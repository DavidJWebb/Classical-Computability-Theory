import ClassicalComputabilityTheory.Prerequisites.PseudojumpConstruction

/-!
# Stabilization in uniform pseudojump inversion

Once columns up to i have stopped changing the oracle, the first observed
convergence on input i protects itself. Its least witnessing time bounds
the use, and no larger column can enumerate below that bound.
-/

open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single TuringDegree.LachlanYates Filter

namespace Computability.JockuschShore

variable (e : Code) (A : Set ℕ)

def extension : Set ℕ := (output e A).join A

noncomputable def realTest (i t : ℕ) : Bool :=
  wMem (aMask (extension e A) t) t (encode e) i

noncomputable def finalRes (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, realTest e A i t = true then Nat.find h else 0

noncomputable def finalTrace (k : ℕ) : ℕ := Nat.pair k (maxBelow k (finalRes e A))

noncomputable def stageHit (s i : ℕ) : Bool := halt e (bits e A s) (aMask A s) i s

noncomputable def bound (s i : ℕ) : ℕ := restraint e (bits e A s) (aMask A s) s i

theorem realTest_iff (i : ℕ) :
    (∃ t, realTest e A i t = true) ↔ i ∈ oracleDomain e (extension e A) := by
  simp only [realTest, exists_wMem_aMask_iff, ofNat_encode, oracleDomain, Set.mem_ofPred_eq]

private theorem bit_limit (x : ℕ) :
    ∀ᶠ s in atTop, ((bits e A s).testBit x = true ↔ x ∈ output e A) := by
  by_cases hx : x ∈ output e A
  · obtain ⟨s, hs⟩ := (show ∃ s, (bits e A s).testBit x = true from hx)
    filter_upwards [eventually_ge_atTop s] with u hu
    refine ⟨fun _ ↦ hx, fun _ ↦ ?_⟩
    induction u, hu using Nat.le_induction with
    | base => exact hs
    | succ u _ ih => exact (entry e A u x).mpr (.inl ih)
  · exact Eventually.of_forall fun s ↦ ⟨fun h ↦ ⟨s,h⟩, fun h ↦ (hx h).elim⟩

private theorem prefix_limit (m : ℕ) :
    ∀ᶠ s in atTop, ∀ z < m, ((bits e A s).testBit z = true ↔ z ∈ output e A) :=
  (eventually_all_finite (Set.finite_Iio m)).mpr fun z _ ↦ bit_limit e A z

private theorem eval_congr {σ τ : ℕ → Option ℕ} {i t : ℕ}
    (h : Set.EqOn σ τ (Set.Iio t)) :
    Code.evaln σ t e i = Code.evaln τ t e i := by
  apply Option.ext
  intro d
  exact ⟨fun hd ↦ Code.evaln_eq_some_of_eqOn hd
    (h.mono (Set.Iio_subset_Iio (Code.evaln_use_le hd))),
    fun hd ↦ Code.evaln_eq_some_of_eqOn hd
      (h.symm.mono (Set.Iio_subset_Iio (Code.evaln_use_le hd)))⟩

private theorem to_real {s m : ℕ} (hms : m ≤ s)
    (hb : ∀ z < m, (bits e A s).testBit z = true ↔ z ∈ output e A)
    (i t : ℕ) (ht : t ≤ m) :
    halt e (bits e A s) (aMask A s) i t = realTest e A i t := by
  rw [halt, realTest, wMem, ofNat_encode, evaln_aAnswers_aMask_eq]
  apply congrArg Option.isSome
  apply eval_congr
  intro z hz
  have hdiv : z / 2 < m := (Nat.div_le_self _ _).trans_lt ((Set.mem_Iio.mp hz).trans_le ht)
  rw [joinAnswers, Code.setAnswers_apply]
  rcases Nat.mod_two_eq_zero_or_one z with he | ho
  · by_cases hx : z / 2 ∈ output e A <;>
      simp [he, extension, Set.mem_join, hb _ hdiv, hx]
  · by_cases hx : z / 2 ∈ A <;>
      simp [ho, indicator_eq_of_lt_aMask (A := A) (hdiv.trans_le hms),
        extension, Set.mem_join, hx]

private def First (p : ℕ → Bool) (m : ℕ) : Prop :=
  p m = true ∧ ∀ t < m, p t = false

private theorem First.transfer {p q : ℕ → Bool} {m : ℕ} (hp : First p m)
    (h : ∀ t ≤ m, p t = q t) : First q m :=
  ⟨by rw [← h m le_rfl, hp.1], fun t ht ↦ by rw [← h _ ht.le, hp.2 t ht]⟩

private theorem bound_spec {s i : ℕ} (h : stageHit e A s i = true) :
    bound e A s i ≤ s ∧ First (halt e (bits e A s) (aMask A s) i) (bound e A s i) := by
  unfold stageHit at h
  simp only [bound, restraint, h, Bool.cond_true]
  have hle := firstTrue_le s (halt e (bits e A s) (aMask A s) i)
  refine ⟨hle, ?_, fun _ ht ↦ firstTrue_min ht⟩
  rcases hle.eq_or_lt with he | hl
  · rw [he, h]
  · exact firstTrue_spec hl

private theorem detect {s i m : ℕ} (hms : m ≤ s)
    (h : First (halt e (bits e A s) (aMask A s) i) m) :
    stageHit e A s i = true ∧ bound e A s i = m := by
  have hh : stageHit e A s i = true := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h.1
    exact Option.isSome_iff_exists.mpr ⟨d, Code.evaln_mono hms hd⟩
  have hf := (bound_spec e A hh).2
  refine ⟨hh, le_antisymm (le_of_not_gt fun hl ↦ ?_) (le_of_not_gt fun hl ↦ ?_)⟩
  · exact Bool.false_ne_true ((hf.2 m hl).symm.trans h.1)
  · exact Bool.false_ne_true ((h.2 _ hl).symm.trans hf.1)

private def Quiet (i s : ℕ) : Prop :=
  ∀ u ≥ s, u.unpair.1 ≤ i → bits e A (u+1) = bits e A u

/-- Higher numbered columns must respect an observed computation as long as
the lower numbered columns do not act. -/
private theorem permanent {s i : ℕ} (hq : Quiet e A i s) (hh : stageHit e A s i = true) :
    i ∈ oracleDomain e (extension e A) := by
  let m := bound e A s i
  obtain ⟨hms, hf⟩ := bound_spec e A hh
  have frozen (u : ℕ) (hu : s ≤ u) :
      ∀ z < m, (bits e A s).testBit z = (bits e A u).testBit z := by
    induction u, hu using Nat.le_induction with
    | base => exact fun _ _ ↦ rfl
    | succ u hu ih =>
      rcases le_or_gt u.unpair.1 i with hk | hk
      · rw [hq u hu hk]
        exact ih
      have hfirst : First (halt e (bits e A u) (aMask A u) i) m := by
        refine hf.transfer fun t ht ↦ congrArg Option.isSome (eval_congr e ?_)
        exact eqOn_joinAnswers_aMask (ht.trans hms) hu (fun z hz ↦ ih z (hz.trans_le ht))
      have hm : m ≤ trace e A u u.unpair.1 := by
        rw [show m = bound e A s i from rfl, ← (detect e A (hms.trans hu) hfirst).2]
        exact (le_maxBelow (f := bound e A u) hk).trans (Nat.right_le_pair _ _)
      intro z hz
      rw [ih z hz, Bool.eq_iff_iff, entry]
      simp [(hz.trans_le hm).ne]
  obtain ⟨u, hu, hp⟩ := ((eventually_ge_atTop s).and (prefix_limit e A m)).exists
  refine (realTest_iff e A i).mp ⟨m, ?_⟩
  rw [← to_real e A hms (fun z hz ↦ by rw [frozen u hu z hz]; exact hp z hz) i m le_rfl]
  exact hf.1

private theorem maxBelow_congr {k : ℕ} {f g : ℕ → ℕ} (h : ∀ j < k, f j = g j) :
    maxBelow k f = maxBelow k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [maxBelow, maxBelow, h k k.lt_succ_self, ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))]

private theorem trace_of_bounds {s k : ℕ}
    (h : ∀ j < k, bound e A s j = finalRes e A j) :
    trace e A s k = finalTrace e A k :=
  congrArg (Nat.pair k) (maxBelow_congr h)

private theorem quiet_limit {i : ℕ}
    (h : ∀ j < i, ∀ᶠ s in atTop, bound e A s j = finalRes e A j) :
    ∀ᶠ s in atTop, Quiet e A i s := by
  have hb : ∀ᶠ s in atTop, ∀ j < i, bound e A s j = finalRes e A j :=
    (eventually_all_finite (Set.finite_Iio i)).mpr h
  have hx : ∀ᶠ s in atTop, ∀ k ≤ i,
      ((bits e A s).testBit (finalTrace e A k) = true ↔ finalTrace e A k ∈ output e A) :=
    (eventually_all_finite (Set.finite_Iic i)).mpr fun k _ ↦ bit_limit e A _
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hb.and hx)
  filter_upwards [eventually_ge_atTop n] with s hs
  intro u hu hk
  obtain ⟨hb', hx'⟩ := hn u (hs.trans hu)
  apply Nat.eq_of_testBit_eq
  intro z
  rw [Bool.eq_iff_iff, entry]
  refine or_iff_left_of_imp ?_
  rintro ⟨rfl, hr⟩
  have htr := trace_of_bounds e A (k := u.unpair.1)
    (fun j hj ↦ hb' j (hj.trans_le hk))
  rw [htr, hx' _ hk]
  exact ⟨u+1, (entry e A u _).mpr (.inr ⟨htr.symm, htr ▸ hr⟩)⟩

/-- Simultaneous stabilization of the domain approximation and the restraints. -/
theorem converges (i : ℕ) :
    ∀ᶠ s in atTop, (stageHit e A s i = true ↔ i ∈ oracleDomain e (extension e A)) ∧
      bound e A s i = finalRes e A i := by
  classical
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : ∃ t, realTest e A i t = true
    · let m := Nat.find h
      have hf : First (realTest e A i) m :=
        ⟨Nat.find_spec h, fun _ ht ↦ Bool.eq_false_iff.mpr (Nat.find_min h ht)⟩
      filter_upwards [eventually_ge_atTop m, prefix_limit e A m] with s hs hb
      have hd := detect e A hs (hf.transfer fun t ht ↦ (to_real e A hs hb i t ht).symm)
      exact ⟨iff_of_true hd.1 ((realTest_iff e A i).mp h), by rw [finalRes, dite_eq_left h]; exact hd.2⟩
    · have hq := quiet_limit e A (i := i) fun j hj ↦ (ih j hj).mono fun _ hs ↦ hs.2
      filter_upwards [hq] with s hs
      have hn := mt (realTest_iff e A i).mpr h
      have hh := mt (permanent e A hs) hn
      refine ⟨iff_of_false hh hn, ?_⟩
      unfold stageHit at hh
      simp [bound, restraint, hh, finalRes, h]

theorem trace_limit (k : ℕ) : ∀ᶠ s in atTop, trace e A s k = finalTrace e A k := by
  have hb : ∀ᶠ s in atTop, ∀ j < k, bound e A s j = finalRes e A j :=
    (eventually_all_finite (Set.finite_Iio k)).mpr fun j _ ↦
      (converges e A j).mono fun _ hs ↦ hs.2
  exact hb.mono fun _ h ↦ trace_of_bounds e A h

end Computability.JockuschShore
