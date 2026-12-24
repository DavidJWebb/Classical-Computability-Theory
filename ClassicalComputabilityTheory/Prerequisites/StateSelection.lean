import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.RE

/-!
# Selecting stages by finite binary states

For a computable array of bits, keep the first stage attaining the largest
n-bit state on the tail starting at n, for every n. The selected stages
form an infinite co-c.e. set. If every finite group of the good columns is
simultaneously true arbitrarily late and the other columns are eventually
false, each good column is true at almost all selected stages.
-/

namespace Computability.StateSelection

open scoped Classical

variable {P : ℕ → ℕ → Prop}

/-- The first bit has the greatest weight. -/
private noncomputable def state (P : ℕ → ℕ → Prop) (s n : ℕ) : ℕ :=
  Nat.rec 0 (fun i a ↦ 2 * a + if P s i then 1 else 0) n

private theorem state_succ (P : ℕ → ℕ → Prop) (s n : ℕ) :
    state P s (n + 1) = 2 * state P s n + if P s n then 1 else 0 := rfl

private theorem state_lt (P : ℕ → ℕ → Prop) (s n : ℕ) :
    state P s n < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [state_succ, pow_succ]
    split <;> omega

private theorem state_le {s t n : ℕ} (h : ∀ i < n, P s i → P t i) :
    state P s n ≤ state P t n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨h, hi⟩ := Nat.forall_lt_succ_right.mp h
    have := ih h
    rw [state_succ, state_succ]
    by_cases hs : P s n
    · rw [ite_eq_left hs, ite_eq_left (hi hs)]
      omega
    · rw [ite_eq_right hs]
      omega

private theorem state_lt_of_prefix {s t k n : ℕ} (hk : k ≤ n)
    (h : state P s k < state P t k) : state P s n < state P t n := by
  induction n, hk using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [state_succ, state_succ]
    split_ifs <;> omega

private theorem computable_state (hp : ComputablePred fun p : ℕ × ℕ ↦ P p.1 p.2) :
    Computable₂ (state P) := by
  have hd : Computable fun p : ℕ × ℕ ↦ if P p.1 p.2 then 1 else (0 : ℕ) := by
    simpa only [Bool.cond_decide] using
      (Computable.cond hp.decide (Computable.const 1) (Computable.const (0 : ℕ)))
  exact Computable.nat_rec Computable.snd (Computable.const 0)
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.snd.comp Computable.snd))
      (hd.comp ((Computable.fst.comp Computable.fst).pair
        (Computable.fst.comp Computable.snd)))).to₂

/-- A witness that s is not the first maximum on the tail from n. -/
private def beats (P : ℕ → ℕ → Prop) (s n t : ℕ) : Prop :=
  n ≤ t ∧ (state P s n < state P t n ∨ (state P s n = state P t n ∧ t < s))

private theorem exists_first (P : ℕ → ℕ → Prop) (n : ℕ) :
    ∃ s ≥ n, ¬ ∃ t, beats P s n t := by
  let R (k : ℕ) := ∃ s ≥ n, state P s n = k
  have hm : R (Nat.findGreatest R (2 ^ n)) :=
    Nat.findGreatest_spec (state_lt P n n).le ⟨n, le_rfl, rfl⟩
  have hs := Nat.find_spec hm
  refine ⟨Nat.find hm, hs.1, ?_⟩
  rintro ⟨t, ht, h | ⟨he, hlt⟩⟩
  · have hmax : state P t n ≤ Nat.findGreatest R (2 ^ n) :=
      Nat.le_findGreatest (state_lt P t n).le ⟨t, ht, rfl⟩
    exact h.not_ge (hmax.trans_eq hs.2.symm)
  · exact hlt.not_ge (Nat.find_min' hm ⟨ht, he.symm.trans hs.2⟩)

private theorem rePred_beaten (hp : ComputablePred fun p : ℕ × ℕ ↦ P p.1 p.2) :
    REPred fun p : ℕ × ℕ ↦ ∃ t, beats P p.1 p.2 t := by
  have hs : Computable fun p : (ℕ × ℕ) × ℕ ↦ state P p.1.1 p.1.2 :=
    (computable_state hp).comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst)
  have ht : Computable fun p : (ℕ × ℕ) × ℕ ↦ state P p.2 p.1.2 :=
    (computable_state hp).comp Computable.snd (Computable.snd.comp Computable.fst)
  apply ComputablePred.rePred_exists (p := fun (p : ℕ × ℕ) t ↦ beats P p.1 p.2 t)
  exact ((Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).computablePred).and
    (PaperLib.ComputablePred.or (Primrec.nat_lt.decide.to_comp.comp hs ht).computablePred
      ((Primrec.eq.decide.to_comp.comp hs ht).computablePred.and
        (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).computablePred))

/-- To reject stage s, find a competing stage for each of the finitely
many lengths n ≤ s. A tie at an earlier stage also counts. -/
private theorem rePred_compl_range (hp : ComputablePred fun p : ℕ × ℕ ↦ P p.1 p.2)
    {pick : ℕ → ℕ} (h : ∀ n, n ≤ pick n ∧ ¬ ∃ t, beats P (pick n) n t) :
    REPred (· ∈ (Set.range pick)ᶜ) := by
  have hneq (s n : ℕ) (hn : n ≤ s) : (∃ t, beats P s n t) ↔ pick n ≠ s := by
    constructor
    · rintro ht rfl
      exact (h n).2 ht
    · intro hne
      have hm : ¬ beats P (pick n) n s := fun hb ↦ (h n).2 ⟨s, hb⟩
      refine ⟨pick n, (h n).1, ?_⟩
      unfold beats at hm
      omega
  have hr := PaperLib.REPred.forall_mem_list
    (Primrec.list_range.to_comp.comp Primrec.succ.to_comp) (rePred_beaten hp)
  refine hr.of_eq fun s ↦ ?_
  simp only [List.mem_range, Nat.lt_succ_iff, Set.mem_compl_iff, Set.mem_range]
  constructor
  · rintro ha ⟨n, rfl⟩
    exact (h n).2 (ha n (h n).1)
  · exact fun ha n hn ↦ (hneq s n hn).mpr fun he ↦ ha ⟨n, he⟩

/-- Suppose the columns in G are simultaneously true arbitrarily late in
every finite group, while each column outside G is true only finitely often.
An infinite co-c.e. set of stages eventually satisfies each column in G.
No computability assumption on G is needed. -/
theorem exists_coCE_stages (hp : ComputablePred fun p : ℕ × ℕ ↦ P p.1 p.2)
    {G : Set ℕ}
    (hpos : ∀ k m : ℕ, ∃ s ≥ m, ∀ i < k, i ∈ G → P s i)
    (hneg : ∀ i, i ∉ G → {s | P s i}.Finite) :
    ∃ S : Set ℕ, S.Infinite ∧ REPred (· ∈ Sᶜ) ∧ ∀ e ∈ G, {s ∈ S | ¬ P s e}.Finite := by
  choose pick h using exists_first P
  refine ⟨Set.range pick, Set.infinite_of_forall_exists_gt fun n ↦
    ⟨pick (n+1), ⟨n+1, rfl⟩, (h (n+1)).1⟩, rePred_compl_range hp h, ?_⟩
  intro e he
  -- Discard the finitely many stages with a spurious positive bit before e.
  have hbad : (⋃ i ∈ Set.Iio e \ G, {s | P s i}).Finite :=
    (Set.finite_Iio e).sdiff.biUnion fun i hi ↦ hneg i hi.2
  refine (((Set.finite_Iic e).image pick).union hbad).subset ?_
  rintro s ⟨⟨n, rfl⟩, hn⟩
  by_cases hsmall : n ≤ e
  · exact Or.inl ⟨n, hsmall, rfl⟩
  right
  by_contra hgood
  -- A stage realizing the genuine bits through e would beat a winner missing e.
  obtain ⟨t, ht, ht'⟩ := hpos (e+1) n
  have hle : state P (pick n) e ≤ state P t e := by
    apply state_le
    intro i hi hsi
    apply ht' i (by omega)
    exact Classical.byContradiction fun hnot ↦
      hgood (Set.mem_iUnion₂.mpr ⟨i, ⟨hi, hnot⟩, hsi⟩)
  apply (h n).2
  refine ⟨t, ht, Or.inl (state_lt_of_prefix (k := e+1) (by omega) ?_)⟩
  rw [state_succ, state_succ, ite_eq_right hn, ite_eq_left (ht' e (by omega) he)]
  omega

end Computability.StateSelection
