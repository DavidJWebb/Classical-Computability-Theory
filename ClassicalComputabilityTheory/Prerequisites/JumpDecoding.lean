import ClassicalComputabilityTheory.Prerequisites.JumpControl

/-!
# Recognizing a safe stage using the jump of the path

Freeze the constraints at stage k and look for a greatest child in
each of the first n columns. The least column that signals after k
is detected correctly since all its higher-priority constraints have
stabilized. Thus a single finite list of jump queries certifies safety.
-/

open scoped Computability
open TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy
open Computability.OracleSearch

namespace Computability.DowneyMiller

variable {P : Set (ℕ → Bool)} {f : ℕ → ℕ} {S R : Set ℕ} {hit : ℕ → Prop}
variable {e k n : ℕ}

def Report (P : Set (ℕ → Bool)) (f : ℕ → ℕ) (R : Set ℕ) (e k : ℕ) (F : List ℕ) :=
  ∃ s ≥ k, col s = e ∧ Extreme P true (R.oraclePrefix (f s)) F (R.oraclePrefix (f (s+1)))

/-- The quantifier over stages precedes only c.e. tests in R. In
particular the list F is an input fixed before asking the jump. -/
theorem compute_report (hp : IsEffectivePi01Class P) (hf : Splits P f) (R : Set ℕ) :
    IsSigma R.jump 0 (fun q : (ℕ × ℕ) × List ℕ ↦ Report P f R q.1.1 q.1.2 q.2) := by
  have hx : ComputableIn {R.oracle} R.oraclePrefix :=
    TuringDegree.computableIn_list_map Primrec.list_range.computableIn
      ((Set.computableIn_memBool R).comp ComputableIn.snd)
  have ha : IsSigma R 0 (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦ q.1.1.2 ≤ q.2) :=
    prim (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  have hb : IsSigma R 0 (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦ col q.2 = q.1.1.1) :=
    prim (Primrec.eq.comp (primrec_col.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  apply by_jump
  exact IsSigma.exists_nat (ha.succ.and (hb.succ.and
    ((re_in R (re_extreme hp true)).preimage
      (((hx.comp (hf.effective.comp Primrec.snd).computableIn).pair
        (ComputableIn.snd.comp ComputableIn.fst)).pair
        (hx.comp (hf.effective.comp (Primrec.succ.comp Primrec.snd)).computableIn)))))

theorem Path.report_iff (hr : Path P f hit R) (hk : Safe hit e k) :
    Report P f R e k (avoid P (run P f hit k) e) ↔
      ∃ s ≥ k, col s = e ∧ hit s := by
  have hne : P.Nonempty := ⟨_, hr.mem⟩
  refine exists_congr fun s ↦ and_congr_right fun hs ↦ and_congr_right fun hc ↦ ?_
  rw [hr.at_level, hr.at_level, ← stable hr.levels hne hk hs]
  have h := (transition hr.levels hne hit s).2
  unfold depth at h
  cases hb : bit (hit s) with
  | true =>
    rw [hb, hc] at h
    exact iff_of_true h (bit_iff.mp hb)
  | false =>
    rw [hb] at h
    obtain ⟨hl, hx⟩ := run_live hr.levels hne hit s
    have hle := hk.1.trans hs
    exact iff_of_false (not_extreme hr.levels hle hl
      (run_live hr.levels hne hit (s+1)).1 hx h) (fun hh ↦ Bool.noConfusion (hb.symm.trans
        (bit_iff.mpr hh)))

theorem Path.safe_iff (hr : Path P f hit R) (n k : ℕ) :
    Safe hit n k ↔ n ≤ k ∧ ∀ e < n, ¬ Report P f R e k (avoid P (run P f hit k) e) := by
  constructor
  · intro hk
    refine ⟨hk.1, fun e he hh ↦ ?_⟩
    obtain ⟨s, hs, hc, ht⟩ := (hr.report_iff (hk.mono he.le)).mp hh
    exact he.not_ge (hc ▸ hk.2 s hs ht)
  · induction n with
    | zero => exact fun _ ↦ ⟨Nat.zero_le _, fun _ _ _ ↦ Nat.zero_le _⟩
    | succ n ih =>
      rintro ⟨hn, ha⟩
      have hk := ih ⟨(Nat.le_succ n).trans hn, fun i hi ↦ ha i (Nat.lt_succ_of_lt hi)⟩
      refine ⟨hn, fun s hs hh ↦ ?_⟩
      have hle := hk.2 s hs hh
      have hne : col s ≠ n := fun hc ↦ ha n (Nat.lt_succ_self _)
        ((hr.report_iff hk).mpr ⟨s, hs, hc, hh⟩)
      omega

theorem Path.compute_safe (hr : Path P f hit R) (hp : IsEffectivePi01Class P)
    (h : Schedule S hit) :
    IsSigma R.jump 0 (fun q : ℕ × ℕ ↦ Safe hit q.1 q.2) := by
  have hK : K.oracle ≤ᵀ R.jump.oracle :=
    Set.turingReducible_jump_jump (Set.empty_turingReducible _)
  have hx := ComputableIn.mono_oracle hK (compute_run hp hr.levels h)
  have hi : Primrec (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) := Primrec.snd.comp Primrec.fst
  have ha := (ComputableIn.mono_oracle hK (compute_avoid hp)).comp
    ((hx.comp hi.computableIn).pair ComputableIn.snd)
  have ht := (compute_report hp hr.levels R).preimage
    ((ComputableIn.snd.pair (ComputableIn.snd.comp ComputableIn.fst)).pair ha)
  have hall := all_lt (ComputableIn.fst (α := ℕ) (β := ℕ)) (neg ht)
  have hle : IsSigma R.jump 0 (fun q : ℕ × ℕ ↦ q.1 ≤ q.2) :=
    prim (Primrec.nat_le.comp Primrec.fst Primrec.snd)
  exact (hle.and hall).of_eq fun q ↦ (hr.safe_iff q.1 q.2).symm

theorem Path.le_jump (hr : Path P f hit R) (hp : IsEffectivePi01Class P)
    (h : Schedule S hit) : S.oracle ≤ᵀ R.jump.oracle := by
  obtain ⟨k, hk, hsafe⟩ := search (hr.compute_safe hp h) h.exists_safe
  have hK : K.oracle ≤ᵀ R.jump.oracle :=
    Set.turingReducible_jump_jump (Set.empty_turingReducible _)
  exact isSigma_zero_mem_iff_turingReducible.mp
    (((lift_oracle h.compute_seen hK).preimage
      (ComputableIn.id.pair (hk.comp ComputableIn.succ))).of_eq
      fun e ↦ h.seen (hsafe (e+1)) (Nat.lt_succ_self _))

end Computability.DowneyMiller
