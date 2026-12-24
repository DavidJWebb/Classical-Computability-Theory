import ClassicalComputabilityTheory.Prerequisites.TruthTable
import ClassicalComputabilityTheory.Prerequisites.Compactness

/-!
# Choosing a point by decisions about open sets

For each open set Uₑ, avoid it if the closed class remaining after
the previous steps permits this. A point in the intersection of all
the remaining classes belongs to Uₑ exactly when avoidance failed.
-/

open Computability

namespace SuperlowBasis

variable {P : Set (ℕ → Bool)} {U : ℕ → Set (ℕ → Bool)} {bad : List ℕ → Bool}

theorem remaining_cons (P : Set (ℕ → Bool)) (U : ℕ → Set (ℕ → Bool))
    (e : ℕ) (F : List ℕ) :
    remaining P U (e :: F) = remaining P U F \ U e := by
  ext X
  simp only [remaining, Set.mem_ofPred_eq, List.forall_mem_cons, Set.mem_sdiff]
  tauto

private theorem select (hp : IsEffectivePi01Class P) (hne : P.Nonempty)
    (hu : IsUniformCEOpenSeq U)
    (hb : ∀ F, bad F = true ↔ ¬ (remaining P U F).Nonempty) :
    ∃ X ∈ P, ∀ e, X ∈ U e ↔ decision bad e = true := by
  let C (e : ℕ) := remaining P U (kept bad e)
  have hzero : C 0 = P := by
    change remaining P U [] = P
    ext
    simp [remaining]
  have hstep (e : ℕ) :
      C (e+1) = bif decision bad e then C e else C e \ U e := by
    unfold C decision
    rw [kept_succ]
    cases bad (e :: kept bad e)
    · exact remaining_cons P U e _
    · rfl
  have hdec (e : ℕ) : decision bad e = true ↔ ¬ (C e \ U e).Nonempty := by
    rw [decision, hb, remaining_cons]
  have hsub (e : ℕ) : C (e+1) ⊆ C e := by
    rw [hstep]
    cases decision bad e
    · exact Set.sdiff_subset
    · exact Set.Subset.rfl
  have hne' (e : ℕ) : (C e).Nonempty := by
    induction e with
    | zero => rwa [hzero]
    | succ e ih =>
      rw [hstep]
      cases he : decision bad e
      · exact Classical.byContradiction fun h ↦ Bool.noConfusion (he.symm.trans ((hdec e).mpr h))
      · exact ih
  obtain ⟨X, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hsub hne' (hzero.symm ▸ hp.isCompact) (fun _ ↦ remaining_closed hp hu _)
  have h (e : ℕ) := Set.mem_iInter.mp hx e
  refine ⟨X, hzero ▸ h 0, fun e ↦ ?_⟩
  rw [hdec]
  constructor
  · intro he hn
    have h' := h (e+1)
    rw [hstep, Bool.eq_false_iff.mpr ((hdec e).mp.mt (not_not.mpr hn))] at h'
    exact h'.2 he
  · intro hn
    exact Classical.byContradiction fun he ↦ hn ⟨X, h e, he⟩

end SuperlowBasis

namespace Computability

open SuperlowBasis

/-- Given a nonempty effective Π⁰₁ class P and a uniformly c.e. open
sequence U, some X in P has its complete sequence of membership answers
truth-table reducible to the halting problem. -/
theorem IsEffectivePi01Class.exists_membership_table
    {P : Set (ℕ → Bool)} (hp : IsEffectivePi01Class P) (hne : P.Nonempty)
    {U : ℕ → Set (ℕ → Bool)} (hu : IsUniformCEOpenSeq U) :
    ∃ X ∈ P, HasDecisionTable {e | X ∈ U e} := by
  classical
  let bad (F : List ℕ) := decide (¬ (remaining P U F).Nonempty)
  have hb (F : List ℕ) : bad F = true ↔ ¬ (remaining P U F).Nonempty := decide_eq_true_iff
  obtain ⟨X, hx, he⟩ := SuperlowBasis.select hp hne hu hb
  exact ⟨X, hx, decision_table ((rePred_empty_remaining hp hu).of_eq fun F ↦ (hb F).symm) he⟩

theorem IsEffectivePi01Class.exists_tt_membership
    {P : Set (ℕ → Bool)} (hp : IsEffectivePi01Class P) (hne : P.Nonempty)
    {U : ℕ → Set (ℕ → Bool)} (hu : IsUniformCEOpenSeq U) :
    ∃ X ∈ P, TruthTableReducible {e | X ∈ U e} (∅ : Set ℕ).jump := by
  obtain ⟨X, hx, ht⟩ := hp.exists_membership_table hne hu
  exact ⟨X, hx, ht.tt⟩

end Computability
