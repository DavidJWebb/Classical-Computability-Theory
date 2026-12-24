import ClassicalComputabilityTheory.Prerequisites.JumpLevels
import ClassicalComputabilityTheory.Theorems.JockuschShorePseudojump

/-!
# A c.e. degree outside every finite high and low level

The Martin–Lachlan–Sacks theorem, via Jockusch and Shore,
*Pseudojump operators. I. The r.e. case* (1983), Corollary 3.4.
-/

open scoped Computability
open TauCeti.Oracle.Single

namespace Computability

/-- A fixed point gives a single pseudojump which strictly raises every
base degree and whose second application has the degree of the jump. -/
theorem exists_half_jump :
    ∃ e : Code, ∀ B, ¬ (pseudojump e B).oracle ≤ᵀ B.oracle ∧
      (pseudojump e (pseudojump e B)).oracle ≡ᵀ B.jump.oracle := by
  obtain ⟨F, hf, hinv⟩ := uniform_pseudojump_inversion
  obtain ⟨e, he⟩ := Code.fixed_point hf.to_comp
  refine ⟨e, fun B ↦ ?_⟩
  have h : oracleDomain (F e) B = oracleDomain e B := by
    ext x
    have hx : Code.eval B.oracle (F e) x = Code.eval B.oracle e x :=
      congrFun (he (B.indicator 1)) x
    exact iff_of_eq (congrArg Part.Dom hx)
  have heq : pseudojump (F e) B = pseudojump e B := by rw [pseudojump, h, pseudojump]
  exact heq ▸ hinv e B

/-- The same index works over every base, simultaneously at all levels. -/
theorem uniform_intermediate_jump_levels :
    ∃ e : Code, ∀ B n, ¬ HighOver B n (pseudojump e B) ∧ ¬ LowOver B n (pseudojump e B) := by
  obtain ⟨e, h⟩ := exists_half_jump
  have step (n : ℕ) (hl : ∀ B, ¬ LowOver B n (pseudojump e B)) (B : Set ℕ) :
      ¬ HighOver B n (pseudojump e B) :=
    mt (highOver_iff_lowOver _ n (h B).2).mp (hl _)
  have low (n : ℕ) (B : Set ℕ) : ¬ LowOver B n (pseudojump e B) := by
    induction n generalizing B with
    | zero => exact (h B).1
    | succ n ih =>
      exact mt (lowOver_succ_iff_highOver _ n (h B).2).mp (step n ih _)
  exact ⟨e, fun B n ↦ ⟨step n (low n) B, low n B⟩⟩

/-- **Martin–Lachlan–Sacks**. One c.e. degree is neither highₙ nor lowₙ
for any finite n. -/
theorem exists_ce_intermediate_jump_levels :
    ∃ A : Set ℕ, REPred (· ∈ A) ∧ ∀ n, ¬ HighOver ∅ n A ∧ ¬ LowOver ∅ n A := by
  obtain ⟨e, he⟩ := uniform_intermediate_jump_levels
  exact ⟨_, rePred_pseudojump_empty e, he ∅⟩

end Computability
