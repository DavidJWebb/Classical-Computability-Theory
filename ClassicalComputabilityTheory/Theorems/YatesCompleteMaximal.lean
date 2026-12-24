import ClassicalComputabilityTheory.Prerequisites.YatesVerification

/-!
# Yates's Complete Maximal Set Theorem

C. E. M. Yates, *Three theorems on the degrees of recursively enumerable
sets*, Duke Mathematical Journal 32 (1965), 461–468.

The relativized statement measures completeness over the base oracle A.
The construction also gives jump recovery from A together with any
infinite subset of the complement.
-/

open scoped Computability
open Computability.Yates

namespace Set

/-- **Yates's Complete Maximal Set Theorem**, relative to A. -/
theorem exists_complete_maximalIn (A : Set ℕ) :
    ∃ M : Set ℕ, M.IsMaximalIn A ∧ (M.join A).oracle ≡ᵀ A.jump.oracle :=
  ⟨maximalSet A, isMaximalIn A, equivalent_jump A⟩

/-- **Yates's Complete Maximal Set Theorem**. There is a maximal c.e.
set of the same Turing degree as the halting problem. -/
theorem exists_complete_maximal :
    ∃ M : Set ℕ, M.IsCEMaximal ∧ M.oracle ≡ᵀ (∅ : Set ℕ).jump.oracle := by
  obtain ⟨M, hm, he⟩ := exists_complete_maximalIn ∅
  exact ⟨M, isMaximalIn_empty_iff.mp hm, turingReducible_join_left.trans he.1,
    he.2.trans (join_turingReducible .rfl (empty_turingReducible _))⟩

/-- The same witness allows every infinite subset of its complement
to compute the jump relative to A. -/
theorem exists_complete_maximalIn_with_jump_recovery (A : Set ℕ) :
    ∃ M : Set ℕ, M.IsMaximalIn A ∧ (M.join A).oracle ≡ᵀ A.jump.oracle ∧
      ∀ C : Set ℕ, C.Infinite → C ⊆ Mᶜ → A.jump.oracle ≤ᵀ (C.join A).oracle :=
  ⟨maximalSet A, isMaximalIn A, equivalent_jump A, fun _ hi hc ↦
    jump_le_of_infinite_subset hi hc turingReducible_join_right turingReducible_join_left⟩

end Set
