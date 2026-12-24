import TauCeti.Computability.Jump.Iterate

/-! # Comparing high and low levels over different bases -/

open scoped Computability

namespace Computability

/-- The lowness inequality at level n over B. For B ≤ᵀ A it gives equality
of the n-th jump degrees. -/
def LowOver (B : Set ℕ) (n : ℕ) (A : Set ℕ) : Prop :=
  (Set.jump^[n] A).oracle ≤ᵀ (Set.jump^[n] B).oracle

/-- The highness inequality at level n over B. For A ≤ᵀ B' it gives equality
of the n-th jump degree of A and the (n+1)-st jump degree of B. -/
def HighOver (B : Set ℕ) (n : ℕ) (A : Set ℕ) : Prop :=
  (Set.jump^[n+1] B).oracle ≤ᵀ (Set.jump^[n] A).oracle

variable {B D : Set ℕ} (C : Set ℕ) (n : ℕ)

/-- If D has the degree of B', being high over B means that D is low over C. -/
theorem highOver_iff_lowOver (h : D.oracle ≡ᵀ B.jump.oracle) :
    HighOver B n C ↔ LowOver C n D := by
  have he := Set.turingEquivalent_iterate_jump_iterate_jump h n
  exact ⟨fun hc ↦ he.1.trans hc, fun hd ↦ he.2.trans hd⟩

/-- Switching in the other direction raises the low index by one. -/
theorem lowOver_succ_iff_highOver (h : D.oracle ≡ᵀ B.jump.oracle) :
    LowOver B (n+1) C ↔ HighOver C n D := by
  have he := Set.turingEquivalent_iterate_jump_iterate_jump h n
  exact ⟨fun hc ↦ TuringReducible.trans hc he.2, fun hd ↦ TuringReducible.trans hd he.1⟩

end Computability
