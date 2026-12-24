import ClassicalComputabilityTheory.Theorems.SuperlowBasis
import TauCeti.Computability.Jump.Low

/-!
# Low Basis Theorem

Jockusch and Soare (1972). See Diamondstone, Dzhafarov and Soare (2010), Theorem 3.8.
-/

namespace Computability

/-- **Low Basis Theorem**. Every nonempty effective Π⁰₁ class contains a low real. -/
theorem IsEffectivePi01Class.exists_low {P : Set (ℕ → Bool)}
    (hp : IsEffectivePi01Class P) (hne : P.Nonempty) :
    ∃ A : Set ℕ, A.memBool ∈ P ∧ A.Low := by
  obtain ⟨A, ha, ht⟩ := hp.exists_superlow hne
  exact ⟨A, ha, Set.low_iff_jump_turingReducible.mpr ht.turingReducible_oracle⟩

end Computability
