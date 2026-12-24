import PaperLib.Computability.AlgorithmicRandomness.BillingsleyDimension
import PaperLib.Computability.AlgorithmicRandomness.KurtzRandom

/-! # Effective closedness in binary Cantor space -/

open Computability

namespace PaperLib.Computability

/-- The two PaperLib predicates agree for subsets of binary Cantor space. -/
theorem isEffectivelyClosedSeqSet_iff_isEffectivePi01Class {P : Set (ℕ → Bool)} :
    IsEffectivelyClosedSeqSet P ↔ IsEffectivePi01Class P := by
  constructor
  · rintro ⟨W, hw, he⟩
    exact ⟨(· ∈ W), hw, he⟩
  · rintro ⟨R, hr, he⟩
    exact ⟨{σ | R σ}, hr, he⟩

end PaperLib.Computability
