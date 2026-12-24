import ClassicalComputabilityTheory.Prerequisites.PseudojumpVerification

/-!
# Jockusch–Shore pseudojump inversion

C. G. Jockusch, Jr. and R. A. Shore, *Pseudojump operators. I. The r.e. case*,
Trans. Amer. Math. Soc. 275 (1983), Theorem 3.1 and Corollary 3.2.
-/

open scoped Computability
open TauCeti.Oracle.Single PaperLib.ArithmeticalHierarchy TauCeti.ArithmeticalHierarchy

namespace Computability

open JockuschShore

theorem pseudojump_base_le (e : Code) (B : Set ℕ) :
    B.oracle ≤ᵀ (pseudojump e B).oracle := Set.turingReducible_join_right

theorem pseudojump_le_jump (e : Code) (B : Set ℕ) :
    (pseudojump e B).oracle ≤ᵀ B.jump.oracle :=
  Set.join_turingReducible (domain_le e B) B.turingReducible_jump

theorem rePred_pseudojump_empty (e : Code) : REPred (· ∈ pseudojump e ∅) :=
  Set.rePred_join (isSigma_one_empty_iff_rePred.mp (sigma_domain e ∅))
    ((Set.turingReducible_empty_iff ∅).mp .rfl).to_re

/-- **Uniform pseudojump inversion** (Corollary 3.2). The index function
can be chosen primitive recursive, independently of the base oracle.
The lower bound B ≤ᵀ J_(F e)(B) follows from the join. -/
theorem uniform_pseudojump_inversion :
    ∃ F : Code → Code, Primrec F ∧ ∀ (e : Code) (B : Set ℕ),
      ¬ (pseudojump (F e) B).oracle ≤ᵀ B.oracle ∧
      (pseudojump e (pseudojump (F e) B)).oracle ≡ᵀ B.jump.oracle := by
  obtain ⟨F, hf, he⟩ := output_index
  refine ⟨F, hf, fun e B ↦ ?_⟩
  have hx : pseudojump (F e) B = extension e B := by rw [pseudojump, he, extension]
  rw [hx]
  exact ⟨strict e B, upper e B, lower e B⟩

/-- **Pseudojump inversion** (Theorem 3.1). Every pseudojump takes a
noncomputable c.e. set to the degree of the halting problem. -/
theorem exists_pseudojump_inversion (e : Code) :
    ∃ A : Set ℕ, REPred (· ∈ A) ∧ ¬ ComputablePred (· ∈ A) ∧
      (pseudojump e A).oracle ≡ᵀ (∅ : Set ℕ).jump.oracle := by
  obtain ⟨F, _, hf⟩ := uniform_pseudojump_inversion
  exact ⟨_, rePred_pseudojump_empty (F e),
    mt (Set.turingReducible_empty_iff _).mpr (hf e ∅).1, (hf e ∅).2⟩

end Computability
