import SuperlowBasis.Basis
import PaperLib.Computability.AlgorithmicRandomness.BillingsleyDimension

/-!
# The Superlow Basis Theorem for computable binary trees

PaperLib uses two presentations of effectively closed sets. On the
binary alphabet these use the same enumerations of cylinders. The computable tree
characterization and König's lemma then give the tree statement.
-/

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

/-- Every infinite computable binary tree has a superlow path. -/
theorem IsPrefixWordTree.exists_superlow_path {T : Set (List Bool)}
    (ht : IsPrefixWordTree T) (hc : ComputablePred (· ∈ T)) (hi : T.Infinite) :
    ∃ A : Set ℕ, A.memBool ∈ treePaths T ∧ TruthTableReducible A.jump (∅ : Set ℕ).jump := by
  have hp : IsEffectivelyClosedSeqSet (treePaths T) :=
    isEffectivelyClosedSeqSet_iff_exists_computable_tree.mpr ⟨T, hc, ht, rfl⟩
  exact (isEffectivelyClosedSeqSet_iff_isEffectivePi01Class.mp hp).exists_superlow
    (ht.nonempty_treePaths_iff_infinite.mpr hi)

/-- Equivalent formulation using a node at every level and explicit prefixes. -/
theorem exists_superlow_path_of_forall_length {T : Set (List Bool)}
    (hc : ComputablePred (· ∈ T)) (hp : ∀ ⦃σ τ⦄, σ <+: τ → τ ∈ T → σ ∈ T)
    (hi : ∀ n : ℕ, ∃ σ ∈ T, σ.length = n) :
    ∃ A : Set ℕ, (∀ n, A.oraclePrefix n ∈ T) ∧ TruthTableReducible A.jump (∅ : Set ℕ).jump := by
  have ht : IsPrefixWordTree T := hp
  have hinf := ht.nonempty_treePaths_iff_infinite.mp
    (ht.nonempty_treePaths_iff_forall_length.mpr hi)
  obtain ⟨A, ha, hj⟩ := ht.exists_superlow_path hc hinf
  exact ⟨A, fun n ↦ prefixWord_memBool A n ▸ mem_treePaths_iff.mp ha n, hj⟩

end PaperLib.Computability
