import ClassicalComputabilityTheory.Prerequisites.BinaryTrees
import ClassicalComputabilityTheory.Prerequisites.JumpTable
import ClassicalComputabilityTheory.Prerequisites.MindChanges

/-!
# Superlow Basis Theorem

See Diamondstone, Dzhafarov and Soare (2010), Theorem 3.11.
The class and tree statements use the same representation of a real as a set of naturals.
-/

namespace Computability

/-- **Superlow Basis Theorem**. Every nonempty effective Π⁰₁ class
contains a real whose jump is truth-table reducible to the halting set. -/
theorem IsEffectivePi01Class.exists_superlow {P : Set (ℕ → Bool)}
    (hp : IsEffectivePi01Class P) (hne : P.Nonempty) :
    ∃ A : Set ℕ, A.memBool ∈ P ∧ TruthTableReducible A.jump (∅ : Set ℕ).jump := by
  obtain ⟨A, ha, ht⟩ := hp.exists_jump_table hne
  exact ⟨A, ha, ht.tt⟩

open TauCeti.Approximation PaperLib.Approximation

/-- The quantitative Superlow Basis Theorem with a computable approximation
to A' that starts at zero and changes at most 2^(e+1) - 1 times on input e. -/
theorem IsEffectivePi01Class.exists_superlow_with_bound {P : Set (ℕ → Bool)}
    (hp : IsEffectivePi01Class P) (hne : P.Nonempty) :
    ∃ A : Set ℕ, A.memBool ∈ P ∧ TruthTableReducible A.jump (∅ : Set ℕ).jump ∧
      ∃ p : ℕ → ℕ → Bool, Computable₂ p ∧ (∀ e, p 0 e = false) ∧ Converges p A.jump.memBool ∧
        HasMindChangeBound p (fun e ↦ 2 ^ (e+1) - 1) := by
  obtain ⟨A, ha, ht⟩ := hp.exists_jump_table hne
  exact ⟨A, ha, ht.tt, ht.approximation⟩

end Computability

open Computability

namespace PaperLib.Computability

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
