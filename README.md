# Classical Computability Theory

An AI-assisted Lean 4 library of classical results for use in other formalizations. The first result is the **Superlow Basis Theorem**.

## Superlow Basis Theorem

Every nonempty effectively closed class $P \subseteq 2^\omega$ contains a real $A$ such that

$$
A' \leq_{\mathrm{tt}} \emptyset'.
$$

The same witness admits a computable approximation to $A'$ starting at the empty set, with at most $2^{e+1}-1$ changes on input $e$. The proof also gives the ordinary Low Basis Theorem.

The main statement uses PaperLib’s `Computability.IsEffectivePi01Class` on Cantor space. A set of naturals represents the witness, and `A.memBool` is its characteristic sequence. The equivalent tree formulation takes a computable, prefix-closed, infinite set of finite binary strings.

## Build and import

This package uses Lean 4.36.0. To build it on its own, run `lake build` in the repository root.

To use the library in another project, add the following dependency to that project's `lakefile.toml`.

```toml
[[require]]
name = "ClassicalComputabilityTheory"
git = "https://github.com/DavidJWebb/Classical-Computability-Theory.git"
rev = "main"
```

Run `lake update ClassicalComputabilityTheory` to record the revision in `lake-manifest.json`. You can also replace `main` with a specific commit. Import `SuperlowBasis` for all statements, or just `SuperlowBasis.Basis` for the class formulation.

```lean
import SuperlowBasis

open Computability

#check IsEffectivePi01Class.exists_superlow
#check IsEffectivePi01Class.exists_superlow_with_bound
#check IsEffectivePi01Class.exists_low
#check IsEffectivePi01Class.exists_tt_membership
#check PaperLib.Computability.IsPrefixWordTree.exists_superlow_path
#check PaperLib.Computability.exists_superlow_path_of_forall_length

example {P : Set (ℕ → Bool)} (hP : IsEffectivePi01Class P) (h : P.Nonempty) :
    ∃ A : Set ℕ, A.memBool ∈ P ∧ TruthTableReducible A.jump (∅ : Set ℕ).jump :=
  hP.exists_superlow h
```

## Proof

The selection argument works for any uniformly c.e. sequence of open sets $(U_e)$. It gives $X\in P$ with $\{e\mid X\in U_e\}\leq_{\mathrm{tt}}\emptyset'$. To obtain the basis theorem, take $U_e$ to consist of the oracles on which program $e$ halts at input $e$.

1. Keep a list $F$ of open sets to avoid. At step $e$, add $e$ if some member of $P$ still avoids every set on the new list. The remaining classes are nested, closed and nonempty. Any point in their intersection belongs to $U_e$ precisely when adding $e$ failed.
2. Failure for a given list is a c.e. condition. The complement of $P$ together with the listed open sets must cover Cantor space. Compactness supplies a finite subcover, and coverage by a finite list of cylinders is decidable.
3. For bit $e$, ask about every nonempty subset of $\{0,\ldots,e\}$ in advance. These $2^{e+1}-1$ answers include every question the construction could need through that step. A fixed primitive recursive evaluator reconstructs the decisions.
4. Approximate each answer using a c.e. enumeration of $\emptyset'$. Each answer changes at most once. The evaluator returns zero on an all-zero vector, so initialization adds no changes.

## Source guide

| Module | Contents |
| --- | --- |
| [Compactness.lean](SuperlowBasis/Compactness.lean) | Uniform c.e. coverage of Cantor space and emptiness of a finite restriction. |
| [TruthTable.lean](SuperlowBasis/TruthTable.lean) | Finite lists of possible questions, their lengths and the truth-table evaluator. |
| [Selection.lean](SuperlowBasis/Selection.lean) | The membership theorem for uniformly c.e. open sequences. |
| [Jump.lean](SuperlowBasis/Jump.lean) | Primitive recursive detection of finite witnesses to a jump computation. |
| [Basis.lean](SuperlowBasis/Basis.lean) | The superlow and low basis theorems for effectively closed classes. |
| [Tree.lean](SuperlowBasis/Tree.lean) | Infinite trees and trees with a node at every level. |
| [MindChanges.lean](SuperlowBasis/MindChanges.lean) | The explicit bound for a zero-initialized approximation to the jump. |

## Dependencies and references

The sole direct Lake dependency is [PaperLib](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86), which supplies effective classes, truth tables, mind-change counters and König’s lemma. [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/v4.36.0) provides oracle computations and the jump. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/v4.36.0) provides computability, finite lists and compactness. The [Lake manifest](lake-manifest.json) records all transitive dependencies.

For the classical result, see Diamondstone, Dzhafarov and Soare, [*Π⁰₁ Classes, Peano Arithmetic, Randomness, and Computable Domination*](https://doi.org/10.1215/00294527-2010-009), Theorem 3.11. The [CSLib Frontier proof](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Computability/LowBasis.html) and [TauCeti’s relativized proof](https://github.com/TauCetiProject/TauCeti/pull/66008) concern the ordinary Low Basis Theorem. This package develops the truth-table argument directly.
