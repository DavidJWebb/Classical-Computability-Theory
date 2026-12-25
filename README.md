# Classical Computability Theory

An AI-assisted Lean 4 library of (mainly) classical results in computability theory.

## Theorems

| Theorem | Lean declaration | Reference |
| --- | --- | --- |
| [Positive-measure basis theorem and random jump inversion](ClassicalComputabilityTheory/Theorems/DowneyMillerJumpInversion.lean) | `Computability.IsEffectivePi01Class.exists_jump_inversion`, `Computability.exists_random_jump_inversion` | [Downey and Miller (2006), Thm. 1 and Cor. 2](https://doi.org/10.1090/S0002-9939-05-07901-3) |
| [Pseudojump inversion](ClassicalComputabilityTheory/Theorems/JockuschShorePseudojump.lean) | `Computability.exists_pseudojump_inversion`, `Computability.uniform_pseudojump_inversion` | [Jockusch and Shore (1983), Thm. 3.1 and Cor. 3.2][js] |
| [Proper levels of the c.e. high and low hierarchies](ClassicalComputabilityTheory/Theorems/JockuschShoreHierarchy.lean) | `Computability.exists_ce_proper_jump_levels` | [Sacks, as in Jockusch and Shore (1983), Cor. 3.3][js] |
| [A c.e. degree outside every finite high and low level](ClassicalComputabilityTheory/Theorems/JockuschShoreIntermediate.lean) | `Computability.exists_ce_intermediate_jump_levels` | [Martin, Lachlan and Sacks, as in Jockusch and Shore (1983), Cor. 3.4][js] |
| [Major Subset Theorem](ClassicalComputabilityTheory/Theorems/LachlanMajorSubset.lean) | `Set.exists_majorSubset` | [Lachlan (1968), p. 29](https://www.jstor.org/stable/1994768) |
| [Low Basis Theorem](ClassicalComputabilityTheory/Theorems/LowBasis.lean) | `Computability.IsEffectivePi01Class.exists_low` | [Diamondstone, Dzhafarov and Soare (2010), Thm. 3.8][low] |
| [Superlow Basis Theorem](ClassicalComputabilityTheory/Theorems/SuperlowBasis.lean) | `Computability.IsEffectivePi01Class.exists_superlow` | [Diamondstone, Dzhafarov and Soare (2010), Thm. 3.11][superlow] |
| [Complete Maximal Set Theorem](ClassicalComputabilityTheory/Theorems/YatesCompleteMaximal.lean) | `Set.exists_complete_maximalIn` | [Yates (1965), pp. 461–468](https://doi.org/10.1215/S0012-7094-65-03247-3) |

Each file in [Theorems](ClassicalComputabilityTheory/Theorems) contains one named theorem and its variants. Supporting definitions and lemmas live in [Prerequisites](ClassicalComputabilityTheory/Prerequisites).

## Build and import

Run `lake build` with Lean 4.36.0. To use this library in another project, add this entry to its `lakefile.toml`.

```toml
[[require]]
name = "ClassicalComputabilityTheory"
git = "https://github.com/DavidJWebb/Classical-Computability-Theory.git"
rev = "main"
```

Run `lake update ClassicalComputabilityTheory` to pin the revision in your manifest. Use `import ClassicalComputabilityTheory` for the whole library or import a single theorem file.

```lean
import ClassicalComputabilityTheory.Theorems.SuperlowBasis

#check Computability.IsEffectivePi01Class.exists_superlow
```

## Dependencies

[PaperLib](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86) is the only direct Lake dependency. It brings in [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/v4.36.0) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/v4.36.0). The [Lake manifest](lake-manifest.json) records all revisions.

[js]: https://doi.org/10.1090/S0002-9947-1983-0682720-1
[low]: https://projecteuclid.org/journals/notre-dame-journal-of-formal-logic/volume-51/issue-1/%CE%A0-1-0-Classes-Peano-Arithmetic-Randomness-and-Computable-Domination/10.1215/00294527-2010-009.pdf#page=8
[superlow]: https://projecteuclid.org/journals/notre-dame-journal-of-formal-logic/volume-51/issue-1/%CE%A0-1-0-Classes-Peano-Arithmetic-Randomness-and-Computable-Domination/10.1215/00294527-2010-009.pdf#page=9
