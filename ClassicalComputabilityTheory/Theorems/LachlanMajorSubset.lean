import ClassicalComputabilityTheory.Prerequisites.EntryStates
import ClassicalComputabilityTheory.Prerequisites.MajorSubset
import ClassicalComputabilityTheory.Prerequisites.StateSelection

/-!
# Lachlan's Major Subset Theorem

A. H. Lachlan, *On the lattice of recursively enumerable sets* (1968), p. 29.

Select an infinite co-c.e. set S of stages at which each genuine cover
eventually passes its entry test. The elements enumerated at stages in S
make up the difference between A and the desired major subset.
-/

open PaperLib.Enumeration Computability.EntryStates Computability.StateSelection

/-- **Lachlan's Major Subset Theorem**. Every noncomputable c.e. set
has a major subset. -/
theorem Set.exists_majorSubset {A : Set ℕ}
    (ha : REPred (· ∈ A)) (hn : ¬ ComputablePred (· ∈ A)) :
    ∃ B : Set ℕ, B.IsMajorSubset A := by
  obtain ⟨f, hi, hf, rfl⟩ := PaperLib.rePred_and_infinite_iff_exists_injective_computable_range.mp
    ⟨ha, Set.Infinite.of_not_computablePred hn⟩
  obtain ⟨S, hS, hc, hgood⟩ := exists_coCE_stages (P := test f)
    (G := {e | (Set.range f)ᶜ ⊆ ceSet e}) (computable_test hf)
    (exists_test hf hn) (fun _ h ↦ finite_test hi h)
  have hgap : Set.range f \ (f '' Sᶜ) = f '' S := by
    rw [← Set.image_compl_eq_range_sdiff_image hi, compl_compl]
  refine ⟨f '' Sᶜ, Set.IsMajorSubset.of_cover ha (PaperLib.REPred.image hc hf)
    (Set.image_subset_range _ _) (hgap.symm ▸ hS.image hi.injOn) ?_⟩
  intro W hw hW
  obtain ⟨e, rfl⟩ := rePred_iff_exists_ceSet_eq.mp hw
  rw [hgap]
  refine ((hgood e hW).image f).subset ?_
  rintro _ ⟨⟨s, hs, rfl⟩, hnw⟩
  exact ⟨s, ⟨hs, fun ht ↦ hnw (mem_of_test hi ht)⟩, rfl⟩
