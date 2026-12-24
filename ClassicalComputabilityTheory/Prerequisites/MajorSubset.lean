import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.RE

/-! # Major subsets of c.e. sets -/

namespace Set

/-- B is a major subset of A if both sets are c.e., B is contained in A
with infinite difference, and every c.e. set covering almost all of the
complement of A also covers almost all of the complement of B. -/
structure IsMajorSubset (B A : Set ℕ) : Prop where
  ceSmall : REPred (· ∈ B)
  ceLarge : REPred (· ∈ A)
  sub : B ⊆ A
  infinite : (A \ B).Infinite
  cover : ∀ W : Set ℕ, REPred (· ∈ W) → (Aᶜ \ W).Finite → (Bᶜ \ W).Finite

/-- It suffices to consider exact covers of the complement of A, and
only the part of the complement of B that lies inside A. -/
theorem IsMajorSubset.of_cover {A B : Set ℕ} (ha : REPred (· ∈ A)) (hb : REPred (· ∈ B))
    (hsub : B ⊆ A) (hi : (A \ B).Infinite)
    (h : ∀ W : Set ℕ, REPred (· ∈ W) → Aᶜ ⊆ W → ((A \ B) \ W).Finite) :
    IsMajorSubset B A := by
  refine ⟨hb, ha, hsub, hi, fun W hw hf ↦ ?_⟩
  have hc : Aᶜ ⊆ W ∪ (Aᶜ \ W) := fun _ hx ↦ or_iff_not_imp_left.mpr fun hn ↦ ⟨hx, hn⟩
  have he := h _ (hw.or hf.computablePred.to_re) hc
  refine (he.union hf).subset ?_
  rintro x ⟨hx, hn⟩
  by_cases ha' : x ∈ A
  · exact Or.inl ⟨⟨ha', hx⟩, fun h' ↦ h'.elim hn fun he' ↦ he'.1 ha'⟩
  · exact Or.inr ⟨ha', hn⟩

end Set
