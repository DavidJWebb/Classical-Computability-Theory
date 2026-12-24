import PaperLib.Computability.AlgorithmicRandomness.KurtzRandom
import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.RE

/-!
# Effective compactness of Cantor space

A c.e. union of cylinders covers Cantor space exactly when it has
a finite subcover. Coverage by a finite list is primitive recursive,
using PaperLib's decomposition of the complement into cylinders.
-/

open Computability PiNat

namespace SuperlowBasis

private theorem covers_iff (L : List (List Bool)) :
    (Set.univ : Set (ℕ → Bool)) ⊆ (⋃ σ ∈ L, wordCylinder σ) ↔ cylinderDiffList [] L = [] := by
  have h := wordCylinder_diff_biUnion_eq_cylinderDiffList [] L
  rw [wordCylinder_nil] at h
  rw [← Set.sdiff_eq_empty, h, Set.iUnion_eq_empty, List.eq_nil_iff_forall_not_mem]
  refine forall_congr' fun σ ↦ ?_
  rw [Set.iUnion_eq_empty]
  exact ⟨fun h' hσ ↦ (wordCylinder_nonempty σ).ne_empty (h' hσ),
    fun h' hσ ↦ (h' hσ).elim⟩

private theorem finite_cover_iff (W : List Bool → Prop) :
    (∀ X : ℕ → Bool, ∃ σ, W σ ∧ X ∈ wordCylinder σ) ↔
      ∃ L : List (List Bool), (∀ σ ∈ L, W σ) ∧ cylinderDiffList [] L = [] := by
  classical
  constructor
  · intro h
    let U (σ : Subtype W) := wordCylinder σ.val
    have hc : Set.univ ⊆ ⋃ σ, U σ := by
      intro X _
      obtain ⟨σ, hw, hx⟩ := h X
      exact Set.mem_iUnion.mpr ⟨⟨σ, hw⟩, hx⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
      (fun σ ↦ isOpen_wordCylinder σ.val) hc
    refine ⟨s.toList.map Subtype.val, ?_, (covers_iff _).mp ?_⟩
    · intro σ hσ
      obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hσ
      exact τ.property
    · intro X hx
      obtain ⟨σ, hσ, hm⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact Set.mem_iUnion₂.mpr ⟨σ.val, List.mem_map.mpr
        ⟨σ, Finset.mem_toList.mpr hσ, rfl⟩, hm⟩
  · rintro ⟨L, hl, hc⟩ X
    obtain ⟨σ, hσ, hx⟩ := Set.mem_iUnion₂.mp ((covers_iff L).mpr hc (Set.mem_univ X))
    exact ⟨σ, hl σ hσ, hx⟩

/-- Coverage is c.e. uniformly in the parameter of an enumeration. -/
theorem rePred_cover {α : Type} [Primcodable α] {W : α × List Bool → Prop} (hw : REPred W) :
    REPred (fun a ↦ ∀ X : ℕ → Bool, ∃ σ, W (a, σ) ∧ X ∈ wordCylinder σ) := by
  have h₁ : REPred (fun q : α × List (List Bool) ↦ ∀ σ ∈ q.2, W (q.1, σ)) :=
    PaperLib.REPred.forall_mem_list Computable.snd
      (PaperLib.REPred.preimage ((Computable.fst.comp Computable.fst).pair Computable.snd) hw)
  have h₂ : REPred (fun q : α × List (List Bool) ↦ cylinderDiffList [] q.2 = []) :=
    (Primrec.eq.comp (primrec_cylinderDiffList.comp (Primrec.const []) Primrec.snd)
      (Primrec.const [])).computablePred.to_re
  exact (PaperLib.REPred.exists_primcodable (h₁.and h₂)).of_eq fun a ↦
    (finite_cover_iff (fun σ ↦ W (a, σ))).symm

variable {P : Set (ℕ → Bool)} {U : ℕ → Set (ℕ → Bool)}

/-- The part of P left after avoiding the open sets indexed by F. -/
def remaining (P : Set (ℕ → Bool)) (U : ℕ → Set (ℕ → Bool)) (F : List ℕ) :
    Set (ℕ → Bool) := {X | X ∈ P ∧ ∀ i ∈ F, X ∉ U i}

theorem remaining_closed (hp : IsEffectivePi01Class P) (hu : IsUniformCEOpenSeq U)
    (F : List ℕ) : IsClosed (remaining P U F) := by
  have he : remaining P U F = P ∩ ⋂ i ∈ F, (U i)ᶜ := by
    ext X
    simp only [remaining, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
  rw [he]
  exact hp.isClosed.inter (isClosed_iInter fun i ↦
    isClosed_iInter fun _ ↦ (hu.isOpen i).isClosed_compl)

/-- Emptiness is uniformly c.e. in the list of open sets to avoid. -/
theorem rePred_empty_remaining (hp : IsEffectivePi01Class P) (hu : IsUniformCEOpenSeq U) :
    REPred (fun F ↦ ¬ (remaining P U F).Nonempty) := by
  obtain ⟨W, hw, hp'⟩ := isEffectivePi01Class_iff.mp hp
  obtain ⟨V, hv, hu'⟩ := hu
  have h₁ : REPred (fun q : List ℕ × List Bool ↦ W q.2) :=
    PaperLib.REPred.preimage Computable.snd hw
  have h₂ : REPred (fun q : List ℕ × List Bool ↦ ∃ i ∈ q.1, V (i, q.2)) :=
    PaperLib.REPred.exists_mem_list Computable.fst
      (PaperLib.REPred.preimage (Computable.snd.pair (Computable.snd.comp Computable.fst)) hv)
  refine (rePred_cover (h₁.or h₂)).of_eq fun F ↦ ?_
  constructor
  · rintro h ⟨X, hx, ha⟩
    obtain ⟨σ, hwσ | ⟨i, hi, hvσ⟩, hσ⟩ := h X
    · have he : X ∈ Pᶜ := hp'.symm ▸ Set.mem_iUnion₂.mpr ⟨σ, hwσ, hσ⟩
      exact he hx
    · exact ha i hi (by rw [hu']; exact Set.mem_iUnion₂.mpr ⟨σ, hvσ, hσ⟩)
  · intro h X
    by_cases hx : X ∈ P
    · have h' : ¬ ∀ i ∈ F, X ∉ U i := fun ha ↦ h ⟨X, hx, ha⟩
      push Not at h'
      obtain ⟨i, hi, hm⟩ := h'
      rw [hu'] at hm
      obtain ⟨σ, hvσ, hσ⟩ := Set.mem_iUnion₂.mp hm
      exact ⟨σ, Or.inr ⟨i, hi, hvσ⟩, hσ⟩
    · have hm : X ∈ Pᶜ := hx
      rw [hp'] at hm
      obtain ⟨σ, hwσ, hσ⟩ := Set.mem_iUnion₂.mp hm
      exact ⟨σ, Or.inl hwσ, hσ⟩

end SuperlowBasis
