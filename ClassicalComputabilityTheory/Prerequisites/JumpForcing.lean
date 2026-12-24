import ClassicalComputabilityTheory.Prerequisites.JumpTable

/-!
# Finite conditions for jump inversion

A condition consists of a prefix x and a list F of jump indices
forced to diverge. At each prefix we recompute the greedy list of
the Low Basis construction up to the current priority.
-/

open Computability PiNat SuperlowBasis Encodable

namespace Computability.DowneyMiller

abbrev Word := List Bool
abbrev Condition := Word × List ℕ

variable {P : Set (ℕ → Bool)} {x y z : Word} {F : List ℕ} {n m : ℕ}

def Live (P : Set (ℕ → Bool)) (x : Word) (F : List ℕ) : Prop :=
  ∃ X ∈ remaining P jumpOpen F, X ∈ wordCylinder x

theorem Live.shorten (h : Live P y F) (hxy : x <+: y) : Live P x F := by
  obtain ⟨X, hX, hy⟩ := h
  exact ⟨X, hX, wordCylinder_subset_wordCylinder_iff.mpr hxy hy⟩

theorem Live.weaken {G : List ℕ} (h : Live P x F) (hG : G ⊆ F) : Live P x G := by
  obtain ⟨X, ⟨hX, ha⟩, hx⟩ := h
  exact ⟨X, ⟨hX, fun i hi ↦ ha i (hG hi)⟩, hx⟩

/-- Uniform recognition of inconsistent conditions by compactness. -/
theorem re_dead (hp : IsEffectivePi01Class P) :
    REPred (fun q : Condition ↦ ¬ Live P q.1 q.2) := by
  obtain ⟨W, hw, he⟩ := isEffectivePi01Class_iff.mp hp
  have h₁ : REPred (fun q : Condition × Word ↦ W q.2) := hw.comp Computable.snd
  have h₂ : REPred (fun q : Condition × Word ↦
      ∃ i ∈ q.1.2, JumpPrefix.halts i q.2 = true) :=
    PaperLib.REPred.exists_mem_list (Computable.snd.comp Computable.fst)
      (PaperLib.REPred.preimage (Computable.snd.pair (Computable.snd.comp Computable.fst))
        (show REPred (fun q : ℕ × Word ↦ JumpPrefix.halts q.1 q.2 = true) from
          (JumpPrefix.primrec_halts.comp Primrec.fst Primrec.snd).to_comp.computablePred.to_re))
  have h₃ : REPred (fun q : Condition × Word ↦
      q.2.length = q.1.1.length ∧ q.2 ≠ q.1.1) :=
    ((Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))).and
      (Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).not).computablePred.to_re
  refine (rePred_cover (h₁.or (h₂.or h₃))).of_eq fun ⟨x, F⟩ ↦ ?_
  constructor
  · rintro h ⟨X, ⟨hX, ha⟩, hx⟩
    obtain ⟨σ, hσ | (⟨i, hi, hh⟩ | ⟨hl, hn⟩), hm⟩ := h X
    · exact (show X ∈ Pᶜ by rw [he]; exact Set.mem_iUnion₂.mpr ⟨σ, hσ, hm⟩) hX
    · exact ha i hi (Set.mem_iUnion₂.mpr ⟨σ, hh, hm⟩)
    · exact hn ((mem_wordCylinder_iff_prefixWord.mp hm).symm.trans
        (hl.symm ▸ mem_wordCylinder_iff_prefixWord.mp hx))
  · intro hn X
    by_cases hx : X ∈ wordCylinder x
    · by_cases hX : X ∈ P
      · have ha : ¬ ∀ i ∈ F, X ∉ jumpOpen i := fun h ↦ hn ⟨X, ⟨hX, h⟩, hx⟩
        push Not at ha
        obtain ⟨i, hi, hm⟩ := ha
        obtain ⟨σ, hh, hσ⟩ := Set.mem_iUnion₂.mp hm
        exact ⟨σ, Or.inr (Or.inl ⟨i, hi, hh⟩), hσ⟩
      · have hm : X ∈ Pᶜ := hX
        rw [he] at hm
        obtain ⟨σ, hσ, hm⟩ := Set.mem_iUnion₂.mp hm
        exact ⟨σ, Or.inl hσ, hm⟩
    · exact ⟨prefixWord X x.length, Or.inr (Or.inr ⟨length_prefixWord _ _,
        mem_wordCylinder_iff_prefixWord.mpr.mt hx⟩), prefixWord_self_mem_wordCylinder _ _⟩

def Child (P : Set (ℕ → Bool)) (x : Word) (F : List ℕ) (n : ℕ) (y : Word) : Prop :=
  y.length = n ∧ x <+: y ∧ Live P y F

theorem Live.child (h : Live P x F) (hn : x.length ≤ n) : ∃ y, Child P x F n y := by
  obtain ⟨X, hX, hx⟩ := h
  exact ⟨prefixWord X n, length_prefixWord _ _, (mem_wordCylinder_iff_isPrefix hn).mp hx,
    X, hX, prefixWord_self_mem_wordCylinder _ _⟩

/-- A universal condition on live children of a fixed length is c.e.
when the comparison on finite words is decidable. -/
theorem re_children (hp : IsEffectivePi01Class P) {T : Word → Word → Prop}
    (ht : PrimrecRel T) :
    REPred (fun q : Condition × Word ↦
      ∀ z, Child P q.1.1 q.1.2 q.2.length z → T q.2 z) := by
  have hr : REPred (fun q : (Condition × Word) × Word ↦
      (¬ q.1.1.1 <+: q.2) ∨ (¬ Live P q.2 q.1.1.2) ∨ T q.1.2 q.2) :=
    (List.primrecRel_isPrefix.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      Primrec.snd).not.computablePred.to_re.or
      ((PaperLib.REPred.preimage (Computable.snd.pair (Computable.snd.comp
        (Computable.fst.comp Computable.fst))) (re_dead hp)).or
        (ht.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).computablePred.to_re)
  refine (PaperLib.REPred.forall_mem_list (primrec_wordsOfLength.comp
    (Primrec.list_length.comp Primrec.snd)).to_comp hr).of_eq fun q ↦ ?_
  simp only [mem_wordsOfLength, Child]
  exact forall_congr' fun z ↦ by tauto

noncomputable def bad (P : Set (ℕ → Bool)) (x : Word) (F : List ℕ) : Bool := by
  classical
  exact decide (¬ Live P x F)

theorem bad_iff : bad P x F = true ↔ ¬ Live P x F := by simp [bad]

noncomputable abbrev avoid (P : Set (ℕ → Bool)) (x : Word) := kept (bad P x)

theorem avoid_mono (P : Set (ℕ → Bool)) (x : Word) (h : n ≤ m) :
    avoid P x n ⊆ avoid P x m := by
  induction m, h using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ m _ ih =>
    unfold avoid at *
    rw [kept_succ]
    cases bad P x (m :: kept (bad P x) m)
    · exact List.subset_cons_of_subset _ ih
    · exact ih

theorem live_avoid (h : Live P x []) (n : ℕ) : Live P x (avoid P x n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    unfold avoid
    rw [kept_succ]
    cases he : bad P x (n :: kept (bad P x) n)
    · exact Classical.byContradiction fun hn ↦ Bool.noConfusion (he.symm.trans (bad_iff.mpr hn))
    · exact ih

/-- Extending a prefix consistently with its first n decisions
preserves all of them, including the positive decisions. -/
theorem avoid_eq (hxy : x <+: y) (h : Live P y (avoid P x n)) :
    avoid P y n = avoid P x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (h.weaken (avoid_mono P x (Nat.le_succ _)))
    unfold avoid at *
    rw [kept_succ] at h
    rw [kept_succ, kept_succ, he]
    cases hx : bad P x (n :: kept (bad P x) n) with
    | true =>
      rw [bad_iff.mpr (fun hy ↦ bad_iff.mp hx (hy.shorten hxy))]
    | false =>
      rw [hx] at h
      change Live P y (n :: kept (bad P x) n) at h
      rw [Bool.eq_false_iff.mpr (fun hy ↦ bad_iff.mp hy h)]

end Computability.DowneyMiller
