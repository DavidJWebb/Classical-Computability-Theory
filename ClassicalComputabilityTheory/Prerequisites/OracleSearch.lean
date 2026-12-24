import PaperLib.Computability.TuringDegree.DoubleJumpTree
import PaperLib.Computability.TuringDegree.DeltaTwo
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Primrec.List

/-! # Finite tests and searches with a set oracle -/

open scoped Computability
open TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy

namespace Computability.OracleSearch

variable {α β : Type} [Primcodable α] [Primcodable β] {Z B : Set ℕ} {p : α → Prop}

noncomputable def bit (p : Prop) : Bool := by classical exact decide p

@[simp] theorem bit_iff {p : Prop} : bit p = true ↔ p := by simp [bit]

theorem compute_bit (h : IsSigma Z 0 p) :
    ComputableIn {Z.oracle} (fun x ↦ bit (p x)) := by
  obtain ⟨b, hb, he⟩ := isSigma_zero_iff.mp h
  exact RecursiveIn.of_eq hb fun x ↦ congrArg Part.some (Bool.eq_iff_iff.mpr
    ((he x).trans bit_iff.symm))

theorem neg (h : IsSigma Z 0 p) : IsSigma Z 0 (fun x ↦ ¬ p x) :=
  isSigma_not_iff.mpr (isPi_zero_iff.mpr h)

theorem lift_oracle (h : IsSigma Z 0 p) (hb : Z.oracle ≤ᵀ B.oracle) : IsSigma B 0 p :=
  isSigma_zero_iff.mpr ⟨_, ComputableIn.mono_oracle hb (compute_bit h), fun _ ↦ bit_iff⟩

theorem prim {p : α → Prop} (h : PrimrecPred p) : IsSigma Z 0 p :=
  lift_oracle (isSigma_zero_empty_iff_computablePred.mpr h.computablePred)
    (Set.empty_turingReducible _)

theorem by_jump (h : IsSigma Z 1 p) : IsSigma Z.jump 0 p := by
  classical
  obtain ⟨b, hb, he⟩ := isSigma_one_iff.mp h
  exact isSigma_zero_iff.mpr ⟨_, TuringDegree.computableIn_jump_decide_exists
    (P := fun x n ↦ b (x, n)) hb, fun x ↦ decide_eq_true_iff.trans (he x).symm⟩

theorem re_jump (h : REPred p) : IsSigma (∅ : Set ℕ).jump 0 p :=
  by_jump (isSigma_one_empty_iff_rePred.mpr h)

theorem re_in (Z : Set ℕ) (h : REPred p) : IsSigma Z 1 p := by
  obtain ⟨b, hb, he⟩ := isSigma_one_iff.mp (isSigma_one_empty_iff_rePred.mpr h)
  exact isSigma_one_iff.mpr ⟨b, ComputableIn.mono_oracle (Set.empty_turingReducible _) hb, he⟩

theorem choose_bit {c : α → Bool} {u v : α → β}
    (hc : ComputableIn {Z.oracle} c) (hu : ComputableIn {Z.oracle} u)
    (hv : ComputableIn {Z.oracle} v) :
    ComputableIn {Z.oracle} (fun a ↦ bif c a then u a else v a) :=
  (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).computableIn.comp (hc.pair (hu.pair hv))

theorem all_lt {p : α × ℕ → Prop} {n : α → ℕ}
    (hn : ComputableIn {Z.oracle} n) (h : IsSigma Z 0 p) :
    IsSigma Z 0 (fun a ↦ ∀ i < n a, p (a, i)) := by
  obtain ⟨b, hb, he⟩ := isSigma_zero_iff.mp h
  have hm : ComputableIn {Z.oracle} (fun a ↦ (List.range (n a)).map (fun i ↦ b (a, i))) :=
    TuringDegree.computableIn_list_map (Primrec.list_range.computableIn.comp hn) hb
  have ha : Primrec (fun l : List Bool ↦ l.all id) := Primrec.list_all Primrec.id Primrec.snd
  exact isSigma_zero_iff.mpr ⟨_, ha.computableIn.comp hm, fun a ↦ by
    simp [List.all_eq_true, he]⟩

theorem some_lt {p : α × ℕ → Prop} {n : α → ℕ}
    (hn : ComputableIn {Z.oracle} n) (h : IsSigma Z 0 p) :
    IsSigma Z 0 (fun a ↦ ∃ i < n a, p (a, i)) :=
  (neg (all_lt hn (neg h))).of_eq fun _ ↦ by push Not; rfl

theorem search {p : α × ℕ → Prop} (h : IsSigma Z 0 p) (ht : ∀ a, ∃ i, p (a, i)) :
    ∃ f, ComputableIn {Z.oracle} f ∧ ∀ a, p (a, f a) := by
  obtain ⟨b, hb, he⟩ := isSigma_zero_iff.mp h
  have hh (a) : ∃ i, b (a, i) = true := (ht a).imp fun _ ↦ (he _).mpr
  exact ⟨_, TuringDegree.computableIn_find_of_forall_exists (P := fun a i ↦ b (a, i)) hb hh,
    fun a ↦ (he _).mp (Nat.find_spec (hh a))⟩

theorem find_in_list [Inhabited β] {L : α → List β} {p : α × β → Prop}
    (hl : ComputableIn {Z.oracle} L) (h : IsSigma Z 0 p) (d : β) :
    ComputableIn {Z.oracle} (fun a ↦ ((L a).find? (fun y ↦ bit (p (a, y)))).getD d) := by
  have hm : ComputableIn {Z.oracle}
      (fun a ↦ (L a).map fun y ↦ (y, bit (p (a, y)))) :=
    TuringDegree.computableIn_list_map hl (ComputableIn.snd.pair (compute_bit h))
  have hf : Primrec (fun l : List (β × Bool) ↦ ((l.find? Prod.snd).map Prod.fst).getD d) :=
    Primrec.option_getD.comp (Primrec.option_map
      (Primrec.list_find? Primrec.id (Primrec.snd.comp Primrec.snd).to₂)
      (Primrec.fst.comp Primrec.snd).to₂) (Primrec.const d)
  refine RecursiveIn.of_eq (hf.computableIn.comp hm) fun a ↦ congrArg Part.some ?_
  simp only [List.find?_map, Option.map_map, Function.comp_def]
  simp

end Computability.OracleSearch
