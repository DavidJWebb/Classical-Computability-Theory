import ClassicalComputabilityTheory.Prerequisites.OracleSearch
import ClassicalComputabilityTheory.Prerequisites.KuceraSplitting

/-!
# Choosing an extreme extension with the halting oracle

Order the words at a level by their codes. Being the greatest possible
child is a c.e. condition on a proposed extension. Finding a live child
with this property takes the halting oracle.
-/

open Encodable SuperlowBasis TauCeti.ArithmeticalHierarchy
open Computability.OracleSearch

namespace Computability.DowneyMiller

abbrev K := (∅ : Set ℕ).jump

variable {P : Set (ℕ → Bool)} {x y : Word} {F : List ℕ} {n : ℕ}

theorem compute_bad (hp : IsEffectivePi01Class P) :
    ComputableIn {K.oracle} (fun q : Condition ↦ bad P q.1 q.2) :=
  RecursiveIn.of_eq (compute_bit (re_jump (re_dead hp))) fun _ ↦
    congrArg Part.some (Bool.eq_iff_iff.mpr (bit_iff.trans bad_iff.symm))

theorem compute_avoid (hp : IsEffectivePi01Class P) :
    ComputableIn {K.oracle} (fun q : Word × ℕ ↦ avoid P q.1 q.2) := by
  have hc : ComputableIn {K.oracle} (fun q : (Word × ℕ) × ℕ × List ℕ ↦ q.2.1 :: q.2.2) :=
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).computableIn
  have ht := (compute_bad hp).comp ((ComputableIn.fst.comp ComputableIn.fst).pair hc)
  have hv := choose_bit (Z := K) ht (ComputableIn.snd.comp ComputableIn.snd) hc
  have hh : ComputableIn₂ {K.oracle} (fun q : Word × ℕ ↦ fun p : ℕ × List ℕ ↦
      bif bad P q.1 (p.1 :: p.2) then p.2 else p.1 :: p.2) :=
    RecursiveIn.of_eq hv fun _ ↦ rfl
  exact RecursiveIn.of_eq (ComputableIn.nat_rec (α := Word × ℕ) (β := List ℕ)
    ComputableIn.snd (ComputableIn.const []) hh) fun _ ↦ rfl

def order (b : Bool) (y z : Word) : Prop :=
  bif b then encode z ≤ encode y else encode y ≤ encode z

def Extreme (P : Set (ℕ → Bool)) (b : Bool) (x : Word) (F : List ℕ) (y : Word) : Prop :=
  ∀ z, Child P x F y.length z → order b y z

theorem re_extreme (hp : IsEffectivePi01Class P) (b : Bool) :
    REPred (fun q : Condition × Word ↦ Extreme P b q.1.1 q.1.2 q.2) := by
  apply re_children hp
  cases b
  · exact Primrec.nat_le.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)
  · exact Primrec.nat_le.comp (Primrec.encode.comp Primrec.snd) (Primrec.encode.comp Primrec.fst)

private def Good (P : Set (ℕ → Bool)) (b : Bool) (q : Condition × Word) : Prop :=
  q.1.1 <+: q.2 ∧ Live P q.2 q.1.2 ∧ Extreme P b q.1.1 q.1.2 q.2

noncomputable def pick (P : Set (ℕ → Bool)) (b : Bool) (x : Word) (F : List ℕ) (n : ℕ) : Word :=
  ((wordsOfLength n).find? fun y ↦ bit (Good P b ((x, F), y))).getD []

theorem compute_pick (hp : IsEffectivePi01Class P) (b : Bool) :
    ComputableIn {K.oracle} (fun q : Condition × ℕ ↦ pick P b q.1.1 q.1.2 q.2) := by
  have hg : IsSigma K 0 (Good P b) := by
    have hl : IsSigma K 0 (fun q : Condition ↦ Live P q.1 q.2) :=
      (neg (re_jump (re_dead hp))).of_eq fun _ ↦ not_not
    exact (prim (List.primrecRel_isPrefix.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).and
      ((hl.preimage (ComputableIn.snd.pair (ComputableIn.snd.comp ComputableIn.fst))).and
        (re_jump (re_extreme hp b)))
  exact find_in_list (primrec_wordsOfLength.computableIn.comp ComputableIn.snd)
    (hg.preimage ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd)) []

theorem pick_spec (b : Bool) (h : Live P x F) (hn : x.length ≤ n) :
    Child P x F n (pick P b x F n) ∧ Extreme P b x F (pick P b x F n) := by
  classical
  let D := (wordsOfLength n).toFinset.filter (Child P x F n)
  have hd (z) : z ∈ D ↔ Child P x F n z := by
    simp only [D, Finset.mem_filter, List.mem_toFinset, mem_wordsOfLength]
    exact ⟨And.right, fun hz ↦ ⟨hz.1, hz⟩⟩
  have hne : D.Nonempty := (h.child hn).imp fun _ ↦ (hd _).mpr
  have he : ∃ y ∈ D, ∀ z ∈ D, order b y z := by
    cases b
    · exact D.exists_min_image encode hne
    · exact D.exists_max_image encode hne
  obtain ⟨y, hy, hm⟩ := he
  obtain ⟨hl, hxy, hy'⟩ := (hd _).mp hy
  have hg : Good P b ((x, F), y) :=
    ⟨hxy, hy', fun z hz ↦ hm z ((hd _).mpr (hl ▸ hz))⟩
  let t := fun z ↦ bit (Good P b ((x, F), z))
  have hsome : (wordsOfLength n).find? t ≠ none := fun hh ↦
    List.find?_eq_none.mp hh y (mem_wordsOfLength.mpr hl) (bit_iff.mpr hg)
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hsome
  have ht := List.find?_some hz
  have hgood : Good P b ((x, F), z) := bit_iff.mp ht
  obtain ⟨hp, hlive, hbest⟩ := hgood
  have heq : pick P b x F n = z := by
    change ((wordsOfLength n).find? t).getD [] = z
    rw [hz]; rfl
  rw [heq]
  exact ⟨⟨mem_wordsOfLength.mp (List.mem_of_find?_eq_some hz), hp, hlive⟩, hbest⟩

/-- A least child of a stronger condition cannot be a greatest child
of a weaker one, provided the stronger condition splits. -/
theorem not_extreme {f : ℕ → ℕ} (hf : Splits P f) {s e : ℕ} (he : e ≤ s)
    (hx : x.length = f s) (hy : y.length = f (s+1)) (hl : Live P x [])
    (hm : Extreme P false x (avoid P x s) y) :
    ¬ Extreme P true x (avoid P x e) y := by
  intro hr
  obtain ⟨z, hz, hne⟩ := hf.split s s le_rfl x y hx hy hl
  exact hne (encode_injective (le_antisymm
    (show encode z ≤ encode y from hr z ⟨hz.1, hz.2.1,
      hz.2.2.weaken (avoid_mono P x he)⟩) (hm z hz)))

end Computability.DowneyMiller
