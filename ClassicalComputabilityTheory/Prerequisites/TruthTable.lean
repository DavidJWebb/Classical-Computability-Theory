import PaperLib.Logic.ReverseMathematics.TuringIdeal
import PaperLib.Computability.TuringDegree.DeltaTwo
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Partrec.List

/-!
# A finite truth table for successive decisions

At step e we try to add e to a list of constraints. The test for
inconsistency is c.e. A question at this step is determined by a subset
of the earlier indices together with e, so the entire decision tree
through step e can be queried in advance.
-/

open Computability TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy

namespace SuperlowBasis

/-- Each index is kept unless the proposed list fails the consistency test. -/
def kept (bad : List ℕ → Bool) (n : ℕ) : List ℕ :=
  Nat.rec [] (fun i F ↦ bif bad (i :: F) then F else i :: F) n

theorem kept_succ (bad : List ℕ → Bool) (n : ℕ) :
    kept bad (n+1) = bif bad (n :: kept bad n) then kept bad n else n :: kept bad n := rfl

def decision (bad : List ℕ → Bool) (n : ℕ) := bad (n :: kept bad n)

/-- All nonempty subsets of the first n indices, written in decreasing order. -/
def questions (n : ℕ) : List (List ℕ) :=
  Nat.rec [] (fun i L ↦ L ++ ([] :: L).map (i :: ·)) n

theorem questions_succ (n : ℕ) :
    questions (n+1) = questions n ++ ([] :: questions n).map (n :: ·) := rfl

theorem questions_length (n : ℕ) : (questions n).length + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [questions_succ, List.length_append, List.length_map, List.length_cons, pow_succ]
    omega

theorem primrec_questions : Primrec questions :=
  Primrec.nat_rec₁ [] (Primrec.list_append.comp Primrec.snd
    (Primrec.list_map (Primrec.list_cons.comp (Primrec.const []) Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).to₂

variable {bad : List ℕ → Bool} {i n : ℕ}

private theorem kept_mem (bad : List ℕ → Bool) (i : ℕ) :
    kept bad i ∈ [] :: questions i := by
  induction i with
  | zero => exact List.mem_cons_self
  | succ i ih =>
    rw [kept_succ, questions_succ]
    cases bad (i :: kept bad i)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem ih))
    · rcases List.mem_cons.mp ih with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)

theorem query_mem (bad : List ℕ → Bool) (hi : i < n) :
    i :: kept bad i ∈ questions n := by
  induction n, hi using Nat.le_induction with
  | base =>
    rw [questions_succ]
    exact List.mem_append_right _ (List.mem_map_of_mem (kept_mem bad i))
  | succ n _ ih =>
    rw [questions_succ]
    exact List.mem_append_left _ ih

local instance : BEq (List ℕ) := instBEqOfDecidableEq

/-- Reconstruct the answer to any candidate query from the finite answer vector. -/
def lookup (p : ℕ × List Bool) (F : List ℕ) : Bool :=
  p.2.getD ((questions (p.1+1)).idxOf F) false

theorem primrec_lookup : Primrec₂ lookup :=
  (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst)
    (Primrec.list_idxOf.comp Primrec.snd
      (primrec_questions.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)))) |>.to₂

def evaluate (n : ℕ) (a : List Bool) := decision (lookup (n,a)) n

theorem primrec_evaluate : Primrec₂ evaluate := by
  have h : Primrec₂ (fun p : ℕ × List Bool ↦ kept (lookup p)) := by
    have hc : Primrec (fun t : (ℕ × List Bool) × ℕ × List ℕ ↦ t.2.1 :: t.2.2) :=
      Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
    exact Primrec.nat_rec (Primrec.const [])
      (Primrec.cond (primrec_lookup.comp Primrec.fst hc) (Primrec.snd.comp Primrec.snd) hc).to₂
  exact (primrec_lookup.comp Primrec.id
    (Primrec.list_cons.comp Primrec.fst (h.comp Primrec.id Primrec.fst))).to₂

theorem evaluate_correct (bad : List ℕ → Bool) (n : ℕ) :
    evaluate n ((questions (n+1)).map bad) = decision bad n := by
  let u := lookup (n, (questions (n+1)).map bad)
  have hu (i : ℕ) (hi : i ≤ n) : u (i :: kept bad i) = bad (i :: kept bad i) := by
    simp only [u, lookup, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_idxOf (query_mem bad (Nat.lt_succ_of_le hi)), Option.map_some, Option.getD_some]
  have hk (i : ℕ) (hi : i ≤ n) : kept u i = kept bad i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h := Nat.le_of_succ_le hi
      rw [kept_succ, kept_succ, ih h, hu i h]
  change u (n :: kept u n) = _
  rw [hk n le_rfl]
  exact hu n le_rfl

/-- A truth table with the fixed evaluator above. On input n the query
list has 2^(n+1) - 1 entries, one for each possible nonempty constraint
list. The entries need not be distinct. -/
def HasDecisionTable (A : Set ℕ) : Prop :=
  ∃ q : ℕ → List ℕ, Computable q ∧ (∀ n, (q n).length + 1 = 2 ^ (n+1)) ∧
    ∀ n, n ∈ A ↔ evaluate n ((q n).map
      (fun x ↦ @decide (x ∈ (∅ : Set ℕ).jump) (Classical.propDecidable _))) = true

theorem HasDecisionTable.tt {A : Set ℕ} (h : HasDecisionTable A) :
    TruthTableReducible A (∅ : Set ℕ).jump := by
  obtain ⟨q, hq, _, he⟩ := h
  exact ⟨q, evaluate, hq, primrec_evaluate.to_comp, he⟩

/-- A c.e. consistency failure predicate suffices to compute the query list. -/
theorem decision_table {A : Set ℕ} (hb : REPred (fun L ↦ bad L = true))
    (ha : ∀ e, e ∈ A ↔ decision bad e = true) :
    HasDecisionTable A := by
  classical
  obtain ⟨u, hu, he⟩ := isSigma_one_iff_manyOneReducible_jump.mp
    (isSigma_one_empty_iff_rePred.mpr hb)
  refine ⟨fun n ↦ (questions (n+1)).map u,
    Computable.list_map (primrec_questions.to_comp.comp Computable.succ) (hu.comp Computable.snd).to₂,
    fun n ↦ by simpa only [List.length_map] using questions_length (n+1), fun n ↦ ?_⟩
  have h (L : List ℕ) :
      (@decide (u L ∈ (∅ : Set ℕ).jump) (Classical.propDecidable _)) = bad L :=
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (he L).symm)
  simp only [List.map_map, Function.comp_def, h, evaluate_correct, ha]

end SuperlowBasis
