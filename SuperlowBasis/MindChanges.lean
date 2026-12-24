import SuperlowBasis.Basis
import PaperLib.Computability.TuringDegree.MindChange

/-!
# A computable bound on changes of the jump

For a fixed input, the list of answers changes at most once per query.
The evaluator returns false on the all-false vector, so there is no
extra change for initialization.
-/

open Filter Computability TauCeti.Approximation PaperLib.Approximation

namespace SuperlowBasis

private theorem changes_map_le {f : ℕ → ℕ → Bool} (hf : HasMindChangeBound f (fun _ ↦ 1))
    (L : List ℕ) (s : ℕ) :
    mindChangesUpTo (fun t (_ : Unit) ↦ L.map (f t)) s () ≤ L.length := by
  induction L with
  | nil => exact le_of_eq (mindChangesUpTo_const (fun _ : Unit ↦ ([] : List Bool)) s ())
  | cons n L ih =>
    have h := mindChangesUpTo_map₂_le List.cons (fun t (_ : Unit) ↦ f t n)
      (fun t (_ : Unit) ↦ L.map (f t)) s ()
    rw [List.length_cons, Nat.add_comm]
    exact h.trans (Nat.add_le_add (hf n s) ih)

private theorem evaluate_false (e : ℕ) (L : List ℕ) {f : ℕ → Bool} (hf : ∀ n, f n = false) :
    evaluate e (L.map f) = false := by
  have h (i : ℕ) : (L.map f).getD i false = false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[i]? <;> simp [hf]
  exact h _

/-- The finite table yields a zero-initialized approximation with at most
2^(n+1) - 1 changes on input n. -/
theorem HasDecisionTable.approximation {A : Set ℕ} (h : HasDecisionTable A) :
    ∃ p : ℕ → ℕ → Bool, Computable₂ p ∧ (∀ x, p 0 x = false) ∧ Converges p A.memBool ∧
      HasMindChangeBound p (fun x ↦ 2 ^ (x+1) - 1) := by
  classical
  obtain ⟨q, hq, hl, he⟩ := h
  obtain ⟨f, hf, h0, hc, hm⟩ := isNCE_one_iff.mpr Set.rePred_mem_jump_empty
  let p (s x : ℕ) := evaluate x ((q x).map (f s))
  have hp : Computable₂ p := primrec_evaluate.to_comp.comp Computable.snd
    (Computable.list_map (hq.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂)
  refine ⟨p, hp, fun x ↦ evaluate_false x (q x) h0, fun x ↦ ?_, fun x s ↦ ?_⟩
  · filter_upwards [hc.eventually_forall_mem (q x).toFinset] with s hs
    have hmap : (q x).map (f s) = (q x).map
        (fun k ↦ @decide (k ∈ (∅ : Set ℕ).jump) (Classical.propDecidable _)) := by
      apply List.map_congr_left
      intro i hi
      have heq := hs i (List.mem_toFinset.mpr hi)
      by_cases hmem : i ∈ (∅ : Set ℕ).jump <;> cases hv : f s i <;>
        simp [hmem, hv] at heq ⊢
    unfold p
    rw [hmap]
    exact Bool.eq_iff_iff.mpr ((he x).symm.trans Set.memBool_eq_true_iff.symm)
  · have h' := mindChangesUpTo_map_le (evaluate x) (fun t (_ : Unit) ↦ (q x).map (f t)) s ()
    dsimp only
    rw [← hl x, Nat.add_sub_cancel]
    exact h'.trans (changes_map_le hm (q x) s)

end SuperlowBasis

namespace Computability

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
