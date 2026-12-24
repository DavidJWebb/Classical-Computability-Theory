import ClassicalComputabilityTheory.Prerequisites.PseudojumpRestraints
import PaperLib.Computability.TuringDegree.DeltaTwo
import PaperLib.Computability.TuringDegree.DoubleJumpTree
import TauCeti.Computability.Hierarchy.One

/-! # Reading the jump and diagonalizing at the final column addresses -/

open PaperLib.Computability TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy
open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single TuringDegree.LachlanYates Filter

namespace Computability.JockuschShore

variable (e : Code) (A : Set ℕ)

private theorem entered {x : ℕ} (h : x ∈ output e A) :
    ∃ s, x = trace e A s s.unpair.1 ∧ request (aMask A s) s s.unpair.1 x = true := by
  obtain ⟨s, hs⟩ := h
  induction s with
  | zero => simp [bits] at hs
  | succ s ih =>
    rcases (entry e A s x).mp hs with h | h
    · exact ih h
    · exact ⟨s, h⟩

/-- At the limiting address we act exactly when the request is eventually made.
Earlier addresses in other columns cannot contaminate this bit. -/
private theorem finalTrace_iff (k : ℕ) :
    finalTrace e A k ∈ output e A ↔
    ∃ t, request (aMask A t) t k (finalTrace e A k) = true := by
  constructor
  · intro h
    obtain ⟨s, hx, hr⟩ := entered e A h
    have hk : k = s.unpair.1 := (Nat.pair_eq_pair.mp hx).1
    exact ⟨s, by rwa [← hk] at hr⟩
  · rintro ⟨t, ht⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (trace_limit e A k)
    obtain ⟨s, hs, hk⟩ := visits k (max t N)
    refine ⟨s+1, (entry e A s _).mpr (.inr ?_)⟩
    rw [hk]
    exact ⟨(hN s (le_of_max_le_right hs)).symm, wMem_aMask_mono (le_of_max_le_left hs) ht⟩

theorem even_iff (i : ℕ) : finalTrace e A (2*i) ∈ output e A ↔ i ∈ A.jump := by
  rw [finalTrace_iff, Set.mem_jump]
  simp [request, exists_wMem_aMask_iff]

theorem odd_iff (i : ℕ) :
    finalTrace e A (2*i+1) ∈ output e A ↔
    (Code.eval A.oracle (ofNat Code i) (finalTrace e A (2*i+1))).Dom := by
  rw [finalTrace_iff]
  simp [request, show (2*i+1) / 2 = i by omega, exists_wMem_aMask_iff]

theorem strict : ¬ (extension e A).oracle ≤ᵀ A.oracle := by
  intro h
  have hd : (output e A).oracle ≤ᵀ A.oracle := Set.turingReducible_join_left.trans h
  have hr := (computablePredIn_not_iff.mpr
    (computablePredIn_singleton_iff_turingReducible_oracle.mpr hd)).rePredIn
  obtain ⟨c, hc⟩ := rePredIn_singleton_iff_exists_code.mp hr
  have hx := odd_iff e A (encode c)
  rw [ofNat_encode] at hx
  exact iff_not_self (hx.trans (hc _).symm)

theorem sigma_domain : IsSigma A 1 (· ∈ oracleDomain e A) :=
  rePredIn_singleton_oracle_iff_isSigma_one.mp
    (rePredIn_singleton_iff_exists_code.mpr ⟨e, fun _ ↦ Iff.rfl⟩)

theorem domain_le : (oracleDomain e A).oracle ≤ᵀ A.jump.oracle :=
  (isSigma_one_iff_manyOneReducible_jump.mp (sigma_domain e A)).turingReducible_oracle

private theorem computableIn_stageHit :
    ComputableIn₂ {A.oracle} (stageHit e A) := by
  have hp : Primrec (fun p : ℕ × ℕ × ℕ × ℕ ↦ halt e p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    open Primrec in
      exact pr_halt (const e) fst (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))
  have hq : ComputableIn {A.oracle} (fun p : ℕ × ℕ ↦
      (bits e A p.1, aMask A p.1, p.2, p.1)) :=
    ((computableIn_bits e A).comp ComputableIn.fst).pair
      (((computableIn_aMask A).comp ComputableIn.fst).pair (ComputableIn.snd.pair ComputableIn.fst))
  exact RecursiveIn.of_eq (hp.computableIn.comp hq) fun _ ↦ rfl

/-- The A-computable limit approximation decides the new domain in A'. -/
theorem upper : (pseudojump e (extension e A)).oracle ≤ᵀ A.jump.oracle := by
  have hx : (extension e A).oracle ≤ᵀ A.jump.oracle := by
    obtain ⟨F, _, hf⟩ := output_index
    rw [extension, ← hf e A]
    exact Set.join_turingReducible (domain_le _ _) A.turingReducible_jump
  refine Set.join_turingReducible (isDelta_two_mem_iff_turingReducible_jump.mp
    (isDelta_two_iff_exists_converges_bool.mpr ⟨stageHit e A,
      (oracleDomain e (extension e A)).memBool, computableIn_stageHit e A, ?_,
      fun _ ↦ Set.memBool_eq_true_iff⟩)) hx
  intro i
  filter_upwards [converges e A i] with s hs
  exact Bool.eq_iff_iff.mpr (hs.1.trans Set.memBool_eq_true_iff.symm)

private theorem computableIn_realTest :
    ComputableIn₂ {(extension e A).oracle} (realTest e A) := by
  have hp : ComputableIn {(extension e A).oracle} (fun p : ℕ × ℕ ↦
      (aMask (extension e A) p.2, p.2, encode e, p.1)) :=
    ((computableIn_aMask _).comp ComputableIn.snd).pair
      (ComputableIn.snd.pair ((ComputableIn.const _).pair ComputableIn.fst))
  exact RecursiveIn.of_eq (primrec_wMem.computableIn.comp hp) fun _ ↦ rfl

/-- Query the domain first. In the positive case search for the least halting time. -/
private theorem computableIn_finalRes :
    ComputableIn {(pseudojump e (extension e A)).oracle} (finalRes e A) := by
  classical
  let W := oracleDomain e (extension e A)
  let J := pseudojump e (extension e A)
  let p := fun i t ↦ !W.memBool i || realTest e A i t
  have hw : ComputableIn {J.oracle} W.memBool :=
    ComputableIn.mono_oracle Set.turingReducible_join_left W.computableIn_memBool
  have ht : ComputableIn₂ {J.oracle} (realTest e A) :=
    ComputableIn.mono_oracle Set.turingReducible_join_right (computableIn_realTest e A)
  have hp : ComputableIn₂ {J.oracle} p :=
    (Primrec.dom_bool₂ (fun a b ↦ !a || b)).computableIn.comp ((hw.comp ComputableIn.fst).pair ht)
  have he (i) : ∃ t, p i t = true := by
    by_cases h : i ∈ W
    · obtain ⟨t, ht'⟩ := (realTest_iff e A i).mpr h
      exact ⟨t, by simp [p, ht']⟩
    · exact ⟨0, by simp [p, Bool.eq_false_iff.mpr (mt Set.memBool_eq_true_iff.mp h)]⟩
  refine RecursiveIn.of_eq (TuringDegree.computableIn_find_of_forall_exists hp he)
    fun i ↦ congrArg Part.some ?_
  rw [Nat.find_eq_iff, finalRes]
  split
  · next h =>
    have hb : W.memBool i = true := Set.memBool_eq_true_iff.mpr ((realTest_iff e A i).mp h)
    simpa only [p, hb, Bool.not_true, Bool.false_or] using (Nat.find_eq_iff h).mp rfl
  · next h =>
    have hb : W.memBool i = false :=
      Bool.eq_false_iff.mpr (mt Set.memBool_eq_true_iff.mp (mt (realTest_iff e A i).mpr h))
    simp [p, hb]

theorem computableIn_finalTrace :
    ComputableIn {(pseudojump e (extension e A)).oracle} (finalTrace e A) := by
  let J := pseudojump e (extension e A)
  have hs : ComputableIn₂ {J.oracle}
      (fun (_ : ℕ) (q : ℕ × ℕ) ↦ max q.2 (finalRes e A q.1)) :=
    Primrec.nat_max.computableIn.comp ((ComputableIn.snd.comp ComputableIn.snd).pair
      ((computableIn_finalRes e A).comp (ComputableIn.fst.comp ComputableIn.snd)))
  have hm : ComputableIn {J.oracle} (fun k ↦ maxBelow k (finalRes e A)) := by
    refine RecursiveIn.of_eq (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const 0) hs)
      fun k ↦ congrArg Part.some ?_
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x ↦ max x (finalRes e A k)) ih
  exact Primrec₂.natPair.computableIn.comp (ComputableIn.id.pair hm)

/-- The pseudojump finds each final address and reads the base jump off the even columns. -/
theorem lower : A.jump.oracle ≤ᵀ (pseudojump e (extension e A)).oracle := by
  have hd : (output e A).oracle ≤ᵀ (pseudojump e (extension e A)).oracle :=
    Set.turingReducible_join_left.trans Set.turingReducible_join_right
  have ht := (computableIn_finalTrace e A).comp
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).computableIn
  have hc := (ComputableIn.mono_oracle hd (output e A).computableIn_memBool).comp ht
  exact isSigma_zero_mem_iff_turingReducible.mp (isSigma_zero_iff.mpr
    ⟨_, hc, fun i ↦ Set.memBool_eq_true_iff.trans (even_iff e A i)⟩)

end Computability.JockuschShore
