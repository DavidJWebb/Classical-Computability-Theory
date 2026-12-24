import PaperLib.Computability.TuringDegree.LachlanYates.ComplementMarkers
import PaperLib.Computability.TuringDegree.SingleOracle.Enumeration
import TauCeti.Computability.SingleOracle.Recursion
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Join

/-!
# Uniform enumeration from finite oracle data

Compile a primitive recursive stage test into a single oracle program
before choosing the oracle. The program can use a parameter for the
index of another oracle machine.
-/

open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single TuringDegree.LachlanYates

namespace Computability

/-- The domain of program e relative to A. -/
def oracleDomain (e : Code) (A : Set ℕ) : Set ℕ :=
  {x | (Code.eval A.oracle e x).Dom}

/-- The pseudojump of A obtained by adjoining the e-th A-c.e. set.
We put the new set on the even positions and A on the odd positions. -/
def pseudojump (e : Code) (A : Set ℕ) : Set ℕ := (oracleDomain e A).join A

namespace JockuschShore

open Primrec

private theorem pure_code {g : ℕ → ℕ} (hg : Primrec g) :
    ∃ c : Code, ∀ O n, Code.eval O c n = Part.some (g n) := by
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec
    (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hg))
  exact ⟨c, fun O n ↦ by rw [hc]; rfl⟩

/-- Read exactly the first s bits of the base oracle. -/
private theorem mask_code :
    ∃ c : Code, ∀ (A : Set ℕ) a s,
      Code.eval A.oracle c (Nat.pair a s) = Part.some (aMask A s) := by
  let g (n : ℕ) := if n.unpair.2 = 1 then n.unpair.1.unpair.2 ||| 2 ^ n.unpair.1.unpair.1
    else n.unpair.1.unpair.2
  have hg : Primrec g := by
    have ht := Primrec.unpair.comp (fst.comp Primrec.unpair)
    exact Primrec.ite (Primrec.eq.comp (snd.comp Primrec.unpair) (const 1))
      (nat_lor.comp (snd.comp ht) (nat_pow.comp (const 2) (fst.comp ht))) (snd.comp ht)
  obtain ⟨d, hd⟩ := pure_code hg
  refine ⟨.prec .zero (.comp d (.pair .right (.comp .oracle (.comp .left .right)))),
    fun A a s ↦ ?_⟩
  induction s with
  | zero => simp [aMask]
  | succ s ih =>
    rw [Code.eval_prec_succ, ih]
    simp [hd, Seq.seq, g, aMask, Set.oracle_apply]

/-- The search for a successful stage is uniform in the index e and A. -/
theorem compile_test {g : Code × ℕ × ℕ × ℕ → Bool} (hg : Primrec g) :
    ∃ F : Code → Code, Primrec F ∧ ∀ (e : Code) (A : Set ℕ) x,
      x ∈ oracleDomain (F e) A ↔ ∃ s, g (e, aMask A s, s, x) = true := by
  obtain ⟨m, hm⟩ := mask_code
  let test (z : ℕ) := bif g (ofNat Code z.unpair.1.unpair.1.unpair.1,
      z.unpair.2, z.unpair.1.unpair.2, z.unpair.1.unpair.1.unpair.2) then 0 else 1
  have ht : Primrec test := by
    have hs := Primrec.unpair.comp (fst.comp Primrec.unpair)
    have hp := Primrec.unpair.comp (fst.comp hs)
    exact Primrec.cond (hg.comp (((Primrec.ofNat Code).comp (fst.comp hp)).pair
      ((snd.comp Primrec.unpair).pair ((snd.comp hs).pair (snd.comp hp))))) (const 0) (const 1)
  obtain ⟨d, hd⟩ := pure_code ht
  let t : Code := .comp d (.pair (.pair .left .right) m)
  let c : Code := .comp (.rfind' t) (.pair (.pair .left .right) .zero)
  have he (e : Code) (A : Set ℕ) (x s : ℕ) :
      Code.eval A.oracle t (Nat.pair (Nat.pair (encode e) x) s) =
        Part.some (bif g (e, aMask A s, s, x) then 0 else 1) := by
    simp [t, hm, hd, Seq.seq, test]
  refine ⟨fun e ↦ c.curry (encode e), Code.primrec₂_curry.comp (const c) Primrec.encode,
    fun e A x ↦ ?_⟩
  change (Code.eval A.oracle _ _).Dom ↔ _
  rw [Code.eval_curry]
  simp [c, Seq.seq, Code.eval_rfind', he, Part.map_eq_map]
  refine (Nat.rfind_dom (p := fun n ↦ Part.some (g (e, aMask A n, n, x)))).trans ?_
  exact exists_congr fun _ ↦ ⟨fun h ↦ (Part.mem_some_iff.mp h.1).symm,
    fun h ↦ ⟨Part.mem_some_iff.mpr h.symm, fun _ ↦ trivial⟩⟩

/-- The ordinary jump is a pseudojump, uniformly over all base sets. -/
theorem jump_index : ∃ e, ∀ A, (pseudojump e A).oracle ≡ᵀ A.jump.oracle := by
  let e := Code.comp Code.universal (Code.pair (.pair .left .right) (.pair .left .right))
  have he (A : Set ℕ) : oracleDomain e A = A.jump := by
    ext x
    change (Code.eval A.oracle e x).Dom ↔ _
    have hv := Code.eval_universal (A.indicator 1) x x
    simp [e, Seq.seq, Set.mem_jump, show A.oracle = (A.indicator 1 : ℕ → ℕ) by rfl, hv]
  refine ⟨e, fun A ↦ ?_⟩
  rw [pseudojump, he]
  exact ⟨Set.join_turingReducible .rfl A.turingReducible_jump, Set.turingReducible_join_left⟩

end JockuschShore

end Computability
