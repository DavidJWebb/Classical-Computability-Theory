import PaperLib.Computability.TuringDegree.LachlanYates.ComplementMarkers
import TauCeti.Computability.Jump.Basic
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.Primrec.FiniteSet

/-!
# The complete maximal set construction

At each stage compare two markers of the complement. The k-th marker
prefers an element x if the k-th diagonal computation has halted within
x steps. This bit outweighs all k lower bits, which record membership
in the first k oracle-c.e. sets at the current stage.
-/

open scoped Computability
open TuringDegree.LachlanYates PaperLib.Computability

noncomputable section

namespace Computability.Yates

/-- Whether x steps suffice to see the k-th bit of the jump. -/
def seen (A : Set ℕ) (k x : ℕ) : Bool := wMem (aMask A x) x k k

theorem seen_mono {A : Set ℕ} {k x y : ℕ} (h : x ≤ y) (hx : seen A k x = true) :
    seen A k y = true := wMem_aMask_mono h hx

theorem mem_jump_iff_seen (A : Set ℕ) (k : ℕ) :
    k ∈ A.jump ↔ ∃ x, seen A k x = true :=
  Set.mem_jump.trans exists_wMem_aMask_iff.symm

/-- The jump test uses the candidate x as a time bound, while the
ordinary k-state uses the current stage s. -/
def score (A : Set ℕ) (k s x : ℕ) : ℕ :=
  rState (aMask A s) k s x + (bif seen A k x then 2 ^ k else 0)

theorem score_bound (A : Set ℕ) (k s x : ℕ) : score A k s x < 2 ^ (k + 1) := by
  have := rState_lt_two_pow (aMask A s) k s x
  rw [score, pow_succ]
  cases seen A k x <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

theorem score_mono (A : Set ℕ) (k s x : ℕ) :
    score A k s x ≤ score A k (s+1) x :=
  Nat.add_le_add_right (rState_aMask_mono (Nat.le_succ s) k x) _

/-- Stage ⟨⟨k,j⟩,t⟩ compares the k-th and j-th markers. -/
def request (s : ℕ) : ℕ × ℕ := s.unpair.1.unpair

theorem request_late (k j N : ℕ) : ∃ s ≥ N, request s = (k,j) :=
  ⟨Nat.pair (Nat.pair k j) N, Nat.right_le_pair _ _, by simp [request]⟩

/-- Promote marker j to position k by enumerating the intervening interval. -/
def step (A : Set ℕ) (s b : ℕ) : ℕ :=
  let k := (request s).1
  let j := (request s).2
  if k < j ∧ score A k s (marker b k) < score A k s (marker b j)
  then dumpRange b (marker b k) (marker b j)
  else b

/-- The finite set enumerated before stage s, represented as a bit mask. -/
def bits (A : Set ℕ) (s : ℕ) : ℕ := Nat.rec 0 (step A) s

theorem bits_succ (A : Set ℕ) (s : ℕ) : bits A (s+1) = step A s (bits A s) := rfl

/-- The set enumerated over the entire construction. -/
def maximalSet (A : Set ℕ) : Set ℕ := {x | ∃ s, (bits A s).testBit x = true}

section Effectivity

variable {α : Type} [Primcodable α] {A : Set ℕ} {k s x : α → ℕ}

theorem computableIn_seen (hk : ComputableIn {A.oracle} k) (hx : ComputableIn {A.oracle} x) :
    ComputableIn {A.oracle} (fun p ↦ seen A (k p) (x p)) :=
  RecursiveIn.of_eq (primrec_wMem.computableIn.comp
    (((computableIn_aMask A).comp hx).pair (hx.pair (hk.pair hk)))) fun _ ↦ rfl

private theorem computableIn_score (hk : ComputableIn {A.oracle} k)
    (hs : ComputableIn {A.oracle} s) (hx : ComputableIn {A.oracle} x) :
    ComputableIn {A.oracle} (fun p ↦ score A (k p) (s p) (x p)) := by
  have hbonus : Primrec fun p : Bool × ℕ ↦ bif p.1 then 2 ^ p.2 else (0 : ℕ) :=
    Primrec.cond Primrec.fst (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd) (Primrec.const 0)
  exact RecursiveIn.of_eq (Primrec.nat_add.computableIn.comp
    ((primrec_rState.computableIn.comp (((computableIn_aMask A).comp hs).pair
      (hk.pair (hs.pair hx)))).pair
      (hbonus.computableIn.comp ((computableIn_seen hk hx).pair hk)))) fun _ ↦ rfl

end Effectivity

open Primrec in
private theorem computableIn_step (A : Set ℕ) :
    ComputableIn {A.oracle} (fun p : ℕ × ℕ ↦ step A p.1 p.2) := by
  have hr : Primrec fun p : ℕ × ℕ ↦ request p.1 :=
    Primrec.unpair.comp (fst.comp (Primrec.unpair.comp fst))
  have hk := fst.comp hr
  have hj := snd.comp hr
  have hm := primrec₂_marker.comp snd hk
  have hn := primrec₂_marker.comp snd hj
  have hleft := computableIn_score (A := A) hk.computableIn fst.computableIn hm.computableIn
  have hright := computableIn_score (A := A) hk.computableIn fst.computableIn hn.computableIn
  have hd := primrec_dumpRange.comp (snd.pair (hm.pair hn))
  have hchoose : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ ↦
      if p.1.1 < p.1.2 ∧ p.2.1.1 < p.2.1.2 then p.2.2.1 else p.2.2.2 :=
    Primrec.ite ((nat_lt.comp (fst.comp fst) (snd.comp fst)).and
      (nat_lt.comp (fst.comp (fst.comp snd)) (snd.comp (fst.comp snd))))
      (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))
  exact RecursiveIn.of_eq (hchoose.computableIn.comp
    (hr.computableIn.pair ((hleft.pair hright).pair (hd.pair snd).computableIn))) fun _ ↦ rfl

theorem computableIn_bits (A : Set ℕ) : ComputableIn {A.oracle} (bits A) := by
  have hs : ComputableIn₂ {A.oracle} (fun (_ : ℕ) (p : ℕ × ℕ) ↦ step A p.1 p.2) :=
    RecursiveIn.of_eq ((computableIn_step A).comp ComputableIn.snd) fun _ ↦ rfl
  exact RecursiveIn.of_eq
    (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const 0) hs) fun _ ↦ rfl

/-- The entire enumeration is c.e. relative to the base oracle. -/
theorem rePredIn_maximalSet (A : Set ℕ) : REPredIn {A.oracle} (· ∈ maximalSet A) := by
  have h : ComputablePredIn {A.oracle}
      (fun p : ℕ × ℕ ↦ (bits A p.2).testBit p.1 = true) :=
    computablePredIn_iff.mpr ⟨_, Primrec.nat_testBit.computableIn.comp
      (((computableIn_bits A).comp ComputableIn.snd).pair ComputableIn.fst), fun _ ↦ Iff.rfl⟩
  exact h.rePredIn_exists_nat

end Computability.Yates
