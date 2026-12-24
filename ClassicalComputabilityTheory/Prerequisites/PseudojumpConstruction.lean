import ClassicalComputabilityTheory.Prerequisites.OracleEnumeration

/-!
# The finite-injury construction for pseudojump inversion

For an oracle A and program e, enumerate D and work with X = D ⊕ A.
At stage ⟨k,t⟩ act in column k. The address exceeds the queries of
all computations currently witnessed on inputs below k. Columns 2i
code the base jump. Columns 2i+1 diagonalize against Wᵢᴬ = Dᶜ.
-/

open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single TuringDegree.LachlanYates

namespace Computability.JockuschShore

/-- With b approximating D and a approximating A, simulate e on i for t steps. -/
def halt (e : Code) (b a i t : ℕ) : Bool :=
  (Code.evaln (joinAnswers b a) t e i).isSome

/-- The first successful time, or zero if there is no success by stage s. -/
def restraint (e : Code) (b a s i : ℕ) : ℕ :=
  bif halt e b a i s then firstTrue s (halt e b a i) else 0

def address (e : Code) (b a s k : ℕ) : ℕ :=
  Nat.pair k (maxBelow k (restraint e b a s))

def request (a s k x : ℕ) : Bool :=
  wMem a s (k / 2) (if k % 2 = 0 then k / 2 else x)

def step (e : Code) (a s b : ℕ) : ℕ :=
  let k := s.unpair.1
  let x := address e b a s k
  bif request a s k x then b ||| 2 ^ x else b

noncomputable def bits (e : Code) (A : Set ℕ) (s : ℕ) : ℕ :=
  Nat.rec 0 (fun t ↦ step e (aMask A t) t) s

def output (e : Code) (A : Set ℕ) : Set ℕ :=
  {x | ∃ s, (bits e A s).testBit x = true}

noncomputable def trace (e : Code) (A : Set ℕ) (s k : ℕ) : ℕ :=
  address e (bits e A s) (aMask A s) s k

theorem entry (e : Code) (A : Set ℕ) (s x : ℕ) :
    (bits e A (s+1)).testBit x = true ↔ (bits e A s).testBit x = true ∨
      x = trace e A s s.unpair.1 ∧ request (aMask A s) s s.unpair.1 x = true := by
  change (step e (aMask A s) s (bits e A s)).testBit x = true ↔ _
  dsimp only [step]
  rw [← show trace e A s s.unpair.1 = address e (bits e A s) (aMask A s) s s.unpair.1 from rfl]
  by_cases hx : x = trace e A s s.unpair.1
  · subst x
    cases request (aMask A s) s s.unpair.1 (trace e A s s.unpair.1) <;> simp
  · cases request (aMask A s) s s.unpair.1 (trace e A s s.unpair.1) <;>
      simp [hx, Ne.symm hx]

theorem visits (k N : ℕ) : ∃ s ≥ N, s.unpair.1 = k :=
  ⟨Nat.pair k N, Nat.right_le_pair _ _, by simp⟩

section Effectivity

open Primrec

variable {α : Type} [Primcodable α] {e : α → Code} {a b s k i x : α → ℕ}

theorem pr_halt (he : Primrec e) (hb : Primrec b) (ha : Primrec a) (hi : Primrec i)
    (hs : Primrec s) : Primrec (fun q ↦ halt (e q) (b q) (a q) (i q) (s q)) :=
  option_isSome.comp ((Code.primrec_evaln primrec_joinAnswers).comp
    ((hb.pair ha).pair (hs.pair (he.pair hi))))

theorem pr_restraint (he : Primrec e) (hb : Primrec b) (ha : Primrec a) (hs : Primrec s)
    (hi : Primrec i) : Primrec (fun q ↦ restraint (e q) (b q) (a q) (s q) (i q)) :=
  Primrec.cond (pr_halt he hb ha hi hs)
    (primrec_firstTrue hs (pr_halt (he.comp fst) (hb.comp fst) (ha.comp fst)
      (hi.comp fst) snd).to₂) (const 0)

theorem pr_address (he : Primrec e) (hb : Primrec b) (ha : Primrec a) (hs : Primrec s)
    (hk : Primrec k) : Primrec (fun q ↦ address (e q) (b q) (a q) (s q) (k q)) :=
  Primrec₂.natPair.comp hk (primrec_maxBelow hk (pr_restraint (he.comp fst)
    (hb.comp fst) (ha.comp fst) (hs.comp fst) snd).to₂)

private theorem pr_request (ha : Primrec a) (hs : Primrec s) (hk : Primrec k) (hx : Primrec x) :
    Primrec (fun q ↦ request (a q) (s q) (k q) (x q)) := by
  have hi := nat_div.comp hk (const 2)
  exact primrec_wMem.comp (ha.pair (hs.pair (hi.pair
    (Primrec.ite (Primrec.eq.comp (nat_mod.comp hk (const 2)) (const 0)) hi hx))))

theorem pr_step (he : Primrec e) (ha : Primrec a) (hs : Primrec s) (hb : Primrec b) :
    Primrec (fun q ↦ step (e q) (a q) (s q) (b q)) := by
  have hk := fst.comp (Primrec.unpair.comp hs)
  have hx := pr_address he hb ha hs hk
  exact Primrec.cond (pr_request ha hs hk hx) (nat_lor.comp hb (nat_pow.comp (const 2) hx)) hb

/-- Simulate all s stages from a single finite oracle prefix. -/
def simulate (e : Code) (a s : ℕ) : ℕ :=
  Nat.rec 0 (fun t ↦ step e (a % 2 ^ t) t) s

theorem simulate_eq (e : Code) (A : Set ℕ) {s u : ℕ} (h : s ≤ u) :
    simulate e (aMask A u) s = bits e A s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hm : aMask A u % 2 ^ s = aMask A s := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow, testBit_aMask, testBit_aMask]
      by_cases hj : j < s
      · simp [hj, (hj.trans (lt_of_lt_of_le (Nat.lt_succ_self s) h))]
      · simp [hj]
    change step _ _ s (simulate _ _ s) = step _ _ s (bits _ _ s)
    rw [hm, ih (Nat.le_of_succ_le h)]

theorem pr_simulate (he : Primrec e) (ha : Primrec a) (hs : Primrec s) :
    Primrec (fun q ↦ simulate (e q) (a q) (s q)) :=
  Primrec.nat_rec' hs (const 0) (pr_step (he.comp fst)
    (nat_mod.comp (ha.comp fst) (nat_pow.comp (const 2) (fst.comp snd)))
    (fst.comp snd) (snd.comp snd)).to₂

/-- The index is primitive recursive in e and works for every A. -/
theorem output_index :
    ∃ F : Code → Code, Primrec F ∧ ∀ (e : Code) (A : Set ℕ), oracleDomain (F e) A = output e A := by
  have h : Primrec (fun q : Code × ℕ × ℕ × ℕ ↦
      (simulate q.1 q.2.1 q.2.2.1).testBit q.2.2.2) :=
    nat_testBit.comp (pr_simulate fst (fst.comp snd) (fst.comp (snd.comp snd)))
      (snd.comp (snd.comp snd))
  obtain ⟨F, hf, he⟩ := compile_test h
  refine ⟨F, hf, fun e A ↦ Set.ext fun x ↦ (he e A x).trans ?_⟩
  exact exists_congr fun s ↦ by rw [simulate_eq e A le_rfl]

theorem computableIn_bits (e : Code) (A : Set ℕ) : ComputableIn {A.oracle} (bits e A) := by
  have h : Primrec (fun q : ℕ × ℕ ↦ simulate e q.1 q.2) := pr_simulate (const e) fst snd
  exact RecursiveIn.of_eq
    (h.computableIn.comp ((computableIn_aMask A).pair ComputableIn.id))
    fun _ ↦ congrArg Part.some (simulate_eq e A le_rfl)

end Effectivity

end Computability.JockuschShore
