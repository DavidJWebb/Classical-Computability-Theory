import ClassicalComputabilityTheory.Prerequisites.JumpSchedule

/-!
# The path through the class

Ordinary stages preserve s decisions and take a least child.
A signal in column e preserves only e decisions and takes a greatest
child. The prefixes themselves are never retracted.
-/

open scoped Computability
open PiNat SuperlowBasis TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy
open Computability.OracleSearch

namespace Computability.DowneyMiller

noncomputable section

variable {P : Set (ℕ → Bool)} {f : ℕ → ℕ} {S R : Set ℕ} {hit : ℕ → Prop}

def depth (hit : ℕ → Prop) (s : ℕ) := bif bit (hit s) then col s else s

def step (P : Set (ℕ → Bool)) (f : ℕ → ℕ) (hit : ℕ → Prop) (s : ℕ) (x : Word) :=
  pick P (bit (hit s)) x (avoid P x (depth hit s)) (f (s+1))

def run (P : Set (ℕ → Bool)) (f : ℕ → ℕ) (hit : ℕ → Prop) (s : ℕ) : Word :=
  Nat.rec [] (step P f hit) s

private theorem pick_cond (P : Set (ℕ → Bool)) (b : Bool) (x : Word) (F : List ℕ) (n : ℕ) :
    (bif b then pick P true x F n else pick P false x F n) = pick P b x F n := by
  cases b <;> rfl

private theorem compute_step (hp : IsEffectivePi01Class P) (hf : Splits P f) (h : Schedule S hit) :
    ComputableIn {K.oracle} (fun q : ℕ × Word ↦ step P f hit q.1 q.2) := by
  have hb := compute_bit h.effective
  have hd := choose_bit (Z := K) hb primrec_col.computableIn ComputableIn.id
  have ha := (compute_avoid hp).comp ((ComputableIn.snd (α := ℕ) (β := Word)).pair
    (hd.comp ComputableIn.fst))
  have ht (b : Bool) := (compute_pick hp b).comp ((ComputableIn.snd.pair ha).pair
    ((hf.effective.comp (Primrec.succ.comp Primrec.fst)).computableIn))
  have hcond := choose_bit (Z := K) (hb.comp ComputableIn.fst) (ht true) (ht false)
  exact RecursiveIn.of_eq hcond fun q ↦ congrArg Part.some
    (pick_cond P (bit (hit q.1)) q.2 (avoid P q.2 (depth hit q.1)) (f (q.1+1)))

theorem compute_run (hp : IsEffectivePi01Class P) (hf : Splits P f) (h : Schedule S hit) :
    ComputableIn {K.oracle} (run P f hit) := by
  have he := compute_step hp hf h
  have hi : ComputableIn₂ {K.oracle} (fun _ : ℕ ↦ fun q : ℕ × Word ↦ step P f hit q.1 q.2) :=
    RecursiveIn.of_eq (he.comp ComputableIn.snd) fun _ ↦ rfl
  exact RecursiveIn.of_eq
    (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const []) hi) fun _ ↦ rfl

theorem run_live (hf : Splits P f) (hne : P.Nonempty) (hit : ℕ → Prop) (s : ℕ) :
    (run P f hit s).length = f s ∧ Live P (run P f hit s) [] := by
  induction s with
  | zero =>
    obtain ⟨X, hX⟩ := hne
    exact ⟨hf.zero.symm, X, ⟨hX, by simp⟩, by change X ∈ wordCylinder []; simp⟩
  | succ s ih =>
    have h := (pick_spec (bit (hit s)) (live_avoid ih.2 (depth hit s))
      (ih.1.trans_le (hf.grow s).le)).1
    exact ⟨h.1, h.2.2.weaken (List.nil_subset _)⟩

theorem transition (hf : Splits P f) (hne : P.Nonempty) (hit : ℕ → Prop) (s : ℕ) :
    Child P (run P f hit s) (avoid P (run P f hit s) (depth hit s)) (f (s+1))
      (run P f hit (s+1)) ∧
    Extreme P (bit (hit s)) (run P f hit s) (avoid P (run P f hit s) (depth hit s))
      (run P f hit (s+1)) := by
  obtain ⟨hl, h⟩ := run_live hf hne hit s
  exact pick_spec _ (live_avoid h (depth hit s)) (hl.trans_le (hf.grow s).le)

/-- The single real whose prefixes are given by the construction. -/
structure Path (P : Set (ℕ → Bool)) (f : ℕ → ℕ) (hit : ℕ → Prop) (R : Set ℕ) : Prop where
  mem : R.memBool ∈ P
  levels : Splits P f
  at_level : ∀ s, R.oraclePrefix (f s) = run P f hit s

theorem exists_path (hp : IsEffectivePi01Class P) (hf : Splits P f) (hne : P.Nonempty)
    (hit : ℕ → Prop) : ∃ R, Path P f hit R := by
  let C (s) := P ∩ wordCylinder (run P f hit s)
  have hc (s) : IsClosed (C s) := hp.isClosed.inter (isClosed_wordCylinder _)
  have hn (s) : (C s).Nonempty := by
    obtain ⟨X, hX, hm⟩ := (run_live hf hne hit s).2
    exact ⟨X, hX.1, hm⟩
  have hm (s) : C (s+1) ⊆ C s :=
    Set.inter_subset_inter_right _ (wordCylinder_subset_wordCylinder_iff.mpr
      (transition hf hne hit s).1.2.1)
  obtain ⟨X, hX⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hm hn (hc 0).isCompact hc
  let R := {i | X i = true}
  have he : R.memBool = X := funext fun i ↦ Bool.eq_iff_iff.mpr Set.memBool_eq_true_iff
  refine ⟨R, he.symm ▸ (Set.mem_iInter.mp hX 0).1, hf, fun s ↦ ?_⟩
  rw [← prefixWord_memBool, he, ← (run_live hf hne hit s).1]
  exact mem_wordCylinder_iff_prefixWord.mp (Set.mem_iInter.mp hX s).2

theorem Path.delta_two (hr : Path P f hit R) (hp : IsEffectivePi01Class P)
    (h : Schedule S hit) : IsDelta ∅ 2 (· ∈ R) := by
  apply isDelta_two_mem_iff_turingReducible_jump.mpr
  apply isSigma_zero_mem_iff_turingReducible.mp
  have hg : Primrec (fun q : Word × ℕ ↦ q.1.getD q.2 false) := Primrec.list_getD false
  refine isSigma_zero_iff.mpr ⟨_, hg.computableIn.comp
    (((compute_run hp hr.levels h).comp ComputableIn.succ).pair ComputableIn.id), fun n ↦ ?_⟩
  have hn : n < f (n+1) := lt_of_lt_of_le (Nat.lt_succ_self _)
    ((strictMono_nat_of_lt_succ hr.levels.grow).id_le _)
  change (run P f hit (n+1)).getD n false = true ↔ n ∈ R
  rw [← hr.at_level]
  simp [List.getD_eq_getElem?_getD, hn]

theorem Safe.le_depth {n k : ℕ} (hk : Safe hit n k) {s : ℕ} (hs : k ≤ s) :
    n ≤ depth hit s := by
  unfold depth
  cases he : bit (hit s)
  · exact hk.1.trans hs
  · exact hk.2 _ hs (bit_iff.mp he)

/-- Once no injury is possible below n, all future prefixes give
exactly the same first n greedy decisions. -/
theorem stable (hf : Splits P f) (hne : P.Nonempty) {n k s : ℕ}
    (hk : Safe hit n k) (hs : k ≤ s) :
    avoid P (run P f hit s) n = avoid P (run P f hit k) n := by
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s h ih =>
    have hstep := (transition hf hne hit s).1
    exact (avoid_eq hstep.2.1 (hstep.2.2.weaken
      (avoid_mono P _ (hk.le_depth h)))).trans ih

end

end Computability.DowneyMiller
