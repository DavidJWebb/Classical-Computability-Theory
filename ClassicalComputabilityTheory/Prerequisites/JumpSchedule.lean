import ClassicalComputabilityTheory.Prerequisites.JumpExtensions

/-!
# A schedule for coding a Σ⁰₂ set

At stage ⟨e, t⟩ we signal in column e if t is the first witness to
membership of e. A stage is safe for the first n decisions if it
is at least n and no subsequent signal has column below n.
-/

open scoped Computability
open TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy
open Computability.OracleSearch

namespace Computability.DowneyMiller

def col (s : ℕ) := s.unpair.1

theorem primrec_col : Primrec col := Primrec.fst.comp Primrec.unpair

structure Schedule (S : Set ℕ) (hit : ℕ → Prop) : Prop where
  effective : IsSigma K 0 hit
  exactness : ∀ e, e ∈ S ↔ ∃ s, col s = e ∧ hit s
  unique : ∀ s t, hit s → hit t → col s = col t → s = t

variable {S : Set ℕ} {hit : ℕ → Prop} {e k n : ℕ}

theorem exists_schedule (hs : IsSigma ∅ 2 (· ∈ S)) : ∃ hit, Schedule S hit := by
  obtain ⟨u, hu, he⟩ := isSigma_one_iff.mp (isSigma_two_iff_isSigma_one_jump.mp hs)
  let hit (s : ℕ) := u s.unpair = true ∧ ∀ j < s.unpair.2, ¬ u (col s, j) = true
  have ht : IsSigma K 0 (fun p ↦ u p = true) :=
    isSigma_zero_iff.mpr ⟨u, hu, fun _ ↦ Iff.rfl⟩
  refine ⟨hit, ⟨(ht.preimage Primrec.unpair.computableIn).and ?_, fun e ↦ ?_, ?_⟩⟩
  · exact all_lt (Primrec.snd.comp Primrec.unpair).computableIn
      (neg (ht.preimage ((primrec_col.comp Primrec.fst).pair Primrec.snd).computableIn))
  · rw [he]
    constructor
    · intro h
      refine ⟨Nat.pair e (Nat.find h), by simp [col], ?_⟩
      simp only [hit, col, Nat.unpair_pair]
      exact ⟨Nat.find_spec h, fun _ hj ↦ Nat.find_min h hj⟩
    · rintro ⟨s, rfl, hs⟩
      exact ⟨s.unpair.2, hs.1⟩
  · intro s t hs ht hc
    have he : s.unpair.2 = t.unpair.2 := by
      rcases lt_trichotomy s.unpair.2 t.unpair.2 with h|h|h
      · exact (ht.2 _ h (hc ▸ (show u (col s, s.unpair.2) = true from hs.1))).elim
      · exact h
      · exact (hs.2 _ h (hc.symm ▸ (show u (col t, t.unpair.2) = true from ht.1))).elim
    exact Nat.pairEquiv.symm.injective (Prod.ext hc he)

def Seen (hit : ℕ → Prop) (e k : ℕ) := ∃ s < k, col s = e ∧ hit s

def Safe (hit : ℕ → Prop) (n k : ℕ) :=
  n ≤ k ∧ ∀ s ≥ k, hit s → n ≤ col s

theorem Safe.mono (h : Safe hit n k) (he : e ≤ n) : Safe hit e k :=
  ⟨he.trans h.1, fun s hs hh ↦ he.trans (h.2 s hs hh)⟩

theorem Schedule.seen (h : Schedule S hit) (hk : Safe hit n k) (he : e < n) :
    Seen hit e k ↔ e ∈ S := by
  rw [h.exactness]
  exact ⟨fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩, fun ⟨s, hc, hs⟩ ↦ ⟨s,
    lt_of_not_ge fun hge ↦ he.not_ge (hc ▸ hk.2 s hge hs), hc, hs⟩⟩

theorem Schedule.safe_iff (h : Schedule S hit) (n k : ℕ) :
    Safe hit n k ↔ n ≤ k ∧ ∀ e < n, e ∉ S ∨ Seen hit e k := by
  refine ⟨fun hk ↦ ⟨hk.1, fun _ he ↦ or_iff_not_imp_left.mpr fun hne ↦
    (h.seen hk he).mpr (not_not.mp hne)⟩, ?_⟩
  rintro ⟨hn, hk⟩
  refine ⟨hn, fun s hs hh ↦ le_of_not_gt fun he ↦ ?_⟩
  obtain ⟨t, ht, hc, hht⟩ := (hk _ he).resolve_left (not_not.mpr
    ((h.exactness _).mpr ⟨s, rfl, hh⟩))
  exact ht.not_ge ((h.unique s t hh hht hc.symm) ▸ hs)

theorem Schedule.exists_safe (h : Schedule S hit) (n : ℕ) : ∃ k, Safe hit n k := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun _ _ _ ↦ Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases hn : n ∈ S
    · obtain ⟨s, hc, hh⟩ := (h.exactness n).mp hn
      refine ⟨k+s+1, by have := hk.1; omega, fun t ht h' ↦ ?_⟩
      have hl := hk.2 t (by omega) h'
      have hne : n ≠ col t := fun he ↦ (show s ≠ t by omega)
        (h.unique s t hh h' (hc.trans he))
      omega
    · refine ⟨k+1, Nat.succ_le_succ hk.1, fun t ht h' ↦ ?_⟩
      have hl := hk.2 t (by omega) h'
      have hne : col t ≠ n := fun he ↦ hn ((h.exactness n).mpr ⟨t, he, h'⟩)
      omega

theorem Schedule.compute_seen (h : Schedule S hit) :
    IsSigma K 0 (fun q : ℕ × ℕ ↦ Seen hit q.1 q.2) := by
  have hc : IsSigma K 0 (fun p : (ℕ × ℕ) × ℕ ↦ col p.2 = p.1.1) :=
    prim (Primrec.eq.comp (primrec_col.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
  exact some_lt ComputableIn.snd (hc.and (h.effective.preimage ComputableIn.snd))

theorem Schedule.compute_safe (h : Schedule S hit) (hs : K.oracle ≤ᵀ S.oracle) :
    IsSigma S 0 (fun q : ℕ × ℕ ↦ Safe hit q.1 q.2) := by
  have h₁ : IsSigma S 0 (fun p : (ℕ × ℕ) × ℕ ↦ p.2 ∉ S) :=
    neg ((isSigma_zero_mem_iff_turingReducible.mpr (TuringReducible.rfl (f := S.oracle))).preimage
      ComputableIn.snd)
  have h₂ := (lift_oracle h.compute_seen hs).preimage
    (ComputableIn.snd.pair (ComputableIn.snd.comp (ComputableIn.fst
      (β := ℕ) (α := ℕ × ℕ))))
  exact ((prim (Primrec.nat_le.comp Primrec.fst Primrec.snd)).and
    (all_lt ComputableIn.fst (h₁.or h₂))).of_eq fun q ↦ (h.safe_iff q.1 q.2).symm

end Computability.DowneyMiller
