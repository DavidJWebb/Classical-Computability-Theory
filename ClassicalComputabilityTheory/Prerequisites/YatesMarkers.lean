import ClassicalComputabilityTheory.Prerequisites.YatesConstruction

/-!
# Stabilization of the complement markers

After the first k markers have settled, moving marker k strictly
increases its bounded score. The limiting markers enumerate exactly
the complement of the constructed set.
-/

open TuringDegree.LachlanYates

noncomputable section

namespace Computability.Yates

/-- The k-th number still outside the set at the start of stage s. -/
def pos (A : Set ℕ) (s k : ℕ) : ℕ := marker (bits A s) k

variable {A : Set ℕ} {k j s : ℕ}

private theorem update (A : Set ℕ) (hr : request s = (k, j)) :
    bits A (s+1) =
      if k < j ∧ score A k s (pos A s k) < score A k s (pos A s j)
      then dumpRange (bits A s) (pos A s k) (pos A s j)
      else bits A s := by
  rw [bits_succ, step, hr]
  rfl

theorem pos_promote (hr : request s = (k, j)) (hk : k < j)
    (hg : score A k s (pos A s k) < score A k s (pos A s j)) :
    pos A (s+1) k = pos A s j := by
  unfold pos
  rw [update A hr, ite_eq_left ⟨hk, hg⟩]
  exact marker_dumpRange_add hk 0

private theorem persists {x s t : ℕ} (hst : s ≤ t) (hx : (bits A s).testBit x = true) :
    (bits A t).testBit x = true := by
  induction t, hst using Nat.le_induction with
  | base => exact hx
  | succ t _ ih =>
    obtain ⟨i, j, hr⟩ : ∃ i j, request t = (i, j) := ⟨_, _, rfl⟩
    rw [update A hr]
    split
    · simp only [testBit_dumpRange, ih, Bool.true_or]
    · exact ih

/-- If k is the first position that changes, it receives a strictly better score. -/
private theorem gain_of_move (hprev : ∀ i < k, pos A (s+1) i = pos A s i)
    (hm : pos A (s+1) k ≠ pos A s k) :
    score A k s (pos A s k) < score A k s (pos A (s+1) k) := by
  obtain ⟨i, j, hr⟩ : ∃ i j, request s = (i, j) := ⟨_, _, rfl⟩
  by_cases h : i < j ∧ score A i s (pos A s i) < score A i s (pos A s j)
  · have hi := pos_promote hr h.1 h.2
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · exact ((strictMono_marker (bits A s) h.1).ne ((hprev i hlt).symm.trans hi)).elim
    · rw [hi]
      exact h.2
    · apply False.elim ∘ hm
      unfold pos
      rw [update A hr, ite_eq_left h]
      exact marker_dumpRange_of_lt h.1 hgt
  · apply False.elim ∘ hm
    unfold pos
    rw [update A hr, ite_eq_right h]

private theorem stable_next (A : Set ℕ) (k N : ℕ)
    (hprev : ∀ s ≥ N, ∀ i < k, pos A (s+1) i = pos A s i) :
    ∃ t ≥ N, ∀ u ≥ t, pos A u k = pos A t k := by
  classical
  let v (s : ℕ) := score A k s (pos A s k)
  let R (z : ℕ) := ∃ s ≥ N, v s = z
  have hb (s : ℕ) : v s ≤ 2 ^ (k+1) := (score_bound A k s _).le
  have hex : R (Nat.findGreatest R (2 ^ (k+1))) :=
    Nat.findGreatest_spec (hb N) ⟨N, le_rfl, rfl⟩
  obtain ⟨t, ht, htop⟩ := hex
  have hmax (u : ℕ) (hu : N ≤ u) : v u ≤ v t := by
    rw [htop]
    exact Nat.le_findGreatest (hb u) ⟨u, hu, rfl⟩
  have hconst (u : ℕ) (hu : t ≤ u) : pos A u k = pos A t k ∧ v t ≤ v u := by
    induction u, hu using Nat.le_induction with
    | base => exact ⟨rfl, le_rfl⟩
    | succ u hu ih =>
      have hm : pos A (u+1) k = pos A u k := by
        by_contra hne
        have hg := gain_of_move (hprev u (ht.trans hu)) hne
        have hgt : v u < v (u+1) := hg.trans_le (score_mono A k u _)
        exact (ih.2.trans_lt hgt).not_ge (hmax _ (by omega))
      refine ⟨hm.trans ih.1, ih.2.trans ?_⟩
      unfold v
      rw [hm]
      exact score_mono _ _ _ _
  exact ⟨t, ht, fun u hu ↦ (hconst u hu).1⟩

/-- Every finite initial segment of the marker sequence stabilizes. -/
theorem stable_prefix (A : Set ℕ) (n : ℕ) :
    ∃ t, ∀ u ≥ t, ∀ i < n, pos A u i = pos A t i := by
  induction n with
  | zero => exact ⟨0, fun _ _ i hi ↦ (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨t, ht, h⟩ := stable_next A k N (fun s hs i hi ↦
      (hN _ (by omega) i hi).trans (hN s hs i hi).symm)
    refine ⟨t, fun u hu i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact (hN u (ht.trans hu) i hlt).trans (hN t ht i hlt).symm
    · exact h u hu

/-- A stage by which the first k + 1 markers have settled. -/
def stableAt (A : Set ℕ) (k : ℕ) : ℕ := (stable_prefix A (k+1)).choose

/-- The limiting position of the k-th complement marker. -/
def limit (A : Set ℕ) (k : ℕ) : ℕ := pos A (stableAt A k) k

theorem pos_eq_limit (h : stableAt A k ≤ s) : pos A s k = limit A k :=
  (stable_prefix A (k+1)).choose_spec s h k (Nat.lt_succ_self _)

theorem strictMono_limit (A : Set ℕ) : StrictMono (limit A) := by
  intro i j hij
  let s := max (stableAt A i) (stableAt A j)
  rw [← pos_eq_limit (s := s) (le_max_left _ _), ← pos_eq_limit (s := s) (le_max_right _ _)]
  exact strictMono_marker (bits A s) hij

theorem range_limit (A : Set ℕ) : Set.range (limit A) = (maximalSet A)ᶜ := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩ ⟨s, hs⟩
    let t := max s (stableAt A k)
    have hh := persists (t := t) (le_max_left _ _) hs
    rw [← pos_eq_limit (s := t) (le_max_right _ _)] at hh
    exact Bool.false_ne_true ((testBit_marker (bits A t) k).symm.trans hh)
  · intro hx
    obtain ⟨t, ht⟩ := stable_prefix A (x+1)
    have hbit : (bits A t).testBit x = false :=
      Bool.eq_false_iff.mpr fun he ↦ hx ⟨t, he⟩
    obtain ⟨k, hk⟩ := exists_marker_eq_iff.mpr hbit
    have hkx : k ≤ x := (le_marker (bits A t) k).trans_eq hk
    let u := max t (stableAt A k)
    exact ⟨k, (pos_eq_limit (s := u) (le_max_right _ _)).symm.trans
      ((ht u (le_max_left _ _) k (Nat.lt_succ_of_le hkx)).trans hk)⟩

theorem infinite_compl (A : Set ℕ) : (maximalSet A)ᶜ.Infinite := by
  rw [← range_limit]
  exact Set.infinite_range_of_injective (strictMono_limit A).injective

/-- Every pair of settled positions is compared arbitrarily late.
The second can no longer improve the first. -/
theorem compare_late (A : Set ℕ) (hkj : k < j) (N : ℕ) :
    ∃ s ≥ N, score A k s (limit A j) ≤ score A k s (limit A k) := by
  obtain ⟨s, hs, hr⟩ := request_late k j (max N (max (stableAt A k) (stableAt A j)))
  obtain ⟨hn, h⟩ := max_le_iff.mp hs
  obtain ⟨hk, hj⟩ := max_le_iff.mp h
  refine ⟨s, hn, ?_⟩
  rw [← pos_eq_limit hk, ← pos_eq_limit hj]
  by_contra! hgt
  have he := pos_promote hr hkj hgt
  rw [pos_eq_limit (hk.trans (Nat.le_succ _)), pos_eq_limit hj] at he
  exact ((strictMono_limit A) hkj).ne he

end Computability.Yates
