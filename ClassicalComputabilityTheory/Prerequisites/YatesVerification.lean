import ClassicalComputabilityTheory.Prerequisites.YatesMarkers
import PaperLib.Computability.TuringDegree.LachlanYates.MarkerStabilization
import PaperLib.Computability.TuringDegree.DeltaTwo
import TauCeti.Computability.Join

/-!
# Maximality and completeness of the Yates construction

The low bits of a settled marker's score enforce cohesiveness. The high bit
bounds the time needed to decide the corresponding bit of the jump.
-/

open scoped Computability
open Denumerable Encodable TauCeti.Oracle.Single PaperLib.Computability
open TuringDegree.LachlanYates

namespace Computability.Yates

variable {A : Set ℕ} {k j r : ℕ}

/-- A gain in the first r bits would raise the k-state. It cannot cost
the jump bit, since a larger candidate allows more running time. -/
private theorem antitone_states (A : Set ℕ) (hr : r ≤ k) (hkj : k < j) :
    limRState A r (limit A j) ≤ limRState A r (limit A k) := by
  obtain ⟨s, hs, hsc⟩ := compare_late A hkj
    (max (rStateStab A r (limit A k)) (rStateStab A r (limit A j)))
  obtain ⟨hk, hj⟩ := max_le_iff.mp hs
  by_contra! hgt
  rw [← rState_eq_limRState_of_le hk, ← rState_eq_limRState_of_le hj] at hgt
  have hh := rState_lt_of_le hr hgt
  unfold score at hsc
  cases he : seen A k (limit A k) with
  | false =>
    rw [he, Bool.cond_false] at hsc
    omega
  | true =>
    rw [he, seen_mono ((strictMono_limit A) hkj).le he] at hsc
    omega

/-- For fixed r the limiting r-states decrease weakly from position r
onward. Any occurrence of their minimum starts a constant tail. -/
private theorem constant_tail (A : Set ℕ) (r : ℕ) :
    ∃ n, ∀ i ≥ n, limRState A r (limit A i) = limRState A r (limit A n) := by
  classical
  let R (v : ℕ) := ∃ i ≥ r, limRState A r (limit A i) = v
  have hex : ∃ v, R v := ⟨_, r, le_rfl, rfl⟩
  obtain ⟨n, hn, hmin⟩ := Nat.find_spec hex
  refine ⟨n, fun i hi ↦ ?_⟩
  rcases hi.eq_or_lt with rfl | hlt
  · rfl
  · exact le_antisymm (antitone_states A hn hlt)
      (hmin.trans_le (Nat.find_min' hex ⟨i, hn.trans hi, rfl⟩))

/-- Each oracle-c.e. set contains either all or none of the limiting
markers from some point on. -/
theorem membership_tail (A : Set ℕ) (c : Code) :
    ∃ n, ∀ i ≥ n, (Code.eval A.oracle c (limit A i)).Dom ↔
      (Code.eval A.oracle c (limit A n)).Dom := by
  obtain ⟨n, hn⟩ := constant_tail A (encode c + 1)
  refine ⟨n, fun i hi ↦ ?_⟩
  have h (x : ℕ) := limRState_succ_mod_two_eq_one_iff A (encode c) x
  simp only [ofNat_encode] at h
  rw [← h, ← h, hn i hi]

theorem isMaximalIn (A : Set ℕ) : (maximalSet A).IsMaximalIn A := by
  rw [Set.isMaximalIn_iff_forall_code]
  refine ⟨rePredIn_maximalSet A, infinite_compl A, fun c hc ↦ ?_⟩
  obtain ⟨n, hn⟩ := membership_tail A c
  have fin (X : Set ℕ) (hsub : X ⊆ (maximalSet A)ᶜ)
      (hout : ∀ i ≥ n, limit A i ∉ X) : X.Finite := by
    rw [← range_limit] at hsub
    refine ((Set.finite_Iio n).image (limit A)).subset fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := hsub hx
    exact ⟨i, lt_of_not_ge fun hi ↦ hout i hi hx, rfl⟩
  by_cases h : (Code.eval A.oracle c (limit A n)).Dom
  · exact Or.inr (fin _ (Set.compl_subset_compl.mpr hc) fun i hi hnot ↦ hnot ((hn i hi).mpr h))
  · exact Or.inl (fin _ (fun _ hx ↦ hx.2) fun i hi hx ↦ h ((hn i hi).mp hx.1))

/-- The k-th limiting marker bounds the running time of the k-th
diagonal computation if that computation ever halts. -/
theorem jump_bound (A : Set ℕ) (k : ℕ) :
    k ∈ A.jump ↔ seen A k (limit A k) = true := by
  rw [mem_jump_iff_seen]
  refine ⟨?_, fun h ↦ ⟨_, h⟩⟩
  rintro ⟨t, ht⟩
  let j := max (k+1) t
  have hkj : k < j := le_max_left (k+1) t
  have hj : t ≤ limit A j := (le_max_right _ _).trans ((strictMono_limit A).id_le j)
  obtain ⟨s, _, hsc⟩ := compare_late A hkj 0
  by_contra he
  rw [score, score, seen_mono hj ht, Bool.eq_false_iff.mpr he,
    Bool.cond_true, Bool.cond_false] at hsc
  have := rState_lt_two_pow (aMask A s) k s (limit A k)
  omega

/-- Any strictly increasing listing of elements outside the set gives
bounds at least as large as the corresponding complement markers. -/
private theorem limit_le_nth {C : Set ℕ} (hi : C.Infinite) (hc : C ⊆ (maximalSet A)ᶜ)
    (k : ℕ) : limit A k ≤ Nat.nth (· ∈ C) k := by
  rw [← range_limit] at hc
  have h (n : ℕ) : ∃ i, limit A i = Nat.nth (· ∈ C) n :=
    hc (Nat.nth_mem_of_infinite (p := (· ∈ C)) hi n)
  choose g hg using h
  have hm : StrictMono g := by
    intro i j hij
    apply (strictMono_limit A).lt_iff_lt.mp
    rw [hg, hg]
    exact Nat.nth_strictMono (p := (· ∈ C)) hi hij
  exact ((strictMono_limit A).monotone (hm.id_le k)).trans_eq (hg k)

/-- An oracle computing A and an infinite subset of the complement
also computes the jump of A. -/
theorem jump_le_of_infinite_subset {C : Set ℕ} {O : ℕ →. ℕ}
    (hi : C.Infinite) (hc : C ⊆ (maximalSet A)ᶜ)
    (ha : A.oracle ≤ᵀ O) (hco : C.oracle ≤ᵀ O) : A.jump.oracle ≤ᵀ O := by
  have hs : ComputableIn {A.oracle} (fun p : ℕ × ℕ ↦ seen A p.1 p.2) :=
    computableIn_seen ComputableIn.fst ComputableIn.snd
  have hs' : ComputableIn {O} (fun p : ℕ × ℕ ↦ seen A p.1 p.2) :=
    RecursiveIn.subst hs fun _ hg ↦ by rwa [Set.mem_singleton_iff.mp hg]
  apply computablePredIn_singleton_iff_turingReducible_oracle.mp
  refine computablePredIn_iff.mpr ⟨_, hs'.comp (ComputableIn.id.pair (hi.computableIn_nth hco)),
    fun k ↦ ?_⟩
  exact ⟨fun hk ↦ seen_mono (limit_le_nth hi hc k) ((jump_bound A k).mp hk),
    fun hk ↦ (mem_jump_iff_seen A k).mpr ⟨_, hk⟩⟩

/-- The constructed set is complete over the base oracle. -/
theorem equivalent_jump (A : Set ℕ) :
    ((maximalSet A).join A).oracle ≡ᵀ A.jump.oracle := by
  have hu : (maximalSet A).oracle ≤ᵀ A.jump.oracle :=
    (PaperLib.ArithmeticalHierarchy.isSigma_one_iff_manyOneReducible_jump.mp
      (rePredIn_singleton_oracle_iff_isSigma_one.mp (rePredIn_maximalSet A))).turingReducible_oracle
  exact ⟨Set.join_turingReducible hu A.turingReducible_jump,
    jump_le_of_infinite_subset (infinite_compl A) Set.Subset.rfl
      Set.turingReducible_join_right
      ((maximalSet A).turingReducible_compl.trans Set.turingReducible_join_left)⟩

end Computability.Yates
