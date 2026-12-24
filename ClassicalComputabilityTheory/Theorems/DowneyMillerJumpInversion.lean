import ClassicalComputabilityTheory.Prerequisites.JumpDecoding

/-!
# Downey–Miller jump inversion for random reals

Rod Downey and Joseph S. Miller, *A basis theorem for Π⁰₁ classes of
positive measure and jump inversion for random reals*, Proc. Amer.
Math. Soc. **134** (2006), 283–288, Theorem 1 and Corollary 2.
https://doi.org/10.1090/S0002-9939-05-07901-3
-/

open scoped Computability ENNReal
open TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy

namespace Computability

open DowneyMiller

/-- **Downey–Miller basis theorem** (Theorem 1). In any positive-measure
effectively closed class one may also require the witness to be random. -/
theorem IsEffectivePi01Class.exists_random_jump_inversion {P : Set (ℕ → Bool)}
    (hp : IsEffectivePi01Class P) (hpos : 0 < fairCoinMeasure P)
    {S : Set ℕ} (hs : IsSigma ∅ 2 (· ∈ S)) (hle : (∅ : Set ℕ).jump.oracle ≤ᵀ S.oracle) :
    ∃ R : Set ℕ, R.memBool ∈ P ∧ IsMartinLofRandom R.memBool ∧
      IsDelta ∅ 2 (· ∈ R) ∧ R.jump.oracle ≡ᵀ S.oracle := by
  have ht : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ m) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  obtain ⟨b, hb⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
  let Q := P ∩ (universalMLTest b)ᶜ
  have hq : IsEffectivePi01Class Q := hp.inter
    (isEffectivePi01Class_compl_iff.mpr (isMartinLofTest_universalMLTest.1.isREOpen b))
  have hn : Q.Nonempty := by
    by_contra h
    have hsub : P ⊆ universalMLTest b := fun X hx ↦
      Classical.byContradiction fun hm ↦ h ⟨X, hx, hm⟩
    exact hb.not_ge ((MeasureTheory.measure_mono hsub).trans
      (isMartinLofTest_universalMLTest.2 b))
  obtain ⟨f, hf⟩ := exists_splitting_levels hq (b := b) Set.inter_subset_right
  obtain ⟨hit, h⟩ := exists_schedule hs
  obtain ⟨R, hr⟩ := exists_path hq hf hn hit
  exact ⟨R, hr.mem.1, isMartinLofRandom_iff_not_mem_universalMLTest.mpr
    (fun hm ↦ hr.mem.2 (Set.mem_iInter.mp hm b)), hr.delta_two hq h,
    hr.jump_le hq h hle, hr.le_jump hq h⟩

/-- The positive-measure basis theorem with just the class constraint. -/
theorem IsEffectivePi01Class.exists_jump_inversion {P : Set (ℕ → Bool)}
    (hp : IsEffectivePi01Class P) (hpos : 0 < fairCoinMeasure P)
    {S : Set ℕ} (hs : IsSigma ∅ 2 (· ∈ S)) (hle : (∅ : Set ℕ).jump.oracle ≤ᵀ S.oracle) :
    ∃ R : Set ℕ, R.memBool ∈ P ∧ IsDelta ∅ 2 (· ∈ R) ∧ R.jump.oracle ≡ᵀ S.oracle := by
  obtain ⟨R, hr, _, h⟩ := hp.exists_random_jump_inversion hpos hs hle
  exact ⟨R, hr, h⟩

/-- **Random jump inversion** (Corollary 2). Every Σ⁰₂ set above the
halting problem has the degree of the jump of a Δ⁰₂ Martin-Löf random. -/
theorem exists_random_jump_inversion {S : Set ℕ} (hs : IsSigma ∅ 2 (· ∈ S))
    (hle : (∅ : Set ℕ).jump.oracle ≤ᵀ S.oracle) :
    ∃ R : Set ℕ, IsMartinLofRandom R.memBool ∧ IsDelta ∅ 2 (· ∈ R) ∧
      R.jump.oracle ≡ᵀ S.oracle := by
  obtain ⟨R, _, h⟩ := isEffectivePi01Class_univ.exists_random_jump_inversion
    (by simp) hs hle
  exact ⟨R, h⟩

/-- Every Δ⁰₂ real has the same jump degree as a Δ⁰₂ Martin-Löf random. -/
theorem exists_random_same_jump {A : Set ℕ} (ha : IsDelta ∅ 2 (· ∈ A)) :
    ∃ R : Set ℕ, IsMartinLofRandom R.memBool ∧ IsDelta ∅ 2 (· ∈ R) ∧
      R.jump.oracle ≡ᵀ A.jump.oracle := by
  have hle := isDelta_two_mem_iff_turingReducible_jump.mp ha
  apply exists_random_jump_inversion _
    (Set.turingReducible_jump_jump (Set.empty_turingReducible _))
  obtain ⟨u, hu, he⟩ := isSigma_one_iff.mp (isSigma_one_jump (Z := A))
  exact isSigma_two_iff_isSigma_one_jump.mpr
    (isSigma_one_iff.mpr ⟨u, ComputableIn.mono_oracle hle hu, he⟩)

end Computability
