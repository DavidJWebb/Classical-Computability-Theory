import ClassicalComputabilityTheory.Prerequisites.JumpForcing
import PaperLib.Computability.AlgorithmicRandomness.UniversalTest

/-!
# Uniform splitting inside a randomness layer

A finite condition with only one possible continuation of a specified
length gives a c.e. description of that continuation. We charge at most
one cylinder per condition to a Martin-Löf test. Universal-test domination
then supplies a single splitting bound for all conditions.
-/

open PiNat SuperlowBasis Encodable
open scoped ENNReal

namespace Computability.DowneyMiller

variable {P : Set (ℕ → Bool)}

private def param (i : ℕ) : Condition :=
  (decode i).getD ([], [])

private def UniqueAt (P : Set (ℕ → Bool)) (q : ℕ × ℕ) (y : Word) : Prop :=
  y.length = q.1 + q.2 + 1 ∧
  ∀ z, Child P (param q.2).1 (param q.2).2 y.length z → y = z

private theorem re_unique (hp : IsEffectivePi01Class P) :
    REPred (fun q : (ℕ × ℕ) × Word ↦ UniqueAt P q.1 q.2) := by
  have hd : Primrec param := Primrec.option_getD.comp Primrec.decode (Primrec.const ([], []))
  exact (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
    (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)))).computablePred.to_re.and
    (PaperLib.REPred.preimage ((hd.comp (Primrec.snd.comp Primrec.fst)).pair
      Primrec.snd).to_comp (re_children hp Primrec.eq))

private def piece (g : ℕ × ℕ →. Word) (m i : ℕ) :=
  ⋃ y ∈ g (m, i), wordCylinder y

private theorem test (g : ℕ × ℕ →. Word) (hg : Partrec g)
    (hs : ∀ q y, y ∈ g q → UniqueAt P q y) :
    IsMartinLofTest (fun m ↦ ⋃ i, piece g m i) := by
  have hr : REPred (fun p : (ℕ × Word) × ℕ ↦ p.1.2 ∈ g (p.1.1, p.2)) :=
    PaperLib.REPred.preimage (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
      (Computable.snd.comp Computable.fst)) (PaperLib.partrec_iff_rePred_graph.mp hg)
  refine ⟨⟨_, PaperLib.REPred.exists_primcodable hr, fun m ↦ ?_⟩, fun m ↦ ?_⟩
  · ext X
    simp only [piece, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨i, y, hy, hx⟩ ↦ ⟨y, ⟨i, hy⟩, hx⟩, fun ⟨y, ⟨i, hy⟩, hx⟩ ↦ ⟨i, y, hy, hx⟩⟩
  · have hbound (i : ℕ) : fairCoinMeasure (piece g m i) ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + i + 1) := by
      by_cases hd : (g (m, i)).Dom
      · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hd
        have sub : piece g m i ⊆ wordCylinder y := by
          intro X hX
          obtain ⟨z, hz, h⟩ := Set.mem_iUnion₂.mp hX
          exact (Part.mem_unique hz hy) ▸ h
        exact (MeasureTheory.measure_mono sub).trans_eq
          ((fairCoinMeasure_wordCylinder y).trans (congrArg _ (hs _ y hy).1))
      · have he : piece g m i = ∅ := Set.eq_empty_of_forall_notMem fun X hX ↦ by
          obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp hX
          exact hd (Part.dom_iff_mem.mpr ⟨y, hy⟩)
        simp [he]
    have ht : (∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ i) = 2 := by
      rw [ENNReal.tsum_geometric, ENNReal.sub_eq_of_eq_add (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)
        ENNReal.inv_two_add_inv_two.symm, inv_inv]
    calc
      _ ≤ ∑' i, fairCoinMeasure (piece g m i) := MeasureTheory.measure_iUnion_le _
      _ ≤ ∑' i, (2 : ℝ≥0∞)⁻¹ ^ (m + i + 1) := tsum_le_tsum hbound
      _ = (2 : ℝ≥0∞)⁻¹ ^ (m+1) * ∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ i := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun i ↦ by rw [← pow_add, show m + 1 + i = m + i + 1 by omega]
      _ = _ := by rw [ht, pow_succ, mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- A bound depending only on the layer and the code of the condition. -/
private theorem splitting_constant (hp : IsEffectivePi01Class P) {b : ℕ}
    (hl : P ⊆ (universalMLTest b)ᶜ) :
    ∃ c : ℕ, ∀ (x : Word) (F : List ℕ) (y : Word), x.length ≤ y.length →
      c + encode (x, F) + 1 ≤ y.length → Live P x F →
      ∃ z, Child P x F y.length z ∧ z ≠ y := by
  obtain ⟨g, hg, hs, ht⟩ := PaperLib.REPred.exists_partrec_selector
    (R := UniqueAt P) (re_unique hp)
  obtain ⟨k, hk⟩ := subset_universalMLTest_of_isMartinLofTest (test g hg hs)
  refine ⟨b+k, fun x F y hx hy h ↦ ?_⟩
  by_contra! hn
  let i := encode (x, F)
  let l := b+k+i+1
  have hi : param i = (x, F) := by simp [param, i]
  have hsame (X : ℕ → Bool) (hX : X ∈ remaining P jumpOpen F) (hm : X ∈ wordCylinder x) :
      prefixWord X y.length = y :=
    hn _ ⟨length_prefixWord _ _, (mem_wordCylinder_iff_isPrefix hx).mp hm,
      X, hX, prefixWord_self_mem_wordCylinder _ _⟩
  have hu : UniqueAt P (b+k, i) (y.take l) := by
    have hlen : (y.take l).length = l := by
      rw [List.length_take, min_eq_left (show l ≤ y.length from hy)]
    refine ⟨hlen, fun z hz ↦ ?_⟩
    simp only [hi, hlen] at hz
    obtain ⟨hzl, hxz, X, hX, hm⟩ := hz
    have he := hsame X hX (wordCylinder_subset_wordCylinder_iff.mpr hxz hm)
    rw [← he, take_prefixWord X (show l ≤ y.length from hy), ← hzl]
    exact mem_wordCylinder_iff_prefixWord.mp hm
  obtain ⟨u, hu'⟩ := Part.dom_iff_mem.mp ((ht (b+k, i)).mpr ⟨_, hu⟩)
  obtain ⟨X, hX, hm⟩ := h
  apply hl hX.1
  apply hk b
  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨u, hu', ?_⟩⟩
  obtain ⟨hul, huniq⟩ := hs _ u hu'
  simp only [hi] at huniq
  by_cases hx' : x.length ≤ u.length
  · rw [mem_wordCylinder_iff_prefixWord]
    exact (huniq _ ⟨length_prefixWord _ _, (mem_wordCylinder_iff_isPrefix hx').mp hm,
      X, hX, prefixWord_self_mem_wordCylinder _ _⟩).symm
  · have hxi : x.length ≤ i := by
      have henc : ∀ w : Word, w.length ≤ encode w := by
        intro w
        induction w with
        | nil => simp
        | cons a w ih =>
          rw [List.length_cons, encode_list_cons]
          exact Nat.succ_le_succ (ih.trans (Nat.right_le_pair _ _))
      exact (henc x).trans (Nat.left_le_pair _ _)
    change u.length = b+k+i+1 at hul
    omega



private theorem encode_le_list {α : Type} [Encodable α] {a : α} {L : List α}
    (ha : a ∈ L) : encode a ≤ encode L := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rw [encode_list_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    · exact (ih h).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

private def levels (c s : ℕ) : ℕ :=
  Nat.rec 0 (fun t n ↦ n + c + encode (wordsOfLength n, questions (t+1)) + 1) s

/-- Fixed block endpoints work even if the constraints change at every stage. -/
structure Splits (P : Set (ℕ → Bool)) (f : ℕ → ℕ) : Prop where
  effective : Primrec f
  zero : f 0 = 0
  grow : ∀ s, f s < f (s+1)
  split : ∀ s d, d ≤ s → ∀ x y : Word, x.length = f s → y.length = f (s+1) →
    Live P x [] → ∃ z, Child P x (avoid P x d) y.length z ∧ z ≠ y

theorem exists_splitting_levels (hp : IsEffectivePi01Class P) {b : ℕ}
    (hl : P ⊆ (universalMLTest b)ᶜ) : ∃ f, Splits P f := by
  obtain ⟨c, hc⟩ := splitting_constant hp hl
  have hs (s : ℕ) : levels c (s+1) =
      levels c s + c + encode (wordsOfLength (levels c s), questions (s+1)) + 1 := rfl
  refine ⟨levels c, ?_, rfl, fun s ↦ by rw [hs]; omega, ?_⟩
  · exact Primrec.nat_rec₁ 0 (Primrec.succ.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp Primrec.snd (Primrec.const c)) (Primrec.encode.comp
      ((primrec_wordsOfLength.comp Primrec.snd).pair (primrec_questions.comp
        (Primrec.succ.comp Primrec.fst)))))).to₂
  · intro s d hd x y hx hy hlive
    have h₁ := encode_le_list (mem_wordsOfLength.mpr hx)
    have h₂ : encode (avoid P x d) ≤ encode (questions (s+1)) :=
      (Nat.right_le_pair (encode d) _).trans ((Nat.le_succ _).trans (encode_le_list
        (query_mem (bad P x) (Nat.lt_succ_of_le hd))))
    have hb : encode (x, avoid P x d) ≤
        encode (wordsOfLength (levels c s), questions (s+1)) := by
      rw [encode_prod_val, encode_prod_val]
      exact (StrictMono.monotone (fun _ _ h ↦ Nat.pair_lt_pair_left _ h) h₁).trans
        (StrictMono.monotone (fun _ _ h ↦ Nat.pair_lt_pair_right _ h) h₂)
    rw [hs] at hy
    exact hc x _ y (by omega) (by omega) (live_avoid hlive d)

end Computability.DowneyMiller
