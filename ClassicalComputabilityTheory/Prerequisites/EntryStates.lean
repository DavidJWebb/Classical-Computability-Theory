import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.RE

/-!
# Cover tests at the moment of entry

For an injective enumeration f of A, test whether the part of A seen
strictly before stage s, together with the stage-s approximation to Wₑ,
covers the interval through f(s). A positive test puts f(s) in Wₑ.
-/

namespace Computability.EntryStates

open Denumerable Nat.Partrec PaperLib.Enumeration

variable {f : ℕ → ℕ} {s t x e : ℕ}

private def seen (f : ℕ → ℕ) (s y : ℕ) : Prop := ∃ j < s, f j = y

private def covered (f : ℕ → ℕ) (s e y : ℕ) : Prop :=
  seen f s y ∨ y ∈ (ofNat Code e).domStage s

private def covers (f : ℕ → ℕ) (s e x : ℕ) : Prop :=
  ∀ y < x + 1, covered f s e y

/-- The e-th bit tested when f enumerates its s-th element. -/
def test (f : ℕ → ℕ) (s e : ℕ) : Prop := covers f s e (f s)

private theorem covered_mono {y : ℕ} (hst : s ≤ t) (h : covered f s e y) :
    covered f t e y := by
  rcases h with ⟨j, hj, rfl⟩ | hw
  · exact Or.inl ⟨j, hj.trans_le hst, rfl⟩
  · exact Or.inr ((ofNat Code e).monotone_domStage hst hw)

private theorem mem_of_stage {y : ℕ} (h : y ∈ (ofNat Code e).domStage s) :
    y ∈ ceSet e :=
  mem_ceSet.mpr (Code.exists_mem_domStage_iff.mp ⟨s, h⟩)

/-- Since f is injective, f(s) was absent just before its entry. -/
theorem mem_of_test (hi : Function.Injective f) (h : test f s e) : f s ∈ ceSet e := by
  rcases h (f s) (Nat.lt_succ_self _) with ⟨j, hj, he⟩ | hw
  · exact (hj.ne (hi he)).elim
  · exact mem_of_stage hw

/-- Missing even one element of the complement makes all but finitely
many of the entry tests fail. -/
theorem finite_test (hi : Function.Injective f) (h : ¬ (Set.range f)ᶜ ⊆ ceSet e) :
    {s | test f s e}.Finite := by
  obtain ⟨y, hy, hw⟩ := Set.not_subset.mp h
  refine ((Set.finite_Iio y).preimage hi.injOn).subset ?_
  intro s hs
  change f s < y
  by_contra! hle
  rcases hs y (Nat.lt_succ_of_le hle) with ⟨j, _, hj⟩ | hmem
  · exact hy ⟨j, hj⟩
  · exact hw (mem_of_stage hmem)

section Computable

variable {α : Type} [Primcodable α]

private theorem computable_seen (hf : Computable f) {s y : α → ℕ}
    (hs : Computable s) (hy : Computable y) :
    ComputablePred fun a ↦ seen f (s a) (y a) := by
  classical
  have h := ComputablePred.exists_lt (p := fun (x j : ℕ) ↦ f j = x)
    (Primrec.eq.decide.to_comp.comp (hf.comp Computable.snd) Computable.fst).computablePred
  exact (h.decide.comp (hy.pair hs)).computablePred

private theorem computable_covers (hf : Computable f) {s e x : α → ℕ}
    (hs : Computable s) (he : Computable e) (hx : Computable x) :
    ComputablePred fun a ↦ covers f (s a) (e a) (x a) := by
  classical
  have hW : ComputablePred fun p : α × ℕ ↦ p.2 ∈ (ofNat Code (e p.1)).domStage (s p.1) :=
    (Code.primrecRel_mem_domStage_ofNat.decide.to_comp.comp
      ((he.pair hs).comp Computable.fst) Computable.snd).computablePred
  have hc := PaperLib.ComputablePred.or
    (computable_seen hf (hs.comp Computable.fst) Computable.snd) hW
  have hn := ComputablePred.exists_lt
    (p := fun (a : α) y ↦ ¬ covered f (s a) (e a) y) hc.not
  have hu := (hn.decide.comp (Computable.id.pair (Primrec.succ.to_comp.comp hx))).computablePred
  exact hu.not.of_eq fun a ↦ by simp [covers]

/-- The entry test is computable uniformly in the stage and the column. -/
theorem computable_test (hf : Computable f) :
    ComputablePred fun p : ℕ × ℕ ↦ test f p.1 p.2 :=
  computable_covers hf Computable.fst Computable.snd (hf.comp Computable.fst)

end Computable

private theorem simultaneous (F : Finset ℕ) (hF : ∀ i ∈ F, (Set.range f)ᶜ ⊆ ceSet i)
    (x : ℕ) : ∃ s, ∀ i ∈ F, covers f s i x := by
  have h : ∀ p ∈ (F : Set ℕ) ×ˢ Set.Iic x, ∃ s, covered f s p.1 p.2 := by
    intro p hp
    by_cases hy : p.2 ∈ Set.range f
    · obtain ⟨j, hj⟩ := hy
      exact ⟨j+1, Or.inl ⟨j, Nat.lt_succ_self _, hj⟩⟩
    obtain ⟨s, hs⟩ := Code.exists_mem_domStage_iff.mpr (mem_ceSet.mp (hF p.1 hp.1 hy))
    exact ⟨s, Or.inr hs⟩
  choose! stage hstage using h
  obtain ⟨s, hs⟩ := ((F.finite_toSet.prod (Set.finite_Iic x)).image stage).exists_le
  refine ⟨s, fun i hi y hy ↦ ?_⟩
  have hp : (i, y) ∈ (F : Set ℕ) ×ˢ Set.Iic x := ⟨hi, Nat.le_of_lt_succ hy⟩
  exact covered_mono (hs _ ⟨_, hp, rfl⟩) (hstage _ hp)

/-- If the simultaneous tests stop succeeding, one can enumerate the
complement of the range. Wait for all the covers through x while x is
still absent. A later entry of x would give a simultaneous success. -/
theorem exists_test (hf : Computable f) (hn : ¬ ComputablePred (· ∈ Set.range f))
    (k m : ℕ) : ∃ s ≥ m, ∀ i < k, (Set.range f)ᶜ ⊆ ceSet i → test f s i := by
  classical
  -- Only this contradiction argument needs the finite set of genuine covers.
  let F := (Finset.range k).filter fun i ↦ (Set.range f)ᶜ ⊆ ceSet i
  have hF (i : ℕ) : i ∈ F ↔ i < k ∧ (Set.range f)ᶜ ⊆ ceSet i := by simp [F]
  have hc : REPred fun p : ℕ × ℕ ↦ ∀ i ∈ F, covers f p.2 i p.1 :=
    PaperLib.REPred.biInter_finset F (P := fun i (p : ℕ × ℕ) ↦ covers f p.2 i p.1)
      fun i _ ↦ (computable_covers hf Computable.snd (Computable.const i) Computable.fst).to_re
  have hm : ComputablePred fun p : ℕ × ℕ ↦ m ≤ p.2 :=
    (Primrec.nat_le.comp (Primrec.const m) Primrec.snd).computablePred
  have hr := PaperLib.REPred.exists_primcodable
    ((hm.and (computable_seen hf Computable.snd Computable.fst).not).to_re.and hc)
  by_contra hstop
  apply hn
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨hf.rePred_mem_range, hr.of_eq ?_⟩
  intro x
  constructor
  · rintro ⟨s, ⟨hs, hx⟩, hall⟩ ⟨t, rfl⟩
    have hst : s ≤ t := le_of_not_gt fun ht ↦ hx ⟨t, ht, rfl⟩
    exact hstop ⟨t, hs.trans hst, fun i hi h y hy ↦
      covered_mono hst (hall i ((hF i).mpr ⟨hi, h⟩) y hy)⟩
  · intro hx
    obtain ⟨s, hs⟩ := simultaneous F (f := f) (fun i hi ↦ ((hF i).mp hi).2) x
    refine ⟨max m s, ⟨le_max_left _ _, ?_⟩, fun i hi y hy ↦
      covered_mono (le_max_right _ _) (hs i hi y hy)⟩
    rintro ⟨j, _, hj⟩
    exact hx ⟨j, hj⟩

end Computability.EntryStates
