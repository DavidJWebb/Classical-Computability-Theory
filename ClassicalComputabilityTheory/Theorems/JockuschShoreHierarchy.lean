import ClassicalComputabilityTheory.Prerequisites.JumpLevels
import ClassicalComputabilityTheory.Theorems.JockuschShorePseudojump

/-!
# Proper levels of the c.e. high and low hierarchies

Sacks's theorem, via Jockusch and Shore, *Pseudojump operators. I.
The r.e. case* (1983), Corollary 3.3.
-/

open scoped Computability
open TauCeti.Oracle.Single

namespace Computability

/-- Uniformly choose two indices at every level, valid over every base B. -/
theorem uniform_proper_jump_levels :
    ∃ l h : ℕ → Code, Primrec l ∧ Primrec h ∧ ∀ n B,
      (LowOver B (n+1) (pseudojump (l n) B) ∧ ¬ LowOver B n (pseudojump (l n) B)) ∧
      (HighOver B (n+1) (pseudojump (h n) B) ∧ ¬ HighOver B n (pseudojump (h n) B)) := by
  obtain ⟨F, hf, hinv⟩ := uniform_pseudojump_inversion
  obtain ⟨e₀, h₀⟩ := JockuschShore.jump_index
  let l := fun n : ℕ ↦ (F ∘ F)^[n] (F e₀)
  have hl : Primrec l := Primrec.nat_iterate (h := fun _ : ℕ ↦ F ∘ F)
    Primrec.id (Primrec.const _) ((hf.comp hf).comp Primrec.snd).to₂
  have high_step (e : Code) (n : ℕ)
      (he : ∀ B, LowOver B (n+1) (pseudojump e B) ∧ ¬ LowOver B n (pseudojump e B))
      (B : Set ℕ) :
      HighOver B (n+1) (pseudojump (F e) B) ∧ ¬ HighOver B n (pseudojump (F e) B) := by
    let C := pseudojump (F e) B
    have shift := fun m ↦ highOver_iff_lowOver C m (hinv e B).2
    exact ⟨(shift _).mpr (he C).1, mt (shift _).mp (he C).2⟩
  have low (n : ℕ) (B : Set ℕ) :
      LowOver B (n+1) (pseudojump (l n) B) ∧ ¬ LowOver B n (pseudojump (l n) B) := by
    induction n generalizing B with
    | zero =>
      let C := pseudojump (F e₀) B
      exact ⟨(lowOver_succ_iff_highOver C 0 (hinv e₀ B).2).mpr (h₀ C).2, (hinv e₀ B).1⟩
    | succ n ih =>
      let e := F (l n)
      let C := pseudojump (F e) B
      have hs : l (n+1) = F e := Function.iterate_succ_apply' (F ∘ F) n (F e₀)
      rw [hs]
      have hh := high_step (l n) n ih C
      have shift := fun m ↦ lowOver_succ_iff_highOver C m (hinv e B).2
      exact ⟨(shift _).mpr hh.1, mt (shift _).mp hh.2⟩
  exact ⟨l, F ∘ l, hl, hf.comp hl, fun n B ↦ ⟨low n B, high_step _ n (low n) B⟩⟩

/-- **Sacks's hierarchy theorem**. Each level of either hierarchy contains
a c.e. degree outside the preceding level, starting with level one. -/
theorem exists_ce_proper_jump_levels (n : ℕ) :
    (∃ A : Set ℕ, REPred (· ∈ A) ∧ HighOver ∅ (n+1) A ∧ ¬ HighOver ∅ n A) ∧
    (∃ A : Set ℕ, REPred (· ∈ A) ∧ LowOver ∅ (n+1) A ∧ ¬ LowOver ∅ n A) := by
  obtain ⟨l, h, _, _, hlh⟩ := uniform_proper_jump_levels
  exact ⟨⟨_, rePred_pseudojump_empty (h n), (hlh n ∅).2⟩,
    ⟨_, rePred_pseudojump_empty (l n), (hlh n ∅).1⟩⟩

end Computability
