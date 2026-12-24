import ClassicalComputabilityTheory.Prerequisites.Jump
import ClassicalComputabilityTheory.Prerequisites.Selection

/-!
# Decision tables for jumps

Apply the selection theorem for uniformly c.e. open sets to the
halting sets of the diagonal oracle programs.
-/

namespace Computability

open JumpPrefix

/-- The oracles witnessing the e-th jump bit. -/
def jumpOpen (e : ℕ) : Set (ℕ → Bool) :=
  ⋃ σ : List Bool, ⋃ (_ : halts e σ = true), PiNat.wordCylinder σ

theorem uniform_jumpOpen : IsUniformCEOpenSeq jumpOpen :=
  ⟨fun q ↦ halts q.1 q.2 = true,
    (primrec_halts.comp Primrec.fst Primrec.snd).to_comp.computablePred.to_re, fun _ ↦ rfl⟩

theorem prefixWord_memBool (A : Set ℕ) (n : ℕ) :
    prefixWord A.memBool n = A.oraclePrefix n := by
  exact prefixWord_eq_iff.mpr ⟨Set.length_oraclePrefix _ _, fun _ hi ↦
    (Set.getElem_oraclePrefix _ _ _ hi).symm⟩

theorem mem_jumpOpen_iff {A : Set ℕ} {e : ℕ} : A.memBool ∈ jumpOpen e ↔ e ∈ A.jump := by
  rw [jump_iff_halts, jumpOpen]
  constructor
  · intro h
    obtain ⟨σ, he, hm⟩ := Set.mem_iUnion₂.mp h
    have hh := mem_wordCylinder_iff_prefixWord.mp hm
    rw [prefixWord_memBool] at hh
    exact ⟨σ.length, hh.symm ▸ he⟩
  · rintro ⟨n, hn⟩
    exact Set.mem_iUnion₂.mpr ⟨A.oraclePrefix n, hn,
      prefixWord_memBool A n ▸ prefixWord_self_mem_wordCylinder A.memBool n⟩

/-- Quantitative form of the basis theorem, retaining the query list. -/
theorem IsEffectivePi01Class.exists_jump_table {P : Set (ℕ → Bool)}
    (hp : IsEffectivePi01Class P) (hne : P.Nonempty) :
    ∃ A : Set ℕ, A.memBool ∈ P ∧ SuperlowBasis.HasDecisionTable A.jump := by
  obtain ⟨X, hx, ht⟩ := hp.exists_membership_table hne uniform_jumpOpen
  let A : Set ℕ := {i | X i = true}
  have he : A.memBool = X := funext fun i ↦ Bool.eq_iff_iff.mpr Set.memBool_eq_true_iff
  have hj : {e | X ∈ jumpOpen e} = A.jump := by
    rw [← he]
    exact Set.ext fun _ ↦ mem_jumpOpen_iff
  exact ⟨A, he.symm ▸ hx, hj ▸ ht⟩

end Computability
