import PaperLib.Computability.TuringDegree.JumpInversion
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.Jump.Basic

/-!
# Finite witnesses to membership in the jump

A diagonal computation can be recognized on a sufficiently long
finite prefix, uniformly in the index and the string.
-/

open TauCeti.Oracle.Single Denumerable

namespace Computability.JumpPrefix

variable {e : ℕ} {σ τ : List Bool} {A : Set ℕ}

/-- A run of length |σ| can only query bits below |σ|. -/
def answers (σ : List Bool) (i : ℕ) := some ((σ.map Bool.toNat)[i]?.getD 0)

noncomputable def halts (e : ℕ) (σ : List Bool) : Bool :=
  (Code.evaln (answers σ) σ.length (ofNat Code e) e).isSome

theorem primrec_halts : Primrec₂ halts := by
  have ha : Primrec₂ answers :=
    Primrec.option_some.comp (Primrec.option_getD.comp (Primrec.list_getElem?.comp
      (Primrec.list_map Primrec.fst ((Primrec.dom_bool Bool.toNat).comp Primrec.snd).to₂)
      Primrec.snd) (Primrec.const 0))
  exact Primrec.option_isSome.comp ((Code.primrec_evaln ha).comp
    (Primrec.snd.pair ((Primrec.list_length.comp Primrec.snd).pair
      (((Primrec.ofNat Code).comp Primrec.fst).pair Primrec.fst))))

theorem halts_mono (h : σ <+: τ) (he : halts e σ = true) : halts e τ = true := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp he
  refine Option.isSome_iff_exists.mpr ⟨d, Code.evaln_mono h.length_le
    (Code.evaln_eq_some_of_eqOn hd fun i hi ↦ ?_)⟩
  have h₁ : i < σ.length := lt_of_lt_of_le hi (Code.evaln_use_le hd)
  simp only [answers, List.getElem?_map, List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem (h₁.trans_le h.length_le), h.getElem h₁]

theorem jump_iff_halts : e ∈ A.jump ↔ ∃ n, halts e (A.oraclePrefix n) = true := by
  rw [Set.mem_jump, Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, d, hd, _⟩ := Code.exists_evaln_eq_some_of_mem_eval
      (σ := fun i ↦ some (A.indicator 1 i)) (by simp) hy
    refine ⟨k, Option.isSome_iff_exists.mpr ⟨d, ?_⟩⟩
    rw [Set.length_oraclePrefix]
    apply Code.evaln_eq_some_of_eqOn hd
    intro i hi
    have hk : i < k := lt_of_lt_of_le hi (Code.evaln_use_le hd)
    simp [answers, hk]
  · rintro ⟨n, hn⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hn
    refine ⟨d.output, Code.evaln_sound hd (fun i hi y hy ↦ ?_)⟩
    have hk : i < n := by simpa using hi.trans_le (Code.evaln_use_le hd)
    simp [answers, hk] at hy
    simp [← hy]

end Computability.JumpPrefix
