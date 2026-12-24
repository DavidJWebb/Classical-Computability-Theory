import ClassicalComputabilityTheory.Prerequisites.RandomPath

/-! # Reading the jump from the target set -/

open scoped Computability
open PiNat SuperlowBasis TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy
open Computability.OracleSearch

namespace Computability.DowneyMiller

variable {P : Set (ℕ → Bool)} {f : ℕ → ℕ} {S R : Set ℕ} {hit : ℕ → Prop} {e k n : ℕ}

/-- An open set avoided from a safe stage onward misses the path.
Otherwise a finite prefix would already witness membership. -/
theorem Path.keeps (hr : Path P f hit R) (hk : Safe hit n k) :
    R.memBool ∈ remaining P jumpOpen (avoid P (run P f hit k) n) := by
  refine ⟨hr.mem, fun i hi hh ↦ ?_⟩
  obtain ⟨σ, hσ, hm⟩ := Set.mem_iUnion₂.mp hh
  let s := k + σ.length
  have hne : P.Nonempty := ⟨_, hr.mem⟩
  rw [← stable hr.levels hne hk (show k ≤ s by unfold s; omega)] at hi
  obtain ⟨X, hX, hx⟩ := live_avoid (run_live hr.levels hne hit s).2 n
  have hle : σ.length ≤ f s :=
    (Nat.le_add_left _ _).trans ((strictMono_nat_of_lt_succ hr.levels.grow).id_le s)
  rw [← hr.at_level, ← prefixWord_memBool] at hx
  exact hX.2 i hi (Set.mem_iUnion₂.mpr ⟨σ, hσ, wordCylinder_subset_wordCylinder_iff.mpr
    ((mem_wordCylinder_iff_isPrefix hle).mp hm) hx⟩)

/-- At a safe stage, a jump bit is one exactly when adding its
divergence requirement would empty the current class. -/
theorem Path.jump_iff (hr : Path P f hit R) (hk : Safe hit (e+1) k) :
    e ∈ R.jump ↔ ¬ Live P (run P f hit k) (e :: avoid P (run P f hit k) e) := by
  rw [← mem_jumpOpen_iff]
  constructor
  · intro he hl
    have hh := hr.keeps hk
    unfold avoid at hh
    rw [kept_succ, Bool.eq_false_iff.mpr (fun h ↦ bad_iff.mp h hl)] at hh
    exact hh.2 e List.mem_cons_self he
  · intro h
    by_contra hn
    apply h
    refine ⟨R.memBool, ?_, ?_⟩
    · rw [remaining_cons]
      exact ⟨hr.keeps (hk.mono (Nat.le_succ _)), hn⟩
    · rw [← hr.at_level, ← prefixWord_memBool]
      exact prefixWord_self_mem_wordCylinder _ _

theorem Path.jump_le (hr : Path P f hit R) (hp : IsEffectivePi01Class P)
    (h : Schedule S hit) (hs : K.oracle ≤ᵀ S.oracle) :
    R.jump.oracle ≤ᵀ S.oracle := by
  obtain ⟨k, hk, hsafe⟩ := search (h.compute_safe hs) h.exists_safe
  have hx := (ComputableIn.mono_oracle hs (compute_run hp hr.levels h)).comp
    (hk.comp ComputableIn.succ)
  have ha := (ComputableIn.mono_oracle hs (compute_avoid hp)).comp
    (hx.pair ComputableIn.id)
  have hc := (Primrec.list_cons.comp Primrec.fst Primrec.snd).computableIn.comp
    (ComputableIn.id.pair ha)
  exact isSigma_zero_mem_iff_turingReducible.mp
    (((lift_oracle (re_jump (re_dead hp)) hs).preimage (hx.pair hc)).of_eq
      fun e ↦ (hr.jump_iff (hsafe (e+1))).symm)

end Computability.DowneyMiller
