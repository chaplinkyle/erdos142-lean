/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Totally singular subspaces of quadratic forms over `𝔽₃`

A quadratic form `Q` on a `ZMod 3`-vector space of dimension `m` vanishes identically on some
subspace of dimension `(m - 1) / 2`. This is the classical lower bound for the Witt index; the
proof here is the standard greedy extension, with the base case "every ternary quadratic form
over `𝔽₃` has a non-trivial zero" (a special case of the Chevalley–Warning theorem) checked by
`decide`.

## Main results

* `Erdos142Lean.Isotropic.ternary_zero`: every ternary quadratic form over `ZMod 3` has a
  non-trivial zero.
* `Erdos142Lean.Isotropic.exists_zero_of_three_le`: a quadratic form has a non-zero zero in
  every subspace of dimension `≥ 3`.
* `Erdos142Lean.Isotropic.exists_totallySingular`: there is a subspace of dimension
  `(m - 1) / 2` on which `Q` vanishes.
-/

namespace Erdos142Lean.Isotropic

open Module Submodule

/-- Every ternary quadratic form over `𝔽₃` has a non-trivial zero (Chevalley–Warning for one
quadric in three variables), by exhaustive check. -/
theorem ternary_zero : ∀ a b c d e f : ZMod 3, ∃ x y z : ZMod 3, ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧
    a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * (x * y) + e * (x * z) + f * (y * z) = 0 := by
  decide

variable {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [FiniteDimensional (ZMod 3) W]
variable (Q : QuadraticForm (ZMod 3) W)

omit [FiniteDimensional (ZMod 3) W] in
lemma map_add' (x y : W) : Q (x + y) = Q x + Q y + QuadraticMap.polar Q x y := by
  simp only [QuadraticMap.polar]; ring

omit [FiniteDimensional (ZMod 3) W] in
/-- The value of `Q` on a combination of three vectors. -/
lemma map_three (x y z : ZMod 3) (v₁ v₂ v₃ : W) :
    Q (x • v₁ + y • v₂ + z • v₃) =
      Q v₁ * x ^ 2 + Q v₂ * y ^ 2 + Q v₃ * z ^ 2 + QuadraticMap.polar Q v₁ v₂ * (x * y) +
        QuadraticMap.polar Q v₁ v₃ * (x * z) + QuadraticMap.polar Q v₂ v₃ * (y * z) := by
  rw [map_add', map_add', QuadraticMap.polar_add_left]
  simp only [QuadraticMap.map_smul, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    smul_eq_mul]
  ring

/-- A quadratic form has a non-zero zero in every subspace of dimension at least `3`. -/
theorem exists_zero_of_three_le (S : Submodule (ZMod 3) W) (hS : 3 ≤ finrank (ZMod 3) S) :
    ∃ v ∈ S, v ≠ 0 ∧ Q v = 0 := by
  let b := Module.finBasis (ZMod 3) S
  let e : Fin 3 → W := fun i => (b (Fin.castLE hS i) : W)
  have hli : LinearIndependent (ZMod 3) e := by
    have h1 := b.linearIndependent.comp (Fin.castLE hS) (Fin.castLE_injective hS)
    exact h1.map' S.subtype (Submodule.ker_subtype S)
  obtain ⟨x, y, z, hne, hz⟩ := ternary_zero (Q (e 0)) (Q (e 1)) (Q (e 2))
    (QuadraticMap.polar Q (e 0) (e 1)) (QuadraticMap.polar Q (e 0) (e 2))
    (QuadraticMap.polar Q (e 1) (e 2))
  refine ⟨x • e 0 + y • e 1 + z • e 2, ?_, ?_, ?_⟩
  · refine S.add_mem (S.add_mem (S.smul_mem _ ?_) (S.smul_mem _ ?_)) (S.smul_mem _ ?_) <;>
      exact (b _).2
  · intro h0
    have := Fintype.linearIndependent_iff.1 hli ![x, y, z]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
    have h := this h0
    exact hne ⟨h 0, h 1, h 2⟩
  · rw [map_three]; exact hz

/-- `Q` vanishes on the subspace `U`. -/
def TotallySingular (U : Submodule (ZMod 3) W) : Prop := ∀ u ∈ U, Q u = 0

/-- **Greedy extension step.** A totally singular subspace of dimension `d` with
`2 d + 3 ≤ m` extends to one of dimension `d + 1`. -/
theorem exists_extend (U : Submodule (ZMod 3) W) (hU : TotallySingular Q U)
    (hd : 2 * finrank (ZMod 3) U + 3 ≤ finrank (ZMod 3) W) :
    ∃ U' : Submodule (ZMod 3) W, TotallySingular Q U' ∧
      finrank (ZMod 3) U' = finrank (ZMod 3) U + 1 := by
  set B := Q.polarBilin with hB
  set P := LinearMap.BilinForm.orthogonal B U with hP
  have hPdim : finrank (ZMod 3) W ≤ finrank (ZMod 3) U + finrank (ZMod 3) P := by
    have := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) U
    change finrank (ZMod 3) U + finrank (ZMod 3) P = _ at this
    omega
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  have hCdim := Submodule.finrank_add_eq_of_isCompl hC
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq P C
  have hsup : finrank (ZMod 3) ↥(P ⊔ C) ≤ finrank (ZMod 3) W := Submodule.finrank_le _
  obtain ⟨v, hvS, hv0, hQv⟩ := exists_zero_of_three_le Q (P ⊓ C) (by omega)
  have hvP : v ∈ P := (Submodule.mem_inf.1 hvS).1
  have hvC : v ∈ C := (Submodule.mem_inf.1 hvS).2
  have hvU : v ∉ U := by
    intro hvU
    have : v ∈ U ⊓ C := Submodule.mem_inf.2 ⟨hvU, hvC⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at this
    exact hv0 this
  have horth : ∀ u ∈ U, QuadraticMap.polar Q u v = 0 := by
    intro u hu
    have := (LinearMap.BilinForm.mem_orthogonal_iff).1 hvP u hu
    simpa [hB] using this
  refine ⟨U ⊔ Submodule.span (ZMod 3) {v}, ?_, ?_⟩
  · intro w hw
    obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
    rw [map_add', hU u hu, QuadraticMap.map_smul, hQv, QuadraticMap.polar_smul_right,
      horth u hu]
    simp
  · have h := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 3) {v})
    have hbot : U ⊓ Submodule.span (ZMod 3) {v} = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      obtain ⟨hwU, hwv⟩ := Submodule.mem_inf.1 hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hwv
      rw [Submodule.mem_bot]
      by_contra hc
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc
      apply hvU
      have := U.smul_mem c⁻¹ hwU
      rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
    rw [hbot, finrank_bot, finrank_span_singleton hv0] at h
    omega

/-- **Witt-index bound.** A quadratic form on a `ZMod 3`-space of dimension `m` vanishes on some
subspace of dimension `(m - 1) / 2`. -/
theorem exists_totallySingular :
    ∃ U : Submodule (ZMod 3) W, TotallySingular Q U ∧
      finrank (ZMod 3) U = (finrank (ZMod 3) W - 1) / 2 := by
  suffices h : ∀ d, 2 * d + 1 ≤ finrank (ZMod 3) W ∨ d = 0 →
      ∃ U : Submodule (ZMod 3) W, TotallySingular Q U ∧ finrank (ZMod 3) U = d by
    exact h _ (by omega)
  intro d
  induction d with
  | zero => exact fun _ => ⟨⊥, fun u hu => by rw [Submodule.mem_bot] at hu; simp [hu], by simp⟩
  | succ d ih =>
    intro hd
    obtain ⟨U, hU, hUd⟩ := ih (by omega)
    obtain ⟨U', hU', hU'd⟩ := exists_extend Q U hU (by omega)
    exact ⟨U', hU', by omega⟩

end Erdos142Lean.Isotropic
