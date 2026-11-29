/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear functionals on `ZMod 3`-vector spaces

Helper facts about vector spaces over `𝔽₃ = ZMod 3` and their duals.

## Main results

* `Erdos142Lean.add_add_eq_zero_iff`: in a `ZMod 3`-module, `x + y + z = 0 ↔ x + z = y + y`,
  so the solutions of `x + y + z = 0` are exactly the three-term progressions.
* `Erdos142Lean.three_mul_card_ker`: the orthogonality relation
  `3 · #{f ∈ V^* | f w = 0} = |V^*| + 2 |V^*| [w = 0]`, a character-free replacement for
  orthogonality of characters.
* `Erdos142Lean.finrank_ker`: the kernel of a non-zero functional has codimension one.
-/

namespace Erdos142Lean

open Finset

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

/-- A sum over `ZMod 3` written out explicitly. -/
lemma sum_zmod_three {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ i : ZMod 3, f i = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

/-- Every element of a `ZMod 3`-module is killed by `3`. -/
lemma three_nsmul_eq_zero (y : V) : (3 : ℕ) • y = 0 := by
  have h : ((3 : ℕ) : ZMod 3) = 0 := rfl
  rw [← Nat.cast_smul_eq_nsmul (ZMod 3), h, zero_smul]

/-- In characteristic 3, `x + y + z = 0 ↔ x + z = y + y`. -/
lemma add_add_eq_zero_iff (x y z : V) : x + y + z = 0 ↔ x + z = y + y := by
  have h3 := three_nsmul_eq_zero y
  have : (3:ℕ) • y = y + y + y := by simp [succ_nsmul, add_assoc]
  constructor
  · intro h
    have : x + z = -y := by rw [← sub_eq_zero]; rw [← h]; abel
    rw [this]; rw [neg_eq_iff_add_eq_zero]; rw [← ‹(3:ℕ) • y = _›.symm.trans h3] ; abel
  · intro h
    calc x + y + z = (x + z) + y := by abel
      _ = (3:ℕ) • y := by rw [h, ‹(3:ℕ) • y = _›]
      _ = 0 := h3


section Count

variable [DecidableEq V] [Fintype (Module.Dual (ZMod 3) V)]

omit [DecidableEq V] in
/-- If `g w = 1`, translation by `j • g` shows all fibres of `f ↦ f w` have the same size. -/
lemma card_fiber_eq (w : V) (g : Module.Dual (ZMod 3) V) (hg : g w = 1) (j : ZMod 3) :
    #{f : Module.Dual (ZMod 3) V | f w = j} = #{f : Module.Dual (ZMod 3) V | f w = 0} := by
  classical
  refine Finset.card_bij (fun f _ => f - j • g) ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    simp [hf, hg]
  · intro a _ b _ h
    simpa using h
  · intro f hf
    refine ⟨f + j • g, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    simp [hf, hg]

/-- Counting linear functionals vanishing at `w`. -/
lemma three_mul_card_ker (w : V) :
    (3 * #{f : Module.Dual (ZMod 3) V | f w = 0} : ℤ) =
      Fintype.card (Module.Dual (ZMod 3) V) +
        if w = 0 then 2 * Fintype.card (Module.Dual (ZMod 3) V) else 0 := by
  classical
  by_cases hw : w = 0
  · subst hw
    simp [Finset.filter_true_of_mem]
    ring
  · rw [if_neg hw, Nat.cast_zero, add_zero]
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one (ZMod 3) hw
    have h := Finset.card_eq_sum_card_fiberwise (f := fun f : Module.Dual (ZMod 3) V => f w)
      (s := univ) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
    rw [sum_zmod_three, card_fiber_eq w g hg 1, card_fiber_eq w g hg 2, card_univ] at h
    rw [h]; push_cast; ring

end Count

/-- The kernel of a non-zero linear functional has codimension one. -/
lemma finrank_ker (f : Module.Dual (ZMod 3) V) (hf : f ≠ 0) [Module.Finite (ZMod 3) V] :
    Module.finrank (ZMod 3) (LinearMap.ker f) + 1 = Module.finrank (ZMod 3) V := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  have hr : LinearMap.range f = ⊤ := by
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra h; push Not at h; exact hf (LinearMap.ext h)
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨(c * (f v)⁻¹) • v, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]⟩
  rw [hr, finrank_top, Module.finrank_self] at h
  omega


end Erdos142Lean
