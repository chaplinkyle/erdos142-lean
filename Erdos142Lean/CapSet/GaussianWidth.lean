/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian width bookkeeping (`docs/BIGJUMP_GENERAL.md` §14, round 20)

* `gaussianReal_conv_list`, `gaussianReal_eq_conv_of_le`: Gaussian widths add in quadrature
  (variances add) under convolution, and every Gaussian splits exactly as a convolution of two
  narrower ones. This is the exact identity that replaces Bohr-set regularity.
* `sum_mul_conv_eq`, `exists_translate_ge`: on a finite abelian group, the density of `f`
  against `τ * σ` is the `τ`-average of its densities on the translates `x + σ`. So some
  translate in the support of `τ` does at least as well, with no error term.
* `sum_inv_sq_le`, `prod_one_add_inv_sq_le`: per-step factors `1 + 1/k²` multiply to at most
  `e²` over any number of steps, and widths `ρ/k` added in quadrature stay below `√3 ρ`.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Erdos142Lean.CapSet.BigJump

/-! ### Gaussian convolution on `ℝ` -/

/-- Iterated convolution of centred Gaussians: variances add. -/
theorem gaussianReal_conv_list (l : List ℝ≥0) (v₀ : ℝ≥0) :
    l.foldr (fun v μ => gaussianReal 0 v ∗ μ) (gaussianReal 0 v₀) =
      gaussianReal 0 (v₀ + l.sum) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.foldr_cons, ih, gaussianReal_conv_gaussianReal, zero_add, List.sum_cons,
      add_left_comm]

/-- **Exact divisibility.** For `w ≤ v`, `N(0, v) = N(0, v - w) ∗ N(0, w)`. -/
theorem gaussianReal_eq_conv_of_le {v w : ℝ≥0} (h : w ≤ v) :
    gaussianReal 0 v = gaussianReal 0 (v - w) ∗ gaussianReal 0 w := by
  rw [gaussianReal_conv_gaussianReal, zero_add, tsub_add_cancel_of_le h]

/-! ### Translate averaging on a finite group -/

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `⟨f, τ * σ⟩ = Σ_x τ(x) ⟨f, σ(· - x)⟩`. -/
theorem sum_mul_conv_eq (f τ σ : G → ℝ) :
    ∑ y, f y * ∑ x, τ x * σ (y - x) = ∑ x, τ x * ∑ y, f y * σ (y - x) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

/-- **No regularity needed.** If `τ` is a probability measure, some `x` in its support has
`⟨f, σ(· - x)⟩ ≥ ⟨f, τ * σ⟩`. -/
theorem exists_translate_ge (f τ σ : G → ℝ) (hτ : ∀ x, 0 ≤ τ x) (h1 : ∑ x, τ x = 1) :
    ∃ x, 0 < τ x ∧ ∑ y, f y * ∑ z, τ z * σ (y - z) ≤ ∑ y, f y * σ (y - x) := by
  set S := ∑ y, f y * ∑ z, τ z * σ (y - z)
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀⟩ : ∃ x, 0 < τ x := by
    by_contra h
    push Not at h
    have : ∑ x, τ x ≤ 0 := sum_nonpos fun x _ => h x
    linarith
  have hlt : ∑ x, τ x * ∑ y, f y * σ (y - x) < ∑ x, τ x * S := by
    refine sum_lt_sum (fun x _ => ?_) ⟨x₀, mem_univ _, ?_⟩
    · rcases (hτ x).lt_or_eq with hp | hz
      · exact (mul_lt_mul_of_pos_left (hcon x hp) hp).le
      · rw [← hz]; simp
    · exact mul_lt_mul_of_pos_left (hcon x₀ hx₀) hx₀
  rw [← sum_mul, h1, one_mul, ← sum_mul_conv_eq] at hlt
  exact lt_irrefl _ hlt

/-! ### Bounded total width loss -/

/-- `Σ_{k<s} 1/(k+1)² ≤ 2 - 2/(s+1)`. -/
theorem sum_inv_sq_le (s : ℕ) :
    ∑ k ∈ range s, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((s : ℝ) + 1) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [sum_range_succ]
    have h1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have key : (1 : ℝ) / ((s : ℝ) + 1) ^ 2 ≤ 2 / ((s : ℝ) + 1) - 2 / (((s + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ h1.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- **Bounded total loss.** `∏_{k<s} (1 + 1/(k+1)²) ≤ e²` for every `s`. -/
theorem prod_one_add_inv_sq_le (s : ℕ) :
    ∏ k ∈ range s, (1 + (1 : ℝ) / ((k : ℝ) + 1) ^ 2) ≤ exp 2 := by
  calc ∏ k ∈ range s, (1 + (1 : ℝ) / ((k : ℝ) + 1) ^ 2)
      ≤ ∏ k ∈ range s, exp ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
        prod_le_prod (fun k _ => by positivity) fun k _ => by
          linarith [add_one_le_exp ((1 : ℝ) / ((k : ℝ) + 1) ^ 2)]
    _ = exp (∑ k ∈ range s, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := (exp_sum _ _).symm
    _ ≤ exp 2 := by
        refine exp_le_exp.2 ((sum_inv_sq_le s).trans ?_)
        have : (0 : ℝ) ≤ 2 / ((s : ℝ) + 1) := by positivity
        linarith

/-- **Quadrature widths stay bounded.** `ρ² + Σ_{k<s} (ρ/(k+1))² ≤ 3ρ²`. -/
theorem sq_add_sum_sq_div_le (ρ : ℝ) (s : ℕ) :
    ρ ^ 2 + ∑ k ∈ range s, (ρ / ((k : ℝ) + 1)) ^ 2 ≤ 3 * ρ ^ 2 := by
  have e : ∑ k ∈ range s, (ρ / ((k : ℝ) + 1)) ^ 2 =
      ρ ^ 2 * ∑ k ∈ range s, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; rw [div_pow]; ring
  have h := sum_inv_sq_le s
  have : (0 : ℝ) ≤ 2 / ((s : ℝ) + 1) := by positivity
  rw [e]
  nlinarith [sq_nonneg ρ]

end Erdos142Lean.CapSet.BigJump
