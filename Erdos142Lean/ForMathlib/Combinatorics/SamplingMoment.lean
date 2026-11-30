/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Combinatorics.SamplingHoeffding

/-!
# Moments of sampled sums

Let `X` have mean zero on a finite set `S` with `|X| ≤ 1`. For a real `p > 0` and `ε > 0` with
`p ≤ m ε²`, the `p`-th moment of the empirical mean over all samples `a ∈ S^m` satisfies
`∑_a (|∑ⱼ X (a j)| / m)^p ≤ 2 |S|^m ε^p exp(-p/2)`.

This is the Marcinkiewicz–Zygmund-type bound behind the `L^p` form of the Croot–Sisask lemma
with sample size `m ≍ p ε⁻²`. It follows from the exponential moment bound `sum_exp_sum_le`
and the elementary inequality `z^p ≤ exp(p z - p)` for `z ≥ 0`, applied with `z = |y|/(m ε)`.
-/

namespace Erdos142Lean.Sampling

open Finset Real

variable {Ω : Type*}

/-- `z^p ≤ exp(p (z - 1))` for `z ≥ 0` and `p ≥ 0`. -/
lemma rpow_le_exp_mul_sub_one {z p : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) :
    z ^ p ≤ exp (p * (z - 1)) := by
  calc z ^ p ≤ exp (z - 1) ^ p := by
        gcongr; linarith [add_one_le_exp (z - 1)]
    _ = exp (p * (z - 1)) := by rw [← exp_mul, mul_comm]

/-- **Moment bound for sampled sums.** If `X` has mean zero on `S` with `|X| ≤ 1`, `m > 0`,
`p > 0`, `ε > 0` and `p ≤ m ε²`, then `∑_a (|∑ⱼ X (a j)| / m)^p ≤ 2 |S|^m ε^p exp(-p/2)`. -/
theorem sum_rpow_abs_sum_le (S : Finset Ω) (X : Ω → ℝ) (hX : ∀ ω ∈ S, |X ω| ≤ 1)
    (hmean : ∑ ω ∈ S, X ω = 0) {m : ℕ} (hm : 0 < m) {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hpm : p ≤ m * ε ^ 2) :
    ∑ a ∈ samples S m, (|∑ j, X (a j)| / m) ^ p ≤
      2 * ((S.card : ℝ) ^ m * (ε ^ p * exp (-(p / 2)))) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set t : ℝ := p / (m * ε) with ht
  have ht0 : 0 < t := by positivity
  -- pointwise: `(|y|/m)^p ≤ ε^p exp(-p) (exp(t y) + exp(-t y))`
  have hpt : ∀ y : ℝ, (|y| / m) ^ p ≤ ε ^ p * exp (-p) * (exp (t * y) + exp ((-t) * y)) := by
    intro y
    have hz : 0 ≤ |y| / (m * ε) := by positivity
    have h1 : (|y| / m) ^ p = ε ^ p * (|y| / (m * ε)) ^ p := by
      rw [← mul_rpow hε.le hz]; congr 1; field_simp
    have h2 : (|y| / (m * ε)) ^ p ≤ exp (-p) * exp (t * |y|) := by
      refine (rpow_le_exp_mul_sub_one hz hp.le).trans (le_of_eq ?_)
      rw [← exp_add, ht]; congr 1; field_simp; ring
    have h3 : exp (t * |y|) ≤ exp (t * y) + exp ((-t) * y) := by
      rcases abs_choice y with h | h <;> rw [h]
      · linarith [exp_pos ((-t) * y)]
      · rw [mul_neg, ← neg_mul]; linarith [exp_pos (t * y)]
    rw [h1, mul_assoc]
    gcongr
    calc _ ≤ exp (-p) * exp (t * |y|) := h2
      _ ≤ _ := by gcongr
  have hmgf := sum_exp_sum_le S X hX hmean t m
  have hmgf' := sum_exp_sum_le S X hX hmean (-t) m
  have hexp : exp (-p) * exp (t ^ 2 / 2) ^ m ≤ exp (-(p / 2)) := by
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    have : (m : ℝ) * (t ^ 2 / 2) = p * (p / (m * ε ^ 2)) / 2 := by rw [ht]; field_simp
    rw [this]
    have : p / (m * ε ^ 2) ≤ 1 := (div_le_one (by positivity)).2 hpm
    nlinarith
  calc ∑ a ∈ samples S m, (|∑ j, X (a j)| / m) ^ p
      ≤ ∑ a ∈ samples S m, ε ^ p * exp (-p) *
          (exp (t * ∑ j, X (a j)) + exp ((-t) * ∑ j, X (a j))) :=
        Finset.sum_le_sum fun a _ => hpt _
    _ = ε ^ p * exp (-p) * (∑ a ∈ samples S m, exp (t * ∑ j, X (a j)) +
          ∑ a ∈ samples S m, exp ((-t) * ∑ j, X (a j))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ε ^ p * exp (-p) * ((S.card * exp (t ^ 2 / 2)) ^ m +
          (S.card * exp ((-t) ^ 2 / 2)) ^ m) := by gcongr
    _ = 2 * ((S.card : ℝ) ^ m * (ε ^ p * (exp (-p) * exp (t ^ 2 / 2) ^ m))) := by
        rw [neg_sq, mul_pow]; ring
    _ ≤ _ := by gcongr

end Erdos142Lean.Sampling
