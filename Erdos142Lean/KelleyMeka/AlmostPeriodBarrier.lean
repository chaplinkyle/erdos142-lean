/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.AverageControl

/-!
# Drift bounds for almost periods (`BIGJUMP_GENERAL.md` §77)

An almost period `t` of a weight `f` is a shift with `f(· + t)` close to `f`. If a test function
`φ` (for example a Bohr coordinate) drifts by `Δ` under the shift, closeness is limited by the
spread of `φ` under `f`. This is the Hammersley–Chapman–Robbins inequality, stated for finite
weights:

* `sum_sub_mul_eq_sum_sub_mul_sub`: centring, when `g` and `f` have equal mass;
* `chapman_robbins`: `(∑ (g - f) φ)² ≤ (∑ (g - f)² / f) * ∑ f (φ - m)²`;
* `chiSq_ge_of_drift`: drift `Δ` and spread `V` force `Δ² ≤ χ² · V`;
* `drift_le_tv`: the total-variation version, `|∑ (g - f) φ| ≤ (∑ |g - f|) · M` when `|φ - m| ≤ M`.

Applied in the continuum model (BJ §77), these say that every `ε`-almost period (in `χ²` or in
total variation) of `μ_{A₁} ∗ μ_{A₂} ∗ 1_S` has Euclidean size `O(ε)` window widths, whether the
almost periods form a set, a measure, or come from sampling.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

variable {ι : Type*}

theorem sum_sub_mul_eq_sum_sub_mul_sub (s : Finset ι) (f g φ : ι → ℝ) (m : ℝ)
    (hmass : ∑ i ∈ s, g i = ∑ i ∈ s, f i) :
    ∑ i ∈ s, (g i - f i) * φ i = ∑ i ∈ s, (g i - f i) * (φ i - m) := by
  have h0 : ∑ i ∈ s, (g i - f i) * m = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hmass, sub_self, zero_mul]
  have : ∑ i ∈ s, (g i - f i) * (φ i - m)
      = ∑ i ∈ s, (g i - f i) * φ i - ∑ i ∈ s, (g i - f i) * m := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, h0, sub_zero]

theorem chapman_robbins (s : Finset ι) (f g φ : ι → ℝ) (m : ℝ) (hf : ∀ i ∈ s, 0 < f i)
    (hmass : ∑ i ∈ s, g i = ∑ i ∈ s, f i) :
    (∑ i ∈ s, (g i - f i) * φ i) ^ 2 ≤
      (∑ i ∈ s, (g i - f i) ^ 2 / f i) * ∑ i ∈ s, f i * (φ i - m) ^ 2 := by
  rw [sum_sub_mul_eq_sum_sub_mul_sub s f g φ m hmass]
  have key := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => (g i - f i) / Real.sqrt (f i))
    (fun i => Real.sqrt (f i) * (φ i - m))
  have e1 : ∀ i ∈ s, (g i - f i) / Real.sqrt (f i) * (Real.sqrt (f i) * (φ i - m))
      = (g i - f i) * (φ i - m) := by
    intro i hi
    have hs : Real.sqrt (f i) ≠ 0 := (Real.sqrt_pos.mpr (hf i hi)).ne'
    field_simp
  have e2 : ∀ i ∈ s, ((g i - f i) / Real.sqrt (f i)) ^ 2 = (g i - f i) ^ 2 / f i := by
    intro i hi
    rw [div_pow, Real.sq_sqrt (hf i hi).le]
  have e3 : ∀ i ∈ s, (Real.sqrt (f i) * (φ i - m)) ^ 2 = f i * (φ i - m) ^ 2 := by
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hf i hi).le]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at key
  exact key

/-- A drift `Δ` of the test function, with spread at most `V`, forces `Δ² ≤ χ² · V`. -/
theorem chiSq_ge_of_drift (s : Finset ι) (f g φ : ι → ℝ) (m Δ V : ℝ) (hf : ∀ i ∈ s, 0 < f i)
    (hmass : ∑ i ∈ s, g i = ∑ i ∈ s, f i) (hΔ : 0 ≤ Δ)
    (hdrift : Δ ≤ ∑ i ∈ s, (g i - f i) * φ i) (hV : ∑ i ∈ s, f i * (φ i - m) ^ 2 ≤ V) :
    Δ ^ 2 ≤ (∑ i ∈ s, (g i - f i) ^ 2 / f i) * V := by
  have hchi : 0 ≤ ∑ i ∈ s, (g i - f i) ^ 2 / f i :=
    Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hf i hi).le
  calc Δ ^ 2 ≤ (∑ i ∈ s, (g i - f i) * φ i) ^ 2 := pow_le_pow_left₀ hΔ hdrift 2
    _ ≤ _ := chapman_robbins s f g φ m hf hmass
    _ ≤ _ := mul_le_mul_of_nonneg_left hV hchi

/-- Total-variation version: a drift is at most the `ℓ¹` distance times the range of `φ`. -/
theorem drift_le_tv (s : Finset ι) (f g φ : ι → ℝ) (m M : ℝ)
    (hmass : ∑ i ∈ s, g i = ∑ i ∈ s, f i) (hM : ∀ i ∈ s, |φ i - m| ≤ M) :
    |∑ i ∈ s, (g i - f i) * φ i| ≤ (∑ i ∈ s, |g i - f i|) * M := by
  rw [sum_sub_mul_eq_sum_sub_mul_sub s f g φ m hmass, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM i hi) (abs_nonneg _)

end Erdos142Lean.KelleyMeka
