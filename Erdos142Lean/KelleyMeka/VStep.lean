/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.CompoundSteps

/-!
# The selection value under absorption: averaging, the Roth increment, and its price

Round 47 (BJ §107). Elementary pieces:

* `avg_le_of_le`: a probability average of values `≤ M` is `≤ M` (if `W = W' ∗ μ` then the sup over
  translates for `W` is at most that for `W'`);
* `exists_ge_avg`: some value is at least a probability average;
* `balanced_pos_part`: for a weighted mean-zero `g`, `Σ w g⁺ = (Σ w |g|) / 2`;
* `exists_ge_half_l1`: a weighted mean-zero `g` has `max (g i) 0 ≥ Σ w |g| / (2 Σ w)` at some `i`
  (the Roth L¹ → L^∞ increment);
* `abs_coeff_le_l1`: `|Σ w g c| ≤ Σ w |g|` when `|c| ≤ 1` (a Fourier coefficient bounds the
  L¹ mass);
* `roth_needs_C0`: a Roth step of gain `1 + δ` with a new direction of radius `δ` is paid at
  exponent `C` only if `C δ ≥ log (1/δ)`;
* `V_shift`: if every old level is dominated one octave finer in the new frame, the selection value
  drops by at most `1/C`.
-/

namespace Erdos142Lean.KelleyMeka.VStep

theorem avg_le_of_le {ι : Type*} (s : Finset ι) (μ f : ι → ℝ) (M : ℝ) (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (hsum : ∑ i ∈ s, μ i = 1) (hf : ∀ i ∈ s, f i ≤ M) : ∑ i ∈ s, μ i * f i ≤ M := by
  calc ∑ i ∈ s, μ i * f i ≤ ∑ i ∈ s, μ i * M :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (hμ i hi)
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

theorem exists_ge_avg {ι : Type*} (s : Finset ι) (μ f : ι → ℝ) (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (hsum : ∑ i ∈ s, μ i = 1) : ∃ i ∈ s, ∑ j ∈ s, μ j * f j ≤ f i := by
  by_contra h
  push Not at h
  set m := ∑ j ∈ s, μ j * f j
  obtain ⟨i, hi, hμi⟩ : ∃ i ∈ s, 0 < μ i := by
    by_contra hc
    push Not at hc
    have : ∑ i ∈ s, μ i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hc i hi) (hμ i hi)
    linarith
  have hlt : m < ∑ j ∈ s, μ j * m :=
    Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (h j hj).le (hμ j hj))
      ⟨i, hi, mul_lt_mul_of_pos_left (h i hi) hμi⟩
  rw [← Finset.sum_mul, hsum, one_mul] at hlt
  exact lt_irrefl _ hlt

theorem balanced_pos_part {ι : Type*} (s : Finset ι) (w g : ι → ℝ)
    (h0 : ∑ i ∈ s, w i * g i = 0) :
    ∑ i ∈ s, w i * max (g i) 0 = (∑ i ∈ s, w i * |g i|) / 2 := by
  have key : ∀ i, w i * |g i| = 2 * (w i * max (g i) 0) - w i * g i := by
    intro i
    rcases le_total 0 (g i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_sub_distrib, ← Finset.mul_sum, h0]
  ring

theorem exists_ge_half_l1 {ι : Type*} (s : Finset ι) (w g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ s, w i) (h0 : ∑ i ∈ s, w i * g i = 0) :
    ∃ i ∈ s, (∑ j ∈ s, w j * |g j|) / (2 * ∑ j ∈ s, w j) ≤ max (g i) 0 := by
  set W := ∑ j ∈ s, w j
  have hμ : ∀ i ∈ s, 0 ≤ w i / W := fun i hi => div_nonneg (hw i hi) hW.le
  have hsum : ∑ i ∈ s, w i / W = 1 := by rw [← Finset.sum_div, div_self hW.ne']
  obtain ⟨i, hi, hle⟩ := exists_ge_avg s (fun i => w i / W) (fun i => max (g i) 0) hμ hsum
  refine ⟨i, hi, ?_⟩
  have hpp := balanced_pos_part s w g h0
  have havg : ∑ j ∈ s, w j / W * max (g j) 0 = (∑ j ∈ s, w j * |g j|) / (2 * W) := by
    rw [show (∑ j ∈ s, w j / W * max (g j) 0) = (∑ j ∈ s, w j * max (g j) 0) / W by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring, hpp]
    field_simp
  rw [havg] at hle
  exact hle

theorem abs_coeff_le_l1 {ι : Type*} (s : Finset ι) (w g c : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hc : ∀ i ∈ s, |c i| ≤ 1) : |∑ i ∈ s, w i * g i * c i| ≤ ∑ i ∈ s, w i * |g i| := by
  calc |∑ i ∈ s, w i * g i * c i| ≤ ∑ i ∈ s, |w i * g i * c i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, w i * |g i| := Finset.sum_le_sum fun i hi => by
        rw [abs_mul, abs_mul, abs_of_nonneg (hw i hi)]
        have := mul_le_mul_of_nonneg_left (hc i hi) (mul_nonneg (hw i hi) (abs_nonneg (g i)))
        linarith

theorem roth_needs_C0 {δ lam C : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hC : 0 ≤ C)
    (hpaid : 1 ≤ (1 + δ) ^ C * δ * lam) : Real.log (1 / δ) ≤ C * δ := by
  have hpos : 0 < (1 + δ) ^ C := Real.rpow_pos_of_pos (by linarith) C
  have h1 := Real.log_le_log (by norm_num) hpaid
  rw [Real.log_one, Real.log_mul (by positivity) hlam.ne', Real.log_mul hpos.ne' hδ.ne',
    Real.log_rpow (by linarith)] at h1
  have h2 : Real.log (1 + δ) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + δ by linarith); linarith
  have h3 : Real.log lam ≤ 0 := Real.log_nonpos hlam.le hlam1
  have h4 : C * Real.log (1 + δ) ≤ C * δ := mul_le_mul_of_nonneg_left h2 hC
  rw [one_div, Real.log_inv]
  linarith

theorem V_shift (a b : ℕ → ℝ) (C V' : ℝ) (n : ℕ) (hV : ∀ j ≤ n, b j - j / C ≤ V')
    (h : ∀ j < n, a j ≤ b (j + 1)) : ∀ j < n, a j - j / C ≤ V' + 1 / C := by
  intro j hj
  have h1 := hV (j + 1) hj
  have h2 := h j hj
  push_cast at h1
  have : (j : ℝ) / C + 1 / C = (j + 1) / C := by ring
  linarith

end Erdos142Lean.KelleyMeka.VStep
