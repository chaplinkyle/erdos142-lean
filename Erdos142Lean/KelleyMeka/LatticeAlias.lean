/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.FrameStep

/-!
# Lattice aliasing: the one-sided coset bound, Gaussian shift and scale bounds, octave pigeonhole
(`BIGJUMP_GENERAL.md` §99)

* `coset_lower`: for `m ≤ 1`, `e₁ ≥ 0`, `e₂ ≥ 0`, `1 − (m+e₁)/(1+e₂) ≤ (1 − m) + e₂`. With
  `E_ν[γ₀] = ρ(c+L)/ρ(L) ≥ ρ(c)/ρ(L)`, averaged annihilation needs only the unshifted alias `e₂`.
* `sq_norm_le_shift`, `gauss_shift_le`, `gauss_shift_sum_le`: `‖y‖² ≤ 2‖y+c‖² + 2‖c‖²`, hence
  `e^{−π‖y+c‖²} ≤ e^{π‖c‖²}·e^{−π‖y‖²/2}`. Shifted alias sums are bounded by half-scale
  unshifted ones.
* `alias_scale`: if every `y ∈ S` has `R ≤ ‖y‖` and `1 ≤ a`, then
  `Σ_S e^{−πa‖y‖²} ≤ e^{−π(a−1)R²}·Σ_S e^{−π‖y‖²}`.
* `flat_octave`: if `Def ≤ 6η(1+η)²`, `0 ≤ η` and `1+η ≤ X`, then `Def ≤ 6(X−1)X²`. With
  `select_regular` (`X = (t*/t)^κ`), a deficit at scale `t` forces `log(t*/t) ≳ Def/κ`.
* `octave_pigeonhole`: if `Σ_{i<J} a_i ≥ ε` with `J > 0`, then some `a_i ≥ ε/J`.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

theorem coset_lower (m e₁ e₂ : ℝ) (hm1 : m ≤ 1) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) :
    1 - (m + e₁) / (1 + e₂) ≤ (1 - m) + e₂ := by
  have hpos : 0 < 1 + e₂ := by linarith
  have h : m - e₂ ≤ (m + e₁) / (1 + e₂) := by
    rw [le_div_iff₀ hpos]; nlinarith
  linarith

theorem sq_norm_le_shift {E : Type*} [SeminormedAddCommGroup E] (y c : E) :
    ‖y‖ ^ 2 ≤ 2 * ‖y + c‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  have h : ‖y‖ ≤ ‖y + c‖ + ‖c‖ := by
    calc ‖y‖ = ‖(y + c) - c‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖y + c‖ + ‖c‖ := norm_sub_le _ _
  have h0 : 0 ≤ ‖y‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖y + c‖ - ‖c‖), norm_nonneg (y + c), norm_nonneg c]

theorem gauss_shift_le {E : Type*} [SeminormedAddCommGroup E] (y c : E) :
    Real.exp (-(Real.pi * ‖y + c‖ ^ 2)) ≤
      Real.exp (Real.pi * ‖c‖ ^ 2) * Real.exp (-(Real.pi * ‖y‖ ^ 2 / 2)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have := sq_norm_le_shift y c
  nlinarith [Real.pi_pos]

theorem gauss_shift_sum_le {E : Type*} [SeminormedAddCommGroup E] (S : Finset E) (c : E) :
    ∑ y ∈ S, Real.exp (-(Real.pi * ‖y + c‖ ^ 2)) ≤
      Real.exp (Real.pi * ‖c‖ ^ 2) * ∑ y ∈ S, Real.exp (-(Real.pi * ‖y‖ ^ 2 / 2)) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => gauss_shift_le y c

theorem alias_scale {E : Type*} [SeminormedAddCommGroup E] (S : Finset E) (a R : ℝ)
    (ha : 1 ≤ a) (hR : 0 ≤ R) (hS : ∀ y ∈ S, R ≤ ‖y‖) :
    ∑ y ∈ S, Real.exp (-(Real.pi * a * ‖y‖ ^ 2)) ≤
      Real.exp (-(Real.pi * (a - 1) * R ^ 2)) * ∑ y ∈ S, Real.exp (-(Real.pi * ‖y‖ ^ 2)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hy' : R ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hR (hS y hy) 2
  have h1 : 0 ≤ Real.pi * (a - 1) := mul_nonneg Real.pi_pos.le (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hy' h1]

theorem flat_octave (D η X : ℝ) (hη : 0 ≤ η) (hX : 1 + η ≤ X) (hD : D ≤ 6 * η * (1 + η) ^ 2) :
    D ≤ 6 * (X - 1) * X ^ 2 := by
  have h1 : η ≤ X - 1 := by linarith
  have h2 : (1 + η) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) hX 2
  calc D ≤ 6 * η * (1 + η) ^ 2 := hD
    _ ≤ 6 * (X - 1) * X ^ 2 := by
      have := mul_le_mul h1 h2 (sq_nonneg _) (by linarith)
      nlinarith

theorem octave_pigeonhole (a : ℕ → ℝ) (J : ℕ) (hJ : 0 < J) (ε : ℝ)
    (h : ε ≤ ∑ i ∈ Finset.range J, a i) : ∃ i < J, ε / J ≤ a i := by
  by_contra hc
  push Not at hc
  have hlt : ∑ i ∈ Finset.range J, a i < ∑ _i ∈ Finset.range J, ε / J :=
    Finset.sum_lt_sum_of_nonempty (by simp [hJ.ne']) fun i hi => hc i (Finset.mem_range.mp hi)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [mul_div_cancel₀ _ hJ'.ne'] at hlt
  linarith

end Erdos142Lean.KelleyMeka
