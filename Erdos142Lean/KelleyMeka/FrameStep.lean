/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.ScaleSelect

/-!
# Frame steps for scale mixtures: telescoping, mixture annihilation, aliasing ratios
(`BIGJUMP_GENERAL.md` §98)

* `net_gain`: if `y ≤ x/(2(1+x))` then `1 + x/2 ≤ (1+x)(1−y)`. A per-step increment `1+cε`
  survives the one selection loss `r^k ≥ 1 − y` per step.
* `step_telescope`: an additive potential that gains `g` per step gains `n·g` over `n` steps.
* `mix_annihilate`: for weights `π ≥ 0`, `Σ π_i (1 − e^{−t_i q}) ≤ q·Σ π_i t_i`. A Chang window can
  be taken to be a scale mixture of combined-form theta windows, so the increment lands on a
  mixture.
* `gauss_frac_pow`: `e^{−s'q} = (e^{−sq})^{s'/s}` for `s ≠ 0`. This is the semigroup identity behind
  the Poisson main term.
* `alias_ratio`: if `0 ≤ m ≤ 1` and the numerator and denominator aliasing errors lie in `[0, ε]`,
  then `|(m + e₁)/(1 + e₂) − m| ≤ ε`. In ℤ/N, the averaged character of a theta window
  (intersections included) is such a ratio of lattice theta sums, by Poisson summation.
* `select_regular`: at a maximiser of `M·w`, every other scale has `M t ≤ M t*·(w t*/w t)`.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

theorem net_gain (x y : ℝ) (hx : 0 ≤ x) (hyx : y ≤ x / (2 * (1 + x))) :
    1 + x / 2 ≤ (1 + x) * (1 - y) := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : y * (2 * (1 + x)) ≤ x := by
    rw [le_div_iff₀ (by positivity)] at hyx; exact hyx
  nlinarith

theorem step_telescope (Ψ : ℕ → ℝ) (g : ℝ) (n : ℕ) (h : ∀ i < n, Ψ i + g ≤ Ψ (i + 1)) :
    Ψ 0 + n * g ≤ Ψ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    have := h n (by omega)
    push_cast
    linarith

theorem mix_annihilate {ι : Type*} (S : Finset ι) (π t : ι → ℝ) (q : ℝ) (hπ : ∀ i, 0 ≤ π i) :
    ∑ i ∈ S, π i * (1 - Real.exp (-(t i * q))) ≤ q * ∑ i ∈ S, π i * t i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : 1 - Real.exp (-(t i * q)) ≤ t i * q := by
    linarith [Real.add_one_le_exp (-(t i * q))]
  calc π i * (1 - Real.exp (-(t i * q))) ≤ π i * (t i * q) :=
        mul_le_mul_of_nonneg_left h (hπ i)
    _ = q * (π i * t i) := by ring

theorem gauss_frac_pow (s s' q : ℝ) (hs : s ≠ 0) :
    Real.exp (-(s' * q)) = Real.exp (-(s * q)) ^ (s' / s) := by
  rw [← Real.exp_mul]
  congr 1
  field_simp

theorem alias_ratio (m e₁ e₂ ε : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (he₁ : 0 ≤ e₁) (he₁' : e₁ ≤ ε)
    (he₂ : 0 ≤ e₂) (he₂' : e₂ ≤ ε) :
    |(m + e₁) / (1 + e₂) - m| ≤ ε := by
  have hpos : 0 < 1 + e₂ := by linarith
  have hrw : (m + e₁) / (1 + e₂) - m = (e₁ - m * e₂) / (1 + e₂) := by
    field_simp; ring
  rw [hrw, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hme : m * e₂ ≤ e₂ := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hm0 he₂]

theorem select_regular {τ : Type*} (S : Set τ) (M w : τ → ℝ) (t₀ : τ)
    (hw : ∀ t, 0 < w t) (hmax : ∀ t ∈ S, M t * w t ≤ M t₀ * w t₀) (t : τ) (ht : t ∈ S) :
    M t ≤ M t₀ * (w t₀ / w t) := by
  have h := hmax t ht
  rw [mul_div_assoc', le_div_iff₀ (hw t)]
  exact h

end Erdos142Lean.KelleyMeka
