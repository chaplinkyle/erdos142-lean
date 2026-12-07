/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.CosetPair

/-!
# The theta semigroup on ℤ/N up to the harmonic-scale alias; compound-Poisson windows
(`BIGJUMP_GENERAL.md` §101)

* `quad_split`: `s‖k+m‖² + b‖k‖² = (s+b)‖k + λm‖² + σ‖m‖²`, with `λ = s/(s+b)` and `σ = sb/(s+b)`.
  This is the completing-the-square step in the Poisson formula for `ν_s ∗ ν_b`.
* `gauss_split`: its exponential form, `ρ_s(k+m)·ρ_b(k) = ρ_{s+b}(k+λm)·ρ_σ(m)`.
* `sum_mul_le_mul_sum`: `Σ aᵢbᵢ ≤ (Σ aᵢ)(Σ bᵢ)` for nonnegative terms. Hence `ρ_{s+b}(L) ≤
  ρ_s(L)ρ_b(L)`.
* `semi_ratio`: if `|X − Θ| ≤ eΘ`, `1 ≤ Z_{s+b} ≤ Z_s Z_b` and `1 ≤ Z_s, Z_b ≤ 1+e` with `0 ≤ e <
  1`, then `(1−e)/(1+e)²·Θ/Z_{s+b} ≤ X/(Z_s Z_b) ≤ (1+e)·Θ/Z_{s+b}`. With `e = ρ_σ(L∖0)` this
  gives the two-sided pointwise bound `ν_s ∗ ν_b ≍ ν_{s+b}` on ℤ/N.
* `poisson_annihilate`: if `x ≥ e^{−a}` and `K ≥ 0`, then `e^{−Ka} ≤ e^{−K(1−x)}`. With
  `coset_ratio_ge`, the compound-Poisson window `exp((s/s₀)(ν_{s₀} − δ))` (an exact semigroup on
  ℤ/N) annihilates frame-near frequencies at least as well as the torus Gaussian at scale `s`.
* `card_large_mul_le`: `#{i : θ ≤ xᵢ}·θ ≤ Σ xᵢ` for `x ≥ 0` (Markov counting, used for the energy
  count).
-/

open Finset
open scoped RealInnerProductSpace

namespace Erdos142Lean.KelleyMeka

theorem quad_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k m : E) (s b : ℝ)
    (hs : 0 < s) (hb : 0 < b) :
    s * ‖k + m‖ ^ 2 + b * ‖k‖ ^ 2 =
      (s + b) * ‖k + (s / (s + b)) • m‖ ^ 2 + (s * b / (s + b)) * ‖m‖ ^ 2 := by
  have hsb : s + b ≠ 0 := by positivity
  rw [norm_add_sq_real, norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs,
    abs_of_pos (div_pos hs (by positivity))]
  field_simp
  ring

theorem gauss_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k m : E)
    (s b : ℝ) (hs : 0 < s) (hb : 0 < b) :
    Real.exp (-(Real.pi * (s * ‖k + m‖ ^ 2))) * Real.exp (-(Real.pi * (b * ‖k‖ ^ 2))) =
      Real.exp (-(Real.pi * ((s + b) * ‖k + (s / (s + b)) • m‖ ^ 2))) *
        Real.exp (-(Real.pi * ((s * b / (s + b)) * ‖m‖ ^ 2))) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have h := quad_split k m s b hs hb
  linear_combination (-Real.pi) * h

theorem sum_mul_le_mul_sum {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i)
    (hb : ∀ i ∈ S, 0 ≤ b i) :
    ∑ i ∈ S, a i * b i ≤ (∑ i ∈ S, a i) * ∑ i ∈ S, b i := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hb hi) (ha i hi)

theorem semi_ratio (Θ X Zs Zb Zsb e : ℝ) (hΘ : 0 < Θ) (hX : |X - Θ| ≤ e * Θ) (he1 : e < 1)
    (hZsb : 1 ≤ Zsb) (hZ : Zsb ≤ Zs * Zb) (hZs1 : 1 ≤ Zs) (hZs : Zs ≤ 1 + e) (hZb1 : 1 ≤ Zb)
    (hZb : Zb ≤ 1 + e) :
    (1 - e) / (1 + e) ^ 2 * (Θ / Zsb) ≤ X / (Zs * Zb) ∧ X / (Zs * Zb) ≤ (1 + e) * (Θ / Zsb) := by
  have hab := abs_le.mp hX
  have hZZ : 0 < Zs * Zb := by positivity
  have hZsb0 : 0 < Zsb := by linarith
  have he0 : 0 ≤ e := by
    have := abs_nonneg (X - Θ)
    nlinarith
  constructor
  · have hlo : (1 - e) * Θ ≤ X := by linarith
    have hden : Zs * Zb ≤ (1 + e) ^ 2 := by nlinarith
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hZZ]
    have h1 : 0 ≤ (1 - e) * Θ := by nlinarith
    calc (1 - e) * Θ * (Zs * Zb) ≤ (1 - e) * Θ * ((1 + e) ^ 2) := mul_le_mul_of_nonneg_left hden h1
      _ ≤ X * ((1 + e) ^ 2) := mul_le_mul_of_nonneg_right hlo (by positivity)
      _ ≤ X * ((1 + e) ^ 2 * Zsb) := by
          have hX0 : 0 ≤ X := le_trans h1 hlo
          have : (1 + e) ^ 2 ≤ (1 + e) ^ 2 * Zsb := le_mul_of_one_le_right (by positivity) hZsb
          exact mul_le_mul_of_nonneg_left this hX0
  · have hhi : X ≤ (1 + e) * Θ := by linarith
    rw [mul_div_assoc', div_le_div_iff₀ hZZ hZsb0]
    calc X * Zsb ≤ (1 + e) * Θ * Zsb := mul_le_mul_of_nonneg_right hhi hZsb0.le
      _ ≤ (1 + e) * Θ * (Zs * Zb) := mul_le_mul_of_nonneg_left hZ (by positivity)

theorem poisson_annihilate (x a K : ℝ) (hx : Real.exp (-a) ≤ x) (hK : 0 ≤ K) :
    Real.exp (-(K * a)) ≤ Real.exp (-(K * (1 - x))) := by
  apply Real.exp_le_exp.mpr
  have h1 : 1 - x ≤ a := by
    have := Real.add_one_le_exp (-a)
    linarith
  nlinarith

theorem card_large_mul_le {ι : Type*} (S : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i)
    (θ : ℝ) : ((S.filter fun i => θ ≤ x i).card : ℝ) * θ ≤ ∑ i ∈ S, x i := by
  calc ((S.filter fun i => θ ≤ x i).card : ℝ) * θ = ∑ _i ∈ S.filter (fun i => θ ≤ x i), θ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S.filter (fun i => θ ≤ x i), x i :=
        Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i ∈ S, x i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i hi _ => hx i hi

end Erdos142Lean.KelleyMeka
