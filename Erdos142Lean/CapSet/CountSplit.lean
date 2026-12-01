/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.StatementZ
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The counting lemma (K): frequency splits of the 3AP count (`docs/BIGJUMP_GENERAL.md` §28)

On `ZMod N` the 3AP count is `Λ = ∑_γ F(γ)² F(−2γ)` with `F` the Fourier transform of `1_A`.

* `norm_sum_sq_mul_le`: **diffuse bound.** If `‖b γ‖ ≤ θ` on `s`, then
  `‖∑_{γ ∈ s} a(γ)² b(γ)‖ ≤ θ ∑_{γ ∈ s} ‖a(γ)‖²`.
* `norm_count_sub_le_of_split`: **frequency split on `ZMod N`.** If `‖F(−2γ)‖ ≤ θ` off a set `S`,
  the count differs from its `S`-part by at most `θ` times the `ℓ²` mass off `S`. With
  Parseval (`∑ ‖F‖² = α`) the diffuse part is at most `θα`; it is below a deficit `cα³` only if
  `θ ≤ cα²` (`mul_le_deficit_iff`).
* `mul_le_deficit_iff`: `θ·m ≤ c·α³ ↔ θ ≤ c·α³/m` for `m > 0` (the threshold arithmetic).
* `single_le_sum_conv`: **positivity.** For non-negative `a, b`, `a(γ) b(0) ≤ ∑_η a(η) b(γ − η)`.
  Applied to `ĝ = (|μ̂_A|²)^{∗q}` it gives `|μ̂_A(γ)|² ≤ ĝ(γ)/ĝ_{q−1}(0)`: a small coefficient
  of `ĝ` bounds `|μ̂_A(γ)|²` only by `θ ĝ(0)/ĝ_{q−1}(0) ≤ θ/α`.
* `deficit_carried`: **carrier arithmetic.** If `Λ = m + P + Q`, `Λ ≤ (1 − c)m` and
  `|Q| ≤ cm/2`, then `P ≤ −cm/2`.
* `sum_mul_mul_ge_of_no_mismatch`: **no mismatch gives the normal value.** If `b, c ≥ (1 − δ)a`
  piecewise (probability weights, mean `α`), then `∑ w a b c ≥ (1 − δ)² α³`. This is the step
  (K) ⇒ (Z′).
-/

open Finset

namespace Erdos142Lean.CapSet.BigJump

/-- **Diffuse bound.** -/
theorem norm_sum_sq_mul_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) {θ : ℝ}
    (hb : ∀ γ ∈ s, ‖b γ‖ ≤ θ) :
    ‖∑ γ ∈ s, a γ ^ 2 * b γ‖ ≤ θ * ∑ γ ∈ s, ‖a γ‖ ^ 2 := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun γ hγ => ?_
  rw [norm_mul, norm_pow]
  calc ‖a γ‖ ^ 2 * ‖b γ‖ ≤ ‖a γ‖ ^ 2 * θ :=
        mul_le_mul_of_nonneg_left (hb γ hγ) (by positivity)
    _ = θ * ‖a γ‖ ^ 2 := mul_comm _ _

/-- **Frequency split of the 3AP count on `ZMod N`.** -/
theorem norm_count_sub_le_of_split {N : ℕ} [NeZero N] (F : ZMod N → ℂ)
    (S : Finset (ZMod N)) {θ : ℝ} (hθ : ∀ γ, γ ∉ S → ‖F (-2 * γ)‖ ≤ θ) :
    ‖∑ γ, F γ ^ 2 * F (-2 * γ) - ∑ γ ∈ S, F γ ^ 2 * F (-2 * γ)‖
      ≤ θ * ∑ γ ∈ univ \ S, ‖F γ‖ ^ 2 := by
  have h := Finset.sum_sdiff (f := fun γ => F γ ^ 2 * F (-2 * γ)) (Finset.subset_univ S)
  rw [← h, add_sub_cancel_right]
  exact norm_sum_sq_mul_le _ F (fun γ => F (-2 * γ)) fun γ hγ =>
    hθ γ (Finset.mem_sdiff.1 hγ).2

/-- **Threshold arithmetic.** -/
theorem mul_le_deficit_iff {θ m c α : ℝ} (hm : 0 < m) :
    θ * m ≤ c * α ^ 3 ↔ θ ≤ c * α ^ 3 / m := by
  rw [le_div_iff₀ hm]

/-- **Positivity of a convolution at one point.** -/
theorem single_le_sum_conv {N : ℕ} [NeZero N] (a b : ZMod N → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hb : ∀ x, 0 ≤ b x) (γ : ZMod N) :
    a γ * b 0 ≤ ∑ η, a η * b (γ - η) := by
  have h := Finset.single_le_sum (f := fun η => a η * b (γ - η))
    (fun η _ => mul_nonneg (ha η) (hb _)) (Finset.mem_univ γ)
  simpa [sub_self] using h

/-- **Carrier arithmetic.** -/
theorem deficit_carried {Λ m P Q c : ℝ} (hΛ : Λ = m + P + Q) (hdef : Λ ≤ (1 - c) * m)
    (hQ : |Q| ≤ c * m / 2) : P ≤ -(c * m / 2) := by
  have := (abs_le.1 hQ).1
  linarith

/-- **No dilation mismatch gives the normal value.** -/
theorem sum_mul_mul_ge_of_no_mismatch {ι : Type*} (s : Finset ι) (w a b c : ι → ℝ)
    {α δ : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hmean : ∑ i ∈ s, w i * a i = α) (ha : ∀ i ∈ s, 0 ≤ a i) (hδ : δ ≤ 1)
    (hb : ∀ i ∈ s, (1 - δ) * a i ≤ b i) (hc : ∀ i ∈ s, (1 - δ) * a i ≤ c i) :
    (1 - δ) ^ 2 * α ^ 3 ≤ ∑ i ∈ s, w i * (a i * b i * c i) := by
  have hpt : ∀ i ∈ s, w i * ((1 - δ) ^ 2 * a i ^ 3) ≤ w i * (a i * b i * c i) := by
    intro i hi
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    have h0 : 0 ≤ (1 - δ) * a i := mul_nonneg (by linarith) (ha i hi)
    have h2 : (1 - δ) * a i * ((1 - δ) * a i) ≤ b i * c i :=
      mul_le_mul (hb i hi) (hc i hi) h0 (h0.trans (hb i hi))
    have h3 := mul_le_mul_of_nonneg_left h2 (ha i hi)
    nlinarith [h3]
  have hα : 0 ≤ α := hmean ▸ Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (ha i hi)
  have hcube := sum_cube_ge_add_var s w a hw hw1 hmean ha
  have hvar : 0 ≤ 2 * α * ∑ i ∈ s, w i * (a i - α) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have hsum : (1 - δ) ^ 2 * ∑ i ∈ s, w i * a i ^ 3 ≤ ∑ i ∈ s, w i * (a i * b i * c i) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum hpt)
    ring_nf
    exact le_refl _
  have hsq : 0 ≤ (1 - δ) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left (show α ^ 3 ≤ ∑ i ∈ s, w i * a i ^ 3 by linarith) hsq]

end Erdos142Lean.CapSet.BigJump
