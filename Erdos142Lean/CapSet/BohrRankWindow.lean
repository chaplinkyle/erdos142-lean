/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.WeakPairs

/-!
# Bohr-rank windows with paid radius (`docs/BIGJUMP_GENERAL.md` §63)

A **window** `(Λ, X)` is a set of frequencies `γ = Σ n_λ λ` with `‖n‖₁ ≤ X`, `|Λ| ≤ M`. Its Bohr set
`B(Λ, 1/(8X))` sees every such `γ` with `Re γ ≥ √2/2`, so it gains `≥ 1 + m/2` (`m` = captured
`ĥ`-mass), at radius ratio `1/(8X)`.

* `cos_l1_combo_ge`: `Σ |ε_i| ≤ X`, `|θ_i| ≤ π/(4X)` ⟹ `cos (Σ ε_i θ_i) ≥ √2/2`
  (the `ℓ¹` form of `cos_combo_ge`).
* `window_radius_paid`: the radius ratio `1/(8X)` is paid in the sense of `KmStepSupplyPaidGain`
  (`ρ' ≥ λ₀ (α/α')^{C₀} ρ`) as soon as `8 X λ₀ ≤ (1 + m/2)^{C₀}`.
* `chang_l3`: Chang in `ℓ³` form: on a dissociated `Λ` with `‖Σ_A γ‖ ≤ s`,
  `Σ_Λ ‖Σ_A γ‖³ ≤ s · 2 |A|² log (|G|/|A|)`.
* `mass_le_card_mul_parts`: a weight of total `≥ δ` covered by parts of weight `≤ c` needs
  `≥ δ / c` parts.
-/

namespace Erdos142Lean.CapSet.BohrRankWindow

open Finset Real ComplexConjugate Erdos142Lean.Fourier

/-- `ℓ¹` form of the window cosine bound. -/
theorem cos_l1_combo_ge {ι : Type*} (S : Finset ι) (ε θ : ι → ℝ) {X : ℝ} (hX : 0 < X)
    (hε : ∑ i ∈ S, |ε i| ≤ X) (hθ : ∀ i ∈ S, |θ i| ≤ π / (4 * X)) :
    √2 / 2 ≤ cos (∑ i ∈ S, ε i * θ i) := by
  have hsum : |∑ i ∈ S, ε i * θ i| ≤ π / 4 := by
    calc |∑ i ∈ S, ε i * θ i| ≤ ∑ i ∈ S, |ε i * θ i| := abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ S, |ε i| * |θ i| := by simp [abs_mul]
      _ ≤ ∑ i ∈ S, |ε i| * (π / (4 * X)) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hθ i hi) (abs_nonneg _)
      _ = (∑ i ∈ S, |ε i|) * (π / (4 * X)) := by rw [sum_mul]
      _ ≤ X * (π / (4 * X)) := mul_le_mul_of_nonneg_right hε (by positivity)
      _ = π / 4 := by field_simp
  rw [← cos_abs, ← cos_pi_div_four]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hsum

/-- **Paying the window radius from the gain.** If the density goes from `d` to `d' ≥ (1+m/2) d`
and the radius from `ρ` to `ρ/(8X)`, then `λ₀ (d/d')^{C₀} ρ ≤ ρ'` provided
`8 X λ₀ ≤ (1 + m/2)^{C₀}`. -/
theorem window_radius_paid {d d' m X lam₀ ρ : ℝ} (C₀ : ℕ) (hd : 0 < d) (hm : 0 ≤ m)
    (hgain : (1 + m / 2) * d ≤ d') (hX : 0 < X) (hρ : 0 ≤ ρ) (hlam : 0 ≤ lam₀)
    (hpay : 8 * X * lam₀ ≤ (1 + m / 2) ^ C₀) :
    lam₀ * (d / d') ^ C₀ * ρ ≤ ρ / (8 * X) := by
  have hg : 0 < 1 + m / 2 := by linarith
  have hd' : 0 < d' := lt_of_lt_of_le (by positivity) hgain
  have hq : d / d' ≤ (1 + m / 2)⁻¹ := by
    rw [div_le_iff₀ hd', ← div_eq_inv_mul, le_div_iff₀ hg]; linarith
  have hq0 : 0 ≤ d / d' := by positivity
  have hpow : (d / d') ^ C₀ ≤ ((1 + m / 2) ^ C₀)⁻¹ := by
    rw [← inv_pow]; exact pow_le_pow_left₀ hq0 hq _
  have hP : 0 < (1 + m / 2) ^ C₀ := pow_pos hg _
  have h1 : lam₀ * (d / d') ^ C₀ ≤ lam₀ * ((1 + m / 2) ^ C₀)⁻¹ :=
    mul_le_mul_of_nonneg_left hpow hlam
  have h2 : lam₀ * ((1 + m / 2) ^ C₀)⁻¹ ≤ 1 / (8 * X) := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hP (by positivity)]; linarith
  calc lam₀ * (d / d') ^ C₀ * ρ ≤ 1 / (8 * X) * ρ :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hρ
    _ = ρ / (8 * X) := by ring

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Chang in `ℓ³` form.** A dissociated set on which every coefficient is `≤ s` carries
`ℓ³` mass `≤ s · 2|A|² log(|G|/|A|)`. -/
theorem chang_l3 (A : Finset G) (hA : A.Nonempty) {Λ : Finset (AddChar G ℂ)}
    (hΛ : Dissociated Λ) {s : ℝ} (hs0 : 0 ≤ s) (hs : ∀ γ ∈ Λ, ‖∑ x ∈ A, γ x‖ ≤ s) :
    ∑ γ ∈ Λ, ‖∑ x ∈ A, γ x‖ ^ 3 ≤ s * (2 * (A.card : ℝ) ^ 2 * log (Fintype.card G / A.card)) := by
  calc ∑ γ ∈ Λ, ‖∑ x ∈ A, γ x‖ ^ 3 ≤ ∑ γ ∈ Λ, s * ‖∑ x ∈ A, γ x‖ ^ 2 := by
        refine sum_le_sum fun γ hγ => ?_
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_right (hs γ hγ) (sq_nonneg _)
    _ = s * ∑ γ ∈ Λ, ‖∑ x ∈ A, γ x‖ ^ 2 := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Erdos142Lean.CapSet.WeakPairs.chang_l2 A hA hΛ) hs0

/-- Covering count: total weight `≥ δ` in parts of weight `≤ c` needs `≥ δ/c` parts. -/
theorem mass_le_card_mul_parts {ι κ : Type*} [DecidableEq ι] (F : Finset ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (I : Finset κ) (P : κ → Finset ι) (hcov : F ⊆ I.biUnion P) {c : ℝ}
    (hc : ∀ j ∈ I, ∑ i ∈ P j, w i ≤ c) :
    ∑ i ∈ F, w i ≤ I.card * c := by
  calc ∑ i ∈ F, w i ≤ ∑ i ∈ I.biUnion P, w i :=
        sum_le_sum_of_subset_of_nonneg hcov fun i _ _ => hw i
    _ ≤ ∑ j ∈ I, ∑ i ∈ P j, w i := by
        clear hcov hc
        classical
        induction I using Finset.induction_on with
        | empty => simp
        | insert j I hj ih =>
          rw [biUnion_insert, sum_insert hj]
          have hu := sum_union_inter (s₁ := P j) (s₂ := I.biUnion P) (f := w)
          have hi : 0 ≤ ∑ i ∈ P j ∩ I.biUnion P, w i := sum_nonneg fun i _ => hw i
          linarith
    _ ≤ ∑ _j ∈ I, c := sum_le_sum hc
    _ = I.card * c := by rw [sum_const, nsmul_eq_mul]

end Erdos142Lean.CapSet.BohrRankWindow
