/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LocalDeficit

/-!
# Average-form control of characters (`BIGJUMP_GENERAL.md` §76)

Bloom (arXiv:1405.5800) defines control pointwise, `|1 - γ x| ≤ ε` for all `x` in a Bohr set,
but Lemma 5.2 there only uses the *average* of `|1 - γ|` against the window. This file records
the average-form toolkit, which is dimension-free:

* `avgCtrl μ γ := ∑ x, μ x * ‖1 - γ x‖`;
* `avgCtrl_mul_le`, `avgCtrl_prod_le`: subadditivity under products of characters;
* `avgCtrl_inv`: invariance under inversion;
* `re_sum_ge_of_avgCtrl`: `re ∑ μ γ ≥ ∑ μ - avgCtrl μ γ`;
* `avg_form_lemma52`: if `γ₀, γ₁` have average control `≤ 1/8` and each `λ ∈ Λ` has average
  control `≤ 1/(4|Λ|)`, then every product `γ₀ * γ₁⁻¹ * ∏ τ λ` (with `τ λ` no worse than `λ`)
  has `re ∑ μ γ ≥ (1/2) ∑ μ`.

No ledger step is proved here: this is the d-free half of a local Chang step only.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Average-form control of a character `γ` against nonnegative weights `μ`. -/
noncomputable def avgCtrl (μ : G → ℝ) (γ : AddChar G ℂ) : ℝ := ∑ x, μ x * ‖1 - γ x‖

theorem avgCtrl_nonneg {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) (γ : AddChar G ℂ) :
    0 ≤ avgCtrl μ γ :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (norm_nonneg _)

theorem norm_one_sub_mul_le {a b : ℂ} (ha : ‖a‖ = 1) :
    ‖1 - a * b‖ ≤ ‖1 - a‖ + ‖1 - b‖ := by
  have h : 1 - a * b = (1 - a) + a * (1 - b) := by ring
  rw [h]
  calc ‖(1 - a) + a * (1 - b)‖ ≤ ‖1 - a‖ + ‖a * (1 - b)‖ := norm_add_le _ _
    _ = ‖1 - a‖ + ‖1 - b‖ := by rw [norm_mul, ha, one_mul]

theorem avgCtrl_mul_le {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) (γ χ : AddChar G ℂ) :
    avgCtrl μ (γ * χ) ≤ avgCtrl μ γ + avgCtrl μ χ := by
  unfold avgCtrl
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [AddChar.mul_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_one_sub_mul_le (AddChar.norm_apply γ x)) (hμ x)

theorem avgCtrl_inv (μ : G → ℝ) (γ : AddChar G ℂ) : avgCtrl μ γ⁻¹ = avgCtrl μ γ := by
  unfold avgCtrl
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [AddChar.inv_apply, AddChar.map_neg_eq_conj]
  congr 1
  rw [← Complex.norm_conj (1 - γ x)]
  simp

theorem avgCtrl_one (μ : G → ℝ) : avgCtrl μ (1 : AddChar G ℂ) = 0 := by
  unfold avgCtrl
  simp

theorem avgCtrl_prod_le {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) {ι : Type*} (s : Finset ι)
    (τ : ι → AddChar G ℂ) : avgCtrl μ (∏ i ∈ s, τ i) ≤ ∑ i ∈ s, avgCtrl μ (τ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avgCtrl_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (avgCtrl_mul_le hμ _ _).trans (by linarith)

theorem re_sum_ge_of_avgCtrl {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) (γ : AddChar G ℂ) :
    (∑ x, μ x) - avgCtrl μ γ ≤ (∑ x, (μ x : ℂ) * γ x).re := by
  unfold avgCtrl
  rw [Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Complex.re_ofReal_mul, ← mul_one_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hμ x)
  have h1 : (1 - γ x).re ≤ ‖1 - γ x‖ := Complex.re_le_norm _
  rw [Complex.sub_re, Complex.one_re] at h1
  linarith

/-- Average-form Bloom Lemma 5.2: dimension-free, since only averages of `‖1 - γ‖` enter. -/
theorem avg_form_lemma52 {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) {ι : Type*} (Λ : Finset ι)
    (lam τ : ι → AddChar G ℂ) (γ₀ γ₁ : AddChar G ℂ)
    (hτ : ∀ i ∈ Λ, avgCtrl μ (τ i) ≤ avgCtrl μ (lam i))
    (h₀ : avgCtrl μ γ₀ ≤ (1 / 8) * ∑ x, μ x) (h₁ : avgCtrl μ γ₁ ≤ (1 / 8) * ∑ x, μ x)
    (hΛ : ∀ i ∈ Λ, avgCtrl μ (lam i) * (4 * Λ.card) ≤ ∑ x, μ x) :
    (1 / 2) * ∑ x, μ x ≤ (∑ x, (μ x : ℂ) * (γ₀ * γ₁⁻¹ * ∏ i ∈ Λ, τ i) x).re := by
  refine le_trans ?_ (re_sum_ge_of_avgCtrl hμ _)
  have hprod := avgCtrl_prod_le hμ Λ τ
  have hsum : ∑ i ∈ Λ, avgCtrl μ (τ i) ≤ (1 / 4) * ∑ x, μ x := by
    by_cases hc : Λ.card = 0
    · rw [Finset.card_eq_zero.mp hc, Finset.sum_empty]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => hμ x)
    · have hcpos : (0 : ℝ) < Λ.card := by exact_mod_cast Nat.pos_of_ne_zero hc
      calc ∑ i ∈ Λ, avgCtrl μ (τ i) ≤ ∑ _i ∈ Λ, (∑ x, μ x) / (4 * Λ.card) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [le_div_iff₀ (by positivity)]
            exact le_trans (mul_le_mul_of_nonneg_right (hτ i hi) (by positivity)) (hΛ i hi)
        _ = (1 / 4) * ∑ x, μ x := by
            rw [Finset.sum_const, nsmul_eq_mul]
            field_simp
  have hm := avgCtrl_mul_le hμ (γ₀ * γ₁⁻¹) (∏ i ∈ Λ, τ i)
  have hm2 := avgCtrl_mul_le hμ γ₀ γ₁⁻¹
  rw [avgCtrl_inv] at hm2
  linarith

end Erdos142Lean.KelleyMeka
