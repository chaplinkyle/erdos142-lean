/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# The sifted floor as a physical split (`docs/BIGJUMP_GENERAL.md` §123)

Class frame `K_ε`, tent midpoint law `T(m) = (q_ε ∗ q_ε)(2m)` (a probability on `K`), the set's
midpoint law `P(m) = (p_ε ∗ p_ε)(2m)`, and the density ratio `r = 1_{A∩K}/α`
(`0 ≤ r ≤ R = 1/α`).
The class 3AP gap is `∑ T − ∑ r P`.

* `gap_split`: `∑ T − ∑ r P = ∑ (1 − r) T + ∑ r (T − P)`. The first term `t₁ = 1 − E_T[r]` is a
  tent-weighted density deficit (no Fourier weight); the second is the sifting term.
* `sift_term_le`: if `T = 0 ⇒ P = 0` and `E_T[r] ≤ 1`, then
  `∑ r (T − P) ≤ R^{1/k} (∑ T |1 − P/T|^k)^{1/k}` (weighted Hölder). With `R = 1/α` and
  `k ≍ log(1/α)` the factor `R^{1/k}` is `O(1)`: no `τ`, no `|E|/|M|`.
* `sift_dichotomy`: a gap `≥ Δ` gives `t₁ ≥ Δ/2` or `R^{1/k} U_k ≥ Δ/2`.
* `located_vacuous`: the located dry-frame bound (`FloorSlab.dry_density_lt`) is automatic, hence
  empty, once `τ ≤ 2^{−d} ≤ 3κ/Δ`; `half_pow_le_of_log`: `2^{−d} ≤ 3κ` once `d log 2 ≥ log(1/(3κ))`.

No improvement is claimed.
-/

namespace Erdos142Lean.KelleyMeka.SiftSplit

open Finset

variable {ι : Type*}

/-- **The physical split of the class gap.** -/
theorem gap_split (s : Finset ι) (T P r : ι → ℝ) :
    ∑ i ∈ s, T i - ∑ i ∈ s, r i * P i =
      ∑ i ∈ s, (1 - r i) * T i + ∑ i ∈ s, r i * (T i - P i) := by
  rw [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- **The sifting term is an `L^k(T)` norm.** -/
theorem sift_term_le (s : Finset ι) (T P r : ι → ℝ) {R k : ℝ} (hk : 1 ≤ k)
    (hT : ∀ i, 0 ≤ T i) (hr0 : ∀ i, 0 ≤ r i) (hrR : ∀ i, r i ≤ R)
    (hTP : ∀ i, T i = 0 → P i = 0) (hm : ∑ i ∈ s, T i * r i ≤ 1) :
    ∑ i ∈ s, r i * (T i - P i) ≤
      R ^ k⁻¹ * (∑ i ∈ s, T i * |1 - P i / T i| ^ k) ^ k⁻¹ := by
  set g : ι → ℝ := fun i => |1 - P i / T i|
  have hR0 : ∀ i, 0 ≤ R := fun i => (hr0 i).trans (hrR i)
  have hpt : ∀ i ∈ s, r i * (T i - P i) ≤ (T i * r i) * g i := by
    intro i _
    rcases (hT i).eq_or_lt with h | h
    · rw [← h, hTP i h.symm]; simp
    · have e : r i * (T i - P i) = (T i * r i) * (1 - P i / T i) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (hT i) (hr0 i))
  have h1 := Real.inner_le_weight_mul_Lp_of_nonneg s hk (fun i => T i * r i) g
    (fun i => mul_nonneg (hT i) (hr0 i)) (fun i => abs_nonneg _)
  have hS0 : 0 ≤ ∑ i ∈ s, T i * r i := sum_nonneg fun i _ => mul_nonneg (hT i) (hr0 i)
  have h2 : (∑ i ∈ s, T i * r i) ^ (1 - k⁻¹) ≤ 1 :=
    Real.rpow_le_one hS0 hm (by have : k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk; linarith)
  have h3 : ∑ i ∈ s, T i * r i * g i ^ k ≤ R * ∑ i ∈ s, T i * g i ^ k := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hg : 0 ≤ g i ^ k := Real.rpow_nonneg (abs_nonneg _) _
    have := mul_le_mul_of_nonneg_left (hrR i) (hT i)
    nlinarith [mul_le_mul_of_nonneg_right this hg]
  have hB0 : 0 ≤ ∑ i ∈ s, T i * r i * g i ^ k :=
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hT i) (hr0 i)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hC0 : 0 ≤ ∑ i ∈ s, T i * g i ^ k :=
    sum_nonneg fun i _ => mul_nonneg (hT i) (Real.rpow_nonneg (abs_nonneg _) _)
  have hk0 : 0 ≤ k⁻¹ := inv_nonneg.2 (by linarith)
  have h4 : (∑ i ∈ s, T i * r i * g i ^ k) ^ k⁻¹ ≤ R ^ k⁻¹ * (∑ i ∈ s, T i * g i ^ k) ^ k⁻¹ := by
    rcases s.eq_empty_or_nonempty with he | ⟨i₀, _⟩
    · subst he; simp only [sum_empty]
      rw [Real.zero_rpow (inv_ne_zero (by linarith)), mul_zero]
    · rw [← Real.mul_rpow (hR0 i₀) hC0]
      exact Real.rpow_le_rpow hB0 h3 hk0
  calc ∑ i ∈ s, r i * (T i - P i) ≤ ∑ i ∈ s, T i * r i * g i := sum_le_sum hpt
    _ ≤ (∑ i ∈ s, T i * r i) ^ (1 - k⁻¹) * (∑ i ∈ s, T i * r i * g i ^ k) ^ k⁻¹ := h1
    _ ≤ 1 * (R ^ k⁻¹ * (∑ i ∈ s, T i * g i ^ k) ^ k⁻¹) :=
        mul_le_mul h2 h4 (Real.rpow_nonneg hB0 _) zero_le_one
    _ = _ := one_mul _

/-- **Sift dichotomy.** -/
theorem sift_dichotomy (s : Finset ι) (T P r : ι → ℝ) {R k Δ : ℝ} (hk : 1 ≤ k)
    (hT : ∀ i, 0 ≤ T i) (hr0 : ∀ i, 0 ≤ r i) (hrR : ∀ i, r i ≤ R)
    (hTP : ∀ i, T i = 0 → P i = 0) (hm : ∑ i ∈ s, T i * r i ≤ 1)
    (hgap : Δ ≤ ∑ i ∈ s, T i - ∑ i ∈ s, r i * P i) :
    Δ / 2 ≤ ∑ i ∈ s, (1 - r i) * T i ∨
      Δ / 2 ≤ R ^ k⁻¹ * (∑ i ∈ s, T i * |1 - P i / T i| ^ k) ^ k⁻¹ := by
  rw [gap_split] at hgap
  have := sift_term_le s T P r hk hT hr0 hrR hTP hm
  by_contra h
  push Not at h
  linarith [h.1, h.2]

/-- **The located dry bound is empty at rank `d` once `2^{−d} ≤ 3κ`.** -/
theorem located_vacuous {Δ τ α κ : ℝ} {d : ℕ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ (1 / 2) ^ d) (hd : (1 / 2 : ℝ) ^ d ≤ 3 * κ) (hα1 : α ≤ 1) :
    Δ * τ * α ≤ 3 * κ := by
  have h1 : Δ * τ ≤ τ := by nlinarith
  have h2 : Δ * τ * α ≤ Δ * τ := by nlinarith [mul_nonneg hΔ0 hτ0]
  linarith

/-- `2^{−d} ≤ 3κ` once `d log 2 ≥ log(1/(3κ))`. -/
theorem half_pow_le_of_log {κ : ℝ} {d : ℕ} (hκ : 0 < κ)
    (hd : Real.log (1 / (3 * κ)) ≤ d * Real.log 2) : (1 / 2 : ℝ) ^ d ≤ 3 * κ := by
  have h3 : 0 < 3 * κ := by positivity
  have hpos : (0 : ℝ) < (1 / 2) ^ d := by positivity
  rw [← Real.log_le_log_iff hpos h3, Real.log_pow, one_div, Real.log_inv]
  rw [one_div, Real.log_inv] at hd
  linarith

end Erdos142Lean.KelleyMeka.SiftSplit
