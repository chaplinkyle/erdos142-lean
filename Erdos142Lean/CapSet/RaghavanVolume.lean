/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Radius-product and volume bookkeeping in the shape of Raghavan's iteration
(`docs/BIGJUMP_GENERAL.md` §44)

These are real-number identities for the product of Bohr radii and the conversion
to volume via the shape of Proposition A.4 in arXiv:2603.27045
(`|B_ρ| ≥ (ρ/4)^d |B|`). They do not formalise Raghavan's increment, and they
do not claim a `log log`-free bound unconditionally.

* `prod_succ_div_eq`: telescoping `∏ ρ_{j+1}/ρ_j = ρ_n/ρ_0`.
* `paid_radius_chain`: a chain `ρ_{j+1} ≥ λ (1/σ_j)^{C₀} ρ_j` with `∏ σ ≤ Γ`
  gives `ρ_n ≥ λ^n Γ^{-C₀} ρ_0`. This is the radius form of
  `LogLogFreePaidStep`.
* `radius_chain_of_log_gain`: the same chain written `ρ_{j+1} ≥ e^{-A log σ_j} ρ_j`.
* `volume_exp_le_of_const_radius`: if `ρ ≥ e^{-C ℓ}` and `d ≤ M ℓ^5` with
  `ℓ ≥ 1`, then `(4/ρ)^{2d} ≤ exp(2M (log 4 + C) ℓ^6)`.
* `volume_exp_le_of_log_radius`: if `ρ ≥ e^{-C ℓ log(ℓ+1)}`, the bound is
  `exp(2M (log 4 + C) ℓ^6 (1 + log(ℓ+1)))`.
* `two_pow_neg_le_of_exp_pow_six`: `N ≤ exp(K ℓ^6)` implies
  `2^{-ℓ} ≤ exp(-log 2 · (log N / K)^{1/6})`, the log-log-free `1/6` density
  shape.
-/

open Real Finset

namespace Erdos142Lean.CapSet.BigJump

/-- Telescoping product of successive radius ratios. -/
theorem prod_succ_div_eq {ρ : ℕ → ℝ} {n : ℕ} (hρ : ∀ j ≤ n, 0 < ρ j) :
    ∏ j ∈ range n, ρ (j + 1) / ρ j = ρ n / ρ 0 := by
  induction n with
  | zero =>
    rw [prod_range_zero, div_self (hρ 0 le_rfl).ne']
  | succ n ih =>
    have ih' := ih fun j hj => hρ j (le_trans hj (Nat.le_succ n))
    rw [prod_range_succ, ih']
    have h0 := (hρ 0 (Nat.zero_le _)).ne'
    have hn := (hρ n (Nat.le_succ n)).ne'
    field_simp

/-- A chain of paid shrinks `ρ_{j+1} ≥ λ (1/σ_j)^{C₀} ρ_j` with `∏ σ ≤ Γ` yields
`ρ_n ≥ λ^n Γ^{-C₀} ρ_0`. -/
theorem paid_radius_chain (ρ σ : ℕ → ℝ) (lam : ℝ) (C₀ n : ℕ)
    (hρ : ∀ j ≤ n, 0 < ρ j) (hσ : ∀ j < n, 0 < σ j) (hlam : 0 < lam)
    (hstep : ∀ j < n, lam * (σ j)⁻¹ ^ C₀ * ρ j ≤ ρ (j + 1))
    {Γ : ℝ} (hΓ : (∏ j ∈ range n, σ j) ≤ Γ) (hΓ0 : 0 < Γ) :
    lam ^ n * Γ⁻¹ ^ C₀ * ρ 0 ≤ ρ n := by
  have hprodσ : 0 < ∏ j ∈ range n, σ j :=
    prod_pos fun j hj => hσ j (mem_range.mp hj)
  have hratio : ∀ j ∈ range n, lam * (σ j)⁻¹ ^ C₀ ≤ ρ (j + 1) / ρ j := by
    intro j hj
    have hj' : j < n := mem_range.mp hj
    have hρj := hρ j (le_of_lt hj')
    exact (le_div_iff₀ hρj).2 (hstep j hj')
  have hL : lam ^ n * (∏ j ∈ range n, σ j)⁻¹ ^ C₀ ≤
      ∏ j ∈ range n, ρ (j + 1) / ρ j := by
    have h1 : (∏ j ∈ range n, lam * (σ j)⁻¹ ^ C₀) ≤
        ∏ j ∈ range n, ρ (j + 1) / ρ j :=
      prod_le_prod (fun j hj => mul_nonneg hlam.le (pow_nonneg (inv_nonneg.2
        (hσ j (mem_range.mp hj)).le) _)) hratio
    have h2 : (∏ j ∈ range n, lam * (σ j)⁻¹ ^ C₀) =
        lam ^ n * (∏ j ∈ range n, σ j)⁻¹ ^ C₀ := by
      rw [prod_mul_distrib, prod_const, card_range, prod_pow, prod_inv_distrib]
    rwa [h2] at h1
  rw [prod_succ_div_eq hρ] at hL
  have hΓinv : Γ⁻¹ ≤ (∏ j ∈ range n, σ j)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le hprodσ hΓ
  have hΓle : Γ⁻¹ ^ C₀ ≤ (∏ j ∈ range n, σ j)⁻¹ ^ C₀ :=
    pow_le_pow_left₀ (inv_pos.mpr hΓ0).le hΓinv _
  have hρ0 := hρ 0 (Nat.zero_le _)
  have hmul : lam ^ n * Γ⁻¹ ^ C₀ * ρ 0 ≤
      lam ^ n * (∏ j ∈ range n, σ j)⁻¹ ^ C₀ * ρ 0 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΓle (pow_nonneg hlam.le _)) hρ0.le
  have hL' : lam ^ n * (∏ j ∈ range n, σ j)⁻¹ ^ C₀ * ρ 0 ≤ ρ n := by
    rwa [le_div_iff₀ hρ0] at hL
  exact hmul.trans hL'

/-- A chain `ρ_{j+1} ≥ e^{-A log σ_j} ρ_j` with `∏ σ ≤ Γ` yields
`ρ_n ≥ e^{-A log Γ} ρ_0`. This is Raghavan's radius product when
`A = O(log(d ℒ(α)))`. -/
theorem radius_chain_of_log_gain (ρ σ : ℕ → ℝ) (A : ℝ) (n : ℕ)
    (hρ : ∀ j ≤ n, 0 < ρ j) (hσ : ∀ j < n, 1 ≤ σ j) (hA : 0 ≤ A)
    (hstep : ∀ j < n, exp (-A * log (σ j)) * ρ j ≤ ρ (j + 1))
    {Γ : ℝ} (hΓ : (∏ j ∈ range n, σ j) ≤ Γ) (_hΓ1 : 1 ≤ Γ) :
    exp (-A * log Γ) * ρ 0 ≤ ρ n := by
  have hσ0 : ∀ j < n, 0 < σ j :=
    fun j hj => lt_of_lt_of_le (by norm_num) (hσ j hj)
  have hprodσ : 0 < ∏ j ∈ range n, σ j :=
    prod_pos fun j hj => hσ0 j (mem_range.mp hj)
  have hratio : ∀ j ∈ range n, exp (-A * log (σ j)) ≤ ρ (j + 1) / ρ j := by
    intro j hj
    have hj' : j < n := mem_range.mp hj
    have hρj := hρ j (le_of_lt hj')
    have := hstep j hj'
    rwa [le_div_iff₀ hρj]
  have hL : (∏ j ∈ range n, exp (-A * log (σ j))) ≤
      ∏ j ∈ range n, ρ (j + 1) / ρ j :=
    prod_le_prod (fun _ _ => exp_nonneg _) hratio
  have hsum : (∏ j ∈ range n, exp (-A * log (σ j))) =
      exp (-A * log (∏ j ∈ range n, σ j)) := by
    have h1 : (∏ j ∈ range n, exp (-A * log (σ j))) =
        exp (∑ j ∈ range n, -A * log (σ j)) := by rw [exp_sum]
    have h2 : (∑ j ∈ range n, -A * log (σ j)) =
        -A * ∑ j ∈ range n, log (σ j) := by
      simp_rw [neg_mul]
      rw [sum_neg_distrib, ← mul_sum]
    have h3 : ∑ j ∈ range n, log (σ j) = log (∏ j ∈ range n, σ j) :=
      (log_prod fun j hj => (hσ0 j (mem_range.mp hj)).ne').symm
    rw [h1, h2, h3]
  rw [hsum, prod_succ_div_eq hρ] at hL
  have hlog : log (∏ j ∈ range n, σ j) ≤ log Γ := log_le_log hprodσ hΓ
  have hexp : exp (-A * log Γ) ≤
      exp (-A * log (∏ j ∈ range n, σ j)) := by
    have e1 : -A * log Γ = -(A * log Γ) := neg_mul _ _
    have e2 : -A * log (∏ j ∈ range n, σ j) =
        -(A * log (∏ j ∈ range n, σ j)) := neg_mul _ _
    rw [e1, e2]
    exact exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hlog hA))
  have hρ0 := hρ 0 (Nat.zero_le _)
  have hmul : exp (-A * log Γ) * ρ 0 ≤
      exp (-A * log (∏ j ∈ range n, σ j)) * ρ 0 :=
    mul_le_mul_of_nonneg_right hexp hρ0.le
  have hL' : exp (-A * log (∏ j ∈ range n, σ j)) * ρ 0 ≤ ρ n := by
    rwa [le_div_iff₀ hρ0] at hL
  exact hmul.trans hL'

/-- `(4/ρ)^{2d} = exp(2d log(4/ρ))`, the volume cost of Proposition A.4 on two
Bohr sets of radius `ρ` and rank `d`. -/
theorem volume_exp_eq {ρ : ℝ} {d : ℕ} (hρ : 0 < ρ) :
    (4 / ρ) ^ (2 * d) = exp ((2 * d : ℝ) * log (4 / ρ)) := by
  have h4 : 0 < (4 : ℝ) / ρ := div_pos (by norm_num) hρ
  have hp : 0 < (4 / ρ) ^ (2 * d) := pow_pos h4 _
  rw [← exp_log hp, log_pow]
  simp

/-- A constant or paid final radius `ρ ≥ e^{-C ℓ}` of rank `d ≤ M ℓ^5` costs
volume at most `exp(2M (log 4 + C) ℓ^6)` when `ℓ ≥ 1`. -/
theorem volume_exp_le_of_const_radius {ρ C ℓ : ℝ} {d M : ℕ}
    (hℓ : 1 ≤ ℓ) (hC : 0 ≤ C) (hρ : exp (-C * ℓ) ≤ ρ) (hρ0 : 0 < ρ)
    (hd : (d : ℝ) ≤ (M : ℝ) * ℓ ^ 5) :
    (4 / ρ) ^ (2 * d) ≤ exp ((2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6) := by
  have hℓ0 : 0 ≤ ℓ := le_trans (by norm_num : (0 : ℝ) ≤ 1) hℓ
  have hlog4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hRHSnn : 0 ≤ (2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6 :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg hlog4 hC)) (by positivity)
  by_cases hle : 4 / ρ ≤ 1
  · have : (4 / ρ) ^ (2 * d) ≤ 1 :=
      pow_le_one₀ (div_nonneg (by norm_num) hρ0.le) hle
    exact this.trans (one_le_exp hRHSnn)
  · have h4ρ : 1 < 4 / ρ := lt_of_not_ge hle
    have hlogρ : log (4 / ρ) ≤ log 4 + C * ℓ := by
      have hinv : ρ⁻¹ ≤ exp (C * ℓ) := by
        have := one_div_le_one_div_of_le (exp_pos _) hρ
        rw [one_div, one_div, ← exp_neg] at this
        simpa [neg_mul, neg_neg] using this
      have hbd : 4 / ρ ≤ 4 * exp (C * ℓ) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv (by norm_num)
      have := log_le_log (lt_trans (by norm_num : (0 : ℝ) < 1) h4ρ) hbd
      rwa [log_mul (by norm_num) (exp_pos _).ne', log_exp] at this
    have hpow56 : ℓ ^ 5 ≤ ℓ ^ 6 := pow_le_pow_right₀ hℓ (by omega : 5 ≤ 6)
    have h1 : (2 * d : ℝ) * log (4 / ρ) ≤
        (2 * (M : ℝ) * ℓ ^ 5) * (log 4 + C * ℓ) := by
      refine mul_le_mul ?_ hlogρ (log_nonneg (le_of_lt h4ρ)) (by positivity)
      nlinarith
    have h2 : (2 * (M : ℝ) * ℓ ^ 5) * (log 4 + C * ℓ) ≤
        (2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6 := by
      calc (2 * (M : ℝ) * ℓ ^ 5) * (log 4 + C * ℓ)
          = (2 * (M : ℝ)) * log 4 * ℓ ^ 5 +
              (2 * (M : ℝ)) * C * ℓ ^ 6 := by ring
        _ ≤ (2 * (M : ℝ)) * log 4 * ℓ ^ 6 +
              (2 * (M : ℝ)) * C * ℓ ^ 6 := by
            gcongr
        _ = (2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6 := by ring
    calc (4 / ρ) ^ (2 * d) = exp ((2 * d : ℝ) * log (4 / ρ)) :=
          volume_exp_eq hρ0
      _ ≤ exp ((2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6) :=
          exp_le_exp.2 (h1.trans h2)

/-- A residual final radius `ρ ≥ e^{-C ℓ log(ℓ+1)}` of rank `d ≤ M ℓ^5` costs
volume at most `exp(2M (log 4 + C) ℓ^6 (1 + log(ℓ+1)))` when `ℓ ≥ 1`. This is
the `ℒ^6 log ℒ` shape of Raghavan's Theorem 1.4. -/
theorem volume_exp_le_of_log_radius {ρ C ℓ : ℝ} {d M : ℕ}
    (hℓ : 1 ≤ ℓ) (hC : 0 ≤ C)
    (hρ : exp (-C * ℓ * log (ℓ + 1)) ≤ ρ) (hρ0 : 0 < ρ)
    (hd : (d : ℝ) ≤ (M : ℝ) * ℓ ^ 5) :
    (4 / ρ) ^ (2 * d) ≤
      exp ((2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6 * (1 + log (ℓ + 1))) := by
  have hℓ0 : 0 ≤ ℓ := le_trans (by norm_num : (0 : ℝ) ≤ 1) hℓ
  have hlogℓ : 0 ≤ log (ℓ + 1) := log_nonneg (by nlinarith)
  have hlog4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hRHSnn : 0 ≤ (2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6 *
      (1 + log (ℓ + 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (add_nonneg hlog4 hC))
      (by positivity)) (add_nonneg (by norm_num) hlogℓ)
  by_cases hle : 4 / ρ ≤ 1
  · have : (4 / ρ) ^ (2 * d) ≤ 1 :=
      pow_le_one₀ (div_nonneg (by norm_num) hρ0.le) hle
    exact this.trans (one_le_exp hRHSnn)
  · have h4ρ : 1 < 4 / ρ := lt_of_not_ge hle
    have hlogρ : log (4 / ρ) ≤ log 4 + C * ℓ * log (ℓ + 1) := by
      have hinv : ρ⁻¹ ≤ exp (C * ℓ * log (ℓ + 1)) := by
        have := one_div_le_one_div_of_le (exp_pos _) hρ
        rw [one_div, one_div, ← exp_neg] at this
        simpa [neg_mul, neg_neg] using this
      have hbd : 4 / ρ ≤ 4 * exp (C * ℓ * log (ℓ + 1)) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv (by norm_num)
      have := log_le_log (lt_trans (by norm_num : (0 : ℝ) < 1) h4ρ) hbd
      rwa [log_mul (by norm_num) (exp_pos _).ne', log_exp] at this
    have hpow56 : ℓ ^ 5 ≤ ℓ ^ 6 := pow_le_pow_right₀ hℓ (by omega : 5 ≤ 6)
    have h1 : (2 * d : ℝ) * log (4 / ρ) ≤
        (2 * (M : ℝ) * ℓ ^ 5) * (log 4 + C * ℓ * log (ℓ + 1)) := by
      refine mul_le_mul ?_ hlogρ (log_nonneg (le_of_lt h4ρ)) (by positivity)
      nlinarith
    have h2 : (2 * (M : ℝ) * ℓ ^ 5) * (log 4 + C * ℓ * log (ℓ + 1)) ≤
        (2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6 * (1 + log (ℓ + 1)) := by
      have hℓ5 : ℓ ^ 5 ≤ ℓ ^ 6 * (1 + log (ℓ + 1)) := by
        have : (1 : ℝ) ≤ 1 + log (ℓ + 1) := by nlinarith
        calc ℓ ^ 5 ≤ ℓ ^ 6 := hpow56
          _ = ℓ ^ 6 * 1 := by ring
          _ ≤ ℓ ^ 6 * (1 + log (ℓ + 1)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
      calc (2 * (M : ℝ) * ℓ ^ 5) * (log 4 + C * ℓ * log (ℓ + 1))
          = (2 * (M : ℝ)) * log 4 * ℓ ^ 5 +
              (2 * (M : ℝ)) * C * ℓ ^ 6 * log (ℓ + 1) := by ring
        _ ≤ (2 * (M : ℝ)) * log 4 * ℓ ^ 6 * (1 + log (ℓ + 1)) +
              (2 * (M : ℝ)) * C * ℓ ^ 6 * (1 + log (ℓ + 1)) := by
            have hA : (2 * (M : ℝ)) * log 4 * ℓ ^ 5 ≤
                (2 * (M : ℝ)) * log 4 * ℓ ^ 6 * (1 + log (ℓ + 1)) := by
              calc (2 * (M : ℝ)) * log 4 * ℓ ^ 5
                  ≤ (2 * (M : ℝ)) * log 4 * (ℓ ^ 6 * (1 + log (ℓ + 1))) := by
                    gcongr
                _ = (2 * (M : ℝ)) * log 4 * ℓ ^ 6 *
                      (1 + log (ℓ + 1)) := by ring
            have hB : (2 * (M : ℝ)) * C * ℓ ^ 6 * log (ℓ + 1) ≤
                (2 * (M : ℝ)) * C * ℓ ^ 6 * (1 + log (ℓ + 1)) := by
              gcongr
              nlinarith
            linarith
        _ = (2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6 *
              (1 + log (ℓ + 1)) := by ring
    calc (4 / ρ) ^ (2 * d) = exp ((2 * d : ℝ) * log (4 / ρ)) :=
          volume_exp_eq hρ0
      _ ≤ exp ((2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6 *
            (1 + log (ℓ + 1))) := exp_le_exp.2 (h1.trans h2)

/-- If `N ≤ exp(K ℓ^6)` with `ℓ > 0` and `K > 0`, then
`2^{-ℓ} ≤ exp(-log 2 · (log N / K)^{1/6})`. This is the density form of a
`log log`-free `1/6` bound. -/
theorem two_pow_neg_le_of_exp_pow_six {N K ℓ : ℝ}
    (hN : 1 ≤ N) (hK : 0 < K) (hℓ : 0 < ℓ)
    (h : N ≤ exp (K * ℓ ^ 6)) :
    (2 : ℝ) ^ (-ℓ) ≤ exp (-log 2 * (log N / K) ^ ((1 : ℝ) / 6)) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hlogN : 0 ≤ log N := log_nonneg hN
  have hlogle : log N ≤ K * ℓ ^ 6 := by
    have := log_le_log hN0 h
    rwa [log_exp] at this
  have hdiv : log N / K ≤ ℓ ^ 6 := (div_le_iff₀ hK).2 (by linarith)
  have hroot : (log N / K) ^ ((1 : ℝ) / 6) ≤ ℓ := by
    have hnn : 0 ≤ log N / K := div_nonneg hlogN hK.le
    have hℓ0 : 0 ≤ ℓ := hℓ.le
    calc (log N / K) ^ ((1 : ℝ) / 6)
        ≤ (ℓ ^ 6) ^ ((1 : ℝ) / 6) := rpow_le_rpow hnn hdiv (by norm_num)
      _ = ℓ := by
        rw [← rpow_natCast, ← rpow_mul hℓ0]
        norm_num
  have hcmp : -log 2 * ℓ ≤ -log 2 * (log N / K) ^ ((1 : ℝ) / 6) := by
    have : 0 < log 2 := log_pos (by norm_num)
    nlinarith
  calc (2 : ℝ) ^ (-ℓ) = exp (log 2 * (-ℓ)) := rpow_def_of_pos (by norm_num) _
    _ = exp (-log 2 * ℓ) := by congr 1; ring
    _ ≤ exp (-log 2 * (log N / K) ^ ((1 : ℝ) / 6)) := exp_le_exp.2 hcmp

end Erdos142Lean.CapSet.BigJump
