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
* §46 (large-`K` Croot–Sisask bookkeeping; not an increment formalisation):
  `cs_xi_log_le`, `cs_xi_log_le_of_logK`, `rank_succ_le`, `rank_chain_geom_le`,
  `rank_add_const_le`, `one_add_mul_sq_pow_le`, `volume_exp_le_of_held_rank`,
  `two_pow_neg_le_of_exp_rpow`.
* §47 (power-law dilate ratios; not a Bohr-set formalisation):
  `pow_dilate_ratio`, `pow_dilate_ratio_exp`, `pow_dilate_ratio_independent`,
  `pow_product_dilate_ratio`, `volume_exp_le_of_spectral_rank`,
  `volume_exp_le_of_full_rank_const`.
* §49 (bounded-radius volume and a polynomial rank budget; not an increment):
  `rank_add_pow_le_of_steps`, `volume_exp_le_of_bounded_radius`.
* §50 (anisotropic box volume, coarser ambients, and harmonics; not an
  increment): `prod_width_ratio`, `reshape_volume_eq_of_prod`,
  `reshape_two_dir_balance`, `inherited_density_of_coarser`,
  `inherited_density_of_coarser_le`, `inherited_density_of_rank_drop`,
  `harmonic_all_dir_ratio`, `harmonic_all_dir_cost`,
  `harmonic_one_dir_ratio`.
* §51 (`docs/PATHS_FORWARD.md`; bookkeeping, not an increment):
  `sum_mul_pow_le_of_le`, `log_inv_measure_le_of_moment`,
  `box_rank_log_le_of_moment`, `rank_log_le_of_dilate_doubling`,
  `volume_exp_le_of_log_radius_small_rank`, `sum_rank_log_ge_of_shrink`.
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


/-! ### Large-`K` Croot–Sisask bookkeeping (BJ §46)

Theorem 4.9 of arXiv:2603.27045 gives a relative density
`ξ ≥ exp(−O(k² ε⁻² ℒ(η) log(2K)))` for the almost-period set. These
identities convert that bound into a Chang rank increment and iterate
it. They do not formalise Croot–Sisask or Chang, and they do not claim
that a large-`K` step is available at constant shrink.
-/

/-- From `ξ ≥ exp(−C * Lη * log(2K))` one has `log(1/ξ) ≤ C * Lη * log(2K)`. -/
theorem cs_xi_log_le {ξ K Lη C : ℝ} (hξ : 0 < ξ) (hK : 1 ≤ K)
    (_hL : 0 ≤ Lη) (_hC : 0 ≤ C)
    (h : exp (-C * Lη * log (2 * K)) ≤ ξ) :
    log (1 / ξ) ≤ C * Lη * log (2 * K) := by
  have h2K : 1 ≤ 2 * K := by linarith
  have hlogξ : -C * Lη * log (2 * K) ≤ log ξ := by
    have := log_le_log (exp_pos _) h
    rwa [log_exp] at this
  have : log (1 / ξ) = -log ξ := by
    rw [log_div one_ne_zero hξ.ne', log_one, zero_sub]
  linarith

/-- If `log(2K) ≤ A d + B`, the same bound is `≤ C * Lη * (A d + B)`. -/
theorem cs_xi_log_le_of_logK {ξ K Lη C A B d : ℝ} (hξ : 0 < ξ) (hK : 1 ≤ K)
    (hL : 0 ≤ Lη) (hC : 0 ≤ C)
    (hξlb : exp (-C * Lη * log (2 * K)) ≤ ξ)
    (hKbd : log (2 * K) ≤ A * d + B) :
    log (1 / ξ) ≤ C * Lη * (A * d + B) := by
  have h0 : 0 ≤ C * Lη := mul_nonneg hC hL
  have h1 := cs_xi_log_le hξ hK hL hC hξlb
  have h2 : C * Lη * log (2 * K) ≤ C * Lη * (A * d + B) :=
    mul_le_mul_of_nonneg_left hKbd h0
  exact h1.trans h2

/-- A rank step `d' ≤ d + C * (A d + B)` rearranges as
`d' ≤ (1 + C * A) * d + C * B`. -/
theorem rank_succ_le {d d' A B C : ℝ}
    (h : d' ≤ d + C * (A * d + B)) :
    d' ≤ (1 + C * A) * d + C * B := by
  linarith

/-- Iterating `d_{j+1} ≤ r * d_j + S` with `r ≥ 1` and `S ≥ 0` gives
`d_n ≤ r^n (d_0 + n S)`. -/
theorem rank_chain_geom_le (d : ℕ → ℝ) (r S : ℝ) (n : ℕ)
    (hr : 1 ≤ r) (hS : 0 ≤ S)
    (hstep : ∀ j < n, d (j + 1) ≤ r * d j + S) :
    d n ≤ r ^ n * (d 0 + n * S) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have ih' := ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)
    have hstepn := hstep n (Nat.lt_succ_self n)
    have hr0 : 0 ≤ r := le_trans (by norm_num) hr
    have hrn1 : 1 ≤ r ^ (n + 1) := one_le_pow₀ hr
    have hS' : S ≤ r ^ (n + 1) * S := le_mul_of_one_le_left hS hrn1
    have hmain : d (n + 1) ≤
        r ^ (n + 1) * (d 0 + ((n : ℝ) + 1) * S) := by
      calc d (n + 1) ≤ r * d n + S := hstepn
        _ ≤ r * (r ^ n * (d 0 + n * S)) + S :=
            add_le_add (mul_le_mul_of_nonneg_left ih' hr0) le_rfl
        _ = r ^ (n + 1) * (d 0 + n * S) + S := by
            rw [← mul_assoc, ← pow_succ']
        _ ≤ r ^ (n + 1) * (d 0 + n * S) + r ^ (n + 1) * S :=
            add_le_add le_rfl hS'
        _ = r ^ (n + 1) * (d 0 + ((n : ℝ) + 1) * S) := by ring
    convert hmain
    norm_cast

/-- Bounded frequency additions `d_{j+1} ≤ d_j + C` give `d_n ≤ d_0 + n C`.
This is the small-`K` rank budget (Raghavan: `+ O(ℒ(α)⁴)` per step). -/
theorem rank_add_const_le (d : ℕ → ℝ) (C : ℝ) (n : ℕ)
    (hstep : ∀ j < n, d (j + 1) ≤ d j + C) :
    d n ≤ d 0 + n * C := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)
    have hstepn := hstep n (Nat.lt_succ_self n)
    have hmain : d (n + 1) ≤ d 0 + ((n : ℝ) + 1) * C := by
      calc d (n + 1) ≤ d n + C := hstepn
        _ ≤ d 0 + n * C + C := add_le_add ih' le_rfl
        _ = d 0 + ((n : ℝ) + 1) * C := by ring
    convert hmain
    norm_cast

/-- `(1 + c ℓ^2)^n ≤ exp(n * (log(1+c) + 2 log ℓ))` for `ℓ ≥ 1`, `c ≥ 0`.
A rank factor `1 + O(ℒ²)` over `O(ℒ)` steps is therefore
`exp(O(ℒ log ℒ))`. -/
theorem one_add_mul_sq_pow_le {c ℓ : ℝ} {n : ℕ}
    (hc : 0 ≤ c) (hℓ : 1 ≤ ℓ) :
    (1 + c * ℓ ^ 2) ^ n ≤
      exp ((n : ℝ) * (log (1 + c) + 2 * log ℓ)) := by
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by norm_num) hℓ
  have hx0 : 0 ≤ 1 + c * ℓ ^ 2 :=
    add_nonneg (by norm_num) (mul_nonneg hc (sq_nonneg _))
  have hℓsq : (1 : ℝ) ≤ ℓ ^ 2 := by
    have : (1 : ℝ) ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ (by norm_num) hℓ 2
    simpa using this
  have hbound : 1 + c * ℓ ^ 2 ≤ (1 + c) * ℓ ^ 2 := by
    calc 1 + c * ℓ ^ 2 = (1 : ℝ) * 1 + c * ℓ ^ 2 := by ring
      _ ≤ 1 * ℓ ^ 2 + c * ℓ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hℓsq (by norm_num)) le_rfl
      _ = (1 + c) * ℓ ^ 2 := by ring
  have hpos : 0 < (1 + c) * ℓ ^ 2 :=
    mul_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      (le_add_of_nonneg_right hc)) (pow_pos hℓ0 2)
  have hpow : (1 + c * ℓ ^ 2) ^ n ≤ ((1 + c) * ℓ ^ 2) ^ n :=
    pow_le_pow_left₀ hx0 hbound n
  have hrew : ((1 + c) * ℓ ^ 2) ^ n =
      exp ((n : ℝ) * (log (1 + c) + 2 * log ℓ)) := by
    have h1c : 0 < 1 + c := lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_right hc)
    have hℓsq0 : 0 < ℓ ^ 2 := pow_pos hℓ0 2
    calc ((1 + c) * ℓ ^ 2) ^ n
        = exp (log (((1 + c) * ℓ ^ 2) ^ n)) := (exp_log (pow_pos hpos n)).symm
      _ = exp ((n : ℝ) * log ((1 + c) * ℓ ^ 2)) := by
          rw [log_pow]
      _ = exp ((n : ℝ) * (log (1 + c) + log (ℓ ^ 2))) := by
          rw [log_mul h1c.ne' hℓsq0.ne']
      _ = exp ((n : ℝ) * (log (1 + c) + 2 * log ℓ)) := by
          rw [log_pow]; ring_nf
  exact hpow.trans (le_of_eq hrew)

/-- If rank stayed `≤ M ℓ^5` (counterfactual for large `K`) and each of
`n ≤ N₀ ℓ` steps paid log-volume `C ℓ^2 d`, the product is
`exp(O(ℓ^8))`. -/
theorem volume_exp_le_of_held_rank {C ℓ d M n N₀ : ℝ}
    (hC : 0 ≤ C) (hℓ : 1 ≤ ℓ) (hd0 : 0 ≤ d) (_hM : 0 ≤ M)
    (_hn0 : 0 ≤ n) (hN : 0 ≤ N₀)
    (hd : d ≤ M * ℓ ^ 5) (hn : n ≤ N₀ * ℓ) :
    exp (n * (C * ℓ ^ 2 * d)) ≤
      exp (C * N₀ * M * ℓ ^ 8) := by
  have hℓ0 : 0 ≤ ℓ := le_trans (by norm_num) hℓ
  have hℓ2 : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
  have hcost : 0 ≤ C * ℓ ^ 2 * d :=
    mul_nonneg (mul_nonneg hC hℓ2) hd0
  have h1 : n * (C * ℓ ^ 2 * d) ≤
      (N₀ * ℓ) * (C * ℓ ^ 2 * (M * ℓ ^ 5)) :=
    mul_le_mul hn
      (mul_le_mul_of_nonneg_left hd (mul_nonneg hC hℓ2))
      hcost (mul_nonneg hN hℓ0)
  have h2 : (N₀ * ℓ) * (C * ℓ ^ 2 * (M * ℓ ^ 5)) =
      C * N₀ * M * ℓ ^ 8 := by
    ring
  exact exp_le_exp.2 (h1.trans (le_of_eq h2))

/-- If `N ≤ exp(K ℓ^p)` with `ℓ, K, p > 0`, then
`2^{-ℓ} ≤ exp(-log 2 · (log N / K)^{1/p})`. -/
theorem two_pow_neg_le_of_exp_rpow {N K ℓ p : ℝ}
    (hN : 1 ≤ N) (hK : 0 < K) (hℓ : 0 < ℓ) (hp : 0 < p)
    (h : N ≤ exp (K * ℓ ^ p)) :
    (2 : ℝ) ^ (-ℓ) ≤ exp (-log 2 * (log N / K) ^ (1 / p)) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hlogN : 0 ≤ log N := log_nonneg hN
  have hlogle : log N ≤ K * ℓ ^ p := by
    have := log_le_log hN0 h
    rwa [log_exp] at this
  have hdiv : log N / K ≤ ℓ ^ p := (div_le_iff₀ hK).2 (by linarith)
  have hroot : (log N / K) ^ (1 / p) ≤ ℓ := by
    have hnn : 0 ≤ log N / K := div_nonneg hlogN hK.le
    have hp0 : 0 < 1 / p := one_div_pos.2 hp
    have : (log N / K) ^ (1 / p) ≤ (ℓ ^ p) ^ (1 / p) :=
      rpow_le_rpow hnn hdiv hp0.le
    have hrw : (ℓ ^ p) ^ (1 / p) = ℓ := by
      rw [← rpow_mul hℓ.le, mul_div_cancel₀ _ hp.ne', rpow_one]
    rwa [hrw] at this
  have hcmp : -log 2 * ℓ ≤ -log 2 * (log N / K) ^ (1 / p) := by
    have : 0 < log 2 := log_pos (by norm_num)
    nlinarith
  calc (2 : ℝ) ^ (-ℓ) = exp (log 2 * (-ℓ)) := rpow_def_of_pos (by norm_num) _
    _ = exp (-log 2 * ℓ) := by congr 1; ring
    _ ≤ exp (-log 2 * (log N / K) ^ (1 / p)) := exp_le_exp.2 hcmp



/-! ### Power-law dilate ratios, independent of current radius (BJ §47)

These are identities in the model `|B_ρ| ≍ ρ^d` suggested by Proposition A.4.
They do not formalise Bohr sets. The ratio of a constant dilate is `C^d`,
independent of `ρ`; widening only `r` of `d` directions costs `C^r`.
-/

/-- `(C ρ)^d / ρ^d = C^d` whenever `ρ ≠ 0`. -/
theorem pow_dilate_ratio {C ρ : ℝ} {d : ℕ} (hρ : ρ ≠ 0) :
    (C * ρ) ^ d / ρ ^ d = C ^ d := by
  rw [mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero d hρ)]

/-- The same ratio is `exp(d log C)` for `C > 0`. -/
theorem pow_dilate_ratio_exp {C ρ : ℝ} {d : ℕ} (hρ : ρ ≠ 0)
    (hC : 0 < C) :
    (C * ρ) ^ d / ρ ^ d = exp ((d : ℝ) * log C) := by
  rw [pow_dilate_ratio hρ]
  have hCd : 0 < C ^ d := pow_pos hC d
  calc C ^ d = exp (log (C ^ d)) := (exp_log hCd).symm
    _ = exp ((d : ℝ) * log C) := by rw [log_pow]

/-- A constant dilate has the same volume ratio at every current radius. -/
theorem pow_dilate_ratio_independent {C ρ σ : ℝ} {d : ℕ}
    (hρ : ρ ≠ 0) (hσ : σ ≠ 0) :
    (C * ρ) ^ d / ρ ^ d = (C * σ) ^ d / σ ^ d := by
  rw [pow_dilate_ratio hρ, pow_dilate_ratio hσ]

/-- Widening only `r` of `d` directions by `C` costs `C^r`, not `C^d`. -/
theorem pow_product_dilate_ratio {C ρ : ℝ} {d r : ℕ}
    (hρ : ρ ≠ 0) (hr : r ≤ d) :
    ((C * ρ) ^ r * ρ ^ (d - r)) / ρ ^ d = C ^ r := by
  have hρd : ρ ^ d ≠ 0 := pow_ne_zero d hρ
  have hsplit : ρ ^ d = ρ ^ r * ρ ^ (d - r) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  calc ((C * ρ) ^ r * ρ ^ (d - r)) / ρ ^ d
      = ((C ^ r * ρ ^ r) * ρ ^ (d - r)) / ρ ^ d := by
        rw [mul_pow]
      _ = (C ^ r * (ρ ^ r * ρ ^ (d - r))) / ρ ^ d := by
        ring
      _ = (C ^ r * ρ ^ d) / ρ ^ d := by rw [← hsplit]
      _ = C ^ r := mul_div_cancel_right₀ _ hρd

/-- If each of `n ≤ N₀ ℓ` steps pays log-volume `C * r` with
`r ≤ M ℓ^4`, the product is `exp(O(ℓ^5))`. -/
theorem volume_exp_le_of_spectral_rank {C ℓ r M n N₀ : ℝ}
    (hC : 0 ≤ C) (hℓ : 1 ≤ ℓ) (hr0 : 0 ≤ r)
    (_hM : 0 ≤ M) (_hn0 : 0 ≤ n) (hN : 0 ≤ N₀)
    (hr : r ≤ M * ℓ ^ 4) (hn : n ≤ N₀ * ℓ) :
    exp (n * (C * r)) ≤ exp (C * N₀ * M * ℓ ^ 5) := by
  have hℓ0 : 0 ≤ ℓ := le_trans (by norm_num) hℓ
  have hcost : 0 ≤ C * r := mul_nonneg hC hr0
  have h1 : n * (C * r) ≤ (N₀ * ℓ) * (C * (M * ℓ ^ 4)) :=
    mul_le_mul hn
      (mul_le_mul_of_nonneg_left hr hC)
      hcost (mul_nonneg hN hℓ0)
  have h2 : (N₀ * ℓ) * (C * (M * ℓ ^ 4)) = C * N₀ * M * ℓ ^ 5 := by
    ring
  exact exp_le_exp.2 (h1.trans (le_of_eq h2))

/-- If each of `n ≤ N₀ ℓ` steps pays log-volume `C * d` with
`d ≤ M ℓ^5` and `C` constant, the product is `exp(O(ℓ^6))`. -/
theorem volume_exp_le_of_full_rank_const {C ℓ d M n N₀ : ℝ}
    (hC : 0 ≤ C) (hℓ : 1 ≤ ℓ) (hd0 : 0 ≤ d)
    (_hM : 0 ≤ M) (_hn0 : 0 ≤ n) (hN : 0 ≤ N₀)
    (hd : d ≤ M * ℓ ^ 5) (hn : n ≤ N₀ * ℓ) :
    exp (n * (C * d)) ≤ exp (C * N₀ * M * ℓ ^ 6) := by
  have hℓ0 : 0 ≤ ℓ := le_trans (by norm_num) hℓ
  have hcost : 0 ≤ C * d := mul_nonneg hC hd0
  have h1 : n * (C * d) ≤ (N₀ * ℓ) * (C * (M * ℓ ^ 5)) :=
    mul_le_mul hn
      (mul_le_mul_of_nonneg_left hd hC)
      hcost (mul_nonneg hN hℓ0)
  have h2 : (N₀ * ℓ) * (C * (M * ℓ ^ 5)) = C * N₀ * M * ℓ ^ 6 := by
    ring
  exact exp_le_exp.2 (h1.trans (le_of_eq h2))



/-! ### Bounded-radius volume and a polynomial rank budget (BJ §49)

These convert a constant-radius (or once-and-for-all bounded radius) Bohr
set of rank `O(ℓ^a)` into volume `exp(O(ℓ^a))`, and a per-step rank
addition `O(ℓ^k)` over `O(ℓ)` steps into rank `O(ℓ^{k+1})`. They do not
formalise an increment. In the shape of Raghavan's finite-field argument
(Theorem 1.5), `a = 5` at bounded radius is the `1/5` density shape; a
further per-step constant shrink of old widths restores the `ℓ^6` / `1/6`
shape of `volume_exp_le_of_const_radius`.
-/

/-- Iterating `d_{j+1} ≤ d_j + C ℓ^k` for `n ≤ N₀ ℓ` steps gives
`d_n ≤ d_0 + N₀ C ℓ^{k+1}`. -/
theorem rank_add_pow_le_of_steps (d : ℕ → ℝ) (C ℓ : ℝ) (k n : ℕ)
    (N₀ : ℝ) (hC : 0 ≤ C) (hℓ : 1 ≤ ℓ) (_hN : 0 ≤ N₀)
    (hstep : ∀ j < n, d (j + 1) ≤ d j + C * ℓ ^ k)
    (hn : (n : ℝ) ≤ N₀ * ℓ) :
    d n ≤ d 0 + N₀ * C * ℓ ^ (k + 1) := by
  have hℓ0 : 0 ≤ ℓ := le_trans (by norm_num) hℓ
  have hCℓ : 0 ≤ C * ℓ ^ k :=
    mul_nonneg hC (pow_nonneg hℓ0 _)
  have h1 := rank_add_const_le d (C * ℓ ^ k) n hstep
  have h2 : (n : ℝ) * (C * ℓ ^ k) ≤ N₀ * C * ℓ ^ (k + 1) := by
    have hmul : (n : ℝ) * (C * ℓ ^ k) ≤ (N₀ * ℓ) * (C * ℓ ^ k) :=
      mul_le_mul_of_nonneg_right hn hCℓ
    have hrew : (N₀ * ℓ) * (C * ℓ ^ k) = N₀ * C * ℓ ^ (k + 1) := by
      rw [pow_succ]
      ring
    exact hmul.trans (le_of_eq hrew)
  linarith

/-- A final radius bounded below by a constant `ρ₀ ∈ (0, 4]` of rank
`d ≤ M ℓ^a` costs volume at most `exp(2M log(4/ρ₀) ℓ^a)` when `ℓ ≥ 1`.
This is the `1/a` density shape at bounded radius. -/
theorem volume_exp_le_of_bounded_radius {ρ ρ0 ℓ : ℝ} {d M a : ℕ}
    (hℓ : 1 ≤ ℓ) (hρ0 : 0 < ρ0) (hρ0le : ρ0 ≤ 4) (hρ : ρ0 ≤ ρ)
    (hd : (d : ℝ) ≤ (M : ℝ) * ℓ ^ a) :
    (4 / ρ) ^ (2 * d) ≤
      exp ((2 * (M : ℝ)) * log (4 / ρ0) * ℓ ^ a) := by
  have hρpos : 0 < ρ := lt_of_lt_of_le hρ0 hρ
  have h4ρ0 : (1 : ℝ) ≤ 4 / ρ0 := (one_le_div hρ0).2 hρ0le
  have hlog : 0 ≤ log (4 / ρ0) := log_nonneg h4ρ0
  have hℓ0 : 0 ≤ ℓ := le_trans (by norm_num) hℓ
  have hRHS : 0 ≤ (2 * (M : ℝ)) * log (4 / ρ0) * ℓ ^ a :=
    mul_nonneg (mul_nonneg (by positivity) hlog) (pow_nonneg hℓ0 _)
  by_cases hle : 4 / ρ ≤ 1
  · have : (4 / ρ) ^ (2 * d) ≤ 1 :=
      pow_le_one₀ (div_nonneg (by norm_num) hρpos.le) hle
    exact this.trans (one_le_exp hRHS)
  · have h4ρ : 1 < 4 / ρ := lt_of_not_ge hle
    have hratio : 4 / ρ ≤ 4 / ρ0 :=
      div_le_div_of_nonneg_left (by norm_num) hρ0 hρ
    have hlogρ : log (4 / ρ) ≤ log (4 / ρ0) :=
      log_le_log (lt_trans (by norm_num : (0 : ℝ) < 1) h4ρ) hratio
    have h1 : (2 * d : ℝ) * log (4 / ρ) ≤
        (2 * (M : ℝ) * ℓ ^ a) * log (4 / ρ0) := by
      refine mul_le_mul ?_ hlogρ (log_nonneg (le_of_lt h4ρ)) (by positivity)
      nlinarith
    have h2 : (2 * (M : ℝ) * ℓ ^ a) * log (4 / ρ0) =
        (2 * (M : ℝ)) * log (4 / ρ0) * ℓ ^ a := by ring
    calc (4 / ρ) ^ (2 * d) = exp ((2 * d : ℝ) * log (4 / ρ)) :=
          volume_exp_eq hρpos
      _ ≤ exp ((2 * (M : ℝ)) * log (4 / ρ0) * ℓ ^ a) :=
          exp_le_exp.2 (h1.trans (le_of_eq h2))


/-! ### Anisotropic box volume, coarser ambients, and harmonics (BJ §50)

These are product-of-widths identities for a Bohr-box / Gaussian model.
They do not formalise an increment. They record three comparisons that
appear in the old-span analysis: a reshape that preserves the product of
widths has volume ratio 1; the model relative density inherited by a
coarser same-rank box is `α (ρ/ρ')^d`; seeing the `k`-th harmonic in one
(resp. all) old directions is a width factor `k` (resp. `k^d`).
-/

/-- The ratio of two box volumes is the product of the width ratios. -/
theorem prod_width_ratio {d : ℕ} (ρ σ : Fin d → ℝ)
    (_hρ : ∀ i, ρ i ≠ 0) :
    (∏ i, σ i) / (∏ i, ρ i) = ∏ i, σ i / ρ i := by
  rw [← prod_div_distrib]

/-- A reshape that preserves the product of widths has volume ratio 1. -/
theorem reshape_volume_eq_of_prod {d : ℕ} (ρ σ : Fin d → ℝ)
    (hρ : ∀ i, ρ i ≠ 0)
    (h : (∏ i, σ i) = (∏ i, ρ i)) :
    (∏ i, σ i) / (∏ i, ρ i) = 1 := by
  rw [h, div_self]
  exact prod_ne_zero_iff.2 fun i _ => hρ i

/-- Shrinking one width by `λ` and stretching another by `λ` preserves
the product of those two widths. -/
theorem reshape_two_dir_balance {a b lam : ℝ} (hlam : lam ≠ 0) :
    (a / lam) * (b * lam) = a * b := by
  field_simp

/-- Model relative density on a coarser isotropic box of the same rank. -/
theorem inherited_density_of_coarser {α ρ ρ' : ℝ} {d : ℕ}
    (_hρ' : ρ' ≠ 0) :
    α * (ρ ^ d) / (ρ' ^ d) = α * (ρ / ρ') ^ d := by
  rw [div_pow, mul_div_assoc]

/-- That inherited density is at most `α` when `0 ≤ ρ ≤ ρ'` and `α ≥ 0`. -/
theorem inherited_density_of_coarser_le {α ρ ρ' : ℝ} {d : ℕ}
    (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (hle : ρ ≤ ρ') (hρ' : 0 < ρ') :
    α * (ρ / ρ') ^ d ≤ α := by
  have hratio : 0 ≤ ρ / ρ' := div_nonneg hρ hρ'.le
  have hle1 : ρ / ρ' ≤ 1 := (div_le_one hρ').2 hle
  have hpow : (ρ / ρ') ^ d ≤ 1 := pow_le_one₀ hratio hle1
  exact mul_le_of_le_one_right hα hpow

/-- Model relative density after dropping `d - r` constraints at the
same radius. -/
theorem inherited_density_of_rank_drop {α ρ : ℝ} {d r : ℕ}
    (hρ : ρ ≠ 0) (hr : r ≤ d) :
    α * (ρ ^ d) / (ρ ^ r) = α * ρ ^ (d - r) := by
  have hsplit : ρ ^ d = ρ ^ (d - r) * ρ ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  rw [hsplit, mul_div_assoc, mul_div_cancel_right₀ _ (pow_ne_zero r hρ)]

/-- Seeing the `k`-th harmonic in every old direction multiplies the
model volume by `k^{-d}`. -/
theorem harmonic_all_dir_ratio {ρ : ℝ} {d k : ℕ}
    (hρ : ρ ≠ 0) (hk : k ≠ 0) :
    (ρ / k) ^ d / ρ ^ d = (k : ℝ)⁻¹ ^ d := by
  have h : ρ / k = (k : ℝ)⁻¹ * ρ := by
    field_simp [Nat.cast_ne_zero.2 hk]
  rw [h, pow_dilate_ratio hρ]

/-- The volume cost of narrowing every old direction by `k` is
`exp(d log k)`. -/
theorem harmonic_all_dir_cost {ρ : ℝ} {d k : ℕ}
    (hρ : ρ ≠ 0) (hk : 0 < k) :
    ρ ^ d / (ρ / k) ^ d = exp ((d : ℝ) * log (k : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.mp hk)
  have hC : 0 < (k : ℝ) := Nat.cast_pos.2 hk
  have hρk : ρ / k ≠ 0 := div_ne_zero hρ hk0
  have hmul : (k : ℝ) * (ρ / k) = ρ := by field_simp
  calc ρ ^ d / (ρ / k) ^ d
      = ((k : ℝ) * (ρ / k)) ^ d / (ρ / k) ^ d := by rw [hmul]
    _ = exp ((d : ℝ) * log (k : ℝ)) :=
        pow_dilate_ratio_exp hρk hC

/-- Seeing the `k`-th harmonic in a single old direction costs a factor
`k`. -/
theorem harmonic_one_dir_ratio {ρ : ℝ} {d k : ℕ}
    (hρ : ρ ≠ 0) (hk : k ≠ 0) (hd : 1 ≤ d) :
    ((ρ / k) * ρ ^ (d - 1)) / ρ ^ d = (k : ℝ)⁻¹ := by
  have h : ρ / k = (k : ℝ)⁻¹ * ρ := by
    field_simp [Nat.cast_ne_zero.2 hk]
  rw [h, show (k : ℝ)⁻¹ * ρ * ρ ^ (d - 1) =
      ((k : ℝ)⁻¹ * ρ) ^ 1 * ρ ^ (d - 1) by rw [pow_one],
    pow_product_dilate_ratio hρ hd, pow_one]

/-! ### §51 (`docs/PATHS_FORWARD.md`): localisation budget, doubling of a dilate,
rank-side saving, and the amortisation floor. Real-number bookkeeping only; none of
these formalises an increment. -/

/-- **Localisation budget, finite-sum form.** If `0 ≤ h ≤ H` on `E` and the weights are
nonnegative, the `p`-th moment carried by `E` is at most `w(E) H^p`. -/
theorem sum_mul_pow_le_of_le {ι : Type*} (E : Finset ι) (w h : ι → ℝ) (H : ℝ) (p : ℕ)
    (hw : ∀ x ∈ E, 0 ≤ w x) (h0 : ∀ x ∈ E, 0 ≤ h x) (hH : ∀ x ∈ E, h x ≤ H) :
    ∑ x ∈ E, w x * h x ^ p ≤ (∑ x ∈ E, w x) * H ^ p := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 x hx) (hH x hx) p) (hw x hx)

/-- If a set of measure `ν` carries `p`-th moment at least `m > 0` of a function
bounded by `H ≥ 1`, then `log (1/ν) ≤ p log H + log (1/m)`. -/
theorem log_inv_measure_le_of_moment {ν m H : ℝ} {p : ℕ}
    (hm : 0 < m) (hH : 0 < H) (hmass : m ≤ ν * H ^ p) :
    log (1 / ν) ≤ (p : ℝ) * log H + log (1 / m) := by
  have hHp : 0 < H ^ p := pow_pos hH p
  have h1 : m / H ^ p ≤ ν := by rw [div_le_iff₀ hHp]; exact hmass
  have h2 : log (m / H ^ p) ≤ log ν := log_le_log (div_pos hm hHp) h1
  rw [log_div hm.ne' hHp.ne', log_pow] at h2
  rw [one_div, one_div, log_inv, log_inv]
  linarith

/-- **Box corollary.** A box narrowed by `s ∈ (0,1)` in `r` directions (relative measure
`s^r`) that carries `p`-th moment `m` of a function bounded by `H` satisfies
`r log (1/s) ≤ p log H + log (1/m)`: an `L^p`-carrying box is low-rank. -/
theorem box_rank_log_le_of_moment {s m H : ℝ} {r p : ℕ}
    (hm : 0 < m) (hH : 0 < H) (hmass : m ≤ s ^ r * H ^ p) :
    (r : ℝ) * log (1 / s) ≤ (p : ℝ) * log H + log (1 / m) := by
  have h := log_inv_measure_le_of_moment (ν := s ^ r) hm hH hmass
  rwa [one_div, ← inv_pow, log_pow, ← one_div] at h

/-- **Doubling of a constant dilate.** If `(1+δ)^d ≤ K` (the Brunn–Minkowski lower
bound for `|A + δB| / |A|` with `A ⊆ B` in a `d`-dimensional model), then
`d log(1+δ) ≤ log K`. -/
theorem rank_log_le_of_dilate_doubling {δ K : ℝ} {d : ℕ}
    (hδ : 0 ≤ δ) (hK : (1 + δ) ^ d ≤ K) :
    (d : ℝ) * log (1 + δ) ≤ log K := by
  have hpos : 0 < (1 + δ) ^ d := pow_pos (by linarith) d
  have := log_le_log hpos hK
  rwa [log_pow] at this

/-- **Rank-side saving.** With Raghavan's residual radius `ρ ≥ e^{-C ℓ log(ℓ+1)}` but a
rank budget smaller by the factor `1 + log(ℓ+1)`, the volume is `exp(O(ℓ^6))`: the
`log log` disappears from the volume. -/
theorem volume_exp_le_of_log_radius_small_rank {ρ C ℓ : ℝ} {d M : ℕ}
    (hℓ : 1 ≤ ℓ) (hC : 0 ≤ C)
    (hρ : exp (-C * ℓ * log (ℓ + 1)) ≤ ρ) (hρ0 : 0 < ρ)
    (hd : (d : ℝ) * (1 + log (ℓ + 1)) ≤ (M : ℝ) * ℓ ^ 5) :
    (4 / ρ) ^ (2 * d) ≤ exp ((2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6) := by
  have hℓ0 : 0 ≤ ℓ := le_trans (by norm_num : (0 : ℝ) ≤ 1) hℓ
  have hL : 0 ≤ log (ℓ + 1) := log_nonneg (by linarith)
  have hlog4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hRHSnn : 0 ≤ (2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6 :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg hlog4 hC)) (by positivity)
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
    have hfac : log 4 + C * ℓ * log (ℓ + 1) ≤ (1 + log (ℓ + 1)) * (log 4 + C * ℓ) := by
      nlinarith [mul_nonneg hlog4 hL, mul_nonneg (mul_nonneg hC hℓ0) hL]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hstep : (2 * d : ℝ) * log (4 / ρ) ≤
        2 * ((d : ℝ) * (1 + log (ℓ + 1))) * (log 4 + C * ℓ) := by
      have hlnn : 0 ≤ log (4 / ρ) := log_nonneg h4ρ.le
      calc (2 * d : ℝ) * log (4 / ρ) ≤ (2 * d) * ((1 + log (ℓ + 1)) * (log 4 + C * ℓ)) :=
            mul_le_mul_of_nonneg_left (hlogρ.trans hfac) (by positivity)
        _ = 2 * ((d : ℝ) * (1 + log (ℓ + 1))) * (log 4 + C * ℓ) := by ring
    have hpos : 0 ≤ log 4 + C * ℓ := add_nonneg hlog4 (mul_nonneg hC hℓ0)
    have hstep2 : 2 * ((d : ℝ) * (1 + log (ℓ + 1))) * (log 4 + C * ℓ) ≤
        2 * ((M : ℝ) * ℓ ^ 5) * (log 4 + C * ℓ) := by gcongr
    have hℓ56 : ℓ ^ 5 ≤ ℓ ^ 6 := pow_le_pow_right₀ hℓ (by omega : 5 ≤ 6)
    have hstep3 : 2 * ((M : ℝ) * ℓ ^ 5) * (log 4 + C * ℓ) ≤
        (2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6 := by
      have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have e1 : 2 * ((M : ℝ) * ℓ ^ 5) * (log 4 + C * ℓ) =
          (2 * (M : ℝ)) * log 4 * ℓ ^ 5 + (2 * (M : ℝ)) * C * ℓ ^ 6 := by ring
      have e2 : (2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6 =
          (2 * (M : ℝ)) * log 4 * ℓ ^ 6 + (2 * (M : ℝ)) * C * ℓ ^ 6 := by ring
      rw [e1, e2]
      have : (2 * (M : ℝ)) * log 4 * ℓ ^ 5 ≤ (2 * (M : ℝ)) * log 4 * ℓ ^ 6 := by gcongr
      linarith
    calc (4 / ρ) ^ (2 * d) = exp ((2 * d : ℝ) * log (4 / ρ)) := volume_exp_eq hρ0
      _ ≤ exp ((2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6) :=
          exp_le_exp.2 (hstep.trans (hstep2.trans hstep3))

/-- **Amortisation floor.** If every step has rank `d_i ≥ M ≥ 1` and shrink
`λ_i ≤ 1/d_i`, the summed log-volume `∑ d_i log(1/λ_i)` is at least `n M log M`, so
the `log d` cannot be amortised away by early low-rank steps. -/
theorem sum_rank_log_ge_of_shrink {n : ℕ} (d lam : ℕ → ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hd : ∀ i ∈ Finset.range n, M ≤ d i) (hl0 : ∀ i ∈ Finset.range n, 0 < lam i)
    (hl : ∀ i ∈ Finset.range n, lam i ≤ 1 / d i) :
    (n : ℝ) * (M * log M) ≤ ∑ i ∈ Finset.range n, d i * log (1 / lam i) := by
  have hterm : ∀ i ∈ Finset.range n, M * log M ≤ d i * log (1 / lam i) := by
    intro i hi
    have hdi : M ≤ d i := hd i hi
    have hdpos : 0 < d i := lt_of_lt_of_le (by linarith) hdi
    have hlogM : 0 ≤ log M := log_nonneg hM
    have h1 : d i ≤ 1 / lam i := by
      have := hl i hi
      rw [le_div_iff₀ hdpos] at this
      rw [le_div_iff₀ (hl0 i hi)]
      linarith [mul_comm (lam i) (d i)]
    have h2 : log (d i) ≤ log (1 / lam i) := log_le_log hdpos h1
    have h3 : log M ≤ log (d i) := log_le_log (by linarith) hdi
    calc M * log M ≤ d i * log M := mul_le_mul_of_nonneg_right hdi hlogM
      _ ≤ d i * log (1 / lam i) := mul_le_mul_of_nonneg_left (h3.trans h2) hdpos.le
  calc (n : ℝ) * (M * log M) = ∑ _i ∈ Finset.range n, M * log M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range n, d i * log (1 / lam i) := Finset.sum_le_sum hterm

end Erdos142Lean.CapSet.BigJump
