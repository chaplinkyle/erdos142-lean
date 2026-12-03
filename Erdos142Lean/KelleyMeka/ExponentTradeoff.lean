/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Roth6

/-!
# Exponent trade-off: `log log`-free exponents below `1/6` (`docs/BIGJUMP_GENERAL.md` §60)

* `rpow_le_div_log_rpow`: for `x > 1` and `θ < 1/6`,
  `(1 - 6θ)^(1/6) x^θ ≤ (x / log x)^(1/6)`.
* `rothNumberNat_le_of_lt_sixth`: **every exponent `θ < 1/6` without `log log`.** For `N ≥ 16`,
  `r₃(N) ≤ 12 N exp(-(1 - 6θ)^(1/6) (log N)^θ / 24000)`. This is an immediate corollary of the
  Raghavan-shape bound `rothNumberNat_le_km_6` (Raghavan, arXiv:2603.27045, Theorem 1.4, states
  `exp(-log(N)^(1/6 - o(1)))`); it is recorded so that the `log log`-free stepping stone has a
  Lean statement. The only `log log`-free exponent not covered is `1/6` itself.
* `volume_exp_le_of_partial_saving`: **gauge interpolation.** With Raghavan's radius
  `ρ ≥ exp(-C ℓ log(ℓ+1))` and rank `d (1 + log(ℓ+1))^γ ≤ M ℓ⁵` (`0 ≤ γ ≤ 1`), the volume is
  `≤ exp(2M(log 4 + C) ℓ⁶ (1 + log(ℓ+1))^(1-γ))`. `γ = 0` is Raghavan's `ℓ⁶ log ℓ`, `γ = 1` is
  `volume_exp_le_of_log_radius_small_rank`.
-/

namespace Erdos142Lean.KelleyMeka.ExponentTradeoff

open Real

/-- `(1 - 6θ)^(1/6) x^θ ≤ (x / log x)^(1/6)` for `x > 1`, `θ < 1/6`. -/
theorem rpow_le_div_log_rpow {x θ : ℝ} (hx : 1 < x) (hθ : θ < 1 / 6) :
    (1 - 6 * θ) ^ (1 / 6 : ℝ) * x ^ θ ≤ (x / log x) ^ (1 / 6 : ℝ) := by
  have hx0 : 0 < x := by linarith
  set s := 1 - 6 * θ with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hlog : 0 < log x := log_pos hx
  have hls : log x ≤ x ^ s / s := Real.log_le_rpow_div hx0.le hs0
  have hxs : 0 < x ^ s := rpow_pos_of_pos hx0 s
  -- s * x^(6θ) ≤ x / log x
  have key : s * x ^ (6 * θ) ≤ x / log x := by
    rw [le_div_iff₀ hlog]
    have h1 : s * log x ≤ x ^ s := by
      have := mul_le_mul_of_nonneg_left hls hs0.le
      rwa [mul_div_cancel₀ _ hs0.ne'] at this
    have h2 : x ^ (6 * θ) * x ^ s = x := by
      rw [← rpow_add hx0, hs]; ring_nf; exact rpow_one x
    calc s * x ^ (6 * θ) * log x = x ^ (6 * θ) * (s * log x) := by ring
      _ ≤ x ^ (6 * θ) * x ^ s :=
          mul_le_mul_of_nonneg_left h1 (rpow_nonneg hx0.le _)
      _ = x := h2
  have hpow : (s * x ^ (6 * θ)) ^ (1 / 6 : ℝ) = s ^ (1 / 6 : ℝ) * x ^ θ := by
    rw [mul_rpow hs0.le (rpow_nonneg hx0.le _), ← rpow_mul hx0.le]
    congr 2; ring
  rw [← hpow]
  exact rpow_le_rpow (by positivity) key (by norm_num)

/-- **`log log`-free bound at every exponent `θ < 1/6`** (corollary of
`rothNumberNat_le_km_6`). -/
theorem rothNumberNat_le_of_lt_sixth {θ : ℝ} (hθ : θ < 1 / 6) (N : ℕ)
    (hN : 16 ≤ N) :
    (rothNumberNat N : ℝ) ≤
      12 * N * exp (-((1 - 6 * θ) ^ (1 / 6 : ℝ) * log N ^ θ / 24000)) := by
  have h6 := rothNumberNat_le_km_6 N hN
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 1 < log (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ log (log N) := one_le_log_log_of_16_le hN16
    by_contra hc
    push Not at hc
    have hl0 : 0 < log (N : ℝ) := log_pos (by linarith)
    have : log (log (N : ℝ)) ≤ 0 := log_nonpos hl0.le hc
    linarith
  have hkey := rpow_le_div_log_rpow hx hθ
  refine h6.trans ?_
  have hN0 : (0 : ℝ) ≤ 12 * N := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hN0
  apply exp_le_exp.2
  have : (1 - 6 * θ) ^ (1 / 6 : ℝ) * log N ^ θ / 24000 ≤
      (log N / log (log N)) ^ (1 / 6 : ℝ) / 24000 := by
    exact div_le_div_of_nonneg_right hkey (by norm_num)
  linarith

/-- **Gauge interpolation for the volume bound.** A partial rank saving `(1+log(ℓ+1))^γ`
leaves `ℓ⁶ (1+log(ℓ+1))^(1-γ)`. -/
theorem volume_exp_le_of_partial_saving {ρ C ℓ γ : ℝ} {d M : ℕ}
    (hℓ : 1 ≤ ℓ) (hC : 0 ≤ C)
    (hρ : exp (-C * ℓ * log (ℓ + 1)) ≤ ρ) (hρ0 : 0 < ρ)
    (hd : (d : ℝ) * (1 + log (ℓ + 1)) ^ γ ≤ (M : ℝ) * ℓ ^ 5) :
    (4 / ρ) ^ (2 * d) ≤
      exp ((2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6 * (1 + log (ℓ + 1)) ^ (1 - γ)) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hlog1 : 0 ≤ log (ℓ + 1) := log_nonneg (by linarith)
  set L := 1 + log (ℓ + 1) with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef]; linarith
  have hL0 : 0 < L := by linarith
  have hlog4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  -- log (4/ρ) ≤ (log 4 + C) ℓ L
  have hρle : log (1 / ρ) ≤ C * ℓ * log (ℓ + 1) := by
    have := log_le_log (exp_pos _) hρ
    rw [log_exp] at this
    rw [one_div, log_inv]; linarith
  have hlog : log (4 / ρ) ≤ (log 4 + C) * ℓ * L := by
    rw [div_eq_mul_one_div, log_mul (by norm_num) (by positivity)]
    have h1 : log 4 ≤ log 4 * ℓ * L := by
      have : (1 : ℝ) ≤ ℓ * L := one_le_mul_of_one_le_of_one_le hℓ hL1
      nlinarith
    have h2 : C * ℓ * log (ℓ + 1) ≤ C * ℓ * L := by
      apply mul_le_mul_of_nonneg_left (by rw [hLdef]; linarith) (by positivity)
    nlinarith
  -- d ≤ M ℓ⁵ L^(-γ), i.e. d * L ≤ M ℓ⁵ L^(1-γ)
  have hLγ : 0 < L ^ γ := rpow_pos_of_pos hL0 γ
  have hdL : (d : ℝ) * L ≤ M * ℓ ^ 5 * L ^ (1 - γ) := by
    have hsplit : L = L ^ γ * L ^ (1 - γ) := by
      rw [← rpow_add hL0]; simp
    calc (d : ℝ) * L = (d * L ^ γ) * L ^ (1 - γ) := by
          conv_lhs => rw [hsplit]
          ring
      _ ≤ (M * ℓ ^ 5) * L ^ (1 - γ) :=
          mul_le_mul_of_nonneg_right hd (rpow_nonneg hL0.le _)
  have hpos : 0 < 4 / ρ := by positivity
  rw [← exp_log (pow_pos hpos _), log_pow]
  apply exp_le_exp.2
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  push_cast
  calc 2 * (d : ℝ) * log (4 / ρ) ≤ 2 * d * ((log 4 + C) * ℓ * L) := by
        apply mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 2 * (log 4 + C) * ℓ * ((d : ℝ) * L) := by ring
    _ ≤ 2 * (log 4 + C) * ℓ * (M * ℓ ^ 5 * L ^ (1 - γ)) :=
        mul_le_mul_of_nonneg_left hdL (by positivity)
    _ = _ := by ring

end Erdos142Lean.KelleyMeka.ExponentTradeoff
