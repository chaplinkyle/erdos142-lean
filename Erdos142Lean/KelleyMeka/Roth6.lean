/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Polylog6
import Erdos142Lean.KelleyMeka.Roth7

/-!
# Kelley–Meka with iterated sifting and radius control for `rothNumberNat`: exponent `1/6`

Transferring `km_card_lt_exp_6` (`|G| < exp(T⁶ log T)`, `T = 16384(ℓ + 1)`) to `ZMod (2N + 1)`:

* `rothNumberNat_le_km_6`: `r₃(N) ≤ 12 N exp(-(log N / log log N)^(1/6)/24000)` for `N ≥ 16`.

This is the shape of Raghavan's bound (arXiv:2603.27045, Theorem 1.4).
-/

namespace Erdos142Lean.KelleyMeka
open Real

/-- `log 16 ≥ e`, so `log (log N) ≥ 1` for `N ≥ 16`. -/
lemma one_le_log_log_of_16_le {x : ℝ} (hx : 16 ≤ x) : 1 ≤ log (log x) := by
  have h16 : exp 1 ≤ log 16 := by
    have h1 := exp_one_lt_d9
    have h2 := log_two_gt_d9
    have e : log 16 = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
    rw [e]; linarith
  have hl : log 16 ≤ log x := log_le_log (by norm_num) hx
  rw [← log_exp 1]
  exact log_le_log (exp_pos 1) (h16.trans hl)

/-- If `L < T⁶ log T` with `T ≥ 1`, `L > 0` and `log L ≥ 1`, then `(L / log L)^(1/6) ≤ T`. -/
lemma rpow_div_log_le_of_lt {L T : ℝ} (hL0 : 0 < L) (hL : 1 ≤ log L) (hT : 1 ≤ T)
    (h : L < T ^ 6 * log T) : (L / log L) ^ (1 / 6 : ℝ) ≤ T := by
  have hlogL : 0 < log L := by linarith
  set q := L / log L with hq
  have hq0 : 0 < q := div_pos hL0 hlogL
  have hqL : q ≤ L := div_le_self hL0.le hL
  by_contra hcon
  push Not at hcon
  have hT6 : T ^ 6 < q := by
    have h6 : ((q ^ (1 / 6 : ℝ)) ^ (6 : ℕ)) = q := by
      rw [← rpow_natCast, ← rpow_mul hq0.le]; norm_num
    calc T ^ 6 < (q ^ (1 / 6 : ℝ)) ^ 6 := pow_lt_pow_left₀ hcon (by linarith) (by norm_num)
      _ = q := h6
  have hlogT : log T < log L / 6 := by
    have h1 : log T < log (q ^ (1 / 6 : ℝ)) := log_lt_log (by linarith) hcon
    rw [log_rpow hq0] at h1
    have h2 : log q ≤ log L := log_le_log hq0 hqL
    linarith
  have hlogT0 : 0 ≤ log T := log_nonneg hT
  have hqe : q * log L = L := by rw [hq]; field_simp
  have : T ^ 6 * log T < L / 6 := by
    calc T ^ 6 * log T ≤ q * log T := mul_le_mul_of_nonneg_right hT6.le hlogT0
      _ < q * (log L / 6) := mul_lt_mul_of_pos_left hlogT hq0
      _ = q * log L / 6 := by ring
      _ = L / 6 := by rw [hqe]
  linarith

/-- **Kelley–Meka with radius control for `r₃`.** For `N ≥ 16` with `r₃(N) > 0`,
`r₃(N) < 4(2N + 1)·exp(-(log 2/16384)·(log N / log log N)^(1/6))`. -/
theorem rothNumberNat_lt_km_6 (N : ℕ) (hN : 16 ≤ N) (hpos : 0 < rothNumberNat N) :
    (rothNumberNat N : ℝ) <
      4 * (2 * N + 1) * exp (-(log 2 / 16384 * (log N / log (log N)) ^ (1 / 6 : ℝ))) := by
  obtain ⟨A, hfree, hdens, hodd⟩ := Erdos142Lean.Bourgain.exists_zmod_data N
  have hM : (0 : ℝ) < 2 * N + 1 := by positivity
  have hNle : (rothNumberNat N : ℝ) ≤ N := by exact_mod_cast rothNumberNat_le N
  have hpR : (0 : ℝ) < rothNumberNat N := by exact_mod_cast hpos
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = rothNumberNat N / (2 * N + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ < 1 := by rw [hδ, div_lt_one hM]; linarith
  rw [← hδ] at hdens
  have hex : ∃ ℓ : ℕ, (1 / 2 : ℝ) ^ ℓ ≤ δ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ0 (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, hn.le⟩
  classical
  set ℓ := Nat.find hex with hℓdef
  have hℓ : (1 / 2 : ℝ) ^ ℓ ≤ δ := Nat.find_spec hex
  have hmin : δ < 2 * (1 / 2 : ℝ) ^ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | h0
    · rw [h0]; linarith
    · have := Nat.find_min hex (show ℓ - 1 < ℓ by omega)
      push Not at this
      have e : (1 / 2 : ℝ) ^ (ℓ - 1) = 2 * (1 / 2 : ℝ) ^ ℓ := by
        conv_rhs => rw [show ℓ = ℓ - 1 + 1 by omega, pow_succ]
        ring
      linarith
  have hd' : (1 / 2 : ℝ) ^ ℓ * Fintype.card (ZMod (2 * N + 1)) ≤ A.card :=
    le_trans (mul_le_mul_of_nonneg_right hℓ (Nat.cast_nonneg _)) hdens
  have key := km_card_lt_exp_6 ℓ (double_injective_of_odd_card hodd) A hfree hd'
  rw [ZMod.card] at key
  push_cast at key
  set T : ℝ := 16384 * ((ℓ : ℝ) + 1) with hT
  have hT1 : (1 : ℝ) ≤ T := by
    have := (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ); rw [hT]; linarith
  have hNr : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : log N < T ^ 6 * log T := by
    have h1 : log (2 * N + 1) < T ^ 6 * log T := by
      rw [← exp_lt_exp, exp_log hM]; exact key
    exact lt_of_le_of_lt (log_le_log (by linarith) (by linarith)) h1
  have hLL := one_le_log_log_of_16_le hNr
  have hroot := rpow_div_log_le_of_lt (log_pos (by linarith)) hLL hT1 hlog2
  have hexp : (1 / 2 : ℝ) ^ (ℓ + 1) ≤
      exp (-(log 2 / 16384 * (log N / log (log N)) ^ (1 / 6 : ℝ))) := by
    rw [show (1 / 2 : ℝ) ^ (ℓ + 1) = exp (-(log 2 * (ℓ + 1))) by
      rw [one_div, inv_pow, ← exp_log (by positivity : (0 : ℝ) < 2 ^ (ℓ + 1)), ← exp_neg,
        log_pow]; push_cast; ring_nf]
    refine exp_le_exp.2 ?_
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    have : log 2 / 16384 * (log N / log (log N)) ^ (1 / 6 : ℝ) ≤ log 2 * (ℓ + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
      rw [hT] at hroot
      nlinarith
    linarith
  have hr : (rothNumberNat N : ℝ) = δ * (2 * N + 1) := by rw [hδ]; field_simp
  rw [hr]
  calc δ * (2 * N + 1) < 2 * (1 / 2 : ℝ) ^ ℓ * (2 * N + 1) := mul_lt_mul_of_pos_right hmin hM
    _ = 4 * (2 * N + 1) * (1 / 2 : ℝ) ^ (ℓ + 1) := by rw [pow_succ]; ring
    _ ≤ 4 * (2 * N + 1) * exp (-(log 2 / 16384 * (log N / log (log N)) ^ (1 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-- **Kelley–Meka bound for `r₃` with iterated sifting and radius control, exponent `1/6`**
(the shape of Raghavan's bound, arXiv:2603.27045). For `N ≥ 16`,
`r₃(N) ≤ 12 N exp(-(log N / log log N)^(1/6)/24000)`. -/
theorem rothNumberNat_le_km_6 (N : ℕ) (hN : 16 ≤ N) :
    (rothNumberNat N : ℝ) ≤
      12 * N * exp (-((log N / log (log N)) ^ (1 / 6 : ℝ) / 24000)) := by
  rcases Nat.eq_zero_or_pos (rothNumberNat N) with h0 | hpos
  · rw [h0]; push_cast; positivity
  have hNr : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have key := rothNumberNat_lt_km_6 N hN hpos
  have hl2 : (16384 : ℝ) / 24000 ≤ log 2 := by
    have := log_two_gt_d9; linarith
  have hr0 : 0 ≤ (log N / log (log N)) ^ (1 / 6 : ℝ) := by
    have h1 : 0 ≤ log N := log_nonneg (by linarith)
    have h2 : 0 ≤ log (log N) := le_trans zero_le_one (one_le_log_log_of_16_le hNr)
    exact rpow_nonneg (div_nonneg h1 h2) _
  have hexp : exp (-(log 2 / 16384 * (log N / log (log N)) ^ (1 / 6 : ℝ))) ≤
      exp (-((log N / log (log N)) ^ (1 / 6 : ℝ) / 24000)) := by
    refine exp_le_exp.2 (neg_le_neg ?_)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  calc (rothNumberNat N : ℝ) ≤
      4 * (2 * N + 1) * exp (-(log 2 / 16384 * (log N / log (log N)) ^ (1 / 6 : ℝ))) := key.le
    _ ≤ (12 * N) * exp (-((log N / log (log N)) ^ (1 / 6 : ℝ) / 24000)) :=
        mul_le_mul (by linarith) hexp (by positivity) (by positivity)

end Erdos142Lean.KelleyMeka
