/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Polylog7
import Erdos142Lean.KelleyMeka.Roth

/-!
# Kelley–Meka with iterated sifting for `rothNumberNat`: exponent `1/7`

Transferring `km_card_lt_exp_7` (`|G| < exp((8192(ℓ + 1))^7)`) to `ZMod (2N + 1)` exactly as in
`Roth`:

* `rothNumberNat_le_km_pow7`: `r₃(N) ≤ 12 N exp(-(log N)^(1/d)/12000)` for every `d ≥ 7`;
* `rothNumberNat_le_km_7`: `r₃(N) ≤ 12 N exp(-(log N)^(1/7)/12000)` for every `N`.
-/

namespace Erdos142Lean.KelleyMeka
open Real

/-- **Kelley–Meka for `r₃`.** For `d ≥ 7`,
`r₃(N) < 4(2N + 1)·exp(-(log 2/8192)·(log(2N + 1))^(1/d))` whenever `r₃(N) > 0`. -/
theorem rothNumberNat_lt_km_pow7 (d : ℕ) (hd : 7 ≤ d) (N : ℕ) (hpos : 0 < rothNumberNat N) :
    (rothNumberNat N : ℝ) <
      4 * (2 * N + 1) * exp (-(log 2 / 8192 * log (2 * N + 1) ^ (1 / d : ℝ))) := by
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
  have key := km_card_lt_exp_7 ℓ (double_injective_of_odd_card hodd) A hfree hd'
  rw [ZMod.card] at key
  push_cast at key
  have hT : (1 : ℝ) ≤ 8192 * ((ℓ : ℝ) + 1) := by
    have := (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ); linarith
  replace key := key.trans_le (exp_le_exp.2 (pow_le_pow_right₀ hT hd))
  -- take logarithms
  have hlog : log (2 * N + 1) < (8192 * ((ℓ : ℝ) + 1)) ^ d := by
    rw [← exp_lt_exp, exp_log hM]; exact key
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL0 : 0 ≤ log (2 * N + 1) := log_nonneg (by linarith)
  have hroot : log (2 * N + 1) ^ (1 / d : ℝ) < 8192 * (ℓ + 1) := by
    have h48 : ((8192 * (ℓ + 1) : ℝ) ^ d) ^ (1 / d : ℝ) = 8192 * (ℓ + 1) := by
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      rw [← rpow_natCast, ← rpow_mul (by positivity), mul_one_div_cancel hd0, rpow_one]
    rw [← h48]
    exact rpow_lt_rpow hL0 hlog (by positivity)
  have hexp : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ exp (-(log 2 / 8192 * log (2 * N + 1) ^ (1 / d : ℝ))) := by
    rw [show (1 / 2 : ℝ) ^ (ℓ + 1) = exp (-(log 2 * (ℓ + 1))) by
      rw [one_div, inv_pow, ← exp_log (by positivity : (0 : ℝ) < 2 ^ (ℓ + 1)), ← exp_neg,
        log_pow]; push_cast; ring_nf]
    refine exp_le_exp.2 ?_
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    have : log 2 / 8192 * log (2 * N + 1) ^ (1 / d : ℝ) ≤ log 2 * (ℓ + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
      nlinarith
    linarith
  have hr : (rothNumberNat N : ℝ) = δ * (2 * N + 1) := by rw [hδ]; field_simp
  rw [hr]
  calc δ * (2 * N + 1) < 2 * (1 / 2 : ℝ) ^ ℓ * (2 * N + 1) := mul_lt_mul_of_pos_right hmin hM
    _ = 4 * (2 * N + 1) * (1 / 2 : ℝ) ^ (ℓ + 1) := by rw [pow_succ]; ring
    _ ≤ 4 * (2 * N + 1) * exp (-(log 2 / 8192 * log (2 * N + 1) ^ (1 / d : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-- **Kelley–Meka bound for `r₃`, explicit form.** For `d ≥ 7` and every `N`,
`r₃(N) ≤ 12 N exp(-(log N)^(1/d)/12000)`. -/
theorem rothNumberNat_le_km_pow7 (d : ℕ) (hd : 7 ≤ d) (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log N ^ (1 / d : ℝ) / 12000)) := by
  rcases Nat.eq_zero_or_pos (rothNumberNat N) with h0 | hpos
  · rw [h0]; push_cast; positivity
  have hN : 1 ≤ N := by
    by_contra h
    have : N = 0 := by omega
    subst this; simp at hpos
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have key := rothNumberNat_lt_km_pow7 d hd N hpos
  have hlogN : log N ≤ log (2 * N + 1) := log_le_log (by linarith) (by linarith)
  have hl0 : 0 ≤ log N := log_nonneg hNr
  have hroot : log N ^ (1 / d : ℝ) ≤ log (2 * N + 1) ^ (1 / d : ℝ) :=
    rpow_le_rpow hl0 hlogN (by positivity)
  have hl2 : (8192 : ℝ) / 12000 ≤ log 2 := by
    have := log_two_gt_d9; linarith
  have hr0 : 0 ≤ log N ^ (1 / d : ℝ) := rpow_nonneg hl0 _
  have hexp : exp (-(log 2 / 8192 * log (2 * N + 1) ^ (1 / d : ℝ))) ≤
      exp (-(log N ^ (1 / d : ℝ) / 12000)) := by
    refine exp_le_exp.2 (neg_le_neg ?_)
    have : log N ^ (1 / d : ℝ) / 12000 ≤ log 2 / 8192 * log N ^ (1 / d : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith
    have h2 : log 2 / 8192 * log N ^ (1 / d : ℝ) ≤
        log 2 / 8192 * log (2 * N + 1) ^ (1 / d : ℝ) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    linarith
  calc (rothNumberNat N : ℝ) ≤
      4 * (2 * N + 1) * exp (-(log 2 / 8192 * log (2 * N + 1) ^ (1 / d : ℝ))) := key.le
    _ ≤ (12 * N) * exp (-(log N ^ (1 / d : ℝ) / 12000)) :=
        mul_le_mul (by linarith) hexp (by positivity) (by positivity)

/-- **Kelley–Meka bound for `r₃` with iterated sifting, exponent `1/7`.** For every `N`,
`r₃(N) ≤ 12 N exp(-(log N)^(1/7)/12000)`. -/
theorem rothNumberNat_le_km_7 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log N ^ (1 / 7 : ℝ) / 12000)) := by
  convert rothNumberNat_le_km_pow7 7 le_rfl N using 6; norm_num

end Erdos142Lean.KelleyMeka
