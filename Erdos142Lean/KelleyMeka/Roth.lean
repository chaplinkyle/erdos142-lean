/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Polylog9
import Erdos142Lean.Bourgain.Sharp

/-!
# Kelley–Meka for `rothNumberNat`

Transferring `km_card_lt_exp_12` to `ZMod (2N + 1)` (`exists_zmod_data`):

* `rothNumberNat_le_km_12`: `r₃(N) ≤ 12 N exp(-(log N)^(1/12)/6000)` for every `N`
  (and `rothNumberNat_le_km_pow` for every exponent `1/d`, `d ≥ 12`);
* `rothNumberNat_isBigO_div_log_sq`: `r₃(N) = O(N/(log N)²)`;
* `rothNumberNat_isLittleO_div_log`: `r₃(N) = o(N/log N)`.
-/

namespace Erdos142Lean.KelleyMeka
open Real Asymptotics Filter

/-- **Kelley–Meka for `r₃`.** For `d ≥ 9`,
`r₃(N) < 4(2N + 1)·exp(-(log 2/4096)·(log(2N + 1))^(1/d))` whenever `r₃(N) > 0`. -/
theorem rothNumberNat_lt_km_pow (d : ℕ) (hd : 9 ≤ d) (N : ℕ) (hpos : 0 < rothNumberNat N) :
    (rothNumberNat N : ℝ) <
      4 * (2 * N + 1) * exp (-(log 2 / 4096 * log (2 * N + 1) ^ (1 / d : ℝ))) := by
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
  have key := km_card_lt_exp_9 ℓ (double_injective_of_odd_card hodd) A hfree hd'
  rw [ZMod.card] at key
  push_cast at key
  have hT : (1 : ℝ) ≤ 4096 * ((ℓ : ℝ) + 1) := by
    have := (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ); linarith
  replace key := key.trans_le (exp_le_exp.2 (pow_le_pow_right₀ hT hd))
  -- take logarithms
  have hlog : log (2 * N + 1) < (4096 * ((ℓ : ℝ) + 1)) ^ d := by
    rw [← exp_lt_exp, exp_log hM]; exact key
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL0 : 0 ≤ log (2 * N + 1) := log_nonneg (by linarith)
  have hroot : log (2 * N + 1) ^ (1 / d : ℝ) < 4096 * (ℓ + 1) := by
    have h48 : ((4096 * (ℓ + 1) : ℝ) ^ d) ^ (1 / d : ℝ) = 4096 * (ℓ + 1) := by
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      rw [← rpow_natCast, ← rpow_mul (by positivity), mul_one_div_cancel hd0, rpow_one]
    rw [← h48]
    exact rpow_lt_rpow hL0 hlog (by positivity)
  have hexp : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ exp (-(log 2 / 4096 * log (2 * N + 1) ^ (1 / d : ℝ))) := by
    rw [show (1 / 2 : ℝ) ^ (ℓ + 1) = exp (-(log 2 * (ℓ + 1))) by
      rw [one_div, inv_pow, ← exp_log (by positivity : (0 : ℝ) < 2 ^ (ℓ + 1)), ← exp_neg,
        log_pow]; push_cast; ring_nf]
    refine exp_le_exp.2 ?_
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    have : log 2 / 4096 * log (2 * N + 1) ^ (1 / d : ℝ) ≤ log 2 * (ℓ + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
      nlinarith
    linarith
  have hr : (rothNumberNat N : ℝ) = δ * (2 * N + 1) := by rw [hδ]; field_simp
  rw [hr]
  calc δ * (2 * N + 1) < 2 * (1 / 2 : ℝ) ^ ℓ * (2 * N + 1) := mul_lt_mul_of_pos_right hmin hM
    _ = 4 * (2 * N + 1) * (1 / 2 : ℝ) ^ (ℓ + 1) := by rw [pow_succ]; ring
    _ ≤ 4 * (2 * N + 1) * exp (-(log 2 / 4096 * log (2 * N + 1) ^ (1 / d : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-- **Kelley–Meka bound for `r₃`, explicit form.** For `d ≥ 9` and every `N`,
`r₃(N) ≤ 12 N exp(-(log N)^(1/d)/6000)`. -/
theorem rothNumberNat_le_km_pow (d : ℕ) (hd : 9 ≤ d) (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log N ^ (1 / d : ℝ) / 6000)) := by
  rcases Nat.eq_zero_or_pos (rothNumberNat N) with h0 | hpos
  · rw [h0]; push_cast; positivity
  have hN : 1 ≤ N := by
    by_contra h
    have : N = 0 := by omega
    subst this; simp at hpos
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have key := rothNumberNat_lt_km_pow d hd N hpos
  have hlogN : log N ≤ log (2 * N + 1) := log_le_log (by linarith) (by linarith)
  have hl0 : 0 ≤ log N := log_nonneg hNr
  have hroot : log N ^ (1 / d : ℝ) ≤ log (2 * N + 1) ^ (1 / d : ℝ) :=
    rpow_le_rpow hl0 hlogN (by positivity)
  have hl2 : (4096 : ℝ) / 6000 ≤ log 2 := by
    have := log_two_gt_d9; linarith
  have hr0 : 0 ≤ log N ^ (1 / d : ℝ) := rpow_nonneg hl0 _
  have hexp : exp (-(log 2 / 4096 * log (2 * N + 1) ^ (1 / d : ℝ))) ≤
      exp (-(log N ^ (1 / d : ℝ) / 6000)) := by
    refine exp_le_exp.2 (neg_le_neg ?_)
    have : log N ^ (1 / d : ℝ) / 6000 ≤ log 2 / 4096 * log N ^ (1 / d : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith
    have h2 : log 2 / 4096 * log N ^ (1 / d : ℝ) ≤
        log 2 / 4096 * log (2 * N + 1) ^ (1 / d : ℝ) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    linarith
  calc (rothNumberNat N : ℝ) ≤
      4 * (2 * N + 1) * exp (-(log 2 / 4096 * log (2 * N + 1) ^ (1 / d : ℝ))) := key.le
    _ ≤ (12 * N) * exp (-(log N ^ (1 / d : ℝ) / 6000)) :=
        mul_le_mul (by linarith) hexp (by positivity) (by positivity)

/-- **Kelley–Meka bound for `r₃`, exponent `1/9`.** For every `N`,
`r₃(N) ≤ 12 N exp(-(log N)^(1/9)/6000)`. -/
theorem rothNumberNat_le_km_9 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log N ^ (1 / 9 : ℝ) / 6000)) := by
  convert rothNumberNat_le_km_pow 9 le_rfl N using 6; norm_num

/-- **Kelley–Meka bound for `r₃`, exponent `1/10`.** For every `N`,
`r₃(N) ≤ 12 N exp(-(log N)^(1/10)/6000)`. -/
theorem rothNumberNat_le_km_10 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log N ^ (1 / 10 : ℝ) / 6000)) := by
  convert rothNumberNat_le_km_pow 10 (by norm_num) N using 6; norm_num

/-- **Kelley–Meka bound for `r₃`, exponent `1/12`.** For every `N`,
`r₃(N) ≤ 12 N exp(-(log N)^(1/12)/6000)`. -/
theorem rothNumberNat_le_km_12 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log N ^ (1 / 12 : ℝ) / 6000)) := by
  convert rothNumberNat_le_km_pow 12 (by norm_num) N using 6; norm_num

/-- **Kelley–Meka bound for `r₃`, exponent `1/13`.** For every `N`,
`r₃(N) ≤ 12 N exp(-(log N)^(1/13)/6000)`. -/
theorem rothNumberNat_le_km_13 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log N ^ (1 / 13 : ℝ) / 6000)) := by
  convert rothNumberNat_le_km_pow 13 (by norm_num) N using 6; norm_num

/-- **Kelley–Meka bound for `r₃`, exponent `1/19`.** For every `N`,
`r₃(N) ≤ 12 N exp(-(log N)^(1/19)/6000)`. -/
theorem rothNumberNat_le_km_19 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log N ^ (1 / 19 : ℝ) / 6000)) := by
  convert rothNumberNat_le_km_pow 19 (by norm_num) N using 6; norm_num

/-- The earlier exponent `1/22`: `r₃(N) ≤ 12 N exp(-(log N)^(1/22)/6000)`. -/
theorem rothNumberNat_le_km_22 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log N ^ (1 / 22 : ℝ) / 6000)) := by
  convert rothNumberNat_le_km_pow 22 (by norm_num) N using 6; norm_num

/-- The earlier exponent `1/32`: `r₃(N) ≤ 12 N exp(-(log N)^(1/32)/6000)`. -/
theorem rothNumberNat_le_km_32 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log N ^ (1 / 32 : ℝ) / 6000)) := by
  convert rothNumberNat_le_km_pow 32 (by norm_num) N using 6; norm_num

/-- The earlier exponent `1/48`: `r₃(N) ≤ 12 N exp(-(log N)^(1/48)/6000)`. -/
theorem rothNumberNat_le_km (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log N ^ (1 / 48 : ℝ) / 6000)) := by
  convert rothNumberNat_le_km_pow 48 (by norm_num) N using 6; norm_num

/-- `(log N)² · exp(-(log N)^(1/19)/6000) → 0`. -/
lemma tendsto_log_sq_mul_exp :
    Tendsto (fun N : ℕ => log N ^ 2 * exp (-(log N ^ (1 / 19 : ℝ) / 6000))) atTop (nhds 0) := by
  have hlog : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun N : ℕ => log N ^ (1 / 19 : ℝ) / 6000) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp hlog).atTop_div_const (by norm_num)
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 38).comp hy).const_mul ((6000 : ℝ) ^ 38)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hlog.eventually_ge_atTop 0] with N hN
  simp only [Function.comp]
  have e : log N ^ 2 = (6000 : ℝ) ^ 38 * (log N ^ (1 / 19 : ℝ) / 6000) ^ 38 := by
    rw [div_pow, mul_div_cancel₀ _ (by positivity), ← rpow_natCast (log N ^ (1 / 19 : ℝ)) 38,
      ← rpow_mul hN, show (1 / 19 : ℝ) * ((38 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [e]; ring

/-- **`r₃(N) = O(N / (log N)²)`**, from the Kelley–Meka bound. -/
theorem rothNumberNat_isBigO_div_log_sq :
    (fun N => (rothNumberNat N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) / log N ^ 2) := by
  refine IsBigO.of_bound 12 ?_
  have hlog : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_log_sq_mul_exp.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hlog.eventually_gt_atTop 0] with N h1 h2
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (show (0 : ℝ) ≤ N / log N ^ 2 by positivity)]
  refine (rothNumberNat_le_km_19 N).trans ?_
  have hsq : 0 < log N ^ 2 := by positivity
  have key2 : (N : ℝ) * exp (-(log (N : ℝ) ^ (1 / 19 : ℝ) / 6000)) ≤
      (N : ℝ) / log (N : ℝ) ^ 2 := by
    rw [le_div_iff₀ hsq]
    have := mul_le_mul_of_nonneg_left h1 hN0
    calc (N : ℝ) * exp (-(log (N : ℝ) ^ (1 / 19 : ℝ) / 6000)) * log (N : ℝ) ^ 2 =
        (N : ℝ) * (log (N : ℝ) ^ 2 * exp (-(log (N : ℝ) ^ (1 / 19 : ℝ) / 6000))) := by ring
      _ ≤ (N : ℝ) * 1 := this
      _ = N := mul_one _
  calc 12 * (N : ℝ) * exp (-(log (N : ℝ) ^ (1 / 19 : ℝ) / 6000)) =
      12 * ((N : ℝ) * exp (-(log (N : ℝ) ^ (1 / 19 : ℝ) / 6000))) := by ring
    _ ≤ 12 * ((N : ℝ) / log (N : ℝ) ^ 2) := by linarith

/-- **`r₃(N) = o(N / log N)`.** -/
theorem rothNumberNat_isLittleO_div_log :
    (fun N => (rothNumberNat N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / log N) := by
  refine rothNumberNat_isBigO_div_log_sq.trans_isLittleO ?_
  have hlog : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun N : ℕ => (log N)⁻¹) atTop (nhds 0) := hlog.inv_tendsto_atTop
  have hlo : (fun N : ℕ => (N : ℝ) / log N * (log N)⁻¹) =o[atTop]
      (fun N : ℕ => (N : ℝ) / log N * 1) :=
    (isBigO_refl _ _).mul_isLittleO ((isLittleO_one_iff ℝ).mpr h0)
  simp only [mul_one] at hlo
  refine hlo.congr' ?_ EventuallyEq.rfl
  filter_upwards [hlog.eventually_gt_atTop 0] with N hN
  field_simp

end Erdos142Lean.KelleyMeka
