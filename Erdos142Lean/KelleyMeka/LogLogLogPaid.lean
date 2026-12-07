/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LogLogPaid
import Erdos142Lean.KelleyMeka.WidthLedger

/-!
# Paid steps whose radius ratio may shrink with `ℒ` (`BIGJUMP_GENERAL.md` §87)

`LogLogFreePaidStep C₀ λ₀` asks for a paid step with a constant `λ₀`. Here `λ` may decay slowly
with `u = ℓ + 1` (a proxy for `ℒ = log(1/α)`), e.g. `λ ≥ c / (1 + log u)`.

* `rothNumberNat_le_of_paidStep_upTo`: the `1/6` bridge only needs the step for
  `ℓ log 2 < log(4N + 2)`, i.e. for densities that can actually occur at size `N`.
* `LogLogLogPaidStep C₀ c`: the paid step with `λ ≥ c / (1 + log (ℓ + 1))`.
* `rothNumberNat_le_of_logLogLogPaidStep`: then
  `r₃(N) ≤ 12 N exp(-log 2 · (log N / B_N)^(1/6))` with
  `B_N = 5·10⁶⁰ (1 + log((1 + log U_N)/c) + C₀)`, `U_N = log(4N+2)/log 2 + 1`. Since
  `log U_N ≍ log log N`, `B_N ≍ log log log N`: a `log log log` shape.

This is conditional, as the `1/6` bridge is: no step with these budgets is proved here.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Bohr Erdos142Lean.Bourgain Real

/-- **The `1/6` bridge, localised.** The paid step is only needed at the levels `ℓ` with
`ℓ log 2 < log (4N + 2)`, so `λ₀` may depend on `N`. -/
theorem rothNumberNat_le_of_paidStep_upTo {C₀ : ℕ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (N : ℕ)
    (hN : 1 ≤ N)
    (hstep : ∀ (G : Type) [AddCommGroup G] [Fintype G], Function.Injective (fun x : G => x + x) →
      ∀ ℓ : ℕ, (ℓ : ℝ) * log 2 < log (4 * N + 2) → ∃ (M J : ℕ) (lam : ℝ), 0 < J ∧
        (M : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ 4 ∧
        (J : ℝ) ≤ 72002 * (((kmIt ℓ + 1) * M : ℕ) : ℝ) ∧ lam₀ ≤ lam ∧ lam ≤ 1 ∧
        KmStepSupplyPaid (G := G) ℓ M ((kmIt ℓ + 1) * M) J C₀ lam) :
    (rothNumberNat N : ℝ) ≤ 12 * N *
      exp (-(log 2 * (log N / (5 * 10 ^ 60 * (1 + log (1 / lam₀) + C₀))) ^ (1 / 6 : ℝ))) := by
  rcases Nat.eq_zero_or_pos (rothNumberNat N) with h0 | hpos
  · rw [h0]; push_cast; positivity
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
  have hinj := double_injective_of_odd_card hodd
  have hℓN : (ℓ : ℝ) * log 2 < log (4 * N + 2) := by
    have hr1 : (1 : ℝ) ≤ rothNumberNat N := by exact_mod_cast hpos
    have hδge : 1 / (2 * (N : ℝ) + 1) ≤ δ := by
      rw [hδ]; exact div_le_div_of_nonneg_right hr1 hM.le
    have h2 : 1 / (2 * (N : ℝ) + 1) < 2 * (1 / 2 : ℝ) ^ ℓ := lt_of_le_of_lt hδge hmin
    have hp : (0 : ℝ) < 2 ^ ℓ := by positivity
    have h3 : (2 : ℝ) ^ ℓ < 4 * N + 2 := by
      have e : 2 * (1 / 2 : ℝ) ^ ℓ = 2 / 2 ^ ℓ := by rw [one_div, inv_pow]; ring
      rw [e, div_lt_div_iff₀ hM hp] at h2
      linarith
    have := log_lt_log (by positivity) h3
    rwa [log_pow] at this
  obtain ⟨M, J, lam, hJ0, hMb, hJb, hlam, hlam1, hsup⟩ := hstep (ZMod (2 * N + 1)) hinj ℓ hℓN
  have key := km_card_lt_exp_of_paid_supply 4 ℓ M J C₀ hJ0 hlam₀ hMb hJb hlam hlam1 hsup A hfree hd'
  rw [ZMod.card] at key
  push_cast at key
  set L : ℝ := log (1 / lam₀) with hL
  set u : ℝ := (ℓ : ℝ) + 1 with hu
  set B : ℝ := 5 * 10 ^ 60 * (1 + L + C₀) with hB
  have hlam₀1 : lam₀ ≤ 1 := hlam.trans hlam1
  have hL0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hlam₀]; linarith)
  have hB0 : 0 < B := by rw [hB]; positivity
  have hu1 : (1 : ℝ) ≤ u := one_le_u ℓ
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : log N < B * u ^ 6 := by
    have h1 : log (2 * N + 1) < B * u ^ 6 := by
      rw [← exp_lt_exp, exp_log hM]
      calc (2 * (N : ℝ) + 1) < _ := key
        _ = exp (B * u ^ 6) := by rw [hB]; ring_nf
    exact lt_of_le_of_lt (log_le_log (by linarith) (by linarith)) h1
  have hx0 : 0 ≤ log N / B := div_nonneg (log_nonneg hNr) hB0.le
  have hxu : log N / B < u ^ 6 := by
    rw [div_lt_iff₀ hB0]; linarith
  have hroot : (log N / B) ^ (1 / 6 : ℝ) < u := by
    have h := rpow_lt_rpow hx0 hxu (by norm_num : (0 : ℝ) < 1 / 6)
    have e : (u ^ 6) ^ (1 / 6 : ℝ) = u := by
      rw [one_div]
      exact pow_rpow_inv_natCast (by linarith) (by norm_num)
    rwa [e] at h
  have hexp : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ exp (-(log 2 * (log N / B) ^ (1 / 6 : ℝ))) := by
    rw [show (1 / 2 : ℝ) ^ (ℓ + 1) = exp (-(log 2 * (ℓ + 1))) by
      rw [one_div, inv_pow, ← exp_log (by positivity : (0 : ℝ) < 2 ^ (ℓ + 1)), ← exp_neg,
        log_pow]; push_cast; ring_nf]
    refine exp_le_exp.2 (neg_le_neg ?_)
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    exact mul_le_mul_of_nonneg_left hroot.le hl2.le
  have hr : (rothNumberNat N : ℝ) = δ * (2 * N + 1) := by rw [hδ]; field_simp
  rw [hr]
  calc δ * (2 * N + 1) ≤ 2 * (1 / 2 : ℝ) ^ ℓ * (2 * N + 1) := by
        exact mul_le_mul_of_nonneg_right hmin.le hM.le
    _ = 4 * (2 * N + 1) * (1 / 2 : ℝ) ^ (ℓ + 1) := by rw [pow_succ]; ring
    _ ≤ 12 * N * exp (-(log 2 * (log N / B) ^ (1 / 6 : ℝ))) :=
        mul_le_mul (by linarith) hexp (by positivity) (by positivity)

/-- A paid step whose radius ratio may decay like `c / (1 + log (ℓ + 1))`, with the rank and
regularity budgets of the `1/6` proof. -/
def LogLogLogPaidStep (C₀ : ℕ) (c : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Function.Injective (fun x : G => x + x) →
    ∀ ℓ : ℕ, ∃ (M J : ℕ) (lam : ℝ), 0 < J ∧ (M : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ 4 ∧
      (J : ℝ) ≤ 72002 * (((kmIt ℓ + 1) * M : ℕ) : ℝ) ∧
      c / (1 + log ((ℓ : ℝ) + 1)) ≤ lam ∧ lam ≤ 1 ∧
      KmStepSupplyPaid (G := G) ℓ M ((kmIt ℓ + 1) * M) J C₀ lam

/-- **Conditional `r₃` bound with a `log log log` shape.** If `LogLogLogPaidStep C₀ c` holds with
`c > 0`, then `r₃(N) ≤ 12 N exp(-log 2 · (log N / B_N)^(1/6))`, where
`B_N = 5·10⁶⁰ (1 + log ((1 + log U_N)/c) + C₀)` and `U_N = log (4N+2) / log 2 + 1`. -/
theorem rothNumberNat_le_of_logLogLogPaidStep {C₀ : ℕ} {c : ℝ} (hc : 0 < c)
    (hstep : LogLogLogPaidStep C₀ c) (N : ℕ) (hN : 1 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log 2 * (log N / (5 * 10 ^ 60 *
      (1 + log ((1 + log (log (4 * N + 2) / log 2 + 1)) / c) + C₀))) ^ (1 / 6 : ℝ))) := by
  set U : ℝ := log (4 * N + 2) / log 2 + 1 with hU
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hU1 : 1 ≤ U := by
    have : 0 ≤ log (4 * (N : ℝ) + 2) / log 2 :=
      div_nonneg (log_nonneg (by linarith)) hl2.le
    rw [hU]; linarith
  have hlogU : 0 ≤ log U := log_nonneg hU1
  set lam₀ : ℝ := c / (1 + log U) with hlam₀
  have hlam₀0 : 0 < lam₀ := div_pos hc (by linarith)
  have e : log (1 / lam₀) = log ((1 + log U) / c) := by rw [hlam₀, one_div_div]
  rw [← e]
  refine rothNumberNat_le_of_paidStep_upTo hlam₀0 N hN fun G _ _ hinj ℓ hℓ => ?_
  obtain ⟨M, J, lam, hJ0, hMb, hJb, hlam, hlam1, hsup⟩ := hstep G hinj ℓ
  refine ⟨M, J, lam, hJ0, hMb, hJb, le_trans ?_ hlam, hlam1, hsup⟩
  have hu : (ℓ : ℝ) + 1 ≤ U := by
    have : (ℓ : ℝ) ≤ log (4 * N + 2) / log 2 := by
      rw [le_div_iff₀ hl2]; exact hℓ.le
    rw [hU]; linarith
  have hlu : log ((ℓ : ℝ) + 1) ≤ log U := log_le_log (by positivity) hu
  have hlu0 : 0 ≤ log ((ℓ : ℝ) + 1) :=
    log_nonneg (by have := (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ); linarith)
  rw [hlam₀]
  exact div_le_div_of_nonneg_left hc.le (by linarith) (by linarith)


/-- `rothNumberNat_le_of_card_bound`, needing the group bound only at the given `N`. -/
theorem rothNumberNat_le_of_card_bound_at {B : ℝ} (hB0 : 0 < B) (N : ℕ) (hN : 1 ≤ N)
    (hcard : ∀ (ℓ : ℕ) (A : Finset (ZMod (2 * N + 1))),
      ThreeAPFree (A : Set (ZMod (2 * N + 1))) →
      (1 / 2 : ℝ) ^ ℓ * Fintype.card (ZMod (2 * N + 1)) ≤ A.card →
      (2 * N + 1 : ℝ) < exp (B * ((ℓ : ℝ) + 1) ^ 6)) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log 2 * (log N / B) ^ (1 / 6 : ℝ))) := by
  rcases Nat.eq_zero_or_pos (rothNumberNat N) with h0 | hpos
  · rw [h0]; push_cast; positivity
  obtain ⟨A, hfree, hdens, -⟩ := Erdos142Lean.Bourgain.exists_zmod_data N
  have hM : (0 : ℝ) < 2 * N + 1 := by positivity
  have hNle : (rothNumberNat N : ℝ) ≤ N := by exact_mod_cast rothNumberNat_le N
  have hpR : (0 : ℝ) < rothNumberNat N := by exact_mod_cast hpos
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = rothNumberNat N / (2 * N + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  rw [← hδ] at hdens
  have hex : ∃ ℓ : ℕ, (1 / 2 : ℝ) ^ ℓ ≤ δ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ0 (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, hn.le⟩
  classical
  set ℓ := Nat.find hex with hℓdef
  have hℓ : (1 / 2 : ℝ) ^ ℓ ≤ δ := Nat.find_spec hex
  have hmin : δ < 2 * (1 / 2 : ℝ) ^ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | h0
    · rw [h0]
      have hδ1 : δ < 1 := by rw [hδ, div_lt_one hM]; linarith
      linarith
    · have := Nat.find_min hex (show ℓ - 1 < ℓ by omega)
      push Not at this
      have e : (1 / 2 : ℝ) ^ (ℓ - 1) = 2 * (1 / 2 : ℝ) ^ ℓ := by
        conv_rhs => rw [show ℓ = ℓ - 1 + 1 by omega, pow_succ]
        ring
      linarith
  have hd' : (1 / 2 : ℝ) ^ ℓ * Fintype.card (ZMod (2 * N + 1)) ≤ A.card :=
    le_trans (mul_le_mul_of_nonneg_right hℓ (Nat.cast_nonneg _)) hdens
  have key := hcard ℓ A hfree hd'
  set u : ℝ := (ℓ : ℝ) + 1 with hu
  have hu1 : (1 : ℝ) ≤ u := one_le_u ℓ
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : log N < B * u ^ 6 := by
    have h1 : log (2 * N + 1) < B * u ^ 6 := by
      rw [← exp_lt_exp, exp_log hM]; exact key
    exact lt_of_le_of_lt (log_le_log (by linarith) (by linarith)) h1
  have hx0 : 0 ≤ log N / B := div_nonneg (log_nonneg hNr) hB0.le
  have hxu : log N / B < u ^ 6 := by
    rw [div_lt_iff₀ hB0]; linarith
  have hroot : (log N / B) ^ (1 / 6 : ℝ) < u := by
    have h := rpow_lt_rpow hx0 hxu (by norm_num : (0 : ℝ) < 1 / 6)
    have e : (u ^ 6) ^ (1 / 6 : ℝ) = u := by
      rw [one_div]
      exact pow_rpow_inv_natCast (by linarith) (by norm_num)
    rwa [e] at h
  have hexp : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ exp (-(log 2 * (log N / B) ^ (1 / 6 : ℝ))) := by
    rw [show (1 / 2 : ℝ) ^ (ℓ + 1) = exp (-(log 2 * (ℓ + 1))) by
      rw [one_div, inv_pow, ← exp_log (by positivity : (0 : ℝ) < 2 ^ (ℓ + 1)), ← exp_neg,
        log_pow]; push_cast; ring_nf]
    refine exp_le_exp.2 (neg_le_neg ?_)
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    exact mul_le_mul_of_nonneg_left hroot.le hl2.le
  have hr : (rothNumberNat N : ℝ) = δ * (2 * N + 1) := by rw [hδ]; field_simp
  rw [hr]
  calc δ * (2 * N + 1) ≤ 2 * (1 / 2 : ℝ) ^ ℓ * (2 * N + 1) := by
        exact mul_le_mul_of_nonneg_right hmin.le hM.le
    _ = 4 * (2 * N + 1) * (1 / 2 : ℝ) ^ (ℓ + 1) := by rw [pow_succ]; ring
    _ ≤ 12 * N * exp (-(log 2 * (log N / B) ^ (1 / 6 : ℝ))) :=
        mul_le_mul (by linarith) hexp (by positivity) (by positivity)

/-- `widthK` is antitone in `λ₀`. -/
theorem widthK_anti {g C₀ lam lam' M₀ X₀ : ℝ} (hg : 0 < g) (hlam : 0 < lam) (hle : lam ≤ lam')
    (hM₀ : 0 ≤ M₀) : widthK g C₀ lam' M₀ X₀ ≤ widthK g C₀ lam M₀ X₀ := by
  have hL : 0 < log (1 + g) := log_pos (by linarith)
  have hlog : log (1 / lam') ≤ log (1 / lam) :=
    log_le_log (by have := hlam.trans_le hle; positivity)
      (one_div_le_one_div_of_le hlam hle)
  unfold widthK
  gcongr

/-- The width-vector KM step with `λ₀ = c / (1 + log (ℓ + 1))` in place of a constant. -/
def WidthLogKMStep (g C₀ c M₀ X₀ : ℝ) : Prop :=
  ∀ N ℓ : ℕ, WidthStepAt (ZMod (2 * N + 1)) ((1 / 2 : ℝ) ^ ℓ) g C₀ (c / (1 + log ((ℓ : ℝ) + 1)))
    (M₀ * ((ℓ : ℝ) + 1) ^ 4) (1 / (X₀ * ((ℓ : ℝ) + 1) ^ 4))
    (M₀ * ((ℓ : ℝ) + 1) ^ 4 * (1 + ((ℓ : ℝ) + 1) / log (1 + g))) (exp (4 * ((ℓ : ℝ) + 1)))

/-- **Conditional `r₃` bound with a `log log log` shape, through the width ledger.**
`WidthLogKMStep g C₀ c M₀ X₀ ⟹ r₃(N) ≤ 12 N exp(-log 2 · (log N / (K_N + 4))^(1/6))` with
`K_N = widthK g C₀ (c / (1 + log U_N)) M₀ X₀`, `U_N = log (4N+2)/log 2 + 1`. Since
`log (1/λ₀) = log ((1 + log U_N)/c) ≍ log log log N`, `K_N ≍ log log log N`. -/
theorem rothNumberNat_le_of_widthLogKMStep {g C₀ c M₀ X₀ : ℝ} (hg : 0 < g) (hc : 0 < c)
    (hc1 : c ≤ 1) (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hX₀ : 1 ≤ X₀)
    (H : WidthLogKMStep g C₀ c M₀ X₀) (N : ℕ) (hN : 1 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log 2 * (log N /
      (widthK g C₀ (c / (1 + log (log (4 * N + 2) / log 2 + 1))) M₀ X₀ + 4)) ^ (1 / 6 : ℝ))) := by
  set U : ℝ := log (4 * N + 2) / log 2 + 1 with hU
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hU1 : 1 ≤ U := by
    have : 0 ≤ log (4 * (N : ℝ) + 2) / log 2 :=
      div_nonneg (log_nonneg (by linarith)) hl2.le
    rw [hU]; linarith
  have hlogU : 0 ≤ log U := log_nonneg hU1
  set lamN : ℝ := c / (1 + log U) with hlamN
  have hlamN0 : 0 < lamN := div_pos hc (by linarith)
  have hlamN1 : lamN ≤ 1 := by
    rw [hlamN, div_le_one (by linarith)]; linarith
  have hL : 0 < log (1 + g) := log_pos (by linarith)
  set KN := widthK g C₀ lamN M₀ X₀ with hKN
  have hKN0 : 0 ≤ KN := by
    have ha : 0 ≤ log (1 / lamN) := log_nonneg (by rw [le_div_iff₀ hlamN0]; linarith)
    have hb : 0 ≤ log (11 * X₀) := log_nonneg (by linarith)
    rw [hKN]; unfold widthK; positivity
  refine rothNumberNat_le_of_card_bound_at (by linarith) N hN fun ℓ A hA hd => ?_
  set u : ℝ := (ℓ : ℝ) + 1 with hu
  have hu1 : (1 : ℝ) ≤ u := one_le_u ℓ
  have hu6 : u ≤ u ^ 6 := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  rcases lt_or_ge ((ℓ : ℝ) * log 2) (log (4 * N + 2)) with hℓ | hℓ
  · -- in range: the step applies with `λ(ℓ) ≥ λ_N`
    have hlu0 : 0 ≤ log u := log_nonneg hu1
    have hlu : log u ≤ log U := by
      refine log_le_log (by linarith) ?_
      have : (ℓ : ℝ) ≤ log (4 * N + 2) / log 2 := by rw [le_div_iff₀ hl2]; exact hℓ.le
      rw [hU, hu]; linarith
    set lamℓ : ℝ := c / (1 + log u) with hlamℓ
    have hlamℓ0 : 0 < lamℓ := div_pos hc (by linarith)
    have hlamℓ1 : lamℓ ≤ 1 := by rw [hlamℓ, div_le_one (by linarith)]; linarith
    have hNℓ : lamN ≤ lamℓ := div_le_div_of_nonneg_left hc.le (by linarith) (by linarith)
    have hα : (0 : ℝ) < (1 / 2) ^ ℓ := by positivity
    have hX0 : 0 < X₀ := by linarith
    have hδ : 0 < 1 / (X₀ * u ^ 4) := by positivity
    have hδ1 : 1 / (X₀ * u ^ 4) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : 1 ≤ u ^ 4 := one_le_pow₀ hu1
      nlinarith
    have hlogα : log (1 / (1 / 2 : ℝ) ^ ℓ) ≤ u := by
      rw [one_div_pow, one_div_one_div, log_pow]
      have := log_two_lt_d9
      have hl0 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
      nlinarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
    have hlogα0 : 0 ≤ log (1 / (1 / 2 : ℝ) ^ ℓ) := by
      rw [one_div_pow, one_div_one_div, log_pow]
      exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
    have hD : M₀ * u ^ 4 * (1 + log (1 / (1 / 2 : ℝ) ^ ℓ) / log (1 + g)) ≤
        M₀ * u ^ 4 * (1 + u / log (1 + g)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := div_le_div_of_nonneg_right hlogα hL.le
      linarith
    have hcard := card_lt_of_widthStepAt (H N ℓ) hα hg hlamℓ0 hlamℓ1 hC₀ hδ hδ1 (by positivity)
      hD A hA hd
    have hrate := widthRate_le (C₀ := C₀) (M₀ := M₀) ℓ hg hlamℓ0 hlamℓ1 hC₀ hM₀ hX₀
    have hmono : widthK g C₀ lamℓ M₀ X₀ ≤ KN := widthK_anti hg hlamN0 hNℓ hM₀
    have hR : widthRate (M₀ * u ^ 4 * (1 + u / log (1 + g))) (M₀ * u ^ 4) g C₀ lamℓ
        (1 / (X₀ * u ^ 4)) * log (1 / (1 / 2 : ℝ) ^ ℓ) ≤
        (KN * u ^ 5) * log (1 / (1 / 2 : ℝ) ^ ℓ) :=
      mul_le_mul_of_nonneg_right (hrate.trans
        (mul_le_mul_of_nonneg_right hmono (by positivity))) hlogα0
    have hfin := exp_bound_of_rate (K := KN) (c := KN * u ^ 5) (T := exp (4 * u)) ℓ
      (by positivity) le_rfl le_rfl
    rw [ZMod.card] at hcard
    push_cast at hcard
    calc (2 * N + 1 : ℝ) < _ := hcard
      _ ≤ exp (4 * u) * exp ((KN * u ^ 5) * log (1 / (1 / 2 : ℝ) ^ ℓ)) :=
          mul_le_mul (le_of_eq rfl) (exp_le_exp.2 hR) (exp_pos _).le (exp_pos _).le
      _ ≤ exp ((KN + 4) * u ^ 6) := hfin
  · -- out of range: `2N + 1 < 2^ℓ`, trivial
    have h2 : log (2 * (N : ℝ) + 1) < (ℓ : ℝ) * log 2 :=
      lt_of_lt_of_le (log_lt_log (by positivity) (by linarith)) hℓ
    have hl2' : log 2 < 1 := by have := log_two_lt_d9; linarith
    rw [← exp_lt_exp, exp_log (by positivity)] at h2
    refine h2.trans_le (exp_le_exp.2 ?_)
    have : (ℓ : ℝ) * log 2 ≤ u := by
      have := (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)
      nlinarith
    nlinarith

end Erdos142Lean.KelleyMeka
