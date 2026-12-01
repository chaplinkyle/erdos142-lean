/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.StepSupplyPow
import Erdos142Lean.KelleyMeka.Roth6

/-!
# Where the `log log` comes from, and a step that would remove it

The iteration bound `km_group_bound_of_supply` reads, after taking logarithms,
`log |G| < log (16 · 4^ℓ) + 2 D (K log (1/λ) + log (44 J))`, with `K = kmIt ℓ ≈ 2000 u`
steps, `D = (K + 1) M` total frequencies and per-step radius ratio `λ` (`u = ℓ + 1`).
With `M ≈ u⁴` the main term is `D K log(1/λ) ≈ u⁶ log(1/λ)`. The `1/6` step has
`λ = kmLamW7 … ≤ 1/u` (`kmLamSix_le`), so `log (1/λ) ≥ log u`: that factor `log u` is the
`log log N` in `rothNumberNat_le_km_6`.

* `km_card_lt_exp_of_const_supply`: a step whose radius ratio is bounded below by an
  **absolute constant** `λ₀` gives `|G| < exp(C (a+1)(1 + log(1/λ₀)) u^(a+2))`, with no `log u`.
* `LogLogFreeStep λ₀`: the precise missing hypothesis (the `1/6` step with `λ ≥ λ₀`).
* `rothNumberNat_le_of_logLogFreeStep`: under `LogLogFreeStep λ₀`,
  `r₃(N) ≤ 12 N exp(-log 2 · (log N / B)^(1/6))`, i.e. `N exp(-c (log N)^(1/6))`.
* `kmLamSix_le`: the radius ratio of the proved `1/6` step is at most `1/u`.
* `sum_log_inv_ge_of_sum_le`: narrowing coordinates by factors `κᵢ` with `∑ κᵢ ≤ ε`
  costs `∑ log (1/κᵢ) ≥ n log (n/ε)`, so per-frequency (weighted) radii cannot beat
  uniform narrowing under an additive regularity budget.

All results are conditional or diagnostic; none improves the unconditional exponent.
See `docs/LOGLOG.md`.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Bohr Erdos142Lean.Bourgain Real

section Group

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **No `log log` from a constant radius ratio.** A step with `M ≤ 10¹⁶ u^a` new
frequencies, `J ≤ 72002 (K+1) M` and radius ratio `λ ≥ λ₀ > 0` forces
`|G| < exp(10⁶⁰ (a+1) (1 + log (1/λ₀)) u^(a+2))`, `u = ℓ + 1`. -/
theorem km_card_lt_exp_of_const_supply (a ℓ M J : ℕ) (hJ0 : 0 < J) {lam lam₀ : ℝ}
    (hlam₀ : 0 < lam₀)
    (hM : (M : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ a)
    (hJ : (J : ℝ) ≤ 72002 * (((kmIt ℓ + 1) * M : ℕ) : ℝ))
    (hlam : lam₀ ≤ lam) (hlam1 : lam ≤ 1)
    (hsup : KmStepSupply (G := G) ℓ M ((kmIt ℓ + 1) * M) J lam)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) <
      exp (10 ^ 60 * ((a : ℝ) + 1) * (1 + log (1 / lam₀)) * ((ℓ : ℝ) + 1) ^ (a + 2)) := by
  have hu := one_le_u ℓ
  set u : ℝ := (ℓ : ℝ) + 1 with hudef
  set C : ℝ := 10 ^ 30 with hC
  set T : ℝ := C * u with hT
  have hC1 : (1 : ℝ) ≤ C := by rw [hC]; norm_num
  have hT1 : (10 ^ 30 : ℝ) ≤ T := by rw [hT]; nlinarith
  have hT0 : 0 < T := by linarith
  have hlam0 : 0 < lam := hlam₀.trans_le hlam
  have hG := km_group_bound_of_supply ℓ M J hJ0 hlam0 hlam1 hsup A hA hdens
  set K := kmIt ℓ with hKdef
  set D : ℕ := (K + 1) * M with hDdef
  set c : ℝ := 2001 * 10 ^ 16 with hc
  set L : ℝ := log (1 / lam₀) with hL
  have hlam₀1 : lam₀ ≤ 1 := hlam.trans hlam1
  have hL0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hlam₀]; linarith)
  clear_value c C
  have hK : ((K : ℕ) : ℝ) = 2000 * u := by rw [hKdef]; unfold kmIt; push_cast; ring
  have hD : (D : ℝ) ≤ c * u ^ (a + 1) := by
    have e : (D : ℝ) = (2000 * u + 1) * M := by rw [hDdef]; push_cast; rw [hK]
    rw [e]
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    calc (2000 * u + 1) * (M : ℝ) ≤ (2001 * u) * (10 ^ 16 * u ^ a) :=
          mul_le_mul (by linarith) hM hM0 (by positivity)
      _ = _ := by rw [hc, pow_succ]; ring
  have hCa : C ≤ C ^ (a + 1) := le_self_pow₀ hC1 (by omega)
  have hJT : 4 * (J : ℝ) * 11 ≤ T ^ (a + 1) := by
    have hJ' : (J : ℝ) ≤ 72002 * (c * u ^ (a + 1)) :=
      hJ.trans (mul_le_mul_of_nonneg_left hD (by norm_num))
    have e : T ^ (a + 1) = C ^ (a + 1) * u ^ (a + 1) := by rw [hT, mul_pow]
    rw [e]
    have hc' : 44 * 72002 * c ≤ C := by rw [hc, hC]; norm_num
    have hu0 : (0 : ℝ) ≤ u ^ (a + 1) := by positivity
    calc 4 * (J : ℝ) * 11 ≤ 44 * (72002 * (c * u ^ (a + 1))) := by linarith
      _ = (44 * 72002 * c) * u ^ (a + 1) := by ring
      _ ≤ C ^ (a + 1) * u ^ (a + 1) :=
          mul_le_mul_of_nonneg_right (hc'.trans hCa) hu0
  have hbase : lam₀ ^ K / T ^ (a + 1) ≤ lam ^ K / (4 * J) / 11 := by
    have hlK : lam₀ ^ K ≤ lam ^ K := pow_le_pow_left₀ hlam₀.le hlam K
    rw [div_div]
    calc lam₀ ^ K / T ^ (a + 1) ≤ lam ^ K / T ^ (a + 1) := by gcongr
      _ ≤ lam ^ K / (4 * J * 11) := by
          gcongr
  have hnum : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ T ^ (ℓ + 1) := by
    have e1 : ((1 / 2 : ℝ) ^ ℓ) ^ 2 * 4 ^ ℓ = 1 := by
      rw [← pow_mul, show (4 : ℝ) ^ ℓ = (2 ^ 2) ^ ℓ by norm_num, ← pow_mul, mul_comm ℓ 2,
        ← mul_pow]
      norm_num
    have e : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 = 16 * 4 ^ ℓ := by
      rw [div_eq_iff (by positivity)]; linear_combination (-16) * e1
    rw [e]
    have h4 : (4 : ℝ) ^ ℓ ≤ T ^ ℓ := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h16 : (16 : ℝ) ≤ T := by linarith
    calc 16 * (4 : ℝ) ^ ℓ ≤ T * T ^ ℓ := mul_le_mul h16 h4 (by positivity) hT0.le
      _ = T ^ (ℓ + 1) := by ring
  have hb0 : 0 < lam₀ ^ K / T ^ (a + 1) := by positivity
  have hcard : (Fintype.card G : ℝ) < T ^ (ℓ + 1) / (lam₀ ^ K / T ^ (a + 1)) ^ (2 * D) := by
    calc (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
          (lam ^ K / (4 * J) / 11) ^ (2 * D) := hG
      _ ≤ T ^ (ℓ + 1) / (lam₀ ^ K / T ^ (a + 1)) ^ (2 * D) := by gcongr
  have hY0 : 0 < T ^ (ℓ + 1) / (lam₀ ^ K / T ^ (a + 1)) ^ (2 * D) := by positivity
  have hlogY : log (T ^ (ℓ + 1) / (lam₀ ^ K / T ^ (a + 1)) ^ (2 * D)) =
      ((ℓ + 1 : ℕ) + ((a + 1 : ℕ) : ℝ) * (2 * D : ℕ)) * log T + ((K : ℝ) * (2 * D : ℕ)) * L := by
    have hlL : log lam₀ = -L := by rw [hL, one_div, log_inv, neg_neg]
    rw [log_div (by positivity) (by positivity), log_pow, log_pow, log_div (by positivity)
      (by positivity), log_pow, log_pow, hlL]
    push_cast; ring
  have hlogT : log T ≤ T := (log_le_sub_one_of_pos hT0).trans (by linarith)
  have hlogT0 : 0 ≤ log T := log_nonneg (by linarith)
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hbound : ((ℓ + 1 : ℕ) + ((a + 1 : ℕ) : ℝ) * (2 * D : ℕ)) * log T +
      ((K : ℝ) * (2 * D : ℕ)) * L ≤ 10 ^ 60 * ((a : ℝ) + 1) * (1 + L) * u ^ (a + 2) := by
    push_cast
    rw [hK, ← hudef]
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hua : u ^ 2 ≤ u ^ (a + 2) := pow_le_pow_right₀ hu (by omega)
    have hDu : (D : ℝ) * u ≤ c * u ^ (a + 2) := by
      calc (D : ℝ) * u ≤ c * u ^ (a + 1) * u := mul_le_mul_of_nonneg_right hD (by linarith)
        _ = c * u ^ (a + 2) := by rw [pow_succ u (a + 1)]; ring
    have hP : (0 : ℝ) ≤ u ^ (a + 2) := by positivity
    have h1 : (u + (a + 1) * (2 * D)) * log T ≤ (u + (a + 1) * (2 * D)) * T :=
      mul_le_mul_of_nonneg_left hlogT (by positivity)
    have e2 : (u + (a + 1) * (2 * D)) * T = C * u ^ 2 + 2 * C * (a + 1) * (D * u) := by
      rw [hT]; ring
    have h3 : 2000 * u * (2 * D) * L = 4000 * (D * u) * L := by ring
    have hcC : 2 * C * c ≤ 10 ^ 60 / 2 := by rw [hc, hC]; norm_num
    have hC' : C ≤ 10 ^ 60 / 2 := by rw [hC]; norm_num
    have h4c : 4000 * c ≤ 10 ^ 60 := by rw [hc]; norm_num
    have hc0 : 0 ≤ c := by rw [hc]; norm_num
    have hA1 : C * u ^ 2 ≤ 10 ^ 60 / 2 * ((a + 1) * u ^ (a + 2)) := by
      have : u ^ 2 ≤ (a + 1) * u ^ (a + 2) :=
        hua.trans (le_mul_of_one_le_left hP (by linarith))
      calc C * u ^ 2 ≤ 10 ^ 60 / 2 * u ^ 2 := mul_le_mul_of_nonneg_right hC' (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by norm_num)
    have hA2 : 2 * C * (a + 1) * (D * u) ≤ 10 ^ 60 / 2 * ((a + 1) * u ^ (a + 2)) := by
      have : 2 * C * (D * u) ≤ 10 ^ 60 / 2 * u ^ (a + 2) := by
        calc 2 * C * (D * u) ≤ 2 * C * (c * u ^ (a + 2)) :=
              mul_le_mul_of_nonneg_left hDu (by linarith)
          _ = (2 * C * c) * u ^ (a + 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcC hP
      have h' := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ a + 1)
      calc 2 * C * (a + 1) * (D * u) = (a + 1) * (2 * C * (D * u)) := by ring
        _ ≤ (a + 1) * (10 ^ 60 / 2 * u ^ (a + 2)) := h'
        _ = _ := by ring
    have hA3 : 4000 * (D * u) * L ≤ 10 ^ 60 * ((a + 1) * L * u ^ (a + 2)) := by
      have : 4000 * (D * u) ≤ 10 ^ 60 * u ^ (a + 2) := by
        calc 4000 * (D * u) ≤ 4000 * (c * u ^ (a + 2)) :=
              mul_le_mul_of_nonneg_left hDu (by norm_num)
          _ = (4000 * c) * u ^ (a + 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h4c hP
      have h' : 4000 * (D * u) * L ≤ 10 ^ 60 * u ^ (a + 2) * L :=
        mul_le_mul_of_nonneg_right this hL0
      have h'' : 10 ^ 60 * u ^ (a + 2) * L ≤ 10 ^ 60 * ((a + 1) * L * u ^ (a + 2)) := by
        have : 0 ≤ 10 ^ 60 * u ^ (a + 2) * L := mul_nonneg (mul_nonneg (by norm_num) hP) hL0
        calc 10 ^ 60 * u ^ (a + 2) * L ≤ (a + 1) * (10 ^ 60 * u ^ (a + 2) * L) :=
              le_mul_of_one_le_left this (by linarith)
          _ = _ := by ring
      linarith
    have e' : 10 ^ 60 * ((a : ℝ) + 1) * (1 + L) * u ^ (a + 2) =
        10 ^ 60 / 2 * ((a + 1) * u ^ (a + 2)) + 10 ^ 60 / 2 * ((a + 1) * u ^ (a + 2)) +
          10 ^ 60 * ((a + 1) * L * u ^ (a + 2)) := by ring
    rw [e']
    linarith [h1, e2, h3, hA1, hA2, hA3]
  calc (Fintype.card G : ℝ) < _ := hcard
    _ = exp (log (T ^ (ℓ + 1) / (lam₀ ^ K / T ^ (a + 1)) ^ (2 * D))) := (exp_log hY0).symm
    _ ≤ _ := by rw [hlogY]; exact exp_le_exp.2 hbound

end Group

/-- **The missing hypothesis.** A density-increment step (an instance of `KmStepSupply`) with
the rank and regularity budgets of the `1/6` proof (`M ≤ 10¹⁶ u⁴`, `J ≤ 72002 (K+1) M`), but with
radius ratio bounded below by the absolute constant `λ₀`, in every finite abelian group of odd
order. The proved step (`kmStepSupply_six`) meets every clause except `λ ≥ λ₀`; its ratio is
`≤ 1/u` (`kmLamSix_le`). -/
def LogLogFreeStep (lam₀ : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Function.Injective (fun x : G => x + x) →
    ∀ ℓ : ℕ, ∃ (M J : ℕ) (lam : ℝ), 0 < J ∧ (M : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ 4 ∧
      (J : ℝ) ≤ 72002 * (((kmIt ℓ + 1) * M : ℕ) : ℝ) ∧ lam₀ ≤ lam ∧ lam ≤ 1 ∧
      KmStepSupply (G := G) ℓ M ((kmIt ℓ + 1) * M) J lam

/-- **Conditional `r₃` bound with no `log log`.** If `LogLogFreeStep λ₀` holds for some
`λ₀ > 0`, then for `N ≥ 1`,
`r₃(N) ≤ 12 N exp(-log 2 · (log N / B)^(1/6))` with `B = 5·10⁶⁰ (1 + log (1/λ₀))`. -/
theorem rothNumberNat_le_of_logLogFreeStep {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hstep : LogLogFreeStep lam₀) (N : ℕ) (hN : 1 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 12 * N *
      exp (-(log 2 * (log N / (5 * 10 ^ 60 * (1 + log (1 / lam₀)))) ^ (1 / 6 : ℝ))) := by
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
  obtain ⟨M, J, lam, hJ0, hMb, hJb, hlam, hlam1, hsup⟩ := hstep (ZMod (2 * N + 1)) hinj ℓ
  have key := km_card_lt_exp_of_const_supply 4 ℓ M J hJ0 hlam₀ hMb hJb hlam hlam1 hsup A hfree hd'
  rw [ZMod.card] at key
  push_cast at key
  set L : ℝ := log (1 / lam₀) with hL
  set u : ℝ := (ℓ : ℝ) + 1 with hu
  set B : ℝ := 5 * 10 ^ 60 * (1 + L) with hB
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

/-- **The `log log` is born here.** The radius ratio of the proved `1/6` step is at most `1/u`:
it carries the regularity scale `1/J` with `J = kmJ6 ℓ ≥ 72000·D` (`D` = total number of
frequencies), so `log (1/λ) ≥ log u` and the iteration costs `D K log(1/λ) ≳ u⁶ log u`. -/
theorem kmLamSix_le (ℓ : ℕ) :
    kmLamW7 (kmR6 ℓ) ℓ (kmJ6 ℓ) (kmJ0P6 ℓ) ≤ 1 / ((ℓ : ℝ) + 1) := by
  have hM := kmM7_pos ℓ
  have hJn : ℓ + 1 ≤ kmJ6 ℓ := by
    unfold kmJ6 kmJh6 kmD7 kmIt
    nlinarith
  have hJ0n : 1 ≤ kmJ0P6 ℓ := kmJ0P6_pos ℓ
  have hJ : (ℓ : ℝ) + 1 ≤ kmJ6 ℓ := by exact_mod_cast hJn
  have hJ0 : (1 : ℝ) ≤ kmJ0P6 ℓ := by exact_mod_cast hJ0n
  have hMr : (1 : ℝ) ≤ kmM7 ℓ := by exact_mod_cast hM
  have hu : (1 : ℝ) ≤ (ℓ : ℝ) + 1 := one_le_u ℓ
  set J : ℝ := (kmJ6 ℓ : ℝ)
  set J₀ : ℝ := (kmJ0P6 ℓ : ℝ)
  have hJ1 : 1 ≤ J := hu.trans hJ
  have hr : kmR6 ℓ ≤ 1 := by
    unfold kmR6; rw [div_le_one (by positivity)]; nlinarith
  have hr0 : 0 ≤ kmR6 ℓ := by unfold kmR6; positivity
  unfold kmLamW7
  rw [show (kmKK7 ℓ : ℝ) = 12 by unfold kmKK7; norm_num]
  have hJ4 : J ≤ J ^ 4 := le_self_pow₀ hJ1 (by norm_num)
  have hden : (ℓ : ℝ) + 1 ≤ 65536 * J ^ 4 * 12 * J₀ := by
    have : J ^ 4 ≤ 65536 * J ^ 4 * 12 * J₀ := by
      have h0 : 0 ≤ J ^ 4 := by positivity
      nlinarith
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Weighted narrowing does not beat uniform narrowing.** If coordinates are narrowed by
factors `κᵢ > 0` with an additive regularity budget `∑ κᵢ ≤ ε`, the total cost in log-volume is
`∑ log (1/κᵢ) ≥ n log (n/ε)` (`n` coordinates), which is the cost of narrowing all by `ε/n`. -/
theorem sum_log_inv_ge_of_sum_le {ι : Type*} (s : Finset ι) (κ : ι → ℝ)
    (hκ : ∀ i ∈ s, 0 < κ i) {ε : ℝ} (hε : 0 < ε) (hsum : ∑ i ∈ s, κ i ≤ ε) :
    (s.card : ℝ) * log (s.card / ε) ≤ ∑ i ∈ s, log (1 / κ i) := by
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · rw [Finset.card_eq_zero.1 h0]; simp
  set n : ℝ := (s.card : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast hpos
  have key : ∀ i ∈ s, log (n / ε) - log (1 / κ i) ≤ n / ε * κ i - 1 := by
    intro i hi
    have hk := hκ i hi
    have e : log (n / ε) - log (1 / κ i) = log (n / ε * κ i) := by
      rw [log_mul (by positivity) hk.ne', one_div, log_inv]; ring
    rw [e]
    exact log_le_sub_one_of_pos (by positivity)
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    ← Finset.mul_sum, nsmul_eq_mul, nsmul_eq_mul, ← hn] at hs
  have h2 : n / ε * ∑ i ∈ s, κ i ≤ n / ε * ε := mul_le_mul_of_nonneg_left hsum (by positivity)
  have h3 : n / ε * ε = n := by field_simp
  linarith

end Erdos142Lean.KelleyMeka
