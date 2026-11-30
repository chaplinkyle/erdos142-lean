/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.StepSupply

/-!
# The abstract iteration with rank growth `M ≲ u^a`

`km_card_lt_exp_pow_of_supply a` is the version of `km_card_lt_exp_5_of_supply` for any power
`a`: a density-increment step (`KmStepSupply`) with `M ≤ 10¹⁶ u^a` new frequencies, polynomial
`J` and radius ratio `λ ≥ T^(-44)` (with `u = ℓ + 1`, `T = 10³⁰ u`) gives
`|G| < exp(T^(a+2) log T)`, i.e. exponent `1/(a+2)` up to `log log`.

The `1/6` proof supplies such a step with `a = 4` (`kmStepSupply_six`). This is **conditional**
for `a < 4`; see `docs/ROUTE_TO_1_5.md` for the decomposition of `M` and the obstructions.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Bohr Erdos142Lean.Bourgain Real

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Conditional exponent `1/(a+2)`.** A step with `M ≤ 10¹⁶ u^a` new frequencies,
`J ≤ 72002 (K+1) M` and radius ratio `λ ≥ (10³⁰ u)^(-44)` forces `|G| < exp(T^(a+2) log T)`
with `u = ℓ + 1`, `T = 10³⁰ u`. -/
theorem km_card_lt_exp_pow_of_supply (a ℓ M J : ℕ) (hJ0 : 0 < J) {lam : ℝ}
    (hM : (M : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ a)
    (hJ : (J : ℝ) ≤ 72002 * (((kmIt ℓ + 1) * M : ℕ) : ℝ))
    (hlam : (1 / (10 ^ 30 * ((ℓ : ℝ) + 1))) ^ 44 ≤ lam) (hlam1 : lam ≤ 1)
    (hsup : KmStepSupply (G := G) ℓ M ((kmIt ℓ + 1) * M) J lam)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) <
      exp ((10 ^ 30 * ((ℓ : ℝ) + 1)) ^ (a + 2) * log (10 ^ 30 * ((ℓ : ℝ) + 1))) := by
  have hu := one_le_u ℓ
  set u : ℝ := (ℓ : ℝ) + 1 with hudef
  set C : ℝ := 10 ^ 30 with hC
  set T : ℝ := C * u with hT
  have hC1 : (1 : ℝ) ≤ C := by rw [hC]; norm_num
  have hT1 : (10 ^ 30 : ℝ) ≤ T := by rw [hT]; nlinarith
  have hT0 : 0 < T := by linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hG := km_group_bound_of_supply ℓ M J hJ0 hlam0 hlam1 hsup A hA hdens
  set K := kmIt ℓ with hKdef
  set D : ℕ := (K + 1) * M with hDdef
  set c : ℝ := 2001 * 10 ^ 16 with hc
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
  have hua : (1 : ℝ) ≤ u ^ (a + 1) := one_le_pow₀ hu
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
  have hbase : (1 / T) ^ (44 * K + (a + 1)) ≤ lam ^ K / (4 * J) / 11 := by
    have hlK : ((1 / T) ^ 44) ^ K ≤ lam ^ K := pow_le_pow_left₀ (by positivity) hlam K
    rw [div_div, le_div_iff₀ (by positivity)]
    calc (1 / T) ^ (44 * K + (a + 1)) * (4 * J * 11)
          ≤ (1 / T) ^ (44 * K + (a + 1)) * T ^ (a + 1) :=
          mul_le_mul_of_nonneg_left hJT (by positivity)
      _ = ((1 / T) ^ 44) ^ K := by
          rw [pow_add, ← pow_mul, mul_assoc, ← mul_pow, one_div_mul_cancel hT0.ne', one_pow,
            mul_one]
      _ ≤ lam ^ K := hlK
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
  set n : ℕ := (ℓ + 1) + (44 * K + (a + 1)) * (2 * D) with hn
  have hcard : (Fintype.card G : ℝ) < T ^ n := by
    calc (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
          (lam ^ K / (4 * J) / 11) ^ (2 * D) := hG
      _ ≤ T ^ (ℓ + 1) / ((1 / T) ^ (44 * K + (a + 1))) ^ (2 * D) := by
          gcongr
      _ = T ^ n := by
          rw [hn, ← pow_mul, one_div_pow, div_div_eq_mul_div, div_one, ← pow_add]
  have hnT : (n : ℝ) ≤ T ^ (a + 2) := by
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have e : (n : ℝ) = u + 176000 * ((D : ℝ) * u) + 2 * ((a : ℝ) + 1) * D := by
      rw [hn]; push_cast; rw [hK]; ring
    rw [e]
    have hu2 : u ^ (a + 1) ≤ u ^ (a + 2) := pow_le_pow_right₀ hu (by omega)
    have hDu : (D : ℝ) * u ≤ c * u ^ (a + 2) := by
      calc (D : ℝ) * u ≤ c * u ^ (a + 1) * u :=
            mul_le_mul_of_nonneg_right hD (by linarith)
        _ = c * u ^ (a + 2) := by rw [pow_succ u (a + 1)]; ring
    have hD2 : (D : ℝ) ≤ c * u ^ (a + 2) := hD.trans (mul_le_mul_of_nonneg_left hu2 (by positivity))
    have huu : u ≤ u ^ (a + 2) := le_self_pow₀ hu (by omega)
    have ha2 : ((a : ℝ) + 1) ≤ C ^ (a + 1) := by
      have h1 : ((a + 1 : ℕ) : ℝ) < 2 ^ (a + 1) := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ (a + 1) ≤ C ^ (a + 1) := pow_le_pow_left₀ (by norm_num) (by
        rw [hC]; norm_num) _
      push_cast at h1; linarith
    have hP : (0 : ℝ) ≤ u ^ (a + 2) := by positivity
    have eT : T ^ (a + 2) = C * C ^ (a + 1) * u ^ (a + 2) := by
      rw [hT, mul_pow, pow_succ C (a + 1)]; ring
    rw [eT]
    have hCa1 : (1 : ℝ) ≤ C ^ (a + 1) := one_le_pow₀ hC1
    have hcpos : (0 : ℝ) ≤ c := by rw [hc]; norm_num
    have hX : 2 * ((a : ℝ) + 1) * D ≤ 2 * C ^ (a + 1) * (c * u ^ (a + 2)) := by
      have := mul_le_mul ha2 hD2 hD0 (by positivity)
      calc 2 * ((a : ℝ) + 1) * D = 2 * (((a : ℝ) + 1) * D) := by ring
        _ ≤ 2 * (C ^ (a + 1) * (c * u ^ (a + 2))) := by linarith only [this]
        _ = _ := by ring
    have hB : (1 + 176000 * c + 2 * c) ≤ C := by rw [hc, hC]; norm_num
    have hsum : u + 176000 * ((D : ℝ) * u) + 2 * ((a : ℝ) + 1) * D ≤
        (1 + 176000 * c + 2 * c) * C ^ (a + 1) * u ^ (a + 2) := by
      have h1 : u ≤ C ^ (a + 1) * u ^ (a + 2) :=
        huu.trans (le_mul_of_one_le_left hP hCa1)
      have h2 : 176000 * ((D : ℝ) * u) ≤ 176000 * (c * u ^ (a + 2) * C ^ (a + 1)) := by
        have : c * u ^ (a + 2) ≤ c * u ^ (a + 2) * C ^ (a + 1) :=
          le_mul_of_one_le_right (by positivity) hCa1
        linarith only [this, hDu]
      have e : (1 + 176000 * c + 2 * c) * C ^ (a + 1) * u ^ (a + 2) =
          C ^ (a + 1) * u ^ (a + 2) + 176000 * (c * u ^ (a + 2) * C ^ (a + 1)) +
            2 * C ^ (a + 1) * (c * u ^ (a + 2)) := by ring
      rw [e]
      linarith only [h1, h2, hX]
    calc _ ≤ (1 + 176000 * c + 2 * c) * C ^ (a + 1) * u ^ (a + 2) := hsum
      _ ≤ C * C ^ (a + 1) * u ^ (a + 2) := by gcongr
  have hlogT : 0 ≤ log T := log_nonneg (by linarith)
  calc (Fintype.card G : ℝ) < T ^ n := hcard
    _ = exp (n * log T) := by rw [← log_pow, exp_log (by positivity)]
    _ ≤ exp (T ^ (a + 2) * log T) := exp_le_exp.2 (mul_le_mul_of_nonneg_right hnT hlogT)

end Erdos142Lean.KelleyMeka
