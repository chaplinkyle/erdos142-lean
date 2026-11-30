/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.GroupBound6
import Erdos142Lean.KelleyMeka.Polylog7

/-!
# Kelley–Meka with iterated sifting and radius control: `|G| < exp(T⁶ log T)`

With radius control (`km_group_bound_of6`) all the radius parameters are polynomial in
`u = ℓ + 1`: the Chang radius `r = 1/(1600 M)`, the width constant `κ₂ = 1/6400`, and
`J, J₀ = poly(u)`. So one step loses a radius factor `λ ≥ T^(-44)` (`T = 16384 u`), and
`log |G| ≲ D · K · log(1/λ) ≲ u⁵ · u · log u`.

## Main results

* `Erdos142Lean.KelleyMeka.km_group_bound_6`
* `Erdos142Lean.KelleyMeka.km_card_lt_exp_6`: `|G| < exp(T⁶ log T)` with `T = 16384(ℓ + 1)`.
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Bohr Erdos142Lean.Bourgain Real

/-- The Chang radius with radius control, `r = 1/(1600 M)`. -/
noncomputable def kmR6 (ℓ : ℕ) : ℝ := 1 / (1600 * kmM7 ℓ)

lemma kmR6_pos (ℓ : ℕ) : 0 < kmR6 ℓ := by
  have : (0 : ℝ) < kmM7 ℓ := by exact_mod_cast kmM7_pos ℓ
  unfold kmR6; positivity

lemma kmR6_le (ℓ : ℕ) : kmR6 ℓ ≤ 1 := by
  have hM : (1 : ℝ) ≤ kmM7 ℓ := by exact_mod_cast kmM7_pos ℓ
  unfold kmR6; rw [div_le_one (by positivity)]; linarith

/-- The widths are bounded by a constant: `4/6400 + M r = 1/800`. -/
lemma km_width6_le (ℓ : ℕ) : 4 * (1 / 6400 : ℝ) + kmM7 ℓ * kmR6 ℓ ≤ 1 / 800 := by
  have hM : (0 : ℝ) < kmM7 ℓ := by exact_mod_cast kmM7_pos ℓ
  have hr : (kmM7 ℓ : ℝ) * kmR6 ℓ = 1 / 1600 := by unfold kmR6; field_simp
  rw [hr]; norm_num

/-- `J₂ = 57600 D + 1`, so that `9 D ≤ J₂/6400`. -/
def kmJ26 (ℓ : ℕ) : ℕ := 57600 * kmD7 ℓ + 1

lemma kmJ26_spec (ℓ : ℕ) : 9 * (kmD7 ℓ : ℝ) ≤ 1 / 6400 * kmJ26 ℓ := by
  unfold kmJ26; push_cast; linarith

/-- `J₀ = 4 J₁ M J₂`. -/
def kmJ0P6 (ℓ : ℕ) : ℕ := 4 * kmJ17 ℓ * kmM7 ℓ * kmJ26 ℓ

lemma kmJ0P6_pos (ℓ : ℕ) : 0 < kmJ0P6 ℓ := by
  unfold kmJ0P6 kmJ17 kmJ26; have := kmM7_pos ℓ; positivity

/-- **The Kelley–Meka group bound with radius control**, explicit parameters. -/
theorem km_group_bound_6 {G : Type*} [AddCommGroup G] [Fintype G] (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
      ((kmLamW7 (kmR6 ℓ) ℓ (kmJ6 ℓ) (kmJ0P6 ℓ) ^ kmIt ℓ / (4 * kmJ6 ℓ)) / 11) ^
        (2 * kmD7 ℓ) := by
  classical
  exact km_group_bound_of6 ℓ hinj (kmJ0P6_pos ℓ) (changSupply_poly7 ℓ (by norm_num)
    (kmR6_pos ℓ).le (Nat.succ_pos _) (kmJ17_spec ℓ) (Nat.succ_pos _) (kmJ26_spec ℓ) le_rfl)
    (kmR6_pos ℓ) (kmR6_le ℓ) (by norm_num) (km_width6_le ℓ) A hA hdens

/-- `D ≤ 2001 · 10^16 u⁵`. -/
lemma kmD7_le_u5 (ℓ : ℕ) : (kmD7 ℓ : ℝ) ≤ 2001 * 10 ^ 16 * ((ℓ : ℝ) + 1) ^ 5 := by
  have hu := one_le_u ℓ
  calc (kmD7 ℓ : ℝ) ≤ 2001 * ((ℓ : ℝ) + 1) * kmM7 ℓ := kmD7_le_u ℓ
    _ ≤ 2001 * ((ℓ : ℝ) + 1) * (10 ^ 16 * ((ℓ : ℝ) + 1) ^ 4) := by
        gcongr; exact kmM7_le_u4 ℓ
    _ = _ := by ring

/-- `J = 2(36000 D + 1) ≤ 72002 D`. -/
lemma kmJ6_le (ℓ : ℕ) : (kmJ6 ℓ : ℝ) ≤ 72002 * kmD7 ℓ := by
  have hD1 : (1 : ℝ) ≤ kmD7 ℓ := by exact_mod_cast kmD7_pos ℓ
  unfold kmJ6 kmJh6; push_cast; linarith

lemma kmJ6_pos (ℓ : ℕ) : 0 < kmJ6 ℓ := by unfold kmJ6 kmJh6; omega

/-- `J₀ ≤ 4 · 37 · 57601 D² M`. -/
lemma kmJ0P6_le (ℓ : ℕ) :
    (kmJ0P6 ℓ : ℝ) ≤ 4 * 37 * 57601 * (kmD7 ℓ : ℝ) ^ 2 * kmM7 ℓ := by
  have hD1 : (1 : ℝ) ≤ kmD7 ℓ := by exact_mod_cast kmD7_pos ℓ
  have hM0 : (0 : ℝ) ≤ kmM7 ℓ := Nat.cast_nonneg _
  have h1 : (kmJ17 ℓ : ℝ) ≤ 37 * kmD7 ℓ := by unfold kmJ17; push_cast; linarith
  have h2 : (kmJ26 ℓ : ℝ) ≤ 57601 * kmD7 ℓ := by unfold kmJ26; push_cast; linarith
  unfold kmJ0P6; push_cast
  calc 4 * (kmJ17 ℓ : ℝ) * kmM7 ℓ * kmJ26 ℓ ≤ 4 * (37 * kmD7 ℓ) * kmM7 ℓ * (57601 * kmD7 ℓ) := by
        gcongr
    _ = _ := by ring

/-- The radius ratio of one step with radius control: `λ ≥ T^(-44)`, `T = 16384 u`. -/
lemma kmLam6_ge (ℓ : ℕ) :
    (1 / (16384 * ((ℓ : ℝ) + 1))) ^ 44 ≤ kmLamW7 (kmR6 ℓ) ℓ (kmJ6 ℓ) (kmJ0P6 ℓ) := by
  have hu := one_le_u ℓ
  set u : ℝ := (ℓ : ℝ) + 1 with hudef
  have hM0 : (0 : ℝ) < kmM7 ℓ := by exact_mod_cast kmM7_pos ℓ
  have hJ0 : (0 : ℝ) < kmJ6 ℓ := by exact_mod_cast kmJ6_pos ℓ
  have hJ00 : (0 : ℝ) < kmJ0P6 ℓ := by exact_mod_cast kmJ0P6_pos ℓ
  have hD0 : (0 : ℝ) ≤ kmD7 ℓ := Nat.cast_nonneg _
  have hkk : (kmKK7 ℓ : ℝ) = 12 := by unfold kmKK7; norm_num
  have hM := kmM7_le_u4 ℓ
  have hD := kmD7_le_u5 ℓ
  have hJ := kmJ6_le ℓ
  have hJ0' := kmJ0P6_le ℓ
  set X : ℝ := 2001 * 10 ^ 16 * u ^ 5 with hX
  set Y : ℝ := 10 ^ 16 * u ^ 4 with hY
  have hden : 1600 * (kmM7 ℓ : ℝ) * (65536 * (kmJ6 ℓ : ℝ) ^ 4 * kmKK7 ℓ * kmJ0P6 ℓ) ≤
      1600 * Y * (65536 * (72002 * X) ^ 4 * 12 * (4 * 37 * 57601 * X ^ 2 * Y)) := by
    rw [hkk]
    have e1 : (kmJ6 ℓ : ℝ) ≤ 72002 * X := hJ.trans (by gcongr)
    have e2 : (kmJ0P6 ℓ : ℝ) ≤ 4 * 37 * 57601 * X ^ 2 * Y := hJ0'.trans (by gcongr)
    gcongr
  have hpoly : 1600 * Y * (65536 * (72002 * X) ^ 4 * 12 * (4 * 37 * 57601 * X ^ 2 * Y)) ≤
      (16384 * u) ^ 44 := by
    rw [hX, hY]
    have e : (16384 * u) ^ 44 = 16384 ^ 44 * u ^ 44 := by ring
    have e2 : 1600 * (10 ^ 16 * u ^ 4) * (65536 * (72002 * (2001 * 10 ^ 16 * u ^ 5)) ^ 4 * 12 *
        (4 * 37 * 57601 * (2001 * 10 ^ 16 * u ^ 5) ^ 2 * (10 ^ 16 * u ^ 4))) =
        (1600 * 10 ^ 16 * 65536 * (72002 * (2001 * 10 ^ 16)) ^ 4 * 12 *
          (4 * 37 * 57601 * (2001 * 10 ^ 16) ^ 2 * 10 ^ 16)) * u ^ 38 := by ring
    rw [e, e2]
    have hu38 : u ^ 38 ≤ u ^ 44 := pow_le_pow_right₀ hu (by norm_num)
    have hc : (1600 * 10 ^ 16 * 65536 * (72002 * (2001 * 10 ^ 16)) ^ 4 * 12 *
        (4 * 37 * 57601 * (2001 * 10 ^ 16) ^ 2 * 10 ^ 16) : ℝ) ≤ 16384 ^ 44 := by norm_num
    calc _ ≤ (16384 : ℝ) ^ 44 * u ^ 38 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hu38 (by positivity)
  unfold kmLamW7 kmR6
  rw [div_div, one_div_pow]
  have hpos : 0 < 1600 * (kmM7 ℓ : ℝ) * (65536 * (kmJ6 ℓ : ℝ) ^ 4 * kmKK7 ℓ * kmJ0P6 ℓ) :=
    mul_pos (mul_pos (by norm_num) hM0)
      (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hJ0 4)) (by rw [hkk]; norm_num)) hJ00)
  exact one_div_le_one_div_of_le hpos (hden.trans hpoly)

/-- **Kelley–Meka with iterated sifting and radius control** (after Raghavan). If `G` has odd
order and contains a 3-AP-free set of density at least `2^(-ℓ)`, then `|G| < exp(T⁶ log T)`
with `T = 16384(ℓ + 1)`. -/
theorem km_card_lt_exp_6 {G : Type*} [AddCommGroup G] [Fintype G] (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) <
      exp ((16384 * ((ℓ : ℝ) + 1)) ^ 6 * log (16384 * ((ℓ : ℝ) + 1))) := by
  classical
  have hG := km_group_bound_6 ℓ hinj A hA hdens
  have hlam := kmLam6_ge ℓ
  have hu := one_le_u ℓ
  set u : ℝ := (ℓ : ℝ) + 1 with hudef
  set T : ℝ := 16384 * u with hT
  have hT1 : (16384 : ℝ) ≤ T := by rw [hT]; linarith
  have hT0 : 0 < T := by linarith
  set lam := kmLamW7 (kmR6 ℓ) ℓ (kmJ6 ℓ) (kmJ0P6 ℓ)
  set K := kmIt ℓ with hKdef
  set D := kmD7 ℓ with hDdef
  have hJ0 : (0 : ℝ) < kmJ6 ℓ := by exact_mod_cast kmJ6_pos ℓ
  -- `4 J · 11 ≤ T^7`
  have hJT : 4 * (kmJ6 ℓ : ℝ) * 11 ≤ T ^ 7 := by
    have h1 := kmJ6_le ℓ
    have h2 := kmD7_le_u5 ℓ
    have hJ' : (kmJ6 ℓ : ℝ) ≤ 72002 * (2001 * 10 ^ 16 * u ^ 5) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    have e : T ^ 7 = 16384 ^ 7 * u ^ 7 := by rw [hT]; ring
    have hu5 : u ^ 5 ≤ u ^ 7 := pow_le_pow_right₀ hu (by norm_num)
    rw [e]
    have hc : (44 * 72002 * 2001 * 10 ^ 16 : ℝ) ≤ 16384 ^ 7 := by norm_num
    have hu50 : (0 : ℝ) ≤ u ^ 5 := by positivity
    calc 4 * (kmJ6 ℓ : ℝ) * 11 ≤ 44 * (72002 * (2001 * 10 ^ 16 * u ^ 5)) := by linarith
      _ = (44 * 72002 * 2001 * 10 ^ 16) * u ^ 5 := by ring
      _ ≤ 16384 ^ 7 * u ^ 5 := mul_le_mul_of_nonneg_right hc hu50
      _ ≤ 16384 ^ 7 * u ^ 7 := mul_le_mul_of_nonneg_left hu5 (by norm_num)
  -- the base is at least `T^(-(44K + 7))`
  have hbase : (1 / T) ^ (44 * K + 7) ≤ lam ^ K / (4 * kmJ6 ℓ) / 11 := by
    have hlK : ((1 / T) ^ 44) ^ K ≤ lam ^ K := pow_le_pow_left₀ (by positivity) hlam K
    rw [div_div, le_div_iff₀ (by positivity)]
    calc (1 / T) ^ (44 * K + 7) * (4 * kmJ6 ℓ * 11) ≤ (1 / T) ^ (44 * K + 7) * T ^ 7 :=
          mul_le_mul_of_nonneg_left hJT (by positivity)
      _ = ((1 / T) ^ 44) ^ K := by
          rw [pow_add, ← pow_mul, mul_assoc, ← mul_pow, one_div_mul_cancel hT0.ne', one_pow,
            mul_one]
      _ ≤ lam ^ K := hlK
  have hpow : ((1 / T) ^ (44 * K + 7)) ^ (2 * D) ≤ (lam ^ K / (4 * kmJ6 ℓ) / 11) ^ (2 * D) :=
    pow_le_pow_left₀ (by positivity) hbase _
  -- the numerator is at most `T^(ℓ+1)`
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
  set n : ℕ := (ℓ + 1) + (44 * K + 7) * (2 * D) with hn
  have hcard : (Fintype.card G : ℝ) < T ^ n := by
    calc (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
          (lam ^ K / (4 * kmJ6 ℓ) / 11) ^ (2 * D) := hG
      _ ≤ T ^ (ℓ + 1) / ((1 / T) ^ (44 * K + 7)) ^ (2 * D) := by
          gcongr
      _ = T ^ n := by
          rw [hn, ← pow_mul, one_div_pow, div_div_eq_mul_div, div_one, ← pow_add]
  have hnT : (n : ℝ) ≤ T ^ 6 := by
    have hK : ((K : ℕ) : ℝ) = 2000 * u := by rw [hKdef]; unfold kmIt; push_cast; ring
    have hD := kmD7_le_u5 ℓ
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have e : (n : ℝ) = u + (44 * (2000 * u) + 7) * (2 * (D : ℝ)) := by
      rw [hn]; push_cast; rw [hK]
    rw [e]
    have hu5 : (D : ℝ) * u ≤ 2001 * 10 ^ 16 * u ^ 6 := by
      have := mul_le_mul_of_nonneg_right hD (by linarith : (0 : ℝ) ≤ u)
      calc (D : ℝ) * u ≤ 2001 * 10 ^ 16 * u ^ 5 * u := this
        _ = _ := by ring
    have hD5 : (D : ℝ) ≤ 2001 * 10 ^ 16 * u ^ 6 := by
      have : (D : ℝ) ≤ D * u := le_mul_of_one_le_right hD0 hu
      linarith
    have hu6 : u ≤ u ^ 6 := le_self_pow₀ hu (by norm_num)
    have e6 : T ^ 6 = 16384 ^ 6 * u ^ 6 := by rw [hT]; ring
    rw [e6]
    have key : u + (44 * (2000 * u) + 7) * (2 * (D : ℝ)) = u + 176000 * (D * u) + 14 * D := by
      ring
    rw [key, show (16384 : ℝ) ^ 6 = 19342813113834066795298816 by norm_num]
    linarith
  have hlogT : 0 ≤ log T := log_nonneg (by linarith)
  calc (Fintype.card G : ℝ) < T ^ n := hcard
    _ = exp (n * log T) := by rw [← log_pow, exp_log (by positivity)]
    _ ≤ exp (T ^ 6 * log T) := exp_le_exp.2 (mul_le_mul_of_nonneg_right hnT hlogT)

end Erdos142Lean.KelleyMeka
