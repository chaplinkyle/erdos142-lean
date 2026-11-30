/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Params

/-!
# Explicit parameters for the localised step with iterated sifting

Parameters of `Erdos142Lean.KelleyMeka.localized_increment_step_rg` as functions of `ℓ`
(`2^(-(ℓ+1)) ≤ α`), keeping `ε = 1/4`, `ε' = 1/2`, `ηₛ = 1/400`, `k`, `p` and `m` from
`Params`:

* `n' + 1 = 9` (iterated sifting exponent, `2^(-9) ≤ 1/400`), `J₀ = ℓ + 2` rounds;
* `Q₇ = Q + (9ℓ + 11)(ℓ + 2)`, so that `24/L' ≤ 2^Q₇` for `L' = L (α⁹/4)^J₀`;
* `kk₇ = 12` smoothing iterations (bounded, thanks to the relative error);
* `ε₁ = 1/(1600 kk₇)`, `n + 1 = (1600 kk₇)² Q₇`, `M₇ = 8(3 + (n + 1) Q₇) = O(u⁴)`.

`km_E_rg` checks that the density factor of `localized_increment_step_rg` is at least
`1 + 1/100`.
-/

namespace Erdos142Lean.KelleyMeka

open Real

/-- `kk₇ = 12`. -/
def kmKK7 (_ℓ : ℕ) : ℕ := 12

/-- `Q₇ = Q + (9ℓ + 11)(ℓ + 2)`. -/
def kmQ7 (ℓ : ℕ) : ℕ := kmQ ℓ + (9 * ℓ + 11) * (ℓ + 2)

/-- `n + 1 = (1600 kk₇)² Q₇`. -/
@[irreducible] def kmN7 (ℓ : ℕ) : ℕ := (1600 * kmKK7 ℓ) ^ 2 * kmQ7 ℓ

/-- `M₇ = 8(3 + (n + 1) Q₇)`. -/
def kmM7 (ℓ : ℕ) : ℕ := 8 * (3 + kmN7 ℓ * kmQ7 ℓ)

/-- `ε₁ = 1/(1600 kk₇)`. -/
noncomputable def kmEps17 (ℓ : ℕ) : ℝ := 1 / (1600 * kmKK7 ℓ)

lemma kmKK7_pos (ℓ : ℕ) : 1 ≤ kmKK7 ℓ := by unfold kmKK7; omega

lemma kmQ7_pos (ℓ : ℕ) : 0 < kmQ7 ℓ := by unfold kmQ7; have := kmQ_pos ℓ; omega

lemma kmN7_pos (ℓ : ℕ) : 1 ≤ kmN7 ℓ := by
  have := kmQ7_pos ℓ
  unfold kmN7 kmKK7; exact Nat.mul_pos (by norm_num) this

lemma kmM7_pos (ℓ : ℕ) : 0 < kmM7 ℓ := by unfold kmM7; omega

lemma kmEps17_pos (ℓ : ℕ) : 0 < kmEps17 ℓ := by unfold kmEps17 kmKK7; positivity

/-- **Croot–Sisask sample condition**: `Q₇ ≤ (n + 1) ε₁²`. -/
lemma km_hsample7 (ℓ : ℕ) : (kmQ7 ℓ : ℝ) ≤ kmN7 ℓ * kmEps17 ℓ ^ 2 := by
  unfold kmN7 kmEps17 kmKK7; push_cast; field_simp; apply le_of_eq; ring

/-- **Rank condition.** If `0 < L` and `8/L ≤ 2^Q₇`, then `2 log(4(8/L)^(n+1)) < ε'² M₇`. -/
lemma km_hM7 (ℓ : ℕ) {L : ℝ} (hL : 0 < L) (h8 : 8 / L ≤ 2 ^ kmQ7 ℓ) :
    2 * log (4 * (8 / L) ^ kmN7 ℓ) < (1 / 2 : ℝ) ^ 2 * kmM7 ℓ := by
  have h8p : 0 < 8 / L := by positivity
  rw [log_mul (by norm_num) (by positivity), log_pow]
  have hl : log (8 / L) ≤ kmQ7 ℓ * log 2 := by
    rw [← log_pow]; exact log_le_log h8p h8
  have hl2 : log 2 < 1 := by have := log_two_lt_d9; linarith
  have hl4 : log 4 < 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith
  have hQ : (0 : ℝ) ≤ kmQ7 ℓ := Nat.cast_nonneg _
  have hN : (0 : ℝ) ≤ kmN7 ℓ := Nat.cast_nonneg _
  have h3 : (kmN7 ℓ : ℝ) * log (8 / L) ≤ kmN7 ℓ * kmQ7 ℓ := by
    have : (kmQ7 ℓ : ℝ) * log 2 ≤ kmQ7 ℓ := by
      nlinarith [log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
    nlinarith
  unfold kmM7; push_cast
  nlinarith

/-- **The size bound after iterated sifting.** If `2^(-(ℓ+1)) ≤ α`, then
`24/(L (α⁹/4)^(ℓ+2)) ≤ 2^Q₇`. -/
lemma km_L7_bound (ℓ : ℕ) {α : ℝ} (hα : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ α) :
    24 / (α ^ kmP ℓ * ((1 + (1 / 4 : ℝ) / 4) ^ kmP ℓ - (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ) *
      (α ^ (8 + 1) / 4) ^ (ℓ + 2)) ≤ 2 ^ kmQ7 ℓ := by
  set L := α ^ kmP ℓ * ((1 + (1 / 4 : ℝ) / 4) ^ kmP ℓ - (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ)
  have hL := km_L_bound ℓ hα
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα
  have hL0 : 0 < L := by
    have := km_R_ge ℓ
    exact mul_pos (pow_pos hα0 _) (by linarith)
  -- `(α⁹/4)^(ℓ+2) ≥ 2^(-(9ℓ+11)(ℓ+2))`
  have hb : ((1 / 2 : ℝ) ^ (9 * ℓ + 11)) ^ (ℓ + 2) ≤ (α ^ (8 + 1) / 4) ^ (ℓ + 2) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h9 : ((1 / 2 : ℝ) ^ (ℓ + 1)) ^ 9 ≤ α ^ 9 := pow_le_pow_left₀ (by positivity) hα 9
    have e : (1 / 2 : ℝ) ^ (9 * ℓ + 11) = ((1 / 2 : ℝ) ^ (ℓ + 1)) ^ 9 / 4 := by
      rw [← pow_mul, show 9 * ℓ + 11 = (ℓ + 1) * 9 + 2 by ring, pow_add]; ring
    rw [e]; norm_num; linarith
  have hb0 : (0 : ℝ) < ((1 / 2 : ℝ) ^ (9 * ℓ + 11)) ^ (ℓ + 2) := by positivity
  have hinv : ((2 : ℝ) ^ (9 * ℓ + 11)) ^ (ℓ + 2) * ((1 / 2 : ℝ) ^ (9 * ℓ + 11)) ^ (ℓ + 2) =
      1 := by
    rw [← mul_pow, ← mul_pow]; norm_num
  calc 24 / (L * (α ^ (8 + 1) / 4) ^ (ℓ + 2))
      ≤ 24 / (L * ((1 / 2 : ℝ) ^ (9 * ℓ + 11)) ^ (ℓ + 2)) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos hL0 hb0)
          (mul_le_mul_of_nonneg_left hb hL0.le)
    _ = 24 / L * ((2 : ℝ) ^ (9 * ℓ + 11)) ^ (ℓ + 2) := by
        field_simp
        linarith [hinv]
    _ ≤ 2 ^ kmQ ℓ * ((2 : ℝ) ^ (9 * ℓ + 11)) ^ (ℓ + 2) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
    _ = 2 ^ kmQ7 ℓ := by
        rw [show kmQ7 ℓ = kmQ ℓ + (9 * ℓ + 11) * (ℓ + 2) from rfl, pow_add (2 : ℝ) (kmQ ℓ),
          pow_mul]

/-- **The error is small.** If `2^(-(ℓ+1)) ≤ α`, `0 < L'`, `24/L' ≤ 2^Q₇` and
`0 ≤ w ≤ 2^(-(ℓ+1))/400`, then the density factor of `localized_increment_step_rg` is at least
`1 + 1/100`. -/
lemma km_E_rg (ℓ : ℕ) {L w : ℝ} (hL : 0 < L)
    (h24 : 24 / L ≤ 2 ^ kmQ7 ℓ) (hw0 : 0 ≤ w) (hw : w ≤ (1 / 2 : ℝ) ^ (ℓ + 1) / 400) :
    1 + 1 / 100 ≤ (1 + 1 / 4 / 8) * (1 - 4 * (1 / 400) -
      2 * (kmKK7 ℓ : ℝ) * kmEps17 ℓ * (24 / L) ^ (1 / (kmQ7 ℓ : ℝ)) -
      4 * √(w ^ 2 + 4 * (1 / 2 : ℝ) ^ (2 * kmKK7 ℓ))) := by
  set Q := kmQ7 ℓ with hQdef
  have hQ : 0 < Q := kmQ7_pos ℓ
  have hq0 : (0 : ℝ) < 1 / (Q : ℝ) := by positivity
  have hT1 : (24 / L) ^ (1 / (Q : ℝ)) ≤ 2 := by
    calc (24 / L) ^ (1 / (Q : ℝ)) ≤ ((2 : ℝ) ^ Q) ^ (1 / (Q : ℝ)) :=
          rpow_le_rpow (by positivity) h24 hq0.le
      _ = 2 := pow_rpow_one_div (by norm_num) hQ
  have hc1 : 2 * (kmKK7 ℓ : ℝ) * kmEps17 ℓ = 1 / 800 := by
    unfold kmEps17 kmKK7; norm_num
  have hw1 : w ≤ 1 / 800 := by
    have : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ 1 / 2 := by
      rw [pow_succ]; have : (1 / 2 : ℝ) ^ ℓ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    linarith
  have hsq : √(w ^ 2 + 4 * (1 / 2 : ℝ) ^ (2 * kmKK7 ℓ)) ≤ w + 1 / 2048 := by
    rw [Real.sqrt_le_left (by positivity)]
    unfold kmKK7; norm_num; nlinarith
  rw [hc1]
  have h0 : 0 ≤ (24 / L) ^ (1 / (Q : ℝ)) := by positivity
  nlinarith

end Erdos142Lean.KelleyMeka
