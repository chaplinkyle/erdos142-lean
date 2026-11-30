/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Explicit parameters for the localised Kelley–Meka step

All parameters of `Erdos142Lean.KelleyMeka.localized_increment_step` as explicit functions of
a natural number `ℓ` with `2^(-ℓ) ≤ α` (so `ℓ ≈ log₂(1/α)`), with `ε = 1/4`, `ε' = 1/2`,
`ηₛ = 1/400`:

* `m = ℓ`, `k = 2ℓ + 5`, `p = 25((ℓ + 4)k + 2)` (unbalancing and sifting),
* `Q = (ℓ + 1)p + 5` (the Hölder exponent `q`), `kk = 5Q + 2` (smoothing iterations),
* `ε₁ = 1/(1600 kk)`, `n + 1 = 2(1600 kk)²(2 + 800 kk Q)` (Croot–Sisask samples),
* `M = 8(3 + (n + 1)Q)` (rank growth), `η = e^(-M/2)`, `κ₀ = η 400^(-Q)/8`,
  `r = 400^(-Q)/(4M)`.

The lemmas check every numeric hypothesis of the step, and that the total error is
`4ηₛ + E ≤ 1/50`.
-/

namespace Erdos142Lean.KelleyMeka

open Real

/-- `k = 2ℓ + 5`. -/
def kmK (ℓ : ℕ) : ℕ := 2 * ℓ + 5

/-- `p = 25(8k + 7)`. -/
def kmP (ℓ : ℕ) : ℕ := 25 * (8 * kmK ℓ + 7)

/-- `Q = (ℓ + 1)p + 5`. -/
def kmQ (ℓ : ℕ) : ℕ := (ℓ + 1) * kmP ℓ + 5

/-- `kk = 5Q + 2`. -/
def kmKK (ℓ : ℕ) : ℕ := 5 * kmQ ℓ + 2

/-- `b = 25 + 2 log₂(ℓ + 1)`, a logarithmic proxy with `800 kk ≤ 2^b` (`kmKK_le_two_pow`). -/
@[irreducible] def kmB (ℓ : ℕ) : ℕ := 25 + 2 * Nat.log 2 (ℓ + 1)

/-- The number of Croot–Sisask samples plus one, `2(1600 kk)²(2 + bQ)`. -/
def kmN (ℓ : ℕ) : ℕ := 2 * (1600 * kmKK ℓ) ^ 2 * (2 + kmB ℓ * kmQ ℓ)

/-- The rank growth `M = 8(3 + (n + 1)Q)`. -/
def kmM (ℓ : ℕ) : ℕ := 8 * (3 + kmN ℓ * kmQ ℓ)

/-- `η = e^(-M/2)`. -/
noncomputable def kmEta (ℓ : ℕ) : ℝ := exp (-((kmM ℓ : ℝ) / 2))

/-- `κ₀ = η 400^(-Q)/8`. -/
noncomputable def kmKappa0 (ℓ : ℕ) : ℝ := kmEta ℓ * (1 / 400 : ℝ) ^ kmQ ℓ / 8

/-- `r = 400^(-Q)/(4M)`. -/
noncomputable def kmR (ℓ : ℕ) : ℝ := (1 / 400 : ℝ) ^ kmQ ℓ / (4 * kmM ℓ)

/-- `ε₁ = 1/(1600 kk)`. -/
noncomputable def kmEps1 (ℓ : ℕ) : ℝ := 1 / (1600 * kmKK ℓ)

lemma kmK_odd (ℓ : ℕ) : Odd (kmK ℓ) := ⟨ℓ + 2, by unfold kmK; ring⟩

lemma kmK_ge (ℓ : ℕ) : 2 * ℓ + 2 ≤ kmK ℓ := by unfold kmK; omega

lemma kmK_pow_le (ℓ : ℕ) : (3 / 4 : ℝ) ^ kmK ℓ ≤ 1 / 4 := by
  calc (3 / 4 : ℝ) ^ kmK ℓ ≤ (3 / 4) ^ 5 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold kmK; omega)
    _ ≤ 1 / 4 := by norm_num

lemma kmQ_pos (ℓ : ℕ) : 0 < kmQ ℓ := by unfold kmQ; omega

lemma kmKK_pos (ℓ : ℕ) : 1 ≤ kmKK ℓ := by unfold kmKK; omega

lemma kmN_pos (ℓ : ℕ) : 1 ≤ kmN ℓ := by
  unfold kmN
  have h1 : 0 < (1600 * kmKK ℓ) ^ 2 := pow_pos (by have := kmKK_pos ℓ; omega) _
  exact Nat.mul_pos (Nat.mul_pos two_pos h1) (by omega)

lemma kmM_pos (ℓ : ℕ) : 0 < kmM ℓ := by unfold kmM; omega

/-- `kk ≤ 5902(ℓ + 1)²`. -/
lemma kmKK_le_nat (ℓ : ℕ) : kmKK ℓ ≤ 5902 * (ℓ + 1) ^ 2 := by
  unfold kmKK kmQ kmP kmK; nlinarith

/-- `800 kk ≤ 2^b`. -/
lemma kmKK_le_two_pow (ℓ : ℕ) : 800 * kmKK ℓ ≤ 2 ^ kmB ℓ := by
  have hu : ℓ + 1 ≤ 2 ^ (Nat.log 2 (ℓ + 1) + 1) := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hu2 : (ℓ + 1) ^ 2 ≤ (2 ^ (Nat.log 2 (ℓ + 1) + 1)) ^ 2 := Nat.pow_le_pow_left hu 2
  have e : 2 ^ kmB ℓ = 2 ^ 23 * (2 ^ (Nat.log 2 (ℓ + 1) + 1)) ^ 2 := by
    unfold kmB; rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [e]
  have := kmKK_le_nat ℓ
  nlinarith

/-- `(25 + 2m)² ≤ 625 · 2^m`. -/
lemma sq_le_pow_two (m : ℕ) : (25 + 2 * m) ^ 2 ≤ 625 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    calc (25 + 2 * (m + 1)) ^ 2 ≤ 2 * (25 + 2 * m) ^ 2 := by
          ring_nf; nlinarith [Nat.zero_le (m ^ 2)]
      _ ≤ 2 * (625 * 2 ^ m) := by omega
      _ = 625 * 2 ^ (m + 1) := by ring

/-- `b² ≤ 625(ℓ + 1)`: the proxy `b` is logarithmic in `ℓ`. -/
lemma kmB_sq_le (ℓ : ℕ) : kmB ℓ ^ 2 ≤ 625 * (ℓ + 1) := by
  have h := sq_le_pow_two (Nat.log 2 (ℓ + 1))
  have h2 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero ℓ)
  unfold kmB; nlinarith

/-- `2^j ≤ (35/34)^(25 j)`. -/
lemma two_pow_le_35_34 (j : ℕ) : (2 : ℝ) ^ j ≤ (35 / 34) ^ (25 * j) := by
  rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) j

/-- `2^j ≤ (34/33)^(25 j)`. -/
lemma two_pow_le_34_33 (j : ℕ) : (2 : ℝ) ^ j ≤ (34 / 33) ^ (25 * j) := by
  rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) j

/-- `2k ≤ p`. -/
lemma km_hkp (ℓ : ℕ) : 2 * kmK ℓ ≤ kmP ℓ := by unfold kmP; omega

/-- **Unbalancing condition** (for `unbalance_weighted_moment`, with `ε = 1/4`):
`64((1 + ε/4)^(2k) + 1)(1 + ε/4)^p ≤ (ε/2)^(2k)(1 + 3ε/8)^p`. -/
lemma km_hp (ℓ : ℕ) :
    64 * ((1 + (1 / 4 : ℝ) / 4) ^ (2 * kmK ℓ) + 1) * (1 + (1 / 4 : ℝ) / 4) ^ kmP ℓ ≤
      ((1 / 4 : ℝ) / 2) ^ (2 * kmK ℓ) * (1 + 3 * (1 / 4 : ℝ) / 8) ^ kmP ℓ := by
  set k := kmK ℓ
  set p := kmP ℓ
  have h1 : (1 + 3 * (1 / 4 : ℝ) / 8) ^ p = (35 / 34) ^ p * (1 + (1 / 4 : ℝ) / 4) ^ p := by
    rw [← mul_pow]; norm_num
  rw [h1]
  have hpos : 0 < (1 + (1 / 4 : ℝ) / 4) ^ p := by positivity
  suffices h : 64 * ((1 + (1 / 4 : ℝ) / 4) ^ (2 * k) + 1) ≤
      ((1 / 4 : ℝ) / 2) ^ (2 * k) * (35 / 34) ^ p by nlinarith
  have h2 : (1 + (1 / 4 : ℝ) / 4) ^ (2 * k) ≤ 2 ^ (2 * k) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h3 : (2 : ℝ) ^ (8 * k + 7) ≤ (35 / 34) ^ p := two_pow_le_35_34 (8 * k + 7)
  have h4 : ((1 / 4 : ℝ) / 2) ^ (2 * k) * 2 ^ (8 * k + 7) = 128 * 2 ^ (2 * k) := by
    have e : ((1 / 4 : ℝ) / 2) ^ (2 * k) * 2 ^ (3 * (2 * k)) = 1 := by
      rw [pow_mul 2 3, ← mul_pow]; norm_num
    rw [show 8 * k + 7 = 3 * (2 * k) + 2 * k + 7 by ring, pow_add, pow_add]
    linear_combination (2 ^ (2 * k) * 2 ^ 7 : ℝ) * e
  have h5 : (1 : ℝ) ≤ 2 ^ (2 * k) := one_le_pow₀ (by norm_num)
  have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ ((1 / 4 : ℝ) / 2) ^ (2 * k))
  nlinarith

/-- `(34/33)^p ≥ 401`. -/
lemma km_ratio_pow (ℓ : ℕ) : (401 : ℝ) ≤ (34 / 33) ^ kmP ℓ := by
  have h := two_pow_le_34_33 (8 * kmK ℓ + 7)
  have hk : 9 ≤ 8 * kmK ℓ + 7 := by unfold kmK; omega
  calc (401 : ℝ) ≤ 2 ^ 9 := by norm_num
    _ ≤ 2 ^ (8 * kmK ℓ + 7) := pow_le_pow_right₀ (by norm_num) hk
    _ ≤ _ := h

/-- **Sifting condition** with `ηₛ = 1/400`:
`(1 + ε/8)^p ≤ ηₛ((1 + ε/4)^p - (1 + ε/8)^p)`, and in fact
`400 (1 + ε/8)^p ≤ (1 + ε/4)^p - (1 + ε/8)^p`. -/
lemma km_hpar (ℓ : ℕ) :
    400 * (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ ≤
      (1 + (1 / 4 : ℝ) / 4) ^ kmP ℓ - (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ := by
  have h1 : (1 + (1 / 4 : ℝ) / 4) ^ kmP ℓ = (34 / 33) ^ kmP ℓ * (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ := by
    rw [← mul_pow]; norm_num
  rw [h1]
  have := km_ratio_pow ℓ
  have hpos : 0 < (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ := by positivity
  nlinarith

/-- The sifting condition in the form used by the step. -/
lemma km_hpar' (ℓ : ℕ) :
    (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ ≤
      1 / 400 * ((1 + (1 / 4 : ℝ) / 4) ^ kmP ℓ - (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ) := by
  have := km_hpar ℓ; linarith

/-- `(1 + ε/4)^p - (1 + ε/8)^p ≥ 400`. -/
lemma km_R_ge (ℓ : ℕ) : (400 : ℝ) ≤ (1 + (1 / 4 : ℝ) / 4) ^ kmP ℓ - (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ :=
  by
  have := km_hpar ℓ
  have : (1 : ℝ) ≤ (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ := one_le_pow₀ (by norm_num)
  linarith

/-- **The relevant size bound.** If `2^(-(ℓ+1)) ≤ α ≤ 1`, then with
`L = α^p((1 + ε/4)^p - (1 + ε/8)^p)` we have `24/L ≤ 2^Q`. -/
lemma km_L_bound (ℓ : ℕ) {α : ℝ} (hα : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ α) :
    24 / (α ^ kmP ℓ * ((1 + (1 / 4 : ℝ) / 4) ^ kmP ℓ - (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ)) ≤
      2 ^ kmQ ℓ := by
  have hR := km_R_ge ℓ
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα
  have hαp : ((1 / 2 : ℝ) ^ (ℓ + 1)) ^ kmP ℓ ≤ α ^ kmP ℓ := pow_le_pow_left₀ (by positivity) hα _
  have hL : 400 * ((1 / 2 : ℝ) ^ (ℓ + 1)) ^ kmP ℓ ≤
      α ^ kmP ℓ * ((1 + (1 / 4 : ℝ) / 4) ^ kmP ℓ - (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ) := by
    have : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ (ℓ + 1)) ^ kmP ℓ := by positivity
    nlinarith
  have hpos : (0 : ℝ) < 400 * ((1 / 2 : ℝ) ^ (ℓ + 1)) ^ kmP ℓ := by positivity
  calc 24 / (α ^ kmP ℓ * ((1 + (1 / 4 : ℝ) / 4) ^ kmP ℓ - (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ))
      ≤ 24 / (400 * ((1 / 2 : ℝ) ^ (ℓ + 1)) ^ kmP ℓ) := div_le_div_of_nonneg_left (by norm_num)
        hpos hL
    _ ≤ (2 ^ (ℓ + 1)) ^ kmP ℓ := by
        rw [div_le_iff₀ hpos, ← pow_mul, ← pow_mul]
        have : (2 : ℝ) ^ ((ℓ + 1) * kmP ℓ) * (1 / 2) ^ ((ℓ + 1) * kmP ℓ) = 1 := by
          rw [← mul_pow]; norm_num
        nlinarith
    _ ≤ 2 ^ kmQ ℓ := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by unfold kmQ; omega)


lemma kmEps1_pos (ℓ : ℕ) : 0 < kmEps1 ℓ := by
  unfold kmEps1; have := kmKK_pos ℓ; positivity

/-- **Croot–Sisask sample condition.** `4 e^(-(n+1)ε₁²/2) ≤ (2ε₁)^Q`. -/
lemma km_hsmall (ℓ : ℕ) :
    4 * exp (-((kmN ℓ : ℝ) * kmEps1 ℓ ^ 2 / 2)) ≤ (2 * kmEps1 ℓ) ^ (kmQ ℓ : ℝ) := by
  have hkk : (1 : ℝ) ≤ kmKK ℓ := by exact_mod_cast kmKK_pos ℓ
  set c : ℝ := 800 * kmKK ℓ with hc
  set b : ℝ := (kmB ℓ : ℝ) with hb
  have hc0 : 0 < c := by positivity
  have hcb : c ≤ exp b := by
    have h : c ≤ 2 ^ kmB ℓ := by rw [hc]; exact_mod_cast kmKK_le_two_pow ℓ
    refine h.trans ?_
    rw [hb, ← mul_one (kmB ℓ : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
  have he : (kmN ℓ : ℝ) * kmEps1 ℓ ^ 2 / 2 = 2 + b * kmQ ℓ := by
    unfold kmN kmEps1; push_cast; rw [hb]; field_simp
  have h2 : 2 * kmEps1 ℓ = 1 / c := by unfold kmEps1; rw [hc]; field_simp; norm_num
  rw [he, h2, rpow_natCast, one_div_pow, le_div_iff₀ (by positivity)]
  rw [neg_add, exp_add]
  have h3 : c ^ kmQ ℓ ≤ exp (b * kmQ ℓ) := by
    rw [mul_comm, exp_nat_mul]
    exact pow_le_pow_left₀ hc0.le hcb _
  have h4 : (4 : ℝ) ≤ exp 2 := by
    have := add_one_le_exp (1 : ℝ)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith
  have h5 : exp (-2) * exp 2 = 1 := by rw [← exp_add]; simp
  have h6 : exp (-(b * kmQ ℓ)) * exp (b * kmQ ℓ) = 1 := by rw [← exp_add]; simp
  have hp1 : 0 < exp (-2) := exp_pos _
  have hp2 : 0 < exp (-(b * kmQ ℓ)) := exp_pos _
  calc 4 * (exp (-2) * exp (-(b * kmQ ℓ))) * c ^ kmQ ℓ
      ≤ exp 2 * (exp (-2) * exp (-(b * kmQ ℓ))) * exp (b * kmQ ℓ) := by gcongr
    _ = (exp (-2) * exp 2) * (exp (-(b * kmQ ℓ)) * exp (b * kmQ ℓ)) := by ring
    _ = 1 := by rw [h5, h6, one_mul]

/-- **Rank condition.** If `0 < L` and `8/L ≤ 2^Q`, then `2 log(4(8/L)^(n+1)) < ε'² M`. -/
lemma km_hM (ℓ : ℕ) {L : ℝ} (hL : 0 < L) (h8 : 8 / L ≤ 2 ^ kmQ ℓ) :
    2 * log (4 * (8 / L) ^ kmN ℓ) < (1 / 2 : ℝ) ^ 2 * kmM ℓ := by
  have h8p : 0 < 8 / L := by positivity
  rw [log_mul (by norm_num) (by positivity), log_pow]
  have hl : log (8 / L) ≤ kmQ ℓ * log 2 := by
    rw [← log_pow]; exact log_le_log h8p h8
  have hl2 : log 2 < 1 := by have := log_two_lt_d9; linarith
  have hl4 : log 4 < 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith
  have hQ : (0 : ℝ) ≤ kmQ ℓ := Nat.cast_nonneg _
  have hN : (0 : ℝ) ≤ kmN ℓ := Nat.cast_nonneg _
  have h3 : (kmN ℓ : ℝ) * log (8 / L) ≤ kmN ℓ * kmQ ℓ := by
    have : (kmQ ℓ : ℝ) * log 2 ≤ kmQ ℓ := by nlinarith [log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
    nlinarith
  unfold kmM; push_cast
  nlinarith

/-- `(2^Q)^(1/Q) = 2`-type identity: `(c^Q)^(1/Q) = c` for `c ≥ 0`. -/
lemma pow_rpow_one_div {c : ℝ} (hc : 0 ≤ c) {Q : ℕ} (hQ : 0 < Q) :
    (c ^ Q) ^ ((1 : ℝ) / Q) = c := by
  rw [← rpow_natCast, ← rpow_mul hc]
  have : (Q : ℝ) * (1 / Q) = 1 := by field_simp
  rw [this, rpow_one]

/-- **The error is small.** If `0 < L` and `24/L ≤ 2^Q`, then
`4 kk ε₁ (24/L)^(1/Q) + (((2κ₀/η + M r)² + 4 ε'^(2kk)) (8/L))^(1/Q) ≤ 1/100`. -/
lemma km_E (ℓ : ℕ) {L : ℝ} (hL : 0 < L) (h24 : 24 / L ≤ 2 ^ kmQ ℓ) :
    4 * (kmKK ℓ : ℝ) * kmEps1 ℓ * (24 / L) ^ (1 / (kmQ ℓ : ℝ)) +
      (((2 * kmKappa0 ℓ / kmEta ℓ + kmM ℓ * kmR ℓ) ^ 2 + 4 * (1 / 2 : ℝ) ^ (2 * kmKK ℓ)) *
        (8 / L)) ^ (1 / (kmQ ℓ : ℝ)) ≤ 1 / 100 := by
  set Q := kmQ ℓ with hQdef
  have hQ : 0 < Q := kmQ_pos ℓ
  have hq0 : (0 : ℝ) < 1 / (Q : ℝ) := by positivity
  have hkk : (1 : ℝ) ≤ kmKK ℓ := by exact_mod_cast kmKK_pos ℓ
  have hM0 : (0 : ℝ) < kmM ℓ := by exact_mod_cast kmM_pos ℓ
  -- first term
  have hT1 : (24 / L) ^ (1 / (Q : ℝ)) ≤ 2 := by
    calc (24 / L) ^ (1 / (Q : ℝ)) ≤ ((2 : ℝ) ^ Q) ^ (1 / (Q : ℝ)) :=
          rpow_le_rpow (by positivity) h24 hq0.le
      _ = 2 := pow_rpow_one_div (by norm_num) hQ
  have hc1 : 4 * (kmKK ℓ : ℝ) * kmEps1 ℓ = 1 / 400 := by
    unfold kmEps1; field_simp; ring
  -- second term
  have hη : 2 * kmKappa0 ℓ / kmEta ℓ = (1 / 400 : ℝ) ^ Q / 4 := by
    unfold kmKappa0; have := exp_pos (-((kmM ℓ : ℝ) / 2)); unfold kmEta; field_simp; ring
  have hr : (kmM ℓ : ℝ) * kmR ℓ = (1 / 400 : ℝ) ^ Q / 4 := by unfold kmR; field_simp; rfl
  set u : ℝ := (1 / 400 : ℝ) ^ Q with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow : 4 * (1 / 2 : ℝ) ^ (2 * kmKK ℓ) ≤ u / 4 := by
    have e1 : 4 * (1 / 2 : ℝ) ^ (2 * kmKK ℓ) = (1 / 4) * (1 / 1024) ^ Q := by
      rw [show 2 * kmKK ℓ = 10 * Q + 4 by unfold kmKK; omega, pow_add, pow_mul]
      norm_num; ring
    rw [e1, hu]
    have : (1 / 1024 : ℝ) ^ Q ≤ (1 / 400) ^ Q := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    linarith
  have hX : (2 * kmKappa0 ℓ / kmEta ℓ + kmM ℓ * kmR ℓ) ^ 2 + 4 * (1 / 2 : ℝ) ^ (2 * kmKK ℓ) ≤
      u / 2 := by
    rw [hη, hr]; nlinarith
  have h8 : 8 / L ≤ 2 ^ Q := le_trans (div_le_div_of_nonneg_right (by norm_num) hL.le) h24
  have hX0 : 0 ≤ (2 * kmKappa0 ℓ / kmEta ℓ + kmM ℓ * kmR ℓ) ^ 2 +
      4 * (1 / 2 : ℝ) ^ (2 * kmKK ℓ) := by positivity
  have hT2 : (((2 * kmKappa0 ℓ / kmEta ℓ + kmM ℓ * kmR ℓ) ^ 2 + 4 * (1 / 2 : ℝ) ^ (2 * kmKK ℓ)) *
      (8 / L)) ^ (1 / (Q : ℝ)) ≤ 1 / 200 := by
    have hle : ((2 * kmKappa0 ℓ / kmEta ℓ + kmM ℓ * kmR ℓ) ^ 2 + 4 * (1 / 2 : ℝ) ^ (2 * kmKK ℓ)) *
        (8 / L) ≤ (1 / 200 : ℝ) ^ Q := by
      calc _ ≤ u / 2 * 2 ^ Q := mul_le_mul hX h8 (by positivity) (by positivity)
        _ ≤ u * 2 ^ Q := by nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) Q]
        _ = (1 / 200 : ℝ) ^ Q := by rw [hu, ← mul_pow]; norm_num
    calc _ ≤ ((1 / 200 : ℝ) ^ Q) ^ (1 / (Q : ℝ)) :=
          rpow_le_rpow (by positivity) hle hq0.le
      _ = 1 / 200 := pow_rpow_one_div (by norm_num) hQ
  rw [hc1]
  nlinarith

end Erdos142Lean.KelleyMeka
