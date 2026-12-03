/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Dust and the 3AP deficit (`docs/BIGJUMP_GENERAL.md` §54)

Finite-sum skeleton of Path 4.

* `odd_pow_eq_posPart_sub_negPart`, `even_pow_eq_posPart_add_negPart`: sign splits of powers.
* `negPart_odd_moment_le`: if `Σ w X^q ≥ 0` (`q` odd) and `X ≤ b`, the negative part has
  `Σ w (X⁻)^q ≤ Σ w b^q` (spectral positivity in moment form).
* `coarse_even_moment_le`: with `Σ w = 1`, `X ≤ b` and `Σ w X^(2k+1) ≥ 0`,
  `Σ w X^(2k) ≤ 3 b^(2k)`. This is the coarse part of `h` in the dust case.
* `deficit_transfer`: `D ≤ |c + f|`, `|c| ≤ e` give `D − e ≤ |f|`.
* `sum_Ico_inv_sq_le`, `tail_sq_le`, `tail_sq_le_of_level`: the Chang-type level count
  `a_j ≤ K/(j+1)` (sorted) with `a_j ≤ t` gives `Σ a_j² ≤ 2Kt + t²`.
* `three_count_one_add`: on a finite group in which doubling is bijective, for `Σ ψ = 0`,
  `Σ_{x,h} φ(x)φ(x+h)φ(x+2h) = |G|² + c³ Σ_{x,h} ψ(x)ψ(x+h)ψ(x+2h)` with `φ = 1 + cψ`
  (R45: blob fields are count-neutral to second order in the global count).
-/

namespace Erdos142Lean.CapSet.DustNeutral

open Finset

/-- Odd powers split into positive minus negative part. -/
theorem odd_pow_eq_posPart_sub_negPart (x : ℝ) {q : ℕ} (hq : Odd q) :
    x ^ q = (max x 0) ^ q - (max (-x) 0) ^ q := by
  have hq0 : q ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hq)
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith), zero_pow hq0, sub_zero]
  · rw [max_eq_right hx, max_eq_left (by linarith), zero_pow hq0, zero_sub, hq.neg_pow, neg_neg]

/-- Even (nonzero) powers split into positive plus negative part. -/
theorem even_pow_eq_posPart_add_negPart (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    x ^ (2 * k) = (max x 0) ^ (2 * k) + (max (-x) 0) ^ (2 * k) := by
  have h0 : 2 * k ≠ 0 := by omega
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith), zero_pow h0, add_zero]
  · rw [max_eq_right hx, max_eq_left (by linarith), zero_pow h0, zero_add,
      (even_two_mul k).neg_pow]

theorem posPart_le {x b : ℝ} (hb : 0 ≤ b) (hx : x ≤ b) : max x 0 ≤ b := max_le hx hb

/-- Spectral positivity in moment form: a nonnegative odd moment and an upper bound `b`
bound the odd moment of the negative part. -/
theorem negPart_odd_moment_le {ι : Type*} (s : Finset ι) (w X : ι → ℝ) {b : ℝ} {q : ℕ}
    (hq : Odd q) (hw : ∀ i ∈ s, 0 ≤ w i) (hb : 0 ≤ b) (hX : ∀ i ∈ s, X i ≤ b)
    (hmom : 0 ≤ ∑ i ∈ s, w i * X i ^ q) :
    ∑ i ∈ s, w i * (max (-X i) 0) ^ q ≤ ∑ i ∈ s, w i * b ^ q := by
  have hsplit : ∑ i ∈ s, w i * X i ^ q =
      ∑ i ∈ s, w i * (max (X i) 0) ^ q - ∑ i ∈ s, w i * (max (-X i) 0) ^ q := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [odd_pow_eq_posPart_sub_negPart (X i) hq]; ring
  have hpos : ∑ i ∈ s, w i * (max (X i) 0) ^ q ≤ ∑ i ∈ s, w i * b ^ q := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
    exact pow_le_pow_left₀ (le_max_right _ _) (posPart_le hb (hX i hi)) q
  linarith

/-- `y^(2k) ≤ y^(2k+1)/b + b^(2k)` for `y ≥ 0`, `b > 0`. -/
theorem pow_le_div_add {y b : ℝ} (hy : 0 ≤ y) (hb : 0 < b) (k : ℕ) :
    y ^ (2 * k) ≤ y ^ (2 * k + 1) / b + b ^ (2 * k) := by
  have h1 : 0 ≤ y ^ (2 * k + 1) / b := div_nonneg (pow_nonneg hy _) hb.le
  have h2 : 0 ≤ b ^ (2 * k) := pow_nonneg hb.le _
  rcases le_total b y with hby | hyb
  · have : y ^ (2 * k) ≤ y ^ (2 * k + 1) / b := by
      rw [le_div_iff₀ hb, pow_succ]
      exact mul_le_mul_of_nonneg_left hby (pow_nonneg hy _)
    linarith
  · have : y ^ (2 * k) ≤ b ^ (2 * k) := pow_le_pow_left₀ hy hyb _
    linarith

/-- **Coarse part in the dust case.** For a probability weight `w`, `X ≤ b` (`b > 0`) and a
nonnegative `(2k+1)`-st moment, the `2k`-th moment is at most `3 b^(2k)`. -/
theorem coarse_even_moment_le {ι : Type*} (s : Finset ι) (w X : ι → ℝ) {b : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hb : 0 < b)
    (hX : ∀ i ∈ s, X i ≤ b) (hmom : 0 ≤ ∑ i ∈ s, w i * X i ^ (2 * k + 1)) :
    ∑ i ∈ s, w i * X i ^ (2 * k) ≤ 3 * b ^ (2 * k) := by
  have hodd : Odd (2 * k + 1) := odd_two_mul_add_one k
  have hneg := negPart_odd_moment_le s w X hodd hw hb.le hX hmom
  rw [← sum_mul, hw1, one_mul] at hneg
  have hneg2 : ∑ i ∈ s, w i * (max (-X i) 0) ^ (2 * k) ≤ 2 * b ^ (2 * k) := by
    calc ∑ i ∈ s, w i * (max (-X i) 0) ^ (2 * k)
        ≤ ∑ i ∈ s, w i * ((max (-X i) 0) ^ (2 * k + 1) / b + b ^ (2 * k)) := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
          exact pow_le_div_add (le_max_right _ _) hb k
      _ = (∑ i ∈ s, w i * (max (-X i) 0) ^ (2 * k + 1)) / b
            + (∑ i ∈ s, w i) * b ^ (2 * k) := by
          rw [sum_mul, sum_div, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          ring
      _ ≤ b ^ (2 * k + 1) / b + 1 * b ^ (2 * k) := by
          rw [hw1]
          gcongr
      _ = 2 * b ^ (2 * k) := by
          rw [pow_succ, mul_div_assoc, div_self hb.ne', mul_one]; ring
  have hpos2 : ∑ i ∈ s, w i * (max (X i) 0) ^ (2 * k) ≤ b ^ (2 * k) := by
    calc ∑ i ∈ s, w i * (max (X i) 0) ^ (2 * k) ≤ ∑ i ∈ s, w i * b ^ (2 * k) := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
          exact pow_le_pow_left₀ (le_max_right _ _) (posPart_le hb.le (hX i hi)) _
      _ = b ^ (2 * k) := by rw [← sum_mul, hw1, one_mul]
  have hsplit : ∑ i ∈ s, w i * X i ^ (2 * k) =
      ∑ i ∈ s, w i * (max (X i) 0) ^ (2 * k) + ∑ i ∈ s, w i * (max (-X i) 0) ^ (2 * k) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [even_pow_eq_posPart_add_negPart (X i) hk]; ring
  linarith

/-- **Deficit transfer.** If the deficit `D` is carried by `c + f` and the coarse part has
`|c| ≤ e`, the fine part carries `D − e`. -/
theorem deficit_transfer {c f D e : ℝ} (hD : D ≤ |c + f|) (hc : |c| ≤ e) : D - e ≤ |f| := by
  have := abs_add_le c f
  linarith

/-- Telescoping: `Σ_{m ≤ j < n} 1/(j+1)² ≤ 1/m − 1/n` for `1 ≤ m ≤ n`. -/
theorem sum_Ico_inv_sq_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ j ∈ Ico m n, 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / (n : ℝ) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [sum_Ico_succ_top hmn]
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hm hmn
    have hn0 : (0 : ℝ) < n := by linarith
    have key : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
      rw [div_sub_div _ _ hn0.ne' (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    push_cast
    linarith

/-- **Level-count tail bound.** If `a_j ≤ t` for `j < m` and `a_j ≤ K/(j+1)` for all `j`,
then `Σ_{j<n} a_j² ≤ m t² + K²/m`. -/
theorem tail_sq_le (a : ℕ → ℝ) {m n : ℕ} {t K : ℝ} (hm : 1 ≤ m) (ha : ∀ j, 0 ≤ a j)
    (ht : ∀ j < m, a j ≤ t) (hK : ∀ j, a j ≤ K / ((j : ℝ) + 1)) :
    ∑ j ∈ range n, a j ^ 2 ≤ m * t ^ 2 + K ^ 2 / m := by
  have ht0 : ∀ j < m, a j ^ 2 ≤ t ^ 2 := fun j hj =>
    pow_le_pow_left₀ (ha j) (ht j hj) 2
  have hK2 : ∀ j, a j ^ 2 ≤ K ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j
    have := pow_le_pow_left₀ (ha j) (hK j) 2
    rw [div_pow] at this
    rw [mul_one_div]; exact this
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rcases le_total n m with hnm | hmn
  · calc ∑ j ∈ range n, a j ^ 2 ≤ ∑ j ∈ range n, t ^ 2 :=
          sum_le_sum fun j hj => ht0 j (lt_of_lt_of_le (mem_range.1 hj) hnm)
      _ = n * t ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ m * t ^ 2 := by gcongr
      _ ≤ m * t ^ 2 + K ^ 2 / m := le_add_of_nonneg_right (by positivity)
  · rw [← sum_range_add_sum_Ico _ hmn]
    have h1 : ∑ j ∈ range m, a j ^ 2 ≤ m * t ^ 2 := by
      calc ∑ j ∈ range m, a j ^ 2 ≤ ∑ j ∈ range m, t ^ 2 :=
            sum_le_sum fun j hj => ht0 j (mem_range.1 hj)
        _ = m * t ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
    have h2 : ∑ j ∈ Ico m n, a j ^ 2 ≤ K ^ 2 / m := by
      calc ∑ j ∈ Ico m n, a j ^ 2 ≤ ∑ j ∈ Ico m n, K ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) :=
            sum_le_sum fun j _ => hK2 j
        _ = K ^ 2 * ∑ j ∈ Ico m n, 1 / ((j : ℝ) + 1) ^ 2 := by rw [mul_sum]
        _ ≤ K ^ 2 * (1 / (m : ℝ) - 1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le hm hmn) (by positivity)
        _ ≤ K ^ 2 * (1 / (m : ℝ)) := by
            gcongr
            have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
            linarith
        _ = K ^ 2 / m := by rw [mul_one_div]
    linarith

/-- With the level `m` chosen in `[K/t, K/t + 1]`: `Σ a_j² ≤ 2Kt + t²`. -/
theorem tail_sq_le_of_level (a : ℕ → ℝ) {m n : ℕ} {t K : ℝ} (hm : 1 ≤ m) (ht0 : 0 < t)
    (ha : ∀ j, 0 ≤ a j) (ht : ∀ j < m, a j ≤ t) (hK : ∀ j, a j ≤ K / ((j : ℝ) + 1))
    (hK0 : 0 ≤ K) (hlo : K / t ≤ m) (hhi : (m : ℝ) ≤ K / t + 1) :
    ∑ j ∈ range n, a j ^ 2 ≤ 2 * K * t + t ^ 2 := by
  have h := tail_sq_le a (n := n) hm ha ht hK
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : (m : ℝ) * t ^ 2 ≤ K * t + t ^ 2 := by
    have : (m : ℝ) * t ≤ K + t := by
      have := mul_le_mul_of_nonneg_right hhi ht0.le
      rwa [add_mul, div_mul_cancel₀ _ ht0.ne', one_mul] at this
    nlinarith
  have e2 : K ^ 2 / m ≤ K * t := by
    rw [div_le_iff₀ hm0]
    have : K ≤ m * t := by rwa [div_le_iff₀ ht0] at hlo
    nlinarith
  linarith

section Count

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem sum_shift (f : G → ℝ) (x : G) : ∑ h, f (x + h) = ∑ h, f h :=
  Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl

theorem sum_double_shift (f : G → ℝ) (hdbl : Function.Bijective fun h : G => h + h) (x : G) :
    ∑ h, f (x + (h + h)) = ∑ h, f h := by
  rw [← sum_shift f x]
  exact Fintype.sum_bijective _ hdbl _ _ fun _ => rfl

/-- **R45 as an identity.** On a finite group where doubling is bijective, if `Σ ψ = 0` then
the 3AP count of `φ = 1 + cψ` is `|G|² + c³ Λ(ψ)`: first- and second-order terms vanish. -/
theorem three_count_one_add (ψ : G → ℝ) (c : ℝ)
    (hdbl : Function.Bijective fun h : G => h + h) (hψ : ∑ x, ψ x = 0) :
    ∑ x, ∑ h, (1 + c * ψ x) * (1 + c * ψ (x + h)) * (1 + c * ψ (x + (h + h))) =
      (Fintype.card G : ℝ) ^ 2 + c ^ 3 * ∑ x, ∑ h, ψ x * ψ (x + h) * ψ (x + (h + h)) := by
  have s1 : ∀ x : G, ∑ h, ψ (x + h) = 0 := fun x => by rw [sum_shift, hψ]
  have s2 : ∀ x : G, ∑ h, ψ (x + (h + h)) = 0 := fun x => by
    rw [sum_double_shift ψ hdbl, hψ]
  have s3 : ∑ x, ∑ h, ψ (x + h) * ψ (x + (h + h)) = 0 := by
    rw [Finset.sum_comm]
    have : ∀ h : G, ∑ x, ψ (x + h) * ψ (x + (h + h)) = ∑ y, ψ y * ψ (y + h) := by
      intro h
      exact Fintype.sum_equiv (Equiv.addRight h) _ _ fun x => by
        simp only [Equiv.coe_addRight]; congr 2; abel
    simp_rw [this]
    rw [Finset.sum_comm]
    simp_rw [← mul_sum, s1, mul_zero, sum_const_zero]
  have t0 : ∑ _x : G, ∑ _h : G, (1 : ℝ) = (Fintype.card G : ℝ) ^ 2 := by
    simp [sum_const, card_univ, sq]
  have t1 : ∑ x : G, ∑ _h : G, ψ x = 0 := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum, hψ, mul_zero]
  have t2 : ∑ x : G, ∑ h, ψ (x + h) = 0 := by simp [s1]
  have t3 : ∑ x : G, ∑ h, ψ (x + (h + h)) = 0 := by simp [s2]
  have t4 : ∑ x : G, ∑ h, ψ x * ψ (x + h) = 0 := by
    simp_rw [← mul_sum, s1, mul_zero, sum_const_zero]
  have t5 : ∑ x : G, ∑ h, ψ x * ψ (x + (h + h)) = 0 := by
    simp_rw [← mul_sum, s2, mul_zero, sum_const_zero]
  have expand : ∀ x h : G,
      (1 + c * ψ x) * (1 + c * ψ (x + h)) * (1 + c * ψ (x + (h + h))) =
      1 + c * ψ x + c * ψ (x + h) + c * ψ (x + (h + h))
        + c ^ 2 * (ψ x * ψ (x + h)) + c ^ 2 * (ψ x * ψ (x + (h + h)))
        + c ^ 2 * (ψ (x + h) * ψ (x + (h + h)))
        + c ^ 3 * (ψ x * ψ (x + h) * ψ (x + (h + h))) := fun x h => by ring
  simp_rw [expand, sum_add_distrib, ← mul_sum]
  rw [t0, t1, t2, t3]
  simp only [s1, s2, s3, mul_zero, sum_const_zero]
  ring

end Count

end Erdos142Lean.CapSet.DustNeutral
