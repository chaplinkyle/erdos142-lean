/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Relative step inequalities for `0 ≤ f ≤ ν` (`docs/BIGJUMP_GENERAL.md` §35)

* `sum_pow_le_of_le_majorant`: `0 ≤ f ≤ ν` ⇒ `Σ fⁿ ≤ Σ νⁿ` (all `L^n` moments are majorised).
* `sum_mul_le_of_le_majorant`: `0 ≤ f ≤ ν`, `0 ≤ F` ⇒ `Σ f F ≤ Σ ν F`: sampling from `f`
  is dominated by sampling from `ν` (relative Croot–Sisask moments).
* `sum_pow_four_le_sq_mul`: `|c i| ≤ m` ⇒ `Σ c⁴ ≤ m² Σ c²` (the `U²` excess of `ν` is at most
  `max‖ψ̂‖² · V`).
* `sum_sum_pow_eq` (weighted dependent random choice):
  `Σ_x (Σ_s w(s) g(s,x))^k = Σ_{p : Fin k → S} (∏ w(p i)) Σ_x ∏ g(p i, x)`.
* `sum_mul_sub_sq_eq`: `Σ w = 1` ⇒ `Σ w (F − m)² = Σ w F² − m²` with `m = Σ w F` (sampling
  variance under a probability weight such as `ν/Σν`).
* `exists_lt_of_lt_sum_mul`: a weighted average above `t` has a term above `t`.
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset

theorem sum_pow_le_of_le_majorant {ι : Type*} (s : Finset ι) {f ν : ι → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x) (n : ℕ) :
    ∑ x ∈ s, f x ^ n ≤ ∑ x ∈ s, ν x ^ n :=
  sum_le_sum fun x _ => pow_le_pow_left₀ (hf x) (hfν x) n

theorem sum_mul_le_of_le_majorant {ι : Type*} (s : Finset ι) {f ν F : ι → ℝ}
    (hfν : ∀ x, f x ≤ ν x) (hF : ∀ x, 0 ≤ F x) :
    ∑ x ∈ s, f x * F x ≤ ∑ x ∈ s, ν x * F x :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hfν x) (hF x)

theorem sum_pow_four_le_sq_mul {ι : Type*} (s : Finset ι) {c : ι → ℝ} {m : ℝ}
    (hc : ∀ i, |c i| ≤ m) :
    ∑ i ∈ s, c i ^ 4 ≤ m ^ 2 * ∑ i ∈ s, c i ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h1 : c i ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
  have h2 : 0 ≤ c i ^ 2 := sq_nonneg _
  calc c i ^ 4 = c i ^ 2 * c i ^ 2 := by ring
    _ ≤ m ^ 2 * c i ^ 2 := mul_le_mul_of_nonneg_right h1 h2

theorem sum_sum_pow_eq {S X : Type*} [Fintype S] [Fintype X] (w : S → ℝ) (g : S → X → ℝ)
    (k : ℕ) :
    ∑ x, (∑ s, w s * g s x) ^ k =
      ∑ p : Fin k → S, (∏ i, w (p i)) * ∑ x, ∏ i, g (p i) x := by
  have h1 : ∀ x, (∑ s, w s * g s x) ^ k = ∑ p : Fin k → S, ∏ i, (w (p i) * g (p i) x) := by
    intro x
    rw [sum_pow', Fintype.piFinset_univ]
  simp only [h1, prod_mul_distrib, mul_sum]
  exact sum_comm

theorem sum_mul_sub_sq_eq {ι : Type*} (s : Finset ι) (w F : ι → ℝ) (hw : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * (F i - ∑ j ∈ s, w j * F j) ^ 2 =
      ∑ i ∈ s, w i * F i ^ 2 - (∑ j ∈ s, w j * F j) ^ 2 := by
  set m := ∑ j ∈ s, w j * F j
  have h : ∀ i ∈ s, w i * (F i - m) ^ 2 = w i * F i ^ 2 - 2 * m * (w i * F i) + m ^ 2 * w i :=
    fun i _ => by ring
  rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hw]
  ring

theorem exists_lt_of_lt_sum_mul {ι : Type*} (s : Finset ι) {w a : ι → ℝ} {t : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1) (ht : t < ∑ i ∈ s, w i * a i) :
    ∃ i ∈ s, t < a i := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have : ∑ i ∈ s, w i * a i ≤ ∑ i ∈ s, w i * t :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hcon i hi) (hw0 i)
  rw [← sum_mul, hw, one_mul] at this
  linarith

end Erdos142Lean.CapSet.BigJump
