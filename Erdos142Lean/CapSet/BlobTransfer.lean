/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Blob fields: self-correlation, weak joint peaks and transfer (`docs/BIGJUMP_GENERAL.md` §31)

* `sum_mul_selfConv_ge`: for a kernel `β = k ∗ k̃`, `Σ_x a(x)(a ∗ β)(x) ≥ (Σa)²(Σk)²/|G|`.
  With `a = 1_A` and `ν = (1_A ∗ β)/mean`, this is `E_A ν ≥ 1`: the size-biased density of `A`
  at scale `λ` is at least its mean (the transference gain of §31 angle 6 is `≥ 1`).
* `exp_sum_sub_sq_le_prod`: `exp(Σ aᵢ − Σ aᵢ²) ≤ ∏ (1 + aᵢ)` for `aᵢ ≥ 0` (joint peaks with many
  weak terms, §31 angle 3).
* `le_or_le_of_mul_ge`: `m H ≥ 1 + c`, `0 ≤ c ≤ 1` ⇒ `m ≥ 1 + c/3` or `H ≥ 1 + c/3` (the
  flatten-and-transfer dichotomy, §31 angle 9).
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset

theorem sum_mul_selfConv_eq {G : Type*} [AddCommGroup G] [Fintype G] (a k : G → ℝ) :
    ∑ x, ∑ y, a x * a y * ∑ z, k (z - x) * k (z - y) =
      ∑ z, (∑ x, a x * k (z - x)) ^ 2 := by
  symm
  calc ∑ z, (∑ x, a x * k (z - x)) ^ 2
      = ∑ z, ∑ x, ∑ y, a x * k (z - x) * (a y * k (z - y)) := by
        refine sum_congr rfl fun z _ => ?_
        rw [sq, Finset.sum_mul_sum]
    _ = ∑ x, ∑ z, ∑ y, a x * k (z - x) * (a y * k (z - y)) := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ z, a x * k (z - x) * (a y * k (z - y)) :=
        sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun z _ => ?_
        ring

/-- **Size-biased self-correlation is at least the mean square.** -/
theorem sum_mul_selfConv_ge {G : Type*} [AddCommGroup G] [Fintype G] (a k : G → ℝ) :
    (∑ x, a x) ^ 2 * (∑ z, k z) ^ 2 ≤
      Fintype.card G * ∑ x, ∑ y, a x * a y * ∑ z, k (z - x) * k (z - y) := by
  rw [sum_mul_selfConv_eq]
  have hF : ∑ z, ∑ x, a x * k (z - x) = (∑ x, a x) * ∑ z, k z := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun z => rfl)
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset G))
    (f := fun z => ∑ x, a x * k (z - x))
  rw [hF, card_univ] at h
  calc (∑ x, a x) ^ 2 * (∑ z, k z) ^ 2 = ((∑ x, a x) * ∑ z, k z) ^ 2 := by ring
    _ ≤ _ := h

theorem div_one_add_le_log_one_add {a : ℝ} (ha : 0 ≤ a) : a / (1 + a) ≤ Real.log (1 + a) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 + a) (by linarith)
  have : a / (1 + a) = 1 - (1 + a)⁻¹ := by field_simp; ring
  rw [this]; exact h

/-- **Joint peaks with many weak terms.** `exp(Σ aᵢ − Σ aᵢ²) ≤ ∏ (1 + aᵢ)` for `aᵢ ≥ 0`. -/
theorem exp_sum_sub_sq_le_prod {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    Real.exp (∑ i ∈ s, a i - ∑ i ∈ s, a i ^ 2) ≤ ∏ i ∈ s, (1 + a i) := by
  rw [← Finset.sum_sub_distrib, Real.exp_sum]
  refine Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) fun i hi => ?_
  have h0 := ha i hi
  have h1 : a i - a i ^ 2 ≤ a i / (1 + a i) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (a i), mul_nonneg h0 (sq_nonneg (a i))]
  calc Real.exp (a i - a i ^ 2) ≤ Real.exp (Real.log (1 + a i)) :=
        Real.exp_le_exp.mpr (h1.trans (div_one_add_le_log_one_add h0))
    _ = 1 + a i := Real.exp_log (by linarith)

/-- **Transfer dichotomy.** A product gain `m H ≥ 1 + c` splits into one factor `≥ 1 + c/3`. -/
theorem le_or_le_of_mul_ge {m H c : ℝ} (hm : 0 < m) (hH : 0 < H) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h : 1 + c ≤ m * H) : 1 + c / 3 ≤ m ∨ 1 + c / 3 ≤ H := by
  by_contra hne
  simp only [not_or, not_le] at hne
  obtain ⟨h1, h2⟩ := hne
  have h3 : m * H < (1 + c / 3) * (1 + c / 3) := mul_lt_mul'' h1 h2 hm.le hH.le
  nlinarith

end Erdos142Lean.CapSet.BigJump
