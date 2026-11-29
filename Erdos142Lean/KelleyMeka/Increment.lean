/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Holder

/-!
# Kelley–Meka, step 5 (last part): from correlation to a density increment

The Kelley–Meka iteration ends each round by showing that `μ_A ∘ μ_A` has average
`≥ 1 + ε` over a translate `B` of a Bohr set. That forces `A` to be denser by a factor
`1 + ε` on some translate of `B`, because
`∑_{z ∈ B} (1_A ∘ 1_A)(z) = ∑_{y ∈ A} |A ∩ (y + B)|`.

## Main results

* `Erdos142Lean.KelleyMeka.sum_autocorrR_eq`: the identity above.
* `Erdos142Lean.KelleyMeka.exists_dense_translate`: if
  `∑_{z ∈ B} (μ_A ∘ μ_A)(z) ≥ (1 + ε) |B|`, then some translate `y + B` has
  `|A ∩ (y + B)| ≥ (1 + ε) α |B|`.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `∑_{z ∈ B} (1_A ∘ 1_A)(z) = ∑_{y ∈ A} #{z ∈ B | y + z ∈ A}`, and
`#{z ∈ B | y + z ∈ A} = |A ∩ (y + B)|`. -/
theorem sum_autocorrR_eq (A B : Finset G) :
    ∑ z ∈ B, autocorrR (indR A) z = ∑ y ∈ A, ((B.filter fun z => y + z ∈ A).card : ℝ) := by
  simp only [autocorrR]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h : ∀ y, ∑ z ∈ B, indR A (y + z) = ((B.filter fun z => y + z ∈ A).card : ℝ) := by
    intro y
    simp only [indR]
    rw [Finset.sum_boole]
  simp_rw [h]
  simp only [indR, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **Density increment from correlation.** If `μ_A ∘ μ_A = (N/|A|²)(1_A ∘ 1_A)` has average
`≥ 1 + ε` over `B`, then for some `y ∈ A` the translate `y + B` has
`|A ∩ (y + B)| = #{z ∈ B | y + z ∈ A} ≥ (1 + ε) α |B|`, with `α = |A|/N`. -/
theorem exists_dense_translate (A B : Finset G) (hA : A.Nonempty) {ε : ℝ}
    (h : (1 + ε) * B.card ≤
      ∑ z ∈ B, (Fintype.card G : ℝ) / (A.card : ℝ) ^ 2 * autocorrR (indR A) z) :
    ∃ y ∈ A, (1 + ε) * ((A.card : ℝ) / Fintype.card G) * B.card ≤
      (B.filter fun z => y + z ∈ A).card := by
  by_contra hcon
  push Not at hcon
  have hN0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have ha0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [← Finset.mul_sum, sum_autocorrR_eq] at h
  have hlt := Finset.sum_lt_sum_of_nonempty hA hcon
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have h2 : (1 + ε) * B.card * (A.card : ℝ) ^ 2 ≤
      Fintype.card G * ∑ y ∈ A, ((B.filter fun z => y + z ∈ A).card : ℝ) := by
    set S := ∑ y ∈ A, ((B.filter fun z => y + z ∈ A).card : ℝ)
    have := mul_le_mul_of_nonneg_right h (sq_nonneg (A.card : ℝ))
    have e : (Fintype.card G : ℝ) / (A.card : ℝ) ^ 2 * S * (A.card : ℝ) ^ 2 =
        Fintype.card G * S := by field_simp
    linarith
  have h3 : (A.card : ℝ) * ((1 + ε) * ((A.card : ℝ) / Fintype.card G) * B.card) *
      Fintype.card G = (1 + ε) * B.card * (A.card : ℝ) ^ 2 := by
    field_simp
  nlinarith [mul_lt_mul_of_pos_right hlt hN0]

end Erdos142Lean.KelleyMeka
