/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Holder
import Erdos142Lean.KelleyMeka.Unbalancing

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
* `Erdos142Lean.KelleyMeka.exists_dense_translate_of_levelSet`: the same when a `(1 - δ)`
  fraction of `B` lies in the level set `{N/|A|² · (1_A ∘ 1_A) ≥ c}`, with `1 + ε = c (1 - δ)`.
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

/-- **Increment from a dense level set.** If at least a `(1 - δ)` fraction of `B` lies in the
level set `{z : N/|A|² · (1_A ∘ 1_A)(z) ≥ c}` (`c ≥ 0`), then some translate `y + B` with
`y ∈ A` meets `A` with relative density `≥ c (1 - δ) |A|/N`. In the Kelley–Meka argument `B` is
a translate of a Bohr set on which the level set with `c > 1` is dense. -/
theorem exists_dense_translate_of_levelSet (A B : Finset G) (hA : A.Nonempty) {c δ : ℝ}
    (hc : 0 ≤ c)
    (hS : (1 - δ) * B.card ≤ ((B.filter fun z =>
      c ≤ (Fintype.card G : ℝ) / (A.card : ℝ) ^ 2 * autocorrR (indR A) z).card : ℝ)) :
    ∃ y ∈ A, c * (1 - δ) * ((A.card : ℝ) / Fintype.card G) * B.card ≤
      (B.filter fun z => y + z ∈ A).card := by
  have h := exists_dense_translate A B hA (ε := c * (1 - δ) - 1) ?_
  · simpa using h
  have hnn : ∀ z, 0 ≤ (Fintype.card G : ℝ) / (A.card : ℝ) ^ 2 * autocorrR (indR A) z :=
    fun z => mul_nonneg (by positivity) (autocorrR_indR_mem A z).1
  calc (1 + (c * (1 - δ) - 1)) * B.card = c * ((1 - δ) * B.card) := by ring
    _ ≤ c * ((B.filter fun z =>
          c ≤ (Fintype.card G : ℝ) / (A.card : ℝ) ^ 2 * autocorrR (indR A) z).card : ℝ) :=
        mul_le_mul_of_nonneg_left hS hc
    _ = ∑ _z ∈ B.filter (fun z =>
          c ≤ (Fintype.card G : ℝ) / (A.card : ℝ) ^ 2 * autocorrR (indR A) z), c := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ z ∈ B.filter (fun z =>
          c ≤ (Fintype.card G : ℝ) / (A.card : ℝ) ^ 2 * autocorrR (indR A) z),
          (Fintype.card G : ℝ) / (A.card : ℝ) ^ 2 * autocorrR (indR A) z :=
        Finset.sum_le_sum fun z hz => (Finset.mem_filter.1 hz).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun z _ _ => hnn z

end Erdos142Lean.KelleyMeka
