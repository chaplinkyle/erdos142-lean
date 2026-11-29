/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Smoothing

/-!
# From a set of `L²` almost periods to a dense translate

Let `g ≥ 0` and let every `y` in a nonempty set `B` be an `L²` almost period of `g`:
`∑ₓ (g x - g (x - y))² ≤ η²`. Then for any `A` some translate `z + B` satisfies
`∑_{x ∈ A} g x - η √|A| ≤ (∑ₓ g x) · |A ∩ (z + B)| / |B|` (`exists_dense_bohr_translate`).

Proof: `g` is `L²`-close to its average `μ_B ∗ g` (Jensen, `sum_sub_avgTR_le`), so by
Cauchy–Schwarz `∑_{A} μ_B ∗ g ≥ ∑_A g - η √|A|`; and `∑_A μ_B ∗ g = ∑_z g z |A ∩ (z + B)|/|B|`.

In the Kelley–Meka argument `B` is the Bohr set of almost periods from
`bohr_almostPeriods_L2`, `g` is (a normalisation of) `μ_A ∗ 1_C`, and a large correlation
`∑_A g` then forces `A` to be denser on a translate of the Bohr set: the density increment.

## Main results

* `Erdos142Lean.KelleyMeka.sum_avgTR_mem_eq`
* `Erdos142Lean.KelleyMeka.exists_dense_bohr_translate`
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `∑_{x ∈ A} (μ_B ∗ g)(x) = ∑_z g z |{a ∈ A : a - z ∈ B}| / |B|`. -/
lemma sum_avgTR_mem_eq (A B : Finset G) (g : G → ℝ) :
    ∑ x ∈ A, avgTR B g x = ∑ z, g z * (A.filter fun a => a - z ∈ B).card / B.card := by
  have h1 : ∀ x, ∑ b ∈ B, g (x - b) = ∑ z, if x - z ∈ B then g z else 0 := fun x => by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun b => x - b) (fun z => x - z) ?_ ?_ ?_ ?_ ?_
    · intro b hb; simp [hb]
    · intro z hz; simpa using hz
    · intro b _; simp
    · intro z _; simp
    · intro b _; rfl
  simp only [avgTR, h1]
  rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Dense translate from `L²` almost periods.** If `g ≥ 0` and every `y ∈ B` has
`∑ₓ (g x - g (x - y))² ≤ η²` (`η ≥ 0`), then for any `A` there is `z` with
`∑_{x ∈ A} g x - η √|A| ≤ (∑ₓ g x) · |{a ∈ A : a - z ∈ B}| / |B|`. -/
theorem exists_dense_bohr_translate (A B : Finset G) (hB : B.Nonempty) (g : G → ℝ)
    (hg : ∀ x, 0 ≤ g x) {η : ℝ} (hη : 0 ≤ η)
    (hper : ∀ y ∈ B, ∑ x, (g x - g (x - y)) ^ 2 ≤ η ^ 2) :
    ∃ z : G, ∑ x ∈ A, g x - η * √(A.card : ℝ) ≤
      (∑ x, g x) * ((A.filter fun a => a - z ∈ B).card / B.card) := by
  -- `g` is `L²`-close to `μ_B ∗ g`
  have hclose : ∑ x, |g x - avgTR B g x| ^ (2 : ℝ) ≤ η ^ 2 :=
    sum_sub_avgTR_le B hB g (by norm_num) fun y hy => by
      simpa [rpow_two, sq_abs] using hper y hy
  simp only [rpow_two, sq_abs] at hclose
  -- Cauchy–Schwarz on `A`
  have hcs : ∑ x ∈ A, (g x - avgTR B g x) ≤ η * √(A.card : ℝ) := by
    have h1 : (∑ x ∈ A, (g x - avgTR B g x)) ^ 2 ≤
        A.card * ∑ x ∈ A, (g x - avgTR B g x) ^ 2 := sq_sum_le_card_mul_sum_sq
    have h2 : ∑ x ∈ A, (g x - avgTR B g x) ^ 2 ≤ η ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        fun _ _ _ => sq_nonneg _).trans hclose
    have h3 : (∑ x ∈ A, (g x - avgTR B g x)) ^ 2 ≤ (η * √(A.card : ℝ)) ^ 2 := by
      rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)]
      nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
    exact abs_le_of_sq_le_sq' h3 (by positivity) |>.2
  -- pick the best translate
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image univ
    (fun z => ((A.filter fun a => a - z ∈ B).card : ℝ)) Finset.univ_nonempty
  refine ⟨z, ?_⟩
  have hB0 : (0 : ℝ) < B.card := Nat.cast_pos.2 hB.card_pos
  have hsum : ∑ x ∈ A, avgTR B g x ≤
      (∑ x, g x) * ((A.filter fun a => a - z ∈ B).card / B.card) := by
    rw [sum_avgTR_mem_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hz w (Finset.mem_univ w)) hB0.le) (hg w)
  have : ∑ x ∈ A, g x = ∑ x ∈ A, (g x - avgTR B g x) + ∑ x ∈ A, avgTR B g x := by
    rw [← Finset.sum_add_distrib]; simp
  linarith

end Erdos142Lean.KelleyMeka
