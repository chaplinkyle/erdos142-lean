/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Smoothing
import Erdos142Lean.KelleyMeka.BohrAlmostPeriods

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
* `Erdos142Lean.KelleyMeka.exists_dense_bohr_translate_Lp`: the `L^p` version (Hölder).
* `Erdos142Lean.KelleyMeka.exists_dense_lowRank_bohr_translate`: the combination with
  `bohr_almostPeriods_L2`, a dense translate of a Bohr set of logarithmic rank.
* `Erdos142Lean.KelleyMeka.exists_dense_lowRank_bohr_translate_Lp`: the same in `L^p`.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr
open scoped Pointwise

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

/-- **Dense translate of a low-rank Bohr set.** For `0 ≤ f ≤ 1`, nonempty `A`, any `C`, and
parameters as in `bohr_almostPeriods_L2`, there are `T` with `|A|^(n+1) ≤ 2 |A - A|^n |T|`, `Λ`
with `ε'² |Λ| ≤ 2 log (N/|T|)` and `z` such that, with `B = B(Λ, ρ/(|Λ|+1))` and
`E = 4kε√(3N) + √((ρ² + 4ε'^(2k)) N)`,
`∑_{x ∈ C} (μ_A ∗ f)(x) - E √|C| ≤ (∑ₓ (μ_A ∗ f)(x)) · |C ∩ (z + B)| / |B|`. -/
theorem exists_dense_lowRank_bohr_translate (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (C : Finset G) (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hsmall : 4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ (2 * ε) ^ (2 : ℝ))
    {ε' ρ : ℝ} (hε' : 0 < ε') (hρ : 0 ≤ ρ) (k : ℕ) :
    ∃ T : Finset G, (A.card : ℝ) ^ (n + 1) ≤ 2 * ((A - A).card : ℝ) ^ n * T.card ∧
      ∃ Λ : Finset (AddChar G ℂ), ε' ^ 2 * Λ.card ≤ 2 * log (Fintype.card G / T.card) ∧
        ∃ z : G, ∑ x ∈ C, avgConv A f x -
            (2 * (k * ((3 * Fintype.card G) ^ (1 / 2 : ℝ) * (2 * ε))) +
              ((ρ ^ 2 + 4 * ε' ^ (2 * k)) * Fintype.card G) ^ (1 / 2 : ℝ)) *
              √(C.card : ℝ) ≤
          (∑ x, avgConv A f x) * ((C.filter fun a => a - z ∈ bohr Λ (ρ / (Λ.card + 1))).card /
            (bohr Λ (ρ / (Λ.card + 1))).card) := by
  obtain ⟨T, hT1, Λ, hcard, hper⟩ := bohr_almostPeriods_L2 A hA f hf n hε hsmall hε' hρ k
  refine ⟨T, hT1, Λ, hcard, ?_⟩
  set E := 2 * (k * ((3 * Fintype.card G) ^ (1 / 2 : ℝ) * (2 * ε))) +
    ((ρ ^ 2 + 4 * ε' ^ (2 * k)) * Fintype.card G) ^ (1 / 2 : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  have hB : (bohr Λ (ρ / (Λ.card + 1))).Nonempty := ⟨0, zero_mem_bohr Λ (by positivity)⟩
  refine exists_dense_bohr_translate C _ hB (avgConv A f)
    (fun x => (avgConv_mem A hA f hf x).1) hE0 fun y hy => ?_
  have h := hper y hy
  set S := ∑ x, |avgConv A f x - avgConv A f (x - y)| ^ (2 : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hSeq : S = (S ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul hS0]; norm_num
  have h2 : S ≤ E ^ 2 := by
    rw [hSeq]
    exact pow_le_pow_left₀ (rpow_nonneg hS0 _) h 2
  simpa [hS, rpow_two, sq_abs] using h2

/-- **Dense translate from `L^p` almost periods** (`p > 1`). If `g ≥ 0` and every `y ∈ B` has
`∑ₓ |g x - g (x - y)|^p ≤ η^p` (`η ≥ 0`), then for any `A` there is `z` with
`∑_{x ∈ A} g x - η |A|^(1 - 1/p) ≤ (∑ₓ g x) · |{a ∈ A : a - z ∈ B}| / |B|`. -/
theorem exists_dense_bohr_translate_Lp (A B : Finset G) (hB : B.Nonempty) (g : G → ℝ)
    (hg : ∀ x, 0 ≤ g x) {p η : ℝ} (hp : 1 < p) (hη : 0 ≤ η)
    (hper : ∀ y ∈ B, ∑ x, |g x - g (x - y)| ^ p ≤ η ^ p) :
    ∃ z : G, ∑ x ∈ A, g x - η * (A.card : ℝ) ^ (1 - 1 / p) ≤
      (∑ x, g x) * ((A.filter fun a => a - z ∈ B).card / B.card) := by
  have hp0 : 0 < p := by linarith
  have hclose : ∑ x, |g x - avgTR B g x| ^ p ≤ η ^ p :=
    sum_sub_avgTR_le B hB g hp.le hper
  -- Hölder on `A`
  have hhol := Real.inner_le_Lp_mul_Lq A (fun x => g x - avgTR B g x) (fun _ => (1 : ℝ))
    (Real.HolderConjugate.conjExponent hp)
  simp only [mul_one, abs_one, one_rpow, Finset.sum_const, nsmul_eq_mul] at hhol
  have hq : 1 / Real.conjExponent p = 1 - 1 / p := by
    unfold Real.conjExponent; field_simp
  rw [hq] at hhol
  have hLp : (∑ x ∈ A, |g x - avgTR B g x| ^ p) ^ (1 / p) ≤ η := by
    calc (∑ x ∈ A, |g x - avgTR B g x| ^ p) ^ (1 / p) ≤ (η ^ p) ^ (1 / p) :=
          rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity)
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
              fun _ _ _ => by positivity).trans hclose) (by positivity)
      _ = η := by rw [← rpow_mul hη, mul_one_div_cancel hp0.ne', rpow_one]
  have hcs : ∑ x ∈ A, (g x - avgTR B g x) ≤ η * (A.card : ℝ) ^ (1 - 1 / p) := by
    exact hhol.trans (mul_le_mul_of_nonneg_right hLp (by positivity))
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

/-- **Dense translate of a low-rank Bohr set, `L^p` form** (`p ≥ 2`). As
`exists_dense_lowRank_bohr_translate`, using `bohr_almostPeriods_Lp` and
`exists_dense_bohr_translate_Lp`: with `B = B(Λ, ρ/(|Λ|+1))`, `ε'² |Λ| ≤ 2 log (N/|T|)` and
`E = 4kε (3N)^(1/p) + ((ρ² + 4ε'^(2k)) N)^(1/p)`,
`∑_{x ∈ C} (μ_A ∗ f)(x) - E |C|^(1 - 1/p) ≤ (∑ₓ (μ_A ∗ f)(x)) · |C ∩ (z + B)| / |B|`. -/
theorem exists_dense_lowRank_bohr_translate_Lp (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (C : Finset G) (n : ℕ) {ε p : ℝ} (hε : 0 < ε) (hp : 2 ≤ p)
    (hsmall : 4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ (2 * ε) ^ p)
    {ε' ρ : ℝ} (hε' : 0 < ε') (hρ : 0 ≤ ρ) (k : ℕ) :
    ∃ T : Finset G, (A.card : ℝ) ^ (n + 1) ≤ 2 * ((A - A).card : ℝ) ^ n * T.card ∧
      ∃ Λ : Finset (AddChar G ℂ), ε' ^ 2 * Λ.card ≤ 2 * log (Fintype.card G / T.card) ∧
        ∃ z : G, ∑ x ∈ C, avgConv A f x -
            (2 * (k * ((3 * Fintype.card G) ^ (1 / p) * (2 * ε))) +
              ((ρ ^ 2 + 4 * ε' ^ (2 * k)) * Fintype.card G) ^ (1 / p)) *
              (C.card : ℝ) ^ (1 - 1 / p) ≤
          (∑ x, avgConv A f x) * ((C.filter fun a => a - z ∈ bohr Λ (ρ / (Λ.card + 1))).card /
            (bohr Λ (ρ / (Λ.card + 1))).card) := by
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨T, hT1, Λ, hcard, hper⟩ := bohr_almostPeriods_Lp A hA f hf n hε hp hsmall hε' hρ k
  refine ⟨T, hT1, Λ, hcard, ?_⟩
  set E := 2 * (k * ((3 * Fintype.card G) ^ (1 / p) * (2 * ε))) +
    ((ρ ^ 2 + 4 * ε' ^ (2 * k)) * Fintype.card G) ^ (1 / p) with hE
  have hE0 : 0 ≤ E := by positivity
  have hB : (bohr Λ (ρ / (Λ.card + 1))).Nonempty := ⟨0, zero_mem_bohr Λ (by positivity)⟩
  refine exists_dense_bohr_translate_Lp C _ hB (avgConv A f)
    (fun x => (avgConv_mem A hA f hf x).1) (by linarith) hE0 fun y hy => ?_
  have h := hper y hy
  set S := ∑ x, |avgConv A f x - avgConv A f (x - y)| ^ p with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hSeq : S = (S ^ (1 / p)) ^ p := by
    rw [← rpow_mul hS0, one_div_mul_cancel hp0.ne', rpow_one]
  rw [hSeq]
  exact rpow_le_rpow (rpow_nonneg hS0 _) h hp0.le

end Erdos142Lean.KelleyMeka
