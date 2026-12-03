/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Fourier.Chang
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Weak-weak pairs in the sandbox (`docs/BIGJUMP_GENERAL.md` §57)

* `sum_exp_weighted_le`: **Rudin's inequality with weights.** For dissociated `Λ`, unit `c_γ` and
  real weights `w_γ`, `Σₓ exp (Σ_γ w_γ Re (c_γ γ(x))) ≤ |G| exp (Σ_γ w_γ² / 2)`.
* `chang_l2`: **Chang's inequality.** For dissociated `Λ`,
  `Σ_{γ∈Λ} ‖Σ_{x∈A} γ(x)‖² ≤ 2 |A|² log (|G| / |A|)`, i.e. `Σ_Λ |μ̂_A|² ≤ 2ℒ`.
* `dissociated_weak_mass_le`: on a dissociated carrier, the pair mass `Σ_Λ |μ̂_A(γ)|² b_γ` with
  `b_γ ≤ η` is at most `2 η ℒ`.
* `sum_sq_mul_le`: `Σ a_i² b_i ≤ η² Σ a_i` for `0 ≤ a_i, b_i ≤ η` (product constructions).
* `mean_pow_le`: `(Σ w h)^q ≤ m Σ h^q` for probability weights `w ≤ m` and `h ≥ 0` (height
  bounds the mass of `ĥ` on a Bohr/subgroup dual).
-/

namespace Erdos142Lean.CapSet.WeakPairs

open Finset Real ComplexConjugate Erdos142Lean.Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Weighted Rudin inequality** (exponential form). -/
theorem sum_exp_weighted_le {Λ : Finset (AddChar G ℂ)} (hΛ : Dissociated Λ)
    (c : AddChar G ℂ → ℂ) (hc : ∀ γ, ‖c γ‖ = 1) (w : AddChar G ℂ → ℝ) :
    ∑ x, exp (∑ γ ∈ Λ, w γ * (c γ * γ x).re) ≤
      Fintype.card G * exp ((∑ γ ∈ Λ, w γ ^ 2) / 2) := by
  have hre : ∀ γ : AddChar G ℂ, ∀ x, |(c γ * γ x).re| ≤ 1 := fun γ x =>
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hc, AddChar.norm_apply, one_mul])
  set k : AddChar G ℂ → ℝ := fun γ => sinh (w γ) / cosh (w γ) with hk
  have step : ∀ x, exp (∑ γ ∈ Λ, w γ * (c γ * γ x).re) ≤
      (∏ γ ∈ Λ, cosh (w γ)) * ∏ γ ∈ Λ, (1 + k γ * (c γ * γ x).re) := by
    intro x
    rw [Real.exp_sum, ← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => (exp_pos _).le) fun γ _ => ?_
    have hcosh : cosh (w γ) ≠ 0 := (cosh_pos _).ne'
    calc exp (w γ * (c γ * γ x).re)
        ≤ (1 + (c γ * γ x).re) / 2 * exp (w γ) + (1 - (c γ * γ x).re) / 2 * exp (-(w γ)) :=
          Sampling.exp_mul_le (w γ) (hre γ x)
      _ = cosh (w γ) * (1 + k γ * (c γ * γ x).re) := by
          rw [hk]; simp only
          rw [cosh_eq, sinh_eq]
          field_simp
          ring
  have heq : ∑ x, ∏ γ ∈ Λ, (1 + k γ * (c γ * γ x).re) = Fintype.card G := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_natCast]
    have h := sum_prod_riesz hΛ (1 : ℂ) (fun γ => (k γ : ℂ) / 2 * c γ)
      (fun γ => (k γ : ℂ) / 2 * conj (c γ))
    rw [one_pow, mul_one] at h
    rw [← h]
    refine sum_congr rfl fun x _ => prod_congr rfl fun γ _ => ?_
    rw [Complex.re_eq_add_conj, map_mul, conj_addChar_apply]
    ring
  calc ∑ x, exp (∑ γ ∈ Λ, w γ * (c γ * γ x).re)
      ≤ ∑ x, (∏ γ ∈ Λ, cosh (w γ)) * ∏ γ ∈ Λ, (1 + k γ * (c γ * γ x).re) :=
        sum_le_sum fun x _ => step x
    _ = (∏ γ ∈ Λ, cosh (w γ)) * Fintype.card G := by rw [← mul_sum, heq]
    _ ≤ (∏ γ ∈ Λ, exp (w γ ^ 2 / 2)) * Fintype.card G := by
        gcongr with γ _
        exact cosh_le_exp_half_sq _
    _ = Fintype.card G * exp ((∑ γ ∈ Λ, w γ ^ 2) / 2) := by
        rw [← Real.exp_sum, mul_comm, sum_div]

/-- **Chang's inequality** (`ℓ²` form). For dissociated `Λ`,
`Σ_{γ∈Λ} ‖Σ_{x∈A} γ(x)‖² ≤ 2 |A|² log (|G| / |A|)`. -/
theorem chang_l2 (A : Finset G) (hA : A.Nonempty) {Λ : Finset (AddChar G ℂ)}
    (hΛ : Dissociated Λ) :
    ∑ γ ∈ Λ, ‖∑ x ∈ A, γ x‖ ^ 2 ≤ 2 * (A.card : ℝ) ^ 2 * log (Fintype.card G / A.card) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : AddChar G ℂ → ℂ, s = fun γ => ∑ x ∈ A, γ x := ⟨_, rfl⟩
  let c : AddChar G ℂ → ℂ := fun γ => if s γ = 0 then 1 else conj (s γ) / (‖s γ‖ : ℂ)
  have hc : ∀ γ, ‖c γ‖ = 1 := by
    intro γ
    by_cases h : s γ = 0
    · simp [c, h]
    · have : ‖s γ‖ ≠ 0 := norm_ne_zero_iff.2 h
      simp only [c, h, if_false, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm]
      exact div_self this
  have hcs : ∀ γ, (c γ * s γ).re = ‖s γ‖ := by
    intro γ
    by_cases h : s γ = 0
    · simp [c, h]
    · have : (‖s γ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
      simp only [c, h, if_false]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self this, mul_one,
        Complex.ofReal_re]
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  set n : ℝ := (A.card : ℝ) with hn
  set S : ℝ := ∑ γ ∈ Λ, ‖s γ‖ ^ 2 with hS
  let w : AddChar G ℂ → ℝ := fun γ => ‖s γ‖ / n
  obtain ⟨F, hF⟩ : ∃ F : G → ℝ, F = fun x => ∑ γ ∈ Λ, w γ * (c γ * γ x).re := ⟨_, rfl⟩
  have hsumF : ∑ x ∈ A, F x = S / n := by
    rw [hF]; simp only
    rw [sum_comm, hS, sum_div]
    refine sum_congr rfl fun γ _ => ?_
    rw [← mul_sum, ← Complex.re_sum, ← mul_sum, show ∑ x ∈ A, γ x = s γ by rw [hs], hcs]
    simp only [w]; ring
  have hw2 : ∑ γ ∈ Λ, w γ ^ 2 = S / n ^ 2 := by
    rw [hS, sum_div]; refine sum_congr rfl fun γ _ => ?_; simp only [w]; ring
  have hjensen := (convexOn_exp).map_sum_le (t := A) (w := fun _ => 1 / n)
    (p := fun x => F x) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, hn]; field_simp) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen
  have hrudin : ∑ x, exp (F x) ≤ Fintype.card G * exp ((S / n ^ 2) / 2) := by
    rw [← hw2, hF]; exact sum_exp_weighted_le hΛ c hc w
  have h1 : ∑ x ∈ A, 1 / n * F x = S / n ^ 2 := by
    rw [← mul_sum, hsumF]; field_simp
  have h2 : ∑ x ∈ A, 1 / n * exp (F x) ≤ 1 / n * (Fintype.card G * exp ((S / n ^ 2) / 2)) := by
    rw [← mul_sum]
    gcongr
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      fun _ _ _ => (exp_pos _).le).trans hrudin
  have h3 : exp (S / n ^ 2) ≤ Fintype.card G / n * exp ((S / n ^ 2) / 2) := by
    calc exp (S / n ^ 2) = exp (∑ x ∈ A, 1 / n * F x) := by rw [h1]
      _ ≤ _ := hjensen
      _ ≤ _ := h2
      _ = _ := by ring
  have h4 : exp ((S / n ^ 2) / 2) ≤ Fintype.card G / n := by
    have he : exp (S / n ^ 2) = exp ((S / n ^ 2) / 2) * exp ((S / n ^ 2) / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [he] at h3
    exact le_of_mul_le_mul_right h3 (exp_pos _)
  have hNA : (0 : ℝ) < Fintype.card G / n := by
    have : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
    positivity
  have h5 := (Real.le_log_iff_exp_le hNA).2 h4
  have h6 : S = n ^ 2 * (S / n ^ 2) := by field_simp
  have hS' : ∑ γ ∈ Λ, ‖∑ x ∈ A, γ x‖ ^ 2 = S := by rw [hS, hs]
  rw [hS', h6]
  nlinarith [sq_nonneg n]

/-- **Dissociated carriers carry little weak-pair mass.** If `b_γ ≤ η` on a dissociated `Λ`
(`η ≥ 0`), then `Σ_{γ∈Λ} |μ̂_A(γ)|² b_γ ≤ 2 η log (|G|/|A|)`, where
`μ̂_A(γ) = |A|⁻¹ Σ_{x∈A} γ(x)`. -/
theorem dissociated_weak_mass_le (A : Finset G) (hA : A.Nonempty) {Λ : Finset (AddChar G ℂ)}
    (hΛ : Dissociated Λ) (b : AddChar G ℂ → ℝ) {η : ℝ} (hη0 : 0 ≤ η)
    (hb : ∀ γ ∈ Λ, b γ ≤ η) :
    ∑ γ ∈ Λ, (‖∑ x ∈ A, γ x‖ / A.card) ^ 2 * b γ ≤
      2 * η * log (Fintype.card G / A.card) := by
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  have hη : ∀ γ ∈ Λ, (‖∑ x ∈ A, γ x‖ / A.card) ^ 2 * b γ ≤
      η * (‖∑ x ∈ A, γ x‖ ^ 2 / (A.card : ℝ) ^ 2) := fun γ hγ => by
    rw [div_pow, mul_comm]; exact mul_le_mul_of_nonneg_right (hb γ hγ) (by positivity)
  calc ∑ γ ∈ Λ, (‖∑ x ∈ A, γ x‖ / A.card) ^ 2 * b γ
      ≤ ∑ γ ∈ Λ, η * (‖∑ x ∈ A, γ x‖ ^ 2 / (A.card : ℝ) ^ 2) := sum_le_sum hη
    _ = η * ((∑ γ ∈ Λ, ‖∑ x ∈ A, γ x‖ ^ 2) / (A.card : ℝ) ^ 2) := by
        rw [← mul_sum, sum_div]
    _ ≤ η * (2 * log (Fintype.card G / A.card)) := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        linarith [chang_l2 A hA hΛ]
    _ = 2 * η * log (Fintype.card G / A.card) := by ring

/-- Product constructions: `Σ a_i² b_i ≤ η² Σ a_i` when `0 ≤ a_i, b_i ≤ η`. -/
theorem sum_sq_mul_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {η : ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha : ∀ i ∈ s, a i ≤ η) (hb0 : ∀ i ∈ s, 0 ≤ b i)
    (hb : ∀ i ∈ s, b i ≤ η) :
    ∑ i ∈ s, a i ^ 2 * b i ≤ η ^ 2 * ∑ i ∈ s, a i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h1 := ha0 i hi; have h2 := ha i hi; have h3 := hb0 i hi; have h4 := hb i hi
  have : a i * b i ≤ η * η := mul_le_mul h2 h4 h3 (h1.trans h2)
  nlinarith

/-- Height controls averages: `(Σ w h)^q ≤ m Σ h^q` for probability weights `0 ≤ w ≤ m` and
`h ≥ 0`. -/
theorem mean_pow_le {ι : Type*} (s : Finset ι) (w h : ι → ℝ) {m : ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hwm : ∀ i ∈ s, w i ≤ m)
    (hh : ∀ i ∈ s, 0 ≤ h i) (q : ℕ) :
    (∑ i ∈ s, w i * h i) ^ q ≤ m * ∑ i ∈ s, h i ^ q := by
  calc (∑ i ∈ s, w i * h i) ^ q ≤ ∑ i ∈ s, w i * h i ^ q :=
        Real.pow_arith_mean_le_arith_mean_pow s w h hw0 hw1 hh q
    _ ≤ ∑ i ∈ s, m * h i ^ q :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hwm i hi) (pow_nonneg (hh i hi) q)
    _ = m * ∑ i ∈ s, h i ^ q := by rw [mul_sum]

end Erdos142Lean.CapSet.WeakPairs
