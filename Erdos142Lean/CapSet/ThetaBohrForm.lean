/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.ThetaBohrGeneral

/-!
# Multi-dimensional Poisson summation for non-diagonal width forms
(`docs/BIGJUMP_GENERAL.md` §37)

* `gauss_poisson_cos`: 1-D Poisson summation with a real shift, frequency and phase
  (the cosine form of Mathlib's `Complex.tsum_exp_neg_quadratic`).
* `gq`: a positive-definite form in `U D Uᵀ` coordinates.
* `summable_gq`, `tsum_gq_cos_nonneg`: the theta series is summable, and
  `Σ_{k∈ℤⁿ} e^{-πq(k)} cos 2π(k·u) ≥ 0` for every real `u`. The proof is Poisson in the first
  coordinate, then induction on the Schur complement.
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset Real

noncomputable section

/-! ### One-dimensional Poisson summation with real shift, frequency and phase -/

theorem summable_gauss_shift {c : ℝ} (hc : 0 < c) (β : ℝ) :
    Summable fun k : ℤ => Real.exp (-(π * c * ((k : ℝ) + β) ^ 2)) := by
  have h := summable_shifted_gauss (one_div_pos.mpr hc) (-β)
  refine h.congr fun k => ?_
  congr 1
  field_simp
  ring

theorem cexp_gauss_split (c β u φ : ℝ) (k : ℤ) :
    Complex.exp (((-(π * c * ((k : ℝ) + β) ^ 2) : ℝ) : ℂ) +
        ((2 * π * ((k : ℝ) * u + φ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(π * c * β ^ 2) : ℝ) : ℂ) + ((2 * π * φ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-π * (c : ℂ) * (k : ℂ) ^ 2 +
          2 * π * (-(c : ℂ) * β + Complex.I * u) * k) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem cexp_gauss_dual {c : ℝ} (hc : 0 < c) (β u φ : ℝ) (m : ℤ) :
    Complex.exp (((-(π * c * β ^ 2) : ℝ) : ℂ) + ((2 * π * φ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-π / (c : ℂ) * ((m : ℂ) + Complex.I * (-(c : ℂ) * β + Complex.I * u)) ^ 2) =
      Complex.exp (((-(π / c * ((m : ℝ) - u) ^ 2)) : ℝ) +
        ((2 * π * (φ + β * ((m : ℝ) - u)) : ℝ) : ℂ) * Complex.I) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  have h4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  have h3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]; ring
  ring_nf
  rw [h4, h3, Complex.I_sq]
  ring

theorem norm_cexp_real (a θ : ℝ) :
    ‖Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)‖ = Real.exp a := by
  rw [Complex.norm_exp]
  simp

theorem re_cexp_real (a θ : ℝ) :
    (Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)).re = Real.exp a * Real.cos θ := by
  rw [Complex.exp_re]
  simp

/-- **1-D Poisson summation, real form.** For `c > 0` and real `β, u, φ`,
`Σ_k e^{-πc(k+β)²} cos 2π(ku+φ) = c^{-1/2} Σ_m e^{-π(m-u)²/c} cos 2π(φ+β(m-u))`. -/
theorem gauss_poisson_cos {c : ℝ} (hc : 0 < c) (β u φ : ℝ) :
    ∑' k : ℤ, Real.exp (-(π * c * ((k : ℝ) + β) ^ 2)) * Real.cos (2 * π * ((k : ℝ) * u + φ)) =
      (c ^ (1 / 2 : ℝ))⁻¹ * ∑' m : ℤ, Real.exp (-(π / c * ((m : ℝ) - u) ^ 2)) *
        Real.cos (2 * π * (φ + β * ((m : ℝ) - u))) := by
  set A : ℤ → ℂ := fun k => Complex.exp (((-(π * c * ((k : ℝ) + β) ^ 2) : ℝ) : ℂ) +
    ((2 * π * ((k : ℝ) * u + φ) : ℝ) : ℂ) * Complex.I)
  set B : ℤ → ℂ := fun m => Complex.exp (((-(π / c * ((m : ℝ) - u) ^ 2)) : ℝ) +
    ((2 * π * (φ + β * ((m : ℝ) - u)) : ℝ) : ℂ) * Complex.I)
  have hA : Summable A := by
    refine Summable.of_norm ((summable_gauss_shift hc β).congr fun k => ?_)
    simp only [A, norm_cexp_real]
  have hB : Summable B := by
    refine Summable.of_norm ((summable_shifted_gauss hc u).congr fun k => ?_)
    simp only [B, norm_cexp_real]
  have hc1 : (0 : ℝ) < (c : ℂ).re := by simpa using hc
  have key : ∑' k, A k = ((c ^ (1 / 2 : ℝ))⁻¹ : ℝ) * ∑' m, B m := by
    simp only [A]
    simp_rw [cexp_gauss_split c β u φ]
    rw [tsum_mul_left, Complex.tsum_exp_neg_quadratic hc1, ← mul_assoc,
      mul_comm (Complex.exp _) (1 / _), mul_assoc, ← tsum_mul_left]
    simp_rw [cexp_gauss_dual hc β u φ]
    congr 1
    rw [Complex.ofReal_inv, Complex.ofReal_cpow hc.le, one_div]
    push_cast
    ring_nf
  have hre := congrArg Complex.re key
  rw [Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
    Complex.reCLM.map_tsum hA, Complex.reCLM.map_tsum hB] at hre
  simpa only [Complex.reCLM_apply, A, B, re_cexp_real] using hre

theorem gauss_shift_le {c : ℝ} (hc : 0 < c) (β : ℝ) :
    ∑' k : ℤ, Real.exp (-(π * c * ((k : ℝ) + β) ^ 2)) ≤
      (c ^ (1 / 2 : ℝ))⁻¹ * ∑' m : ℤ, Real.exp (-(π / c * ((m : ℝ) - 0) ^ 2)) := by
  have h := gauss_poisson_cos hc β 0 0
  simp only [mul_zero, add_zero, Real.cos_zero, mul_one] at h
  rw [h]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs := summable_shifted_gauss hc 0
  refine Summable.tsum_le_tsum (fun m => ?_) ?_ hs
  · exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
  · refine Summable.of_norm_bounded hs fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-! ### Positive-definite width forms in `U D Uᵀ` coordinates -/

/-- The quadratic form `q(k) = Σᵢ cᵢ (kᵢ + Σ_{j>i} Lᵢⱼ kⱼ)²` on `ℤⁿ` (an upper-unitriangular
`U D Uᵀ` parametrisation; with all `cᵢ > 0` this is a positive-definite form). -/
def gq : (n : ℕ) → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → ℤ) → ℝ
  | 0, _, _, _ => 0
  | n + 1, c, L, k => c 0 * ((k 0 : ℝ) + ∑ j : Fin n, L 0 j.succ * (k j.succ : ℝ)) ^ 2 +
      gq n (fun i => c i.succ) (fun i j => L i.succ j.succ) (fun i => k i.succ)

/-- `ℤⁿ × ℤ ≃ ℤⁿ⁺¹`, `(k', a) ↦ (a, k')`. -/
def consEquiv (n : ℕ) : (Fin n → ℤ) × ℤ ≃ (Fin (n + 1) → ℤ) where
  toFun p := Fin.cons p.2 p.1
  invFun k := (Fin.tail k, k 0)
  left_inv p := by simp
  right_inv k := by simp

theorem gq_cons (n : ℕ) (c : Fin (n + 1) → ℝ) (L : Fin (n + 1) → Fin (n + 1) → ℝ)
    (k' : Fin n → ℤ) (a : ℤ) :
    gq (n + 1) c L (consEquiv n (k', a)) =
      c 0 * ((a : ℝ) + ∑ j : Fin n, L 0 j.succ * (k' j : ℝ)) ^ 2 +
        gq n (fun i => c i.succ) (fun i j => L i.succ j.succ) k' := by
  simp [gq, consEquiv]

theorem sum_cons_mul (n : ℕ) (k' : Fin n → ℤ) (a : ℤ) (u : Fin (n + 1) → ℝ) :
    ∑ i, ((consEquiv n (k', a) i : ℤ) : ℝ) * u i = a * u 0 + ∑ j, (k' j : ℝ) * u j.succ := by
  rw [Fin.sum_univ_succ]
  simp [consEquiv]

/-- **Summability of the theta series of a positive-definite form.** -/
theorem summable_gq : ∀ (n : ℕ) (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ), (∀ i, 0 < c i) →
    Summable fun k => Real.exp (-(π * gq n c L k))
  | 0, _, _, _ => Summable.of_finite
  | n + 1, c, L, hc => by
    have ih := summable_gq n (fun i => c i.succ) (fun i j => L i.succ j.succ) (fun i => hc i.succ)
    rw [← (consEquiv n).summable_iff]
    have hF : ∀ (k' : Fin n → ℤ) (a : ℤ), Real.exp (-(π * gq (n + 1) c L (consEquiv n (k', a)))) =
        Real.exp (-(π * gq n (fun i => c i.succ) (fun i j => L i.succ j.succ) k')) *
          Real.exp (-(π * c 0 * ((a : ℝ) + ∑ j : Fin n, L 0 j.succ * (k' j : ℝ)) ^ 2)) := by
      intro k' a
      rw [gq_cons, ← Real.exp_add]
      congr 1
      ring
    refine (summable_prod_of_nonneg (fun p => (Real.exp_pos _).le)).mpr ⟨fun k' => ?_, ?_⟩
    · change Summable fun a : ℤ => Real.exp (-(π * gq (n + 1) c L (consEquiv n (k', a))))
      simp_rw [hF]
      exact (summable_gauss_shift (hc 0) _).mul_left _
    · change Summable fun k' => ∑' a : ℤ, Real.exp (-(π * gq (n + 1) c L (consEquiv n (k', a))))
      simp_rw [hF, tsum_mul_left]
      refine Summable.of_nonneg_of_le (fun k' => mul_nonneg (Real.exp_pos _).le
        (tsum_nonneg fun _ => (Real.exp_pos _).le)) (fun k' => mul_le_mul_of_nonneg_left
          (gauss_shift_le (hc 0) _) (Real.exp_pos _).le) (ih.mul_right _)

theorem norm_exp_mul_cos_le (a θ : ℝ) : ‖Real.exp a * Real.cos θ‖ ≤ Real.exp a := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- **Multi-dimensional theta positivity (Poisson summation for a non-diagonal form).**
For a positive-definite form `q` in `U D Uᵀ` coordinates and any real `u`,
`Σ_{k ∈ ℤⁿ} e^{-π q(k)} cos 2π(k·u) ≥ 0`. Proof: Poisson in the first coordinate (`k₀` occurs
only in the first square), then induction on the Schur complement. -/
theorem tsum_gq_cos_nonneg : ∀ (n : ℕ) (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ),
    (∀ i, 0 < c i) → ∀ u : Fin n → ℝ,
      0 ≤ ∑' k, Real.exp (-(π * gq n c L k)) * Real.cos (2 * π * ∑ i, (k i : ℝ) * u i)
  | 0, _, _, _, _ => tsum_nonneg fun k => by simp [gq]
  | n + 1, c, L, hc, u => by
    set c' : Fin n → ℝ := fun i => c i.succ
    set L' : Fin n → Fin n → ℝ := fun i j => L i.succ j.succ
    set β : (Fin n → ℤ) → ℝ := fun k' => ∑ j : Fin n, L 0 j.succ * (k' j : ℝ)
    set φ : (Fin n → ℤ) → ℝ := fun k' => ∑ j, (k' j : ℝ) * u j.succ
    set G : ℤ → ℝ := fun m => Real.exp (-(π / c 0 * ((m : ℝ) - u 0) ^ 2))
    set K : ℝ := (c 0 ^ (1 / 2 : ℝ))⁻¹
    have hK : 0 ≤ K := inv_nonneg.mpr (Real.rpow_nonneg (hc 0).le _)
    have ih := tsum_gq_cos_nonneg n c' L' (fun i => hc i.succ)
    have hs' := summable_gq n c' L' (fun i => hc i.succ)
    set F : (Fin (n + 1) → ℤ) → ℝ := fun k =>
      Real.exp (-(π * gq (n + 1) c L k)) * Real.cos (2 * π * ∑ i, (k i : ℝ) * u i)
    have hFs : Summable F :=
      Summable.of_norm_bounded (summable_gq (n + 1) c L hc) fun k => norm_exp_mul_cos_le _ _
    have hFe : Summable (F ∘ consEquiv n) := (consEquiv n).summable_iff.mpr hFs
    have hpt : ∀ k' a, F (consEquiv n (k', a)) = Real.exp (-(π * gq n c' L' k')) *
        (Real.exp (-(π * c 0 * ((a : ℝ) + β k') ^ 2)) *
          Real.cos (2 * π * ((a : ℝ) * u 0 + φ k'))) := by
      intro k' a
      simp only [F]
      rw [gq_cons, sum_cons_mul, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    set H : (Fin n → ℤ) → ℤ → ℝ := fun k' m =>
      K * (Real.exp (-(π * gq n c' L' k')) * G m) *
        Real.cos (2 * π * (φ k' + β k' * ((m : ℝ) - u 0)))
    have hinner : ∀ k', ∑' a : ℤ, F (consEquiv n (k', a)) = ∑' m, H k' m := by
      intro k'
      simp_rw [hpt]
      rw [tsum_mul_left, gauss_poisson_cos (hc 0), ← mul_assoc, ← tsum_mul_left]
      refine tsum_congr fun m => ?_
      simp only [H, G, K]
      ring
    have hHs : Summable (Function.uncurry H) := by
      have hG : Summable G := summable_shifted_gauss (hc 0) (u 0)
      have hP : Summable fun z : (Fin n → ℤ) × ℤ =>
          Real.exp (-(π * gq n c' L' z.1)) * G z.2 :=
        hs'.mul_of_nonneg hG (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
      refine Summable.of_norm_bounded (hP.mul_left K) fun z => ?_
      simp only [Function.uncurry, H]
      have h0 : 0 ≤ K * (Real.exp (-(π * gq n c' L' z.1)) * G z.2) :=
        mul_nonneg hK (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_right h0 (Real.abs_cos_le_one _)
    have hlin : ∀ k' (m : ℤ), φ k' + β k' * ((m : ℝ) - u 0) =
        ∑ j, (k' j : ℝ) * (u j.succ + L 0 j.succ * ((m : ℝ) - u 0)) := by
      intro k' m
      simp only [φ, β]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [← (consEquiv n).tsum_eq F]
    change 0 ≤ ∑' p, (F ∘ consEquiv n) p
    rw [hFe.tsum_prod]
    change 0 ≤ ∑' k', ∑' a : ℤ, F (consEquiv n (k', a))
    simp_rw [hinner]
    rw [← hHs.tsum_comm]
    refine tsum_nonneg fun m => ?_
    have : ∑' k', H k' m = K * G m * ∑' k', Real.exp (-(π * gq n c' L' k')) *
        Real.cos (2 * π * ∑ j, (k' j : ℝ) * (u j.succ + L 0 j.succ * ((m : ℝ) - u 0))) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k' => ?_
      simp only [H]
      rw [hlin]
      ring
    rw [this]
    exact mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (ih _)

end

end Erdos142Lean.CapSet.BigJump
