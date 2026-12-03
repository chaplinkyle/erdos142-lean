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
* `FormData`, `GData.ofForm`: the §17.1 datum in these coordinates (real phases, `S = 0`),
  with the `GData` fields proved. Residue regrouping is the finite Poisson expansion on
  `ZMod N`.
* `form_tail_le`: if `π q(k) ≥ T²` for `k ≠ 0`, the off-origin theta mass is at most
  `e^{-T²/2}` times the half-width theta.
* `FormCoordQ`: the remaining field of Theorem Q (re-smoothing of births of smooth
  `FormData` with a size bound). The intended construction is a unimodular completion of
  short relations, a fibre merge by `gauss_poisson_cos`, and `form_tail_le` at threshold
  `T`, giving a useful `K` such as `T^{-r}`.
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

theorem gq_zero : ∀ (n : ℕ) (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ), gq n c L 0 = 0
  | 0, _, _ => rfl
  | n + 1, c, L => by
    simp only [gq, Pi.zero_apply, Int.cast_zero]
    rw [show (fun i : Fin n => (0 : ℤ)) = 0 from rfl, gq_zero]
    simp

theorem gq_neg : ∀ (n : ℕ) (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ) (k : Fin n → ℤ),
    gq n c L (-k) = gq n c L k
  | 0, _, _, _ => rfl
  | n + 1, c, L, k => by
    simp only [gq, Pi.neg_apply, Int.cast_neg]
    rw [show (fun i : Fin n => -k i.succ) = -fun i => k i.succ from rfl,
      gq_neg]
    congr 2
    have hs : ∑ j : Fin n, L 0 j.succ * -(k j.succ : ℝ) =
        -∑ j : Fin n, L 0 j.succ * (k j.succ : ℝ) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => mul_neg _ _
    rw [hs]
    ring

theorem gq_smul : ∀ (n : ℕ) (t : ℝ) (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ)
    (k : Fin n → ℤ), gq n (fun i => t * c i) L k = t * gq n c L k
  | 0, t, _, _, _ => by simp [gq]
  | n + 1, t, c, L, k => by
    have h := gq_smul n t (fun i => c i.succ) (fun i j => L i.succ j.succ)
      (fun i => k i.succ)
    simp only [gq, h]
    ring

/-- Power-mean bound: `(Σ a)^t ≤ Σ a^t` for `0 < t ≤ 1` and summable `a ≥ 0`. -/
theorem tsum_rpow_le {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : Summable f)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hs' : Summable fun i => f i ^ t) :
    (∑' i, f i) ^ t ≤ ∑' i, f i ^ t := by
  have hsum : 0 ≤ ∑' i, f i := tsum_nonneg hf
  rcases hsum.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow ht0.ne']
    exact tsum_nonneg fun i => Real.rpow_nonneg (hf i) _
  · have hterm : ∀ i, f i * (∑' j, f j) ^ (t - 1) ≤ f i ^ t := by
      intro i
      rcases (hf i).eq_or_lt with hi0 | hipos
      · rw [← hi0, zero_mul, Real.zero_rpow ht0.ne']
      · have hle : f i ≤ ∑' j, f j := hs.le_tsum i (fun _ _ => hf _)
        have := Real.rpow_le_rpow_of_nonpos hipos hle (sub_nonpos.mpr ht1)
        rw [rpow_eq_mul_rpow_sub_one hipos t]
        exact mul_le_mul_of_nonneg_left this hipos.le
    rw [rpow_eq_mul_rpow_sub_one hpos t, ← tsum_mul_right]
    exact Summable.tsum_le_tsum hterm (hs.mul_right _) hs'

theorem im_cexp_real (a θ : ℝ) :
    (Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)).im = Real.exp a * Real.sin θ := by
  rw [Complex.exp_im]
  simp

/-- **Tail bound.** If every nonzero lattice point has `π q(k) ≥ T²`, the off-origin
theta mass is at most `e^{-T²/2}` times the half-width theta. -/
theorem form_tail_le {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) {T : ℝ}
    (hq : ∀ k : Fin n → ℤ, k ≠ 0 → T ^ 2 ≤ π * gq n c L k) :
    (∑' k, Real.exp (-(π * gq n c L k))) - 1 ≤
      Real.exp (-(T ^ 2 / 2)) *
        ∑' k, Real.exp (-(π * gq n c L k / 2)) := by
  classical
  set f : (Fin n → ℤ) → ℝ := fun k => Real.exp (-(π * gq n c L k))
  have hs : Summable f := summable_gq n c L hc
  have hs2 : Summable fun k => Real.exp (-(π * gq n c L k / 2)) :=
    (summable_gq n (fun i => (1 / 2) * c i) L
        (fun i => mul_pos (by norm_num) (hc i))).congr
      fun k => by rw [gq_smul]; congr 1; ring
  have h0 : f 0 = 1 := by simp [f, gq_zero]
  have hterm : ∀ k, (if k = (0 : Fin n → ℤ) then 0 else f k) ≤
      Real.exp (-(T ^ 2 / 2)) * Real.exp (-(π * gq n c L k / 2)) := by
    intro k
    split_ifs with hk
    · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    · have := hq k hk
      have hcmp : T ^ 2 / 2 + π * gq n c L k / 2 ≤ π * gq n c L k := by
        linarith
      have hexp := Real.exp_le_exp.2 (neg_le_neg hcmp)
      have hadd : Real.exp (-(T ^ 2 / 2 + π * gq n c L k / 2)) =
          Real.exp (-(T ^ 2 / 2)) * Real.exp (-(π * gq n c L k / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hadd] at hexp
      exact hexp
  have hnn : ∀ k, 0 ≤ if k = (0 : Fin n → ℤ) then 0 else f k := fun k => by
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hsrest := Summable.of_nonneg_of_le hnn hterm (hs2.mul_left _)
  have heq : ∑' k, f k - 1 =
      ∑' k, if k = (0 : Fin n → ℤ) then 0 else f k := by
    rw [hs.tsum_eq_add_tsum_ite 0, h0]
    ring
  rw [heq]
  refine (Summable.tsum_le_tsum hterm hsrest (hs2.mul_left _)).trans_eq ?_
  rw [tsum_mul_left]

/-! ### Residue classes and the §17.1 datum (`S = 0`) -/

variable {N : ℕ} [NeZero N]

/-- Residue-class mass `P_t(ζ) = Σ_{k ≡ ζ} e^{-π t q(k)}`. -/
def formP (n : ℕ) (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ) (t : ℝ)
    (ζ : Fin n → ZMod N) : ℝ :=
  ∑' k : Fin n → ℤ,
    if (fun i => (k i : ZMod N)) = ζ then Real.exp (-(π * t * gq n c L k)) else 0

omit [NeZero N] in
theorem summable_formP_term {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) {t : ℝ} (ht : 0 < t) (ζ : Fin n → ZMod N) :
    Summable fun k : Fin n → ℤ =>
      if (fun i => (k i : ZMod N)) = ζ then
        Real.exp (-(π * t * gq n c L k)) else 0 := by
  have hsc : ∀ i, 0 < t * c i := fun i => mul_pos ht (hc i)
  have hnn : ∀ k : Fin n → ℤ, 0 ≤
      (if (fun i => (k i : ZMod N)) = ζ then
        Real.exp (-(π * t * gq n c L k)) else 0) := fun k => by
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hdom : Summable fun k => Real.exp (-(π * t * gq n c L k)) :=
    (summable_gq n (fun i => t * c i) L hsc).congr fun k => by
      rw [gq_smul]; congr 1; ring
  refine Summable.of_nonneg_of_le hnn (fun k => ?_) hdom
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem formP_pos {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) {t : ℝ} (ht : 0 < t) (ζ : Fin n → ZMod N) :
    0 < formP (N := N) n c L t ζ := by
  have hs := summable_formP_term (N := N) hc L ht ζ
  have hif : (fun i => (((ζ i).val : ℤ) : ZMod N)) = ζ :=
    funext fun i => by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine hs.tsum_pos (fun k => by
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl)
    (fun i => ((ζ i).val : ℤ)) ?_
  change 0 < if (fun i => (((ζ i).val : ℤ) : ZMod N)) = ζ then
    Real.exp (-(π * t * gq n c L fun i => ((ζ i).val : ℤ))) else 0
  rw [if_pos hif]
  exact Real.exp_pos _

omit [NeZero N] in
theorem formP_rpow_le {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (ζ : Fin n → ZMod N) :
    formP (N := N) n c L 1 ζ ^ t ≤ formP (N := N) n c L t ζ := by
  set f : (Fin n → ℤ) → ℝ := fun k =>
    if (fun i => (k i : ZMod N)) = ζ then
      Real.exp (-(π * 1 * gq n c L k)) else 0
  have hf : ∀ k, 0 ≤ f k := fun k => by
    simp only [f]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hs := summable_formP_term (N := N) hc L one_pos ζ
  have hs' : Summable fun k => f k ^ t := by
    refine (summable_formP_term (N := N) hc L ht0 ζ).congr fun k => ?_
    simp only [f]
    split_ifs
    · rw [← Real.exp_mul]; congr 1; ring
    · rw [Real.zero_rpow ht0.ne']
  have h := tsum_rpow_le f hf hs ht0 ht1 hs'
  convert h using 2
  · rfl
  · refine tsum_congr fun k => ?_
    simp only [f]
    split_ifs
    · rw [← Real.exp_mul]; congr 1; ring
    · rw [Real.zero_rpow ht0.ne']

/-- Complex Gaussian term `e^{-π q(k) + 2π i k·u}`. -/
def formTermC (n : ℕ) (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ) (u : Fin n → ℝ)
    (k : Fin n → ℤ) : ℂ :=
  Complex.exp (((-(π * gq n c L k) : ℝ) : ℂ) +
    ((2 * π * ∑ i, (k i : ℝ) * u i : ℝ) : ℂ) * Complex.I)

theorem summable_formTermC {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    Summable (formTermC n c L u) :=
  Summable.of_norm ((summable_gq n c L hc).congr fun k => by
    rw [formTermC, norm_cexp_real])

/-- The real theta `Σ_k e^{-π q(k)} cos 2π(k·u)`. -/
def formTheta (n : ℕ) (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑' k, Real.exp (-(π * gq n c L k)) *
    Real.cos (2 * π * ∑ i, (k i : ℝ) * u i)

theorem formTheta_eq_re {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    formTheta n c L u = (∑' k, formTermC n c L u k).re := by
  have hs := summable_formTermC hc L u
  rw [formTheta, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hs]
  refine tsum_congr fun k => ?_
  rw [Complex.reCLM_apply, formTermC, re_cexp_real]

theorem formTermC_im_neg {n : ℕ} (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ)
    (u : Fin n → ℝ) (k : Fin n → ℤ) :
    (formTermC n c L u (-k)).im = -(formTermC n c L u k).im := by
  simp only [formTermC, gq_neg, Pi.neg_apply, Int.cast_neg]
  rw [im_cexp_real, im_cexp_real]
  have hsum : ∑ i, (-k i : ℝ) * u i = -∑ i, (k i : ℝ) * u i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hsum, show 2 * π * -∑ i, (k i : ℝ) * u i =
      -(2 * π * ∑ i, (k i : ℝ) * u i) by ring, sin_neg]
  ring

theorem formThetaC_ofReal {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    ∑' k, formTermC n c L u k = (formTheta n c L u : ℂ) := by
  have hs := summable_formTermC hc L u
  have him : (∑' k, formTermC n c L u k).im = 0 := by
    rw [← Complex.imCLM_apply, Complex.imCLM.map_tsum hs]
    have hodd : (∑' k, (formTermC n c L u k).im) =
        ∑' k, (formTermC n c L u (-k)).im :=
      ((Equiv.neg (Fin n → ℤ)).tsum_eq fun k => (formTermC n c L u k).im).symm
    have hneg : ∑' k, (formTermC n c L u (-k)).im =
        -∑' k, (formTermC n c L u k).im := by
      rw [← tsum_neg]
      exact tsum_congr fun k => formTermC_im_neg c L u k
    simp only [Complex.imCLM_apply] at hodd hneg ⊢
    linarith
  rw [formTheta_eq_re hc L u, ← Complex.re_add_im (∑' k, formTermC n c L u k), him]
  simp

theorem formTheta_nonneg {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) (u : Fin n → ℝ) : 0 ≤ formTheta n c L u := by
  simpa [formTheta] using tsum_gq_cos_nonneg n c L hc u

/-- Phased residue coefficient `c(ζ) = Σ_{k ≡ ζ} e^{-π q(k)} e(-k·a)`. -/
def formCoeff (n : ℕ) (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ) (a : Fin n → ℝ)
    (ζ : Fin n → ZMod N) : ℂ :=
  ∑' k : Fin n → ℤ, if (fun i => (k i : ZMod N)) = ζ then
    formTermC n c L (fun i => -a i) k else 0

omit [NeZero N] in
theorem summable_formCoeff_term {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (ζ : Fin n → ZMod N) :
    Summable fun k : Fin n → ℤ =>
      if (fun i => (k i : ZMod N)) = ζ then
        formTermC n c L (fun i => -a i) k else 0 :=
  Summable.of_norm ((summable_formP_term (N := N) hc L one_pos ζ).congr fun k => by
    split_ifs
    · rw [formTermC, norm_cexp_real]
      congr 1; ring
    · simp)

omit [NeZero N] in
theorem norm_formCoeff_le {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (ζ : Fin n → ZMod N) :
    ‖formCoeff (N := N) n c L a ζ‖ ≤ formP (N := N) n c L 1 ζ := by
  have hs := summable_formCoeff_term (N := N) hc L a ζ
  refine (norm_tsum_le_tsum_norm hs.norm).trans (le_of_eq ?_)
  refine tsum_congr fun k => ?_
  split_ifs
  · rw [formTermC, norm_cexp_real]
    congr 1; ring
  · simp


omit [NeZero N] in
theorem re_formCoeff_zero {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) (a : Fin n → ℝ) :
    2 - formP (N := N) n c L 1 0 ≤ (formCoeff (N := N) n c L a 0).re := by
  have hs := summable_formCoeff_term (N := N) hc L a (0 : Fin n → ZMod N)
  have hP := summable_formP_term (N := N) hc L one_pos (0 : Fin n → ZMod N)
  have hre : (formCoeff (N := N) n c L a 0).re =
      ∑' k, (if (fun i => (k i : ZMod N)) = 0 then
        formTermC n c L (fun i => -a i) k else 0).re := by
    rw [formCoeff, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hs]
    rfl
  have hsre : Summable fun k : Fin n → ℤ =>
      (if (fun i => (k i : ZMod N)) = 0 then
        formTermC n c L (fun i => -a i) k else 0).re :=
    hs.map Complex.reCLM Complex.reCLM.cont
  have hsum : (formCoeff (N := N) n c L a 0).re + formP (N := N) n c L 1 0 =
      ∑' k, ((if (fun i => (k i : ZMod N)) = 0 then
          formTermC n c L (fun i => -a i) k else 0).re +
        if (fun i => (k i : ZMod N)) = 0 then
          Real.exp (-(π * 1 * gq n c L k)) else 0) := by
    rw [hre, formP, ← hsre.tsum_add hP]
  have hnn : ∀ k, 0 ≤
      (if (fun i => (k i : ZMod N)) = 0 then
        formTermC n c L (fun i => -a i) k else 0).re +
      if (fun i => (k i : ZMod N)) = 0 then
        Real.exp (-(π * 1 * gq n c L k)) else 0 := by
    intro k
    split_ifs
    · rw [formTermC, re_cexp_real]
      have : Real.exp (-(π * gq n c L k)) =
          Real.exp (-(π * 1 * gq n c L k)) := by congr 1; ring
      rw [this]
      have hcos := abs_le.mp
        (Real.abs_cos_le_one (2 * π * ∑ i, (k i : ℝ) * (-a i)))
      nlinarith [hcos.1, (Real.exp_pos (-(π * 1 * gq n c L k))).le]
    · simp
  have hz : (fun i => ((0 : Fin n → ℤ) i : ZMod N)) = 0 :=
    funext fun i => by simp
  have h0 :
      ((if (fun i => ((0 : Fin n → ℤ) i : ZMod N)) = 0 then
          formTermC n c L (fun i => -a i) 0 else 0).re +
        (if (fun i => ((0 : Fin n → ℤ) i : ZMod N)) = 0 then
          Real.exp (-(π * 1 * gq n c L 0)) else 0)) = 2 := by
    rw [if_pos hz, if_pos hz, formTermC, re_cexp_real, gq_zero]
    norm_num
  have hge := (hsre.add hP).le_tsum (0 : Fin n → ℤ) (fun k _ => hnn k)
  have h2 : 2 ≤ (formCoeff (N := N) n c L a 0).re + formP (N := N) n c L 1 0 :=
    h0 ▸ hge.trans_eq hsum.symm
  linarith

theorem stdAddChar_int_sum {n : ℕ} (k : Fin n → ℤ) (y : Fin n → ZMod N) :
    ZMod.stdAddChar (∑ i, (k i : ZMod N) * y i) =
      Complex.exp (((2 * π * ∑ i, (k i : ℝ) * (y i).val / N : ℝ) : ℂ) *
        Complex.I) := by
  rw [addChar_sum_eq_prod]
  simp_rw [stdAddChar_intCast_mul]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp [mul_comm, mul_assoc, Finset.mul_sum]

theorem formTermC_shift {n : ℕ} (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ)
    (a u : Fin n → ℝ) (k : Fin n → ℤ) :
    formTermC n c L (fun i => u i - a i) k =
      formTermC n c L (fun i => -a i) k *
        Complex.exp (((2 * π * ∑ i, (k i : ℝ) * u i : ℝ) : ℂ) * Complex.I) := by
  simp only [formTermC]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  simp [mul_add, sub_eq_add_neg, add_comm, add_assoc, mul_comm,
    mul_left_comm, mul_assoc, sum_add_distrib, Finset.mul_sum]

/-- **Finite multi-dimensional Poisson expansion** of a form theta on `ZMod N`. -/
theorem formTheta_expansion {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (γ : Fin n → ZMod N) (x : ZMod N) :
    (formTheta n c L (fun i => ((γ i * x).val : ℝ) / N - a i) : ℂ) =
      ∑ ζ : Fin n → ZMod N, formCoeff (N := N) n c L a ζ *
        ZMod.stdAddChar ((∑ i, ζ i * γ i) * x) := by
  have hs := summable_formTermC hc L (fun i => ((γ i * x).val : ℝ) / N - a i)
  have hsa := summable_formTermC hc L (fun i => -a i)
  rw [← formThetaC_ofReal hc L]
  have hpt : ∀ k, formTermC n c L (fun i => ((γ i * x).val : ℝ) / N - a i) k =
      formTermC n c L (fun i => -a i) k *
        ZMod.stdAddChar (∑ i, (k i : ZMod N) * γ i * x) := by
    intro k
    rw [formTermC_shift]
    congr 1
    have hdiv : ∑ i, (k i : ℝ) * (((γ i * x).val : ℝ) / N) =
        ∑ i, (k i : ℝ) * (γ i * x).val / N :=
      sum_congr rfl fun i _ => by simp [div_eq_mul_inv, mul_assoc]
    rw [hdiv, ← stdAddChar_int_sum]
    congr 1
    exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  simp_rw [hpt]
  have hfiber : ∀ k, formTermC n c L (fun i => -a i) k *
        ZMod.stdAddChar (∑ i, (k i : ZMod N) * γ i * x) =
      ∑ ζ : Fin n → ZMod N,
        (if (fun i => (k i : ZMod N)) = ζ then
          formTermC n c L (fun i => -a i) k else 0) *
        ZMod.stdAddChar ((∑ i, ζ i * γ i) * x) := by
    intro k
    rw [Finset.sum_eq_single (fun i => (k i : ZMod N))]
    · rw [if_pos rfl]
      congr 2
      exact (sum_mul univ (fun i => (k i : ZMod N) * γ i) x).symm
    · intro ζ _ hne
      simp only [if_neg hne.symm, zero_mul]
    · intro h
      exact (h (mem_univ _)).elim
  simp_rw [hfiber]
  have hterm : ∀ ζ ∈ (univ : Finset (Fin n → ZMod N)),
      Summable fun k : Fin n → ℤ =>
        (if (fun i => (k i : ZMod N)) = ζ then
          formTermC n c L (fun i => -a i) k else 0) *
        ZMod.stdAddChar ((∑ i, ζ i * γ i) * x) :=
    fun ζ _ => (summable_formCoeff_term (N := N) hc L a ζ).mul_right _
  change ∑' k, ∑ ζ ∈ univ,
        (if (fun i => (k i : ZMod N)) = ζ then
          formTermC n c L (fun i => -a i) k else 0) *
        ZMod.stdAddChar ((∑ i, ζ i * γ i) * x) =
      ∑ ζ ∈ univ, formCoeff (N := N) n c L a ζ *
        ZMod.stdAddChar ((∑ i, ζ i * γ i) * x)
  rw [Summable.tsum_finsetSum hterm]
  refine sum_congr rfl fun ζ _ => ?_
  rw [formCoeff, tsum_mul_right]


omit [NeZero N] in
theorem formCoeff_zero_phase {n : ℕ} {c : Fin n → ℝ} (_hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) {t : ℝ} (_ht : 0 < t) (ζ : Fin n → ZMod N) :
    formCoeff (N := N) n (fun i => t * c i) L (fun _ => (0 : ℝ)) ζ =
      (formP (N := N) n c L t ζ : ℂ) := by
  rw [formCoeff, formP, Complex.ofReal_tsum]
  refine tsum_congr fun k => ?_
  split_ifs
  · rw [formTermC]
    simp only [neg_zero, mul_zero, sum_const_zero, Complex.ofReal_zero,
      zero_mul, add_zero, Complex.ofReal_exp, gq_smul]
    congr 1
    push_cast
    ring
  · rfl

/-! ### The §17.1 datum (`S = 0`) as `GData` -/

variable (N) in
/-- A §17.1 datum with `S = 0`: frequencies, a positive-definite width form in
`U D Uᵀ` coordinates, and real phases. -/
structure FormData where
  n : ℕ
  γ : Fin n → ZMod N
  c : Fin n → ℝ
  L : Fin n → Fin n → ℝ
  a : Fin n → ℝ
  c_pos : ∀ i, 0 < c i

namespace FormData

variable (d : FormData N)

/-- The unnormalised weight at `x`. -/
def wt (x : ZMod N) : ℝ :=
  formTheta d.n d.c d.L (fun i => ((d.γ i * x).val : ℝ) / N - d.a i)

/-- The phase-free weight at width scale `t`. -/
def pfwt (t : ℝ) (x : ZMod N) : ℝ :=
  formTheta d.n (fun i => t * d.c i) d.L
    (fun i => ((d.γ i * x).val : ℝ) / N)

end FormData

/-- `FormData` as a general datum: the `GData` fields are proved from
multi-dimensional Poisson positivity and residue regrouping. -/
def GData.ofForm (d : FormData N) : GData N where
  n := d.n
  γ := d.γ
  c := formCoeff (N := N) d.n d.c d.L d.a
  P t := formP (N := N) d.n d.c d.L t
  wt := d.wt
  pfwt t := if h : 0 < t then d.pfwt t else fun _ => 0
  wt_nonneg x := formTheta_nonneg d.c_pos d.L _
  wt_eq x := formTheta_expansion d.c_pos d.L d.a d.γ x
  pfwt_nonneg t ht x := by
    rw [dif_pos ht]
    exact formTheta_nonneg (fun i => mul_pos ht (d.c_pos i)) d.L _
  pfwt_eq t ht x := by
    rw [dif_pos ht]
    have h := formTheta_expansion (fun i => mul_pos ht (d.c_pos i)) d.L
      (fun _ => (0 : ℝ)) d.γ x
    have hθ : formTheta d.n (fun i => t * d.c i) d.L
        (fun i => ((d.γ i * x).val : ℝ) / N - 0) = d.pfwt t x := by
      simp [FormData.pfwt]
    rw [hθ] at h
    refine h.trans (sum_congr rfl fun ζ _ => ?_)
    rw [formCoeff_zero_phase d.c_pos d.L ht]
  P_pos t ht ζ := formP_pos d.c_pos d.L ht ζ
  norm_c_le ζ := norm_formCoeff_le d.c_pos d.L d.a ζ
  re_c_zero := re_formCoeff_zero d.c_pos d.L d.a
  rpow_le t ht ht1 ζ := formP_rpow_le d.c_pos d.L ht ht1 ζ

theorem GData.ofForm_wt (d : FormData N) : (GData.ofForm d).wt = d.wt := rfl


variable (N) in
/-- **Theorem Q in coordinates.** A re-smoothing of every birth of a smooth
`FormData`, smooth and with no loss of relative mass, together with a size bound.
The intended map completes short primitive relations to a unimodular basis, writes
the form in `U D Uᵀ` coordinates, sums out the relation coordinates by
`gauss_poisson_cos`, and restores smoothness by `form_tail_le` at threshold `T`.
What remains is that construction, with a useful `K` (Theorem Q(iv): `T^{-r}`). -/
structure FormCoordQ (X : Finset (ZMod N)) (ε ct K : ℝ) where
  requot : FormData N → ZMod N → ZMod N → FormData N
  smooth : ∀ d θ s, gSmooth N ε ct (GData.ofForm d) →
    gSmooth N ε ct (GData.ofForm (requot d θ s))
  ratio : ∀ d θ s, gSmooth N ε ct (GData.ofForm d) →
    relRatio X (fun x => (GData.ofForm d).wt x *
      tbFac N 1 (θ * x - s)) ≤ relRatio X (GData.ofForm (requot d θ s)).wt
  size : ∀ d θ s, gSmooth N ε ct (GData.ofForm d) →
    K * gColl (GData.ofForm d) ≤ gColl (GData.ofForm (requot d θ s))


end

end Erdos142Lean.CapSet.BigJump
