/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Fourier.SpectralPositivity
import Mathlib.Algebra.Order.Chebyshev

/-!
# Even moments are controlled by the absolute spectrum

For `h x = ∑_ψ a ψ ψ x` on a finite abelian group, the even moments satisfy
`∑_x |h x|^(2m) ≤ ∑_x |∑_ψ |a ψ| ψ x|^(2m)`: expanding both sides gives the same sum over
additive relations `ψ₁ + ⋯ + ψₘ = φ₁ + ⋯ + φₘ`, and the triangle inequality compares the
weights. In the Kelley–Meka argument this lets one replace the convolution `1_A ∗ 1_A`
(coefficients `f̂²`) by the autocorrelation `1_A ∘ 1_A` (coefficients `|f̂|²`), to which
spectral positivity applies.

We also record the elementary Hölder step `|∑_{x ∈ C} g x|^(n+1) ≤ |C|^n ∑_x |g x|^(n+1)`.

## Main results

* `Erdos142Lean.Fourier.sum_specFun_pow_mul_pow`: the expansion of `∑_x h(x)^m h'(x)^m`.
* `Erdos142Lean.Fourier.sum_norm_specFun_pow_le`: the even-moment comparison.
* `Erdos142Lean.Fourier.abs_sum_pow_le_card_pow_mul_sum`: the Hölder step.
-/

namespace Erdos142Lean.Fourier

open Finset ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The function with spectral coefficients `a`: `specFun a x = ∑_ψ a ψ ψ x`. -/
noncomputable def specFun (a : AddChar G ℂ → ℂ) (x : G) : ℂ := ∑ ψ, a ψ * ψ x

/-- `m`-th power of `specFun a`, expanded over `m`-tuples of characters. -/
lemma specFun_pow (a : AddChar G ℂ → ℂ) (m : ℕ) (x : G) :
    specFun a x ^ m = ∑ φ ∈ Fintype.piFinset fun _ : Fin m => (univ : Finset (AddChar G ℂ)),
      (∏ i, a (φ i)) * (∑ i, φ i) x := by
  rw [specFun, ← Fin.prod_const, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [AddChar.sum_apply, Finset.prod_mul_distrib]

/-- **Expansion of mixed moments.** `∑_x (specFun a x)^m (specFun b x)^m` equals `|G|` times the
weighted number of solutions of `ψ₁ + ⋯ + ψₘ + φ₁ + ⋯ + φₘ = 0`. -/
theorem sum_specFun_pow_mul_pow (a b : AddChar G ℂ → ℂ) (m : ℕ) :
    ∑ x, specFun a x ^ m * specFun b x ^ m =
      (Fintype.card G : ℂ) *
        ∑ φ ∈ Fintype.piFinset fun _ : Fin m => (univ : Finset (AddChar G ℂ)),
          ∑ φ' ∈ Fintype.piFinset fun _ : Fin m => (univ : Finset (AddChar G ℂ)),
            if (∑ i, φ i) + ∑ i, φ' i = 0 then (∏ i, a (φ i)) * ∏ i, b (φ' i) else 0 := by
  classical
  simp_rw [specFun_pow, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ' _ => ?_
  have : ∀ x : G, (∏ i, a (φ i)) * (∑ i, φ i) x * ((∏ i, b (φ' i)) * (∑ i, φ' i) x) =
      ((∏ i, a (φ i)) * ∏ i, b (φ' i)) * ((∑ i, φ i) + ∑ i, φ' i) x := by
    intro x; rw [AddChar.add_apply]; ring
  simp_rw [this, ← Finset.mul_sum, AddChar.sum_eq_ite]
  split_ifs <;> ring

omit [Fintype G] in
/-- Conjugating `specFun` reflects the coefficients. -/
lemma conj_specFun [Fintype G] (a : AddChar G ℂ → ℂ) (x : G) :
    conj (specFun a x) = specFun (fun ψ => conj (a (-ψ))) x := by
  rw [specFun, specFun, map_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun ψ => ?_
  simp [conj_addChar_apply]

/-- `‖z‖^(2m) = z^m (conj z)^m` as complex numbers. -/
lemma norm_pow_two_mul_eq (z : ℂ) (m : ℕ) :
    ((‖z‖ ^ (2 * m) : ℝ) : ℂ) = z ^ m * conj z ^ m := by
  rw [← mul_pow, Complex.mul_conj', pow_mul]; push_cast; ring

/-- **Even moments are dominated by the absolute spectrum.**
`∑_x ‖∑_ψ a ψ ψ x‖^(2m) ≤ ∑_x ‖∑_ψ ‖a ψ‖ ψ x‖^(2m)`. -/
theorem sum_norm_specFun_pow_le (a : AddChar G ℂ → ℂ) (m : ℕ) :
    ∑ x, ‖specFun a x‖ ^ (2 * m) ≤ ∑ x, ‖specFun (fun ψ => (‖a ψ‖ : ℂ)) x‖ ^ (2 * m) := by
  classical
  set P := Fintype.piFinset fun _ : Fin m => (univ : Finset (AddChar G ℂ))
  have key : ∀ c : AddChar G ℂ → ℂ, ((∑ x, ‖specFun c x‖ ^ (2 * m) : ℝ) : ℂ) =
      (Fintype.card G : ℂ) * ∑ φ ∈ P, ∑ φ' ∈ P, if (∑ i, φ i) + ∑ i, φ' i = 0 then
        (∏ i, c (φ i)) * ∏ i, conj (c (-φ' i)) else 0 := by
    intro c
    rw [Complex.ofReal_sum]
    simp_rw [norm_pow_two_mul_eq, conj_specFun]
    exact sum_specFun_pow_mul_pow _ _ m
  have hL := congrArg norm (key a)
  have hR := key fun ψ => (‖a ψ‖ : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    at hL
  rw [hL]
  have hR' : (∑ x, ‖specFun (fun ψ => (‖a ψ‖ : ℂ)) x‖ ^ (2 * m) : ℝ) =
      (Fintype.card G : ℝ) * ∑ φ ∈ P, ∑ φ' ∈ P, if (∑ i, φ i) + ∑ i, φ' i = 0 then
        (∏ i, ‖a (φ i)‖) * ∏ i, ‖a (-φ' i)‖ else 0 := by
    apply Complex.ofReal_injective
    rw [hR]; push_cast
    congr 1
    refine Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun φ' _ => ?_
    split_ifs
    · simp [Complex.conj_ofReal]
    · rfl
  rw [hR', norm_mul, Complex.norm_natCast]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun φ _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun φ' _ => ?_)
  split_ifs
  · rw [norm_mul, norm_prod, norm_prod]
    simp
  · simp

/-- **Hölder step.** `|∑_{x ∈ C} g x|^(n+1) ≤ |C|^n ∑_x |g x|^(n+1)`. -/
theorem abs_sum_pow_le_card_pow_mul_sum {ι : Type*} [Fintype ι] (C : Finset ι) (g : ι → ℝ)
    (n : ℕ) : |∑ x ∈ C, g x| ^ (n + 1) ≤ (C.card : ℝ) ^ n * ∑ x, |g x| ^ (n + 1) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp only [Finset.sum_empty, abs_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, Finset.card_empty, Nat.cast_zero]
    rcases n with _ | n
    · simp only [pow_zero, one_mul]; positivity
    · simp
  have hcard : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have h1 := pow_sum_div_card_le_sum_pow (s := C) (f := fun x => |g x|)
    (fun _ _ => abs_nonneg _) n
  rw [div_le_iff₀ (pow_pos hcard n)] at h1
  calc |∑ x ∈ C, g x| ^ (n + 1) ≤ (∑ x ∈ C, |g x|) ^ (n + 1) := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ x ∈ C, |g x| ^ (n + 1)) * (C.card : ℝ) ^ n := h1
    _ ≤ (C.card : ℝ) ^ n * ∑ x, |g x| ^ (n + 1) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun _ _ _ => by positivity) (by positivity)

/-! ### Convolution versus autocorrelation -/

/-- The convolution `(f ∗ f)(x) = ∑_y f y f (x - y)` of a complex function. -/
noncomputable def conv (f : G → ℂ) (x : G) : ℂ := ∑ y, f y * f (x - y)

/-- The convolution `(f ∗ f)(x) = ∑_y f y f (x - y)` of a real function. -/
def convR (f : G → ℝ) (x : G) : ℝ := ∑ y, f y * f (x - y)

/-- **Spectral expansion of the convolution.** `|G| (f ∗ f)(x) = ∑_ψ f̂(ψ)² ψ(-x)`. -/
theorem card_mul_conv (f : G → ℂ) (x : G) :
    (Fintype.card G : ℂ) * conv f x = ∑ ψ, fhat f ψ ^ 2 * ψ (-x) := by
  classical
  have hR : ∀ ψ : AddChar G ℂ, fhat f ψ ^ 2 * ψ (-x) =
      ∑ y, ∑ z, f y * f z * ψ (y + z - x) := by
    intro ψ
    rw [sq, fhat, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun ψ _ => hR ψ, Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := AddChar G ℂ), ← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  rw [conv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (x - y)]
  · rw [if_pos (by abel)]; ring
  · intro z _ hz
    rw [if_neg, mul_zero]
    intro h; apply hz
    rw [← sub_eq_zero, show z - (x - y) = y + z - x by abel, h]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Dropping the trivial character from a spectral expansion. -/
lemma specFun_ite_zero [DecidableEq (AddChar G ℂ)] (c : AddChar G ℂ → ℂ) (x : G) :
    specFun (fun ψ => if ψ = 0 then 0 else c ψ) x = specFun c x - c 0 := by
  rw [specFun, specFun, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : AddChar G ℂ)),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : AddChar G ℂ))]
  rw [if_pos rfl, zero_mul, add_zero, AddChar.zero_apply, mul_one, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun ψ hψ => by rw [if_neg (Finset.ne_of_mem_erase hψ)]

/-- For a real function, `f̂(-ψ) = conj (f̂ ψ)`. -/
lemma fhat_neg_ofReal (f : G → ℝ) (ψ : AddChar G ℂ) :
    fhat (fun y => (f y : ℂ)) (-ψ) = conj (fhat (fun y => (f y : ℂ)) ψ) := by
  simp only [fhat, map_sum, map_mul, Complex.conj_ofReal, conj_addChar_apply,
    AddChar.neg_apply]

/-- **Convolution versus autocorrelation (Kelley–Meka).** For a real function `f` and its
mean-square `S²/|G|` (`S = ∑ f`), the even moments of the balanced convolution are at most those
of the balanced autocorrelation:
`∑_x |f ∗ f (x) - S²/|G||^(2m) ≤ ∑_x |f ∘ f (x) - S²/|G||^(2m)`. -/
theorem sum_convR_sub_pow_le (f : G → ℝ) (m : ℕ) :
    ∑ x, |convR f x - (∑ y, f y) ^ 2 / Fintype.card G| ^ (2 * m) ≤
      ∑ x, |autocorrR f x - (∑ y, f y) ^ 2 / Fintype.card G| ^ (2 * m) := by
  classical
  set F : G → ℂ := fun y => (f y : ℂ) with hF
  set N : ℝ := (Fintype.card G : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set S : ℝ := ∑ y, f y with hS
  have hzero : fhat F 0 = (S : ℂ) := by simp [fhat, F, S]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  let a : AddChar G ℂ → ℂ := fun ψ => if ψ = 0 then 0 else conj (fhat F ψ) ^ 2
  have hnorm : (fun ψ => (‖a ψ‖ : ℂ)) =
      fun ψ => if ψ = 0 then 0 else ((‖fhat F ψ‖ : ℂ) ^ 2) := by
    funext ψ
    simp only [a]
    split_ifs <;> simp
  have hA : ∀ x, ((N * (convR f x - S ^ 2 / N) : ℝ) : ℂ) = specFun a x := by
    intro x
    rw [specFun_ite_zero, specFun]
    have h1 : ∑ ψ, conj (fhat F ψ) ^ 2 * ψ x = (N : ℂ) * conv F x := by
      rw [hN, Complex.ofReal_natCast, card_mul_conv]
      refine Fintype.sum_equiv (Equiv.neg _) _ _ fun ψ => ?_
      simp [hF, fhat_neg_ofReal]
    rw [h1, hzero, Complex.conj_ofReal]
    simp only [conv, convR, F]
    push_cast
    field_simp
  have hB : ∀ x, ((N * (autocorrR f x - S ^ 2 / N) : ℝ) : ℂ) =
      specFun (fun ψ => (‖a ψ‖ : ℂ)) x := by
    intro x
    rw [hnorm, specFun_ite_zero, specFun]
    have h1 : ∑ ψ, (‖fhat F ψ‖ : ℂ) ^ 2 * ψ x = (N : ℂ) * autocorr F x := by
      rw [hN, Complex.ofReal_natCast, card_mul_autocorr]
      exact Finset.sum_congr rfl fun ψ _ => by rw [Complex.mul_conj']
    rw [h1, hzero, ← autocorrR_ofReal]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    field_simp
    rw [← Complex.ofReal_pow (|S|), sq_abs, Complex.ofReal_pow]
  have key := sum_norm_specFun_pow_le a m
  simp_rw [← hA, ← hB, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hN0,
    mul_pow, ← Finset.mul_sum] at key
  exact le_of_mul_le_mul_left key (by positivity)

end Erdos142Lean.Fourier
