/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Fourier.ThreeAP
/-!
# Spectral positivity: moments of spectrally nonnegative functions

A function on a finite abelian group `G` is *spectrally nonnegative* if it is a nonnegative
combination of characters, `g x = ∑_ψ c ψ ψ x` with `c ψ ≥ 0`. All its moments `∑_x g(x)^k` are
then nonnegative. The main example is the autocorrelation `f ∘ f`, whose spectral coefficients
are `|f̂ ψ|² / |G|`, and its balanced version `f ∘ f - (∑ f)²/|G|`.

This is the "spectral positivity" input of the Kelley–Meka bound for 3-AP-free sets: for odd
`k` it lets one pass from `‖g‖_k` to the positive part of `g` ("unbalancing").

## Main results

* `Erdos142Lean.Fourier.sum_pow_nonneg_of_spectral`: `0 ≤ ∑_x (∑_ψ c ψ ψ x)^k` when all
  `c ψ ≥ 0` (in `ℂ` with `ComplexOrder`).
* `Erdos142Lean.Fourier.card_mul_autocorr`: `|G| (f ∘ f)(x) = ∑_ψ |f̂ ψ|² ψ x`.
* `Erdos142Lean.Fourier.sum_autocorr_pow_nonneg`,
  `Erdos142Lean.Fourier.sum_balancedAutocorr_pow_nonneg`: the moments of `f ∘ f` and of
  `f ∘ f - (∑ f)²/|G|` are nonnegative, for real `f`.
* `Erdos142Lean.Fourier.sum_abs_pow_le_two_mul_sum_posPart_pow`: for odd `k`, if
  `∑ g^k ≥ 0` then `∑ |g|^k ≤ 2 ∑ (max g 0)^k`.

## References

* Z. Kelley, R. Meka, *Strong bounds for 3-progressions*, FOCS 2023.
* T. F. Bloom, O. Sisask, *An improvement to the Kelley–Meka bounds on three-term arithmetic
  progressions*, 2023.
-/

namespace Erdos142Lean.Fourier

open Finset ComplexConjugate
open scoped ComplexOrder

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
/-- A complex character takes unimodular values, so `conj (ψ z) = ψ (-z)`. -/
lemma conj_addChar_apply [Finite G] (ψ : AddChar G ℂ) (z : G) : conj (ψ z) = ψ (-z) := by
  have h1 : ‖ψ z‖ = 1 := AddChar.norm_apply ψ z
  have h0 : ψ z ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
  have h2 : ψ (-z) * ψ z = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have h3 : conj (ψ z) * ψ z = 1 := by
    rw [mul_comm, Complex.mul_conj', h1]; norm_num
  exact mul_right_cancel₀ h0 (h3.trans h2.symm)

/-- **Spectral positivity.** If `c ψ ≥ 0` for every character, then every moment of
`g x = ∑_ψ c ψ ψ x` is nonnegative: `0 ≤ ∑_x g(x)^k`. -/
theorem sum_pow_nonneg_of_spectral (c : AddChar G ℂ → ℂ) (hc : ∀ ψ, 0 ≤ c ψ) (k : ℕ) :
    0 ≤ ∑ x, (∑ ψ, c ψ * ψ x) ^ k := by
  have hexp : ∀ x : G, (∑ ψ, c ψ * ψ x) ^ k =
      ∑ φ ∈ Fintype.piFinset fun _ : Fin k => (univ : Finset (AddChar G ℂ)),
        (∏ i, c (φ i)) * (∑ i, φ i) x := by
    intro x
    rw [← Fin.prod_const, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [AddChar.sum_apply, Finset.prod_mul_distrib]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun φ _ => ?_
  rw [← Finset.mul_sum, AddChar.sum_eq_ite]
  refine mul_nonneg (Finset.prod_nonneg fun i _ => hc _) ?_
  split_ifs
  · exact_mod_cast Nat.zero_le _
  · exact le_rfl

/-- The autocorrelation `(f ∘ f)(x) = ∑_y f y · conj (f (y + x))`. -/
noncomputable def autocorr (f : G → ℂ) (x : G) : ℂ := ∑ y, f y * conj (f (y + x))

/-- **Spectral expansion of the autocorrelation.** `|G| (f ∘ f)(x) = ∑_ψ |f̂ ψ|² ψ x`. -/
theorem card_mul_autocorr (f : G → ℂ) (x : G) :
    (Fintype.card G : ℂ) * autocorr f x = ∑ ψ, (fhat f ψ * conj (fhat f ψ)) * ψ x := by
  classical
  have hR : ∀ ψ : AddChar G ℂ, (fhat f ψ * conj (fhat f ψ)) * ψ x =
      ∑ y, ∑ z, f y * conj (f z) * ψ (y - z + x) := by
    intro ψ
    rw [fhat, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, conj_addChar_apply, sub_eq_add_neg, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun ψ _ => hR ψ]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := AddChar G ℂ), ← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  rw [autocorr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (y + x)]
  · rw [if_pos (by abel)]; ring
  · intro z _ hz
    rw [if_neg, mul_zero]
    intro h; apply hz
    rw [← sub_eq_zero, show z - (y + x) = -(y - z + x) by abel, h, neg_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `z conj z = |z|²` is nonnegative. -/
lemma zero_le_mul_conj (z : ℂ) : 0 ≤ z * conj z := by
  rw [Complex.mul_conj]; exact_mod_cast Complex.normSq_nonneg z

/-- **The moments of an autocorrelation are nonnegative.** -/
theorem sum_autocorr_pow_nonneg' (f : G → ℂ) (k : ℕ) : 0 ≤ ∑ x, autocorr f x ^ k := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hc : ∀ ψ : AddChar G ℂ, 0 ≤ (Fintype.card G : ℂ)⁻¹ * (fhat f ψ * conj (fhat f ψ)) := by
    intro ψ
    refine mul_nonneg ?_ (zero_le_mul_conj _)
    have : (Fintype.card G : ℂ)⁻¹ = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact_mod_cast (inv_pos.mpr hG).le
  have hG0 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  have heq : ∀ x, autocorr f x =
      ∑ ψ, (Fintype.card G : ℂ)⁻¹ * (fhat f ψ * conj (fhat f ψ)) * ψ x := by
    intro x
    have h := card_mul_autocorr f x
    calc autocorr f x = (Fintype.card G : ℂ)⁻¹ * ((Fintype.card G : ℂ) * autocorr f x) := by
          field_simp
      _ = ∑ ψ, (Fintype.card G : ℂ)⁻¹ * (fhat f ψ * conj (fhat f ψ)) * ψ x := by
          rw [h, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ψ _ => by ring
  simp_rw [heq]
  exact sum_pow_nonneg_of_spectral _ hc k

/-- The real autocorrelation `∑_y f y f (y + x)` of a real function. -/
def autocorrR (f : G → ℝ) (x : G) : ℝ := ∑ y, f y * f (y + x)

lemma autocorrR_ofReal (f : G → ℝ) (x : G) :
    ((autocorrR f x : ℝ) : ℂ) = autocorr (fun y => (f y : ℂ)) x := by
  simp [autocorrR, autocorr]

/-- **Spectral positivity, real form.** For real `f`, `0 ≤ ∑_x (∑_y f y f (y + x))^k`. -/
theorem sum_autocorr_pow_nonneg (f : G → ℝ) (k : ℕ) : 0 ≤ ∑ x, autocorrR f x ^ k := by
  have h := sum_autocorr_pow_nonneg' (fun y => (f y : ℂ)) k
  simp_rw [← autocorrR_ofReal] at h
  exact_mod_cast h

/-- **Balanced spectral positivity.** For real `f`, the balanced autocorrelation
`g x = ∑_y f y f (y + x) - (∑ f)²/|G|` has nonnegative moments `∑_x g(x)^k`. -/
theorem sum_balancedAutocorr_pow_nonneg (f : G → ℝ) (k : ℕ) :
    0 ≤ ∑ x, (autocorrR f x - (∑ y, f y) ^ 2 / Fintype.card G) ^ k := by
  classical
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hG0 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  set F : G → ℂ := fun y => (f y : ℂ)
  let c : AddChar G ℂ → ℂ := fun ψ =>
    if ψ = 0 then 0 else (Fintype.card G : ℂ)⁻¹ * (fhat F ψ * conj (fhat F ψ))
  have hc : ∀ ψ, 0 ≤ c ψ := by
    intro ψ
    simp only [c]
    split_ifs
    · exact le_rfl
    · refine mul_nonneg ?_ (zero_le_mul_conj _)
      have : (Fintype.card G : ℂ)⁻¹ = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this]; exact_mod_cast (inv_pos.mpr hG).le
  have hzero : fhat F 0 = ((∑ y, f y : ℝ) : ℂ) := by simp [fhat, F]
  have heq : ∀ x, (((autocorrR f x - (∑ y, f y) ^ 2 / Fintype.card G) : ℝ) : ℂ) =
      ∑ ψ, c ψ * ψ x := by
    intro x
    have h1 : ∑ ψ, c ψ * ψ x = ∑ ψ, (Fintype.card G : ℂ)⁻¹ * (fhat F ψ * conj (fhat F ψ)) * ψ x -
        (Fintype.card G : ℂ)⁻¹ * (fhat F 0 * conj (fhat F 0)) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : AddChar G ℂ)),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : AddChar G ℂ))]
      simp only [c, if_pos rfl, add_zero, AddChar.zero_apply, mul_one]
      rw [add_sub_cancel_right]
      refine Finset.sum_congr rfl fun ψ hψ => ?_
      rw [if_neg (Finset.ne_of_mem_erase hψ)]
    have h2 : ∑ ψ, (Fintype.card G : ℂ)⁻¹ * (fhat F ψ * conj (fhat F ψ)) * ψ x =
        (Fintype.card G : ℂ)⁻¹ * ((Fintype.card G : ℂ) * autocorr F x) := by
      rw [card_mul_autocorr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ψ _ => by ring
    rw [h1, h2, hzero, ← autocorrR_ofReal, Complex.conj_ofReal]
    push_cast
    field_simp
  have h := sum_pow_nonneg_of_spectral c hc k
  simp_rw [← heq] at h
  exact_mod_cast h

/-- **Unbalancing, first step.** For odd `k`, if `∑ g^k ≥ 0` then the `k`-th absolute moment is
controlled by the positive part: `∑ |g|^k ≤ 2 ∑ (max g 0)^k`. -/
theorem sum_abs_pow_le_two_mul_sum_posPart_pow {ι : Type*} (s : Finset ι) (g : ι → ℝ) {k : ℕ}
    (hk : Odd k) (hpos : 0 ≤ ∑ i ∈ s, g i ^ k) :
    ∑ i ∈ s, |g i| ^ k ≤ 2 * ∑ i ∈ s, max (g i) 0 ^ k := by
  have hpt : ∀ i, |g i| ^ k + g i ^ k = 2 * max (g i) 0 ^ k := by
    intro i
    rcases le_or_gt 0 (g i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_neg h, max_eq_right h.le, hk.neg_pow, zero_pow hk.pos.ne']; ring
  have := Finset.sum_congr rfl fun i (_ : i ∈ s) => hpt i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
  linarith

end Erdos142Lean.Fourier
