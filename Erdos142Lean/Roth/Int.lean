/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Erdos142Lean.ForMathlib.Combinatorics.ThreeAPFreeAffine
import Erdos142Lean.ForMathlib.Fourier.ThreeAP

/-!
# Roth's theorem on the integers: Fourier-analytic building blocks

## Main results

* `Erdos142Lean.Roth.exists_large_coeff_int`: a large non-trivial Fourier coefficient on `ZMod M`
  for 3AP-free subsets of `{0, …, n-1}`.
* `Erdos142Lean.Roth.addChar_zmod_eq_exp`: every character of `ZMod M` is `y ↦ exp(2πi r y / M)`.
* `Erdos142Lean.Roth.norm_exp_progression_sub_le`: near-constancy of characters along
  progressions.
* `Erdos142Lean.Roth.dirichlet_zmod`: Dirichlet approximation in the form used by Roth.
-/

namespace Erdos142Lean.Roth

open Finset Erdos142Lean Erdos142Lean.Fourier

/-- **Large Fourier coefficient for integer sets.** If `A ⊆ {0,…,n-1}` is 3-AP-free, `M` is odd,
`2n ≤ M` and `M < |A|²`, then some non-trivial character `χ` of `ZMod M` has
`‖∑_{a ∈ A} χ(a)‖ ≥ |A|²/M - 1`. -/
theorem exists_large_coeff_int {A : Finset ℕ} {n M : ℕ} [NeZero M] (hodd : Odd M)
    (hAn : ∀ a ∈ A, a < n) (hM : 2 * n ≤ M) (hA : ThreeAPFree (A : Set ℕ))
    (hbig : (M : ℝ) < (A.card : ℝ) ^ 2) :
    ∃ χ : AddChar (ZMod M) ℂ, χ ≠ 0 ∧
      (A.card : ℝ) ^ 2 / M - 1 ≤ ‖∑ a ∈ A, χ (a : ZMod M)‖ := by
  have hAM : ∀ a ∈ A, a < M := fun a ha => by have := hAn a ha; omega
  set A' := A.image (fun a : ℕ => (a : ZMod M))
  have hcard := card_image_cast_zmod hAM
  have hfree := threeAPFree_cast_zmod hAn hM hA
  have hoddG : Odd (Fintype.card (ZMod M)) := by rwa [ZMod.card]
  have hbig' : (Fintype.card (ZMod M) : ℝ) < (A'.card : ℝ) ^ 2 := by
    rw [ZMod.card, hcard]; exact hbig
  obtain ⟨χ, hχ, hle⟩ := exists_large_fourier_coeff hoddG A' hfree hbig'
  refine ⟨χ, hχ, ?_⟩
  rw [ZMod.card, hcard] at hle
  have : fhat (ind A') χ = ∑ a ∈ A, χ (a : ZMod M) := by
    unfold fhat ind
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image]
    intro x hx y hy hxy
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hAM x hx),
      Nat.mod_eq_of_lt (hAM y hy)] at hxy
    exact hxy
  rwa [this] at hle

/- ### Characters of `ZMod M` and near-constancy -/

/-- Every complex character of `ZMod M` is `y ↦ exp(2π i r y / M)` for some `r`. -/
theorem addChar_zmod_eq_exp {M : ℕ} [NeZero M] (χ : AddChar (ZMod M) ℂ) :
    ∃ r : ℕ, ∀ y : ℤ, χ (y : ZMod M) = Complex.exp (2 * Real.pi * Complex.I * (r * y / M)) := by
  have h0 : χ 1 ≠ 0 := by
    intro h; have := AddChar.norm_apply χ 1; simp [h] at this
  have hpow : χ 1 ^ M = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hmem : Units.mk0 (χ 1) h0 ∈ rootsOfUnity M ℂ := by
    rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val]; simpa using hpow
  obtain ⟨r, -, hr⟩ := (Complex.mem_rootsOfUnity M _).mp hmem
  refine ⟨r, fun y => ?_⟩
  have hy : (y : ZMod M) = y • (1 : ZMod M) := by simp
  rw [hy, AddChar.map_zsmul_eq_zpow, ← Units.val_mk0 h0, ← hr, ← Complex.exp_int_mul]
  congr 1; ring

/-- **Near-constancy along progressions.** For real `θ`, integers `m, j` and natural `q`,
`‖e(θ(a + q j)) - e(θ a)‖ ≤ 2π |j| |qθ - m|`, where `e(t) = exp(2π i t)`. -/
theorem norm_exp_progression_sub_le (θ a : ℝ) (q m j : ℤ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ * (a + q * j))) -
        Complex.exp (2 * Real.pi * Complex.I * (θ * a))‖ ≤
      2 * Real.pi * |(j : ℝ)| * |q * θ - m| := by
  have hsplit : Complex.exp (2 * Real.pi * Complex.I * (θ * (a + q * j))) =
      Complex.exp (2 * Real.pi * Complex.I * (θ * a)) *
        Complex.exp (Complex.I * ((2 * Real.pi * (j * (q * θ - m)) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    have hper : Complex.exp (2 * Real.pi * Complex.I * (θ * (a + q * j))) =
        Complex.exp (2 * Real.pi * Complex.I * (θ * (a + q * j)) -
          ((j * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    rw [hper]; congr 1; push_cast; ring
  rw [hsplit, ← mul_sub_one, norm_mul]
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (θ * a))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [h1, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos Real.pi_pos]
  ring_nf; rfl

/- ### Dirichlet approximation -/

/-- **Dirichlet** (in the form used for Roth): for any `r` and `M ≥ 1` and any `L ≥ 1` there is
`1 ≤ q ≤ L` and an integer `m` with `|q r / M - m| ≤ 1/(L+1)`. -/
theorem dirichlet_zmod (r : ℤ) (M L : ℕ) (hL : 0 < L) :
    ∃ q : ℕ, 0 < q ∧ q ≤ L ∧ ∃ m : ℤ, |(q : ℝ) * (r / M) - m| ≤ 1 / (L + 1) := by
  obtain ⟨q, hq0, hqL, h⟩ := Real.exists_nat_abs_mul_sub_round_le ((r : ℝ) / M) hL
  exact ⟨q, hq0, hqL, _, h⟩

end Erdos142Lean.Roth
