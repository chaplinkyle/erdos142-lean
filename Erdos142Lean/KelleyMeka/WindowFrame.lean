/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.PairingTV

/-!
# Window-adapted frames and modulated windows in total variation (`BIGJUMP_GENERAL.md` §79)

* `IsParseval`: a family `φ` with `∑ᵢ ⟨h, φᵢ⟩² = ∑ h²` for every `h`.
* `isParseval_delta`: the delta family is Parseval, so Parseval families exist on any finite set.
* `parseval_transport`: if `φ` is Parseval and `ν > 0`, the atoms `√ν · φᵢ` are Parseval for
  the weighted norm `∑ h² / ν` (the `χ²` norm). The frame bound is `1` in every dimension.
* `sum_abs_le_sqrt_mass_mul`: `∑ |h| ≤ √(∑ ν) · √(∑ h² / ν)`, so these coefficients control
  total variation.
* `sum_abs_sq_sub_sq_le`: the Hellinger step `∑ |a² − b²| ≤ ‖a − b‖₂‖a + b‖₂`.
* `tv_modulated_le`: a modulated window `ν · χ` is an approximate eigenvector of `τ∗` in total
  variation, with error `TV(τ∗ν, ν) + (∑ ν) · avgCtrl τ χ`. Only the average control of `χ`
  enters, which is dimension-free on Gaussian sub-windows.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

section Frames

variable {X ι : Type*} [Fintype X] [Fintype ι]

/-- A Parseval (normalised tight) family on a finite set. -/
def IsParseval (φ : ι → X → ℝ) : Prop :=
  ∀ h : X → ℝ, ∑ i, (∑ x, h x * φ i x) ^ 2 = ∑ x, h x ^ 2

theorem isParseval_delta [DecidableEq X] :
    IsParseval (fun (i : X) (x : X) => if i = x then (1 : ℝ) else 0) := by
  intro h
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_ite]

theorem parseval_transport {φ : ι → X → ℝ} (hφ : IsParseval φ) (ν : X → ℝ)
    (hν : ∀ x, 0 < ν x) (h : X → ℝ) :
    ∑ i, (∑ x, h x * (φ i x / Real.sqrt (ν x))) ^ 2 = ∑ x, h x ^ 2 / ν x := by
  have key := hφ (fun x => h x / Real.sqrt (ν x))
  have e1 : ∀ i, ∑ x, h x / Real.sqrt (ν x) * φ i x = ∑ x, h x * (φ i x / Real.sqrt (ν x)) :=
    fun i => Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∀ x, (h x / Real.sqrt (ν x)) ^ 2 = h x ^ 2 / ν x := fun x => by
    rw [div_pow, Real.sq_sqrt (hν x).le]
  simp only [e1, e2] at key
  exact key

omit [Fintype ι] in
theorem sum_abs_le_sqrt_mass_mul (ν h : X → ℝ) (hν : ∀ x, 0 < ν x) :
    ∑ x, |h x| ≤ Real.sqrt (∑ x, ν x) * Real.sqrt (∑ x, h x ^ 2 / ν x) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => Real.sqrt (ν x))
    (fun x => |h x| / Real.sqrt (ν x))
  have e1 : ∀ x, Real.sqrt (ν x) * (|h x| / Real.sqrt (ν x)) = |h x| := fun x => by
    have : Real.sqrt (ν x) ≠ 0 := (Real.sqrt_pos.mpr (hν x)).ne'
    field_simp
  have e2 : ∀ x, Real.sqrt (ν x) ^ 2 = ν x := fun x => Real.sq_sqrt (hν x).le
  have e3 : ∀ x, (|h x| / Real.sqrt (ν x)) ^ 2 = h x ^ 2 / ν x := fun x => by
    rw [div_pow, sq_abs, Real.sq_sqrt (hν x).le]
  simp only [e1, e2, e3] at cs
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun x _ => (hν x).le)]
  exact Real.le_sqrt_of_sq_le cs

omit [Fintype ι] in
/-- The Hellinger step of Hosseini–Kelley–Lovett (arXiv:2612.03344, Lemma 9):
`∑ |a² − b²| ≤ ‖a − b‖₂ · ‖a + b‖₂`, so `L²` closeness of square roots gives `L¹` closeness. -/
theorem sum_abs_sq_sub_sq_le (a b : X → ℝ) :
    ∑ x, |a x ^ 2 - b x ^ 2| ≤
      Real.sqrt (∑ x, (a x - b x) ^ 2) * Real.sqrt (∑ x, (a x + b x) ^ 2) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => |a x - b x|)
    (fun x => |a x + b x|)
  have e1 : ∀ x, |a x - b x| * |a x + b x| = |a x ^ 2 - b x ^ 2| := fun x => by
    rw [← abs_mul]; ring_nf
  simp only [e1, sq_abs] at cs
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun x _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le cs

end Frames

section Modulated

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem tv_modulated_le (τ ν : G → ℝ) (hτ : ∀ t, 0 ≤ τ t) (hν : ∀ x, 0 ≤ ν x)
    (χ : AddChar G ℂ) :
    ∑ y, ‖∑ t, (τ t : ℂ) * ((ν (y - t) : ℂ) * χ (y - t)) - (ν y : ℂ) * χ y‖ ≤
      ∑ y, |∑ t, τ t * ν (y - t) - ν y| + (∑ y, ν y) * avgCtrl τ χ := by
  have hpt : ∀ y, ‖∑ t, (τ t : ℂ) * ((ν (y - t) : ℂ) * χ (y - t)) - (ν y : ℂ) * χ y‖ ≤
      ∑ t, τ t * ν (y - t) * ‖1 - χ (-t)‖ + |∑ t, τ t * ν (y - t) - ν y| := by
    intro y
    have hsplit : ∑ t, (τ t : ℂ) * ((ν (y - t) : ℂ) * χ (y - t)) - (ν y : ℂ) * χ y
        = χ y * (∑ t, (τ t : ℂ) * (ν (y - t) : ℂ) * (χ (-t) - 1)
          + ((∑ t, τ t * ν (y - t) - ν y : ℝ) : ℂ)) := by
      have hχ : ∀ t, χ (y - t) = χ y * χ (-t) := fun t => by
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
      simp only [hχ]
      push_cast
      rw [mul_add, Finset.mul_sum, mul_sub, Finset.mul_sum, ← add_sub_assoc,
        ← Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun t _ => by ring
      · ring
    rw [hsplit, norm_mul, AddChar.norm_apply, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (hτ t), abs_of_nonneg (hν _), norm_sub_rev]
    · rw [Complex.norm_real, Real.norm_eq_abs]
  refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
  rw [Finset.sum_add_distrib, add_comm]
  refine add_le_add le_rfl (le_of_eq ?_)
  have hswap : ∑ y, ∑ t, τ t * ν (y - t) * ‖1 - χ (-t)‖
      = ∑ t, τ t * ‖1 - χ (-t)‖ * ∑ y, ν (y - t) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hshift : ∀ t, ∑ y, ν (y - t) = ∑ y, ν y := fun t =>
    Fintype.sum_equiv (Equiv.subRight t) _ _ (fun y => rfl)
  have hinv : ∑ t, τ t * ‖1 - χ (-t)‖ = avgCtrl τ χ := by
    rw [← avgCtrl_inv τ χ]
    rfl
  rw [hswap]
  simp only [hshift]
  rw [← Finset.sum_mul, hinv, mul_comm]

end Modulated

end Erdos142Lean.KelleyMeka
