/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.ConvolutionAP

/-!
# Pointwise convolution almost periods are total-variation smoothing (`BIGJUMP_GENERAL.md` §78)

For `f(x) = ∑ₐ ν(a) 1_S(a + x)` (the Kelley–Meka quantity, with `ν = μ_{A₁} ∘ μ_{A₂}`), the
convolution error at a point is a pairing of `ν ∗ τ - ν` with `1_S`. Hence:

* `sum_conv_pairing`: `∑ₜ τ t ∑ₓ ν x h (x + t) = ∑_y (∑ₜ τ t ν (y - t)) h y`;
* `sum_filter_le_half_sum_abs`: if `∑ g = 0`, every partial sum of `g` is at most `½ ∑ |g|`;
* `sum_filter_pos_eq_half_sum_abs`: with equality on `{g > 0}`;
* `abs_conv_pairing_sub_le_tv`: the pointwise convolution error of `f` is at most the total
  variation `½ ∑ |ν ∗ τ - ν|`. By the equality case, this is sharp uniformly in `S`.

So (G1) in the uniform-in-`S` form is exactly: the difference measure `μ_{A₁} ∘ μ_{A₂}` is
`τ`-smooth in total variation.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem sum_conv_pairing (τ ν h : G → ℝ) :
    ∑ t, τ t * ∑ x, ν x * h (x + t) = ∑ y, (∑ t, τ t * ν (y - t)) * h y := by
  have hr : ∑ y, (∑ t, τ t * ν (y - t)) * h y = ∑ t, ∑ y, τ t * ν (y - t) * h y := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hr]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.addRight t) _ _ (fun x => by
    simp only [Equiv.coe_addRight, add_sub_cancel_right]; ring)

omit [AddCommGroup G] in
theorem sum_filter_le_half_sum_abs (g : G → ℝ) (hg : ∑ x, g x = 0) (S : Finset G) :
    ∑ x ∈ S, g x ≤ (1 / 2) * ∑ x, |g x| := by
  classical
  have hpos : ∑ x ∈ S, g x ≤ ∑ x, max (g x) 0 := by
    calc ∑ x ∈ S, g x ≤ ∑ x ∈ S, max (g x) 0 := Finset.sum_le_sum fun x _ => le_max_left _ _
      _ ≤ ∑ x, max (g x) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun x _ _ => le_max_right _ _)
  have hsplit : ∑ x, |g x| = 2 * ∑ x, max (g x) 0 - ∑ x, g x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases le_total 0 (g x) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  rw [hsplit, hg]
  linarith

omit [AddCommGroup G] in
theorem sum_filter_pos_eq_half_sum_abs (g : G → ℝ) (hg : ∑ x, g x = 0) :
    ∑ x ∈ Finset.univ.filter (fun x => 0 < g x), g x = (1 / 2) * ∑ x, |g x| := by
  classical
  have h1 : ∑ x ∈ Finset.univ.filter (fun x => 0 < g x), g x = ∑ x, max (g x) 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : 0 < g x
    · rw [if_pos h, max_eq_left h.le]
    · rw [if_neg h, max_eq_right (not_lt.mp h)]
  have hsplit : ∑ x, |g x| = 2 * ∑ x, max (g x) 0 - ∑ x, g x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases le_total 0 (g x) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  rw [h1, hsplit, hg]
  ring

/-- The pointwise convolution error of `f(x) = ∑ₐ ν a 1_S (a + x)` at `0` is at most the total
variation distance between `ν ∗ τ` and `ν`. -/
theorem abs_conv_pairing_sub_le_tv [DecidableEq G] (τ ν : G → ℝ) (hτ : ∑ t, τ t = 1)
    (S : Finset G) :
    |∑ t, τ t * ∑ x, ν x * (if x + t ∈ S then 1 else 0)
      - ∑ x, ν x * (if x ∈ S then 1 else 0)|
      ≤ (1 / 2) * ∑ y, |(∑ t, τ t * ν (y - t)) - ν y| := by
  classical
  set g : G → ℝ := fun y => (∑ t, τ t * ν (y - t)) - ν y with hgdef
  have hmass : ∑ y, g y = 0 := by
    have : ∑ y, ∑ t, τ t * ν (y - t) = ∑ y, ν y := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      have hs : ∀ t, ∑ y, ν (y - t) = ∑ y, ν y := fun t =>
        Fintype.sum_equiv (Equiv.subRight t) _ _ (fun y => rfl)
      simp_rw [hs, ← Finset.sum_mul, hτ, one_mul]
    simp only [hgdef, Finset.sum_sub_distrib, this, sub_self]
  have hpair := sum_conv_pairing τ ν (fun y => if y ∈ S then (1 : ℝ) else 0)
  have hdiff : ∑ t, τ t * ∑ x, ν x * (if x + t ∈ S then 1 else 0)
      - ∑ x, ν x * (if x ∈ S then 1 else 0) = ∑ y ∈ S, g y := by
    rw [hpair, ← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y => y ∈ S)]
    have h2 : ∑ y ∈ Finset.univ.filter (fun y => ¬ y ∈ S),
        ((∑ t, τ t * ν (y - t)) * (if y ∈ S then (1 : ℝ) else 0)
          - ν y * (if y ∈ S then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun y hy => by simp [(Finset.mem_filter.mp hy).2]
    rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp [hy, hgdef]
  rw [hdiff, abs_le]
  constructor
  · have hneg := sum_filter_le_half_sum_abs (fun y => -g y) (by simp [hmass]) S
    simp only [abs_neg, Finset.sum_neg_distrib] at hneg
    linarith
  · exact sum_filter_le_half_sum_abs g hmass S

end Erdos142Lean.KelleyMeka
