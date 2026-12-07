/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.WindowFrame

/-!
# Local-ready pieces of Hosseini–Kelley–Lovett (arXiv:2612.03344) (`BIGJUMP_GENERAL.md` §80)

* `gibbs_sum_le`: `∑ φ log(π/φ) ≤ ∑ π − ∑ φ` for `π > 0` (Gibbs, via `log z ≤ z − 1`).
* `lee_upper_rel`: the upper bound in HKL Lemma 8 (Lee's exponential approximation), relative to an
  arbitrary reference probability `ν > 0`: for `π = ν eʰ / Z`, `∑ (φ − π) h ≤ KL(φ ‖ ν)`. No
  dimension enters, so the step is local-ready with the window `ν` as reference.
* `kl_le_log_of_le`: `KL(φ ‖ ν) ≤ log R` when `φ ≤ R ν` (e.g. `R = 1/α′` for `μ_A` inside a window).
* `tv_conv_contract`: convolution by a nonnegative `φ` contracts `ℓ¹` by `∑ φ` (HKL Step 2).
* `affinity_avg_le_conv`: the averaged per-shift Hellinger affinity is at most the affinity of the
  convolution. So every per-shift (Hellinger/`L²`) certificate upper-bounds the convolution
  distance, and the Jensen gap is where a dimension-free convolution bound can hide.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

section Gibbs

variable {X : Type*} [Fintype X]

theorem gibbs_sum_le (φ π : X → ℝ) (hφ : ∀ x, 0 ≤ φ x) (hπ : ∀ x, 0 < π x) :
    ∑ x, φ x * Real.log (π x / φ x) ≤ ∑ x, π x - ∑ x, φ x := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (hφ x).eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using (hπ x).le
  · have := Real.log_le_sub_one_of_pos (div_pos (hπ x) hpos)
    calc φ x * Real.log (π x / φ x) ≤ φ x * (π x / φ x - 1) :=
          mul_le_mul_of_nonneg_left this hpos.le
      _ = π x - φ x := by field_simp

theorem lee_upper_rel (φ ν h π : X → ℝ) (Z : ℝ) (hφ : ∀ x, 0 ≤ φ x) (hφ1 : ∑ x, φ x = 1)
    (hν : ∀ x, 0 < ν x) (hν1 : ∑ x, ν x = 1)
    (hZ : Z = ∑ x, ν x * Real.exp (h x)) (hπ : ∀ x, π x = ν x * Real.exp (h x) / Z) :
    ∑ x, (φ x - π x) * h x ≤ ∑ x, φ x * Real.log (φ x / ν x) := by
  have hZpos : 0 < Z := by
    rw [hZ]
    exact Finset.sum_pos (fun x _ => mul_pos (hν x) (Real.exp_pos _))
      (Finset.nonempty_of_sum_ne_zero (by rw [hν1]; norm_num))
  have hπpos : ∀ x, 0 < π x := fun x => by
    rw [hπ]; exact div_pos (mul_pos (hν x) (Real.exp_pos _)) hZpos
  have hπ1 : ∑ x, π x = 1 := by
    simp only [hπ, ← Finset.sum_div, ← hZ]; exact div_self hZpos.ne'
  have hlog : ∀ x, Real.log (π x / ν x) = h x - Real.log Z := fun x => by
    rw [hπ, mul_div_assoc, mul_div_cancel_left₀ _ (hν x).ne', Real.log_div (Real.exp_pos _).ne'
      hZpos.ne', Real.log_exp]
  -- `∑ π log(π/ν) ≥ 0`
  have hKLπ : 0 ≤ ∑ x, π x * Real.log (π x / ν x) := by
    have g := gibbs_sum_le π ν (fun x => (hπpos x).le) hν
    rw [hν1, hπ1, sub_self] at g
    have e : ∀ x, π x * Real.log (π x / ν x) = -(π x * Real.log (ν x / π x)) := fun x => by
      rw [← inv_div, Real.log_inv]; ring
    simp only [e, Finset.sum_neg_distrib]
    linarith
  -- `∑ φ log(π/ν) ≤ ∑ φ log(φ/ν)`
  have hcross : ∑ x, φ x * Real.log (π x / ν x) ≤ ∑ x, φ x * Real.log (φ x / ν x) := by
    have key : ∀ x, φ x * Real.log (π x / ν x) ≤
        φ x * Real.log (φ x / ν x) + (π x - φ x) := by
      intro x
      rcases (hφ x).eq_or_lt with h0 | hpos
      · rw [← h0]; simpa using (hπpos x).le
      · have hsplit : Real.log (π x / ν x) = Real.log (π x / φ x) + Real.log (φ x / ν x) := by
          rw [← Real.log_mul (div_pos (hπpos x) hpos).ne' (div_pos hpos (hν x)).ne']
          congr 1; field_simp
        have := Real.log_le_sub_one_of_pos (div_pos (hπpos x) hpos)
        rw [hsplit, mul_add]
        have : φ x * Real.log (π x / φ x) ≤ π x - φ x := by
          calc φ x * Real.log (π x / φ x) ≤ φ x * (π x / φ x - 1) :=
                mul_le_mul_of_nonneg_left this hpos.le
            _ = π x - φ x := by field_simp
        linarith
    refine (Finset.sum_le_sum fun x _ => key x).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hπ1, hφ1, sub_self, add_zero]
  have e2 : ∑ x, (φ x - π x) * h x =
      ∑ x, φ x * Real.log (π x / ν x) - ∑ x, π x * Real.log (π x / ν x) := by
    simp only [hlog, mul_sub, ← Finset.sum_mul, Finset.sum_sub_distrib, sub_mul, hφ1, hπ1]
    ring
  rw [e2]
  linarith

theorem kl_le_log_of_le (φ ν : X → ℝ) (R : ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (hφ1 : ∑ x, φ x = 1) (hν : ∀ x, 0 < ν x) (hle : ∀ x, φ x ≤ R * ν x) :
    ∑ x, φ x * Real.log (φ x / ν x) ≤ Real.log R := by
  have key : ∀ x, φ x * Real.log (φ x / ν x) ≤ φ x * Real.log R := fun x => by
    rcases (hφ x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hpos (hν x)) ?_) hpos.le
      rw [div_le_iff₀ (hν x)]; exact hle x
  refine (Finset.sum_le_sum fun x _ => key x).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, hφ1, one_mul]

end Gibbs

section Conv

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem tv_conv_contract (φ D : G → ℝ) (hφ : ∀ x, 0 ≤ φ x) :
    ∑ y, |∑ x, φ x * D (y - x)| ≤ (∑ x, φ x) * ∑ y, |D y| := by
  calc ∑ y, |∑ x, φ x * D (y - x)| ≤ ∑ y, ∑ x, φ x * |D (y - x)| :=
        Finset.sum_le_sum fun y _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hφ x)]))
    _ = ∑ x, φ x * ∑ y, |D (y - x)| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    _ = (∑ x, φ x) * ∑ y, |D y| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun y => rfl)

theorem affinity_avg_le_conv (τ p : G → ℝ) (hτ : ∀ t, 0 ≤ τ t) (hτ1 : ∑ t, τ t = 1)
    (hp : ∀ x, 0 ≤ p x) :
    ∑ t, τ t * ∑ x, Real.sqrt (p (x - t)) * Real.sqrt (p x) ≤
      ∑ x, Real.sqrt (∑ t, τ t * p (x - t)) * Real.sqrt (p x) := by
  have hpt : ∀ x, ∑ t, τ t * Real.sqrt (p (x - t)) ≤ Real.sqrt (∑ t, τ t * p (x - t)) := by
    intro x
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun t => Real.sqrt (τ t))
      (fun t => Real.sqrt (τ t) * Real.sqrt (p (x - t)))
    have e1 : ∀ t, Real.sqrt (τ t) * (Real.sqrt (τ t) * Real.sqrt (p (x - t))) =
        τ t * Real.sqrt (p (x - t)) := fun t => by
      rw [← mul_assoc, Real.mul_self_sqrt (hτ t)]
    have e2 : ∀ t, Real.sqrt (τ t) ^ 2 = τ t := fun t => Real.sq_sqrt (hτ t)
    have e3 : ∀ t, (Real.sqrt (τ t) * Real.sqrt (p (x - t))) ^ 2 = τ t * p (x - t) := fun t => by
      rw [mul_pow, Real.sq_sqrt (hτ t), Real.sq_sqrt (hp _)]
    simp only [e1, e2, e3, hτ1, one_mul] at cs
    exact Real.le_sqrt_of_sq_le cs
  calc ∑ t, τ t * ∑ x, Real.sqrt (p (x - t)) * Real.sqrt (p x)
      = ∑ x, (∑ t, τ t * Real.sqrt (p (x - t))) * Real.sqrt (p x) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => by ring
    _ ≤ ∑ x, Real.sqrt (∑ t, τ t * p (x - t)) * Real.sqrt (p x) :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hpt x) (Real.sqrt_nonneg _)

end Conv

end Erdos142Lean.KelleyMeka
