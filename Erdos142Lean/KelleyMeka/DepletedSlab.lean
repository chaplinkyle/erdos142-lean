/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.JointCell

/-!
# Depleted slabs: gain, Bonferroni, and the bookkeeping of a strip iteration

Round 53 (BJ §113). A box is the complement of a union `U` of slabs, of frame mass `t`, holding a
share `F_s` of the points. At `C₀ = 2`, `λ₀ = 1` the box is paid iff `√(1 - t) ≤ 1 - F_s`.

* `depleted_gain`: if `F_s ≤ (1/2 - c) t` then `(1 + 2ct)(1 - t) ≤ (1 - F_s)²`, i.e. the box
  margin is at least `½ log₂ (1 + 2ct)` bits: bounded below iff `c t` is;
* `bonferroni_count`: for every `k : ℕ`, `k - k(k-1)/2 ≤ [k ≠ 0]` (second Bonferroni inequality,
  pointwise in the number `k` of slabs containing a point);
* `bonferroni_weighted`: its weighted sum, `Σ w k - Σ w k(k-1)/2 ≤ Σ_{k ≠ 0} w`;
* `union_balanced`: if each slab holds at least `b` times its mass and the pairwise `F`-overlap
  is `P`, the union holds at least `b μ(U) - P`: depletion of the union needs pairwise clustering;
* `prod_rpow_ge`: (non-uniform `C₀`) for `x_j ∈ (0, 1]` and `C_j ≤ C`, `(∏ x_j)^C ≤ ∏ x_j^{C_j}`:
  a bounded but varying exponent costs no more than the uniform worst one;
* `steps_le`: if `n` steps each multiply the density by at least `g > 1` and it stays `≤ 1`, then
  `n ≤ log (1/α) / log g`.
-/

namespace Erdos142Lean.KelleyMeka.DepletedSlab

open Finset

theorem depleted_gain {t Fs c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c)
    (h : Fs ≤ (1 / 2 - c) * t) : (1 + 2 * c * t) * (1 - t) ≤ (1 - Fs) ^ 2 := by
  have hu : 0 ≤ 1 - t / 2 + c * t := by nlinarith
  have h1 : 1 - t / 2 + c * t ≤ 1 - Fs := by linarith
  have h2 : (1 - t / 2 + c * t) ^ 2 ≤ (1 - Fs) ^ 2 := by
    exact pow_le_pow_left₀ hu h1 2
  nlinarith [sq_nonneg (t / 2 - c * t), mul_nonneg hc0 (mul_nonneg ht0 ht0)]

theorem bonferroni_count (k : ℕ) :
    (k : ℝ) - (k : ℝ) * ((k : ℝ) - 1) / 2 ≤ if k = 0 then 0 else 1 := by
  rcases k with _ | _ | k
  · simp
  · norm_num
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    push_cast
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ k) (by positivity : (0 : ℝ) ≤ k + 1)]

theorem bonferroni_weighted {ι : Type*} (s : Finset ι) (w : ι → ℝ) (k : ι → ℕ)
    (hw : ∀ x ∈ s, 0 ≤ w x) :
    ∑ x ∈ s, w x * k x - ∑ x ∈ s, w x * ((k x : ℝ) * ((k x : ℝ) - 1) / 2)
      ≤ ∑ x ∈ s, w x * (if k x = 0 then 0 else 1) := by
  rw [← sum_sub_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (bonferroni_count (k x)) (hw x hx)

theorem union_balanced {ι : Type*} (s : Finset ι) (F μ : ι → ℝ) {FU μU P b : ℝ} (hb : 0 ≤ b)
    (hbon : ∑ i ∈ s, F i - P ≤ FU) (hslab : ∀ i ∈ s, b * μ i ≤ F i) (hμ : μU ≤ ∑ i ∈ s, μ i) :
    b * μU - P ≤ FU := by
  have h1 : b * ∑ i ∈ s, μ i ≤ ∑ i ∈ s, F i := by
    rw [mul_sum]; exact sum_le_sum hslab
  nlinarith [mul_le_mul_of_nonneg_left hμ hb]

theorem prod_rpow_ge {ι : Type*} (s : Finset ι) (x C : ι → ℝ) {D : ℝ}
    (hx0 : ∀ j ∈ s, 0 < x j) (hx1 : ∀ j ∈ s, x j ≤ 1) (hC : ∀ j ∈ s, C j ≤ D) :
    (∏ j ∈ s, x j) ^ D ≤ ∏ j ∈ s, x j ^ C j := by
  rw [← Real.finsetProd_rpow s x (fun j hj => (hx0 j hj).le)]
  refine prod_le_prod (fun j hj => Real.rpow_nonneg (hx0 j hj).le _) fun j hj => ?_
  exact Real.rpow_le_rpow_of_exponent_ge (hx0 j hj) (hx1 j hj) (hC j hj)

theorem steps_le {α g : ℝ} (n : ℕ) (hα : 0 < α) (hg : 1 < g) (h : g ^ n * α ≤ 1) :
    (n : ℝ) ≤ Real.log (1 / α) / Real.log g := by
  have hlg : 0 < Real.log g := Real.log_pos hg
  rw [le_div_iff₀ hlg]
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_one, Real.log_mul (by positivity) hα.ne', Real.log_pow] at h1
  rw [one_div, Real.log_inv]
  linarith

end Erdos142Lean.KelleyMeka.DepletedSlab
