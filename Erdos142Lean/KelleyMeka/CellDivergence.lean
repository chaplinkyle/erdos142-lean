/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.CellShare

/-!
# Divergence forms of "no paid arc"

Round 51 (BJ §111). A frame law `μ` and the law `F` of the set's points over phase cells or arcs.
With `λ₀ = 1`, an arc `T` of window share `t` and point share `F` is paid at exponent `C` iff
`F ≥ t^{1 - 1/C}`; its complement is paid iff `1 - F ≥ (1 - t)^{1 - 1/C}`.

* `lt_two_mul_of_unpaid_compl`: (`C = 2`) if the complement is not paid, `t < 2F - F²`, so `t < 2F`;
* `lower_of_unpaid_compl`: (any `C ≥ 1`) if the complement is not paid, `(1 - 1/C) t < F`
  (Bernoulli), so no depletion below the factor `1 - 1/C` on any arc;
* `kl_le_entropy`: if no cell is paid, `Σ F log (F/μ) ≤ Σ F log (1/F) / (C - 1)`, i.e.
  `KL(F‖μ) ≤ H(F)/(C - 1)`;
* `le_sqrt_of_perturb`: a relative perturbation by at most `β` with `(1 + β)² ≤ 2`
  (`β ≤ √2 - 1`) on an arc and its complement leaves the arc unpaid (`F ≤ √t`);
* `trilinear_ge`: if `c μ ≤ F` pointwise with `μ ≥ 0`, the 3AP count on `ZMod n` satisfies
  `c³ Λ(μ) ≤ Λ(F)`; with the previous item, a cyclic phase deficit above `1 - (1 - 1/C)³` forces a
  paid cell at the finest level.
-/

namespace Erdos142Lean.KelleyMeka.CellDivergence

open Finset

theorem lt_two_mul_of_unpaid_compl {t F : ℝ} (hF1 : F ≤ 1) (h : 1 - F < Real.sqrt (1 - t)) :
    t < 2 * F - F ^ 2 := by
  have h2 := (Real.lt_sqrt (by linarith)).1 h
  nlinarith

theorem lower_of_unpaid_compl {t F C : ℝ} (ht1 : t ≤ 1) (hC : 1 ≤ C)
    (h : 1 - F < (1 - t) ^ (1 - 1 / C)) : (1 - 1 / C) * t < F := by
  have hp0 : 0 ≤ 1 - 1 / C := by
    have : 1 / C ≤ 1 := by rw [div_le_one (by linarith)]; exact hC
    linarith
  have hp1 : 1 - 1 / C ≤ 1 := by
    have : 0 ≤ 1 / C := by positivity
    linarith
  have hb := rpow_one_add_le_one_add_mul_self (s := -t) (by linarith) hp0 hp1
  rw [← sub_eq_add_neg] at hb
  nlinarith

theorem kl_le_entropy {ι : Type*} (s : Finset ι) (F μ : ι → ℝ) {C : ℝ} (hC : 1 < C)
    (hF : ∀ c ∈ s, 0 ≤ F c)
    (h : ∀ c ∈ s, Real.log (F c) ≤ (1 - 1 / C) * Real.log (μ c)) :
    ∑ c ∈ s, F c * (Real.log (F c) - Real.log (μ c))
      ≤ ∑ c ∈ s, F c * (-Real.log (F c)) / (C - 1) := by
  refine sum_le_sum fun c hc => ?_
  have hC1 : 0 < C - 1 := by linarith
  have hk : Real.log (F c) * C ≤ (C - 1) * Real.log (μ c) := by
    have := h c hc
    have e : (1 - 1 / C) = (C - 1) / C := by field_simp
    rw [e, div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at this
    linarith
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hF c hc)
  rw [le_div_iff₀ hC1]
  nlinarith

theorem le_sqrt_of_perturb {t F β : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hβ0 : 0 ≤ β)
    (hβ : (1 + β) ^ 2 ≤ 2) (hup : F ≤ (1 + β) * t) (hlow : (1 - β) * (1 - t) ≤ 1 - F) :
    F ≤ Real.sqrt t := by
  set s := Real.sqrt t with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg t
  have hst : s ^ 2 = t := Real.sq_sqrt ht0
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr ht1
  rcases le_total t (1 / 2) with h | h
  · -- small arcs: (1 + β) t ≤ √t
    have : (1 + β) * t ≤ s := by
      have h1 : (1 + β) ^ 2 * t ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ((1 + β) * s - 1), mul_nonneg hs0 hs0]
    linarith
  · -- large arcs: β + (1 - β) t ≤ √t
    have hβ1 : β < 1 := by nlinarith
    have hkey : β ≤ (1 - β) * s := by
      have h2 : β ^ 2 ≤ ((1 - β) * s) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (β - (1 - β) * s), mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - β) hs0]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - s) (by linarith : (0 : ℝ) ≤ (1 - β) * s - β)]

theorem trilinear_ge {n : ℕ} [NeZero n] (F μ : ZMod n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hμ : ∀ x, 0 ≤ μ x) (h : ∀ x, c * μ x ≤ F x) :
    c ^ 3 * ∑ x, ∑ d, μ x * μ (x + d) * μ (x + 2 * d)
      ≤ ∑ x, ∑ d, F x * F (x + d) * F (x + 2 * d) := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  have h1 := h x; have h2 := h (x + d); have h3 := h (x + 2 * d)
  have p1 := mul_nonneg hc (hμ x); have p2 := mul_nonneg hc (hμ (x + d))
  have p3 := mul_nonneg hc (hμ (x + 2 * d))
  calc c ^ 3 * (μ x * μ (x + d) * μ (x + 2 * d))
      = (c * μ x) * (c * μ (x + d)) * (c * μ (x + 2 * d)) := by ring
    _ ≤ F x * F (x + d) * F (x + 2 * d) :=
      mul_le_mul (mul_le_mul h1 h2 p2 (p1.trans h1)) h3 p3
        (mul_nonneg (p1.trans h1) (p2.trans h2))

end Erdos142Lean.KelleyMeka.CellDivergence
