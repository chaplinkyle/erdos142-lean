/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.VStep

/-!
# Intermediate frequencies: anisotropic absorption, quotients, and energy splitting

Round 48 (BJ §108). Elementary pieces:

* `paid_each_of_max`: under the per-direction ledger an anisotropic zoom is paid in every
  direction once the gain pays the most-shrunk direction;
* `quotient_paid`: a quotient (coset split) of index `q` with gain `1 + δ`, `0 ≤ δ ≤ 1`, is paid
  at exponent `C` once `C δ / 2 ≥ log (q / λ)`;
* `log_q_lt_log_inv`: the quotient cost `log q` is below the Roth cost `log (1/δ)` iff `q δ < 1`;
* `exp_neg_comb`: the Gaussian annihilation of a combination `Σ mₖ γₖ` factorises over the
  directions;
* `comb_var_scale`: shrinking every scale by `t` shrinks the phase variance of a combination by `t`;
* `energy_split`: the unpaid energy splits over a frequency class and its complement.
-/

namespace Erdos142Lean.KelleyMeka.Intermediate

theorem paid_each_of_max {ι : Type*} (s : Finset ι) (ratio : ι → ℝ) (R lam G : ℝ)
    (hR : ∀ i ∈ s, ratio i ≤ R) (hpaid : R ≤ lam * G) : ∀ i ∈ s, ratio i ≤ lam * G :=
  fun i hi => (hR i hi).trans hpaid

theorem quotient_paid {q lam δ C : ℝ} (hq : 0 < q) (hlam : 0 < lam) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hC : 0 ≤ C) (h : Real.log (q / lam) ≤ C * δ / 2) : q / lam ≤ (1 + δ) ^ C := by
  have h1 : δ / 2 ≤ Real.log (1 + δ) := CompoundSteps.log_one_add_ge_half hδ0 hδ1
  have h2 : Real.log (q / lam) ≤ C * Real.log (1 + δ) := by
    calc Real.log (q / lam) ≤ C * δ / 2 := h
      _ = C * (δ / 2) := by ring
      _ ≤ C * Real.log (1 + δ) := mul_le_mul_of_nonneg_left h1 hC
  rw [← Real.log_rpow (by linarith)] at h2
  exact (Real.log_le_log_iff (div_pos hq hlam) (Real.rpow_pos_of_pos (by linarith) C)).mp h2

theorem log_q_lt_log_inv {q δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) (h : q * δ < 1) :
    Real.log q < Real.log (1 / δ) := by
  apply Real.log_lt_log hq
  rw [lt_div_iff₀ hδ]
  exact h

theorem exp_neg_comb {ι : Type*} (s : Finset ι) (c : ℝ) (m t : ι → ℝ) :
    Real.exp (-(c * ∑ k ∈ s, m k ^ 2 * t k)) = ∏ k ∈ s, Real.exp (-(c * (m k ^ 2 * t k))) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]

theorem comb_var_scale {ι : Type*} (s : Finset ι) (m t : ι → ℝ) (a : ℝ) :
    ∑ k ∈ s, m k ^ 2 * (a * t k) = a * ∑ k ∈ s, m k ^ 2 * t k := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem energy_split {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (u : ι → ℝ) :
    ∑ r ∈ s, u r = ∑ r ∈ s.filter p, u r + ∑ r ∈ s.filter (fun r => ¬ p r), u r :=
  (Finset.sum_filter_add_sum_filter_not s p u).symm

end Erdos142Lean.KelleyMeka.Intermediate
