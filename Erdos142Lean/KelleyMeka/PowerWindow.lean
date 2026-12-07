/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.SemiAlias

/-!
# Convolution-power windows, the compound-Poisson atom and core bounds, and round decay
(`BIGJUMP_GENERAL.md` §102)

* `pow_annihilate`: if `e^{−a} ≤ x` then `e^{−u·a} ≤ xᵘ`. For the convolution powers
  `W_u = ν_b^{∗u}` (an exact semigroup in `u` on ℤ/N), with `coset_ratio_ge` this gives
  `Ŵ_u(γ) ≥ e^{−2π²ub|c|²}`.
* `pow_core_le`: `(e^{−x} + ε)ᵘ ≤ e^{−ux}·e^{uεe^x}` for `ε ≥ 0`. With a base alias `ε ≤ 1/u`
  the powers match the torus Gaussian on the core.
* `atom_sq_le`: `ν(i₀)² ≤ Σ ν(i)²`. A compound-Poisson window has an atom `e^{−K}` at 0, so
  `‖P_s‖₂² ≥ e^{−2K}`.
* `one_sub_exp_neg_ge`: `u − u² ≤ 1 − e^{−u}` for `0 ≤ u ≤ 1`.
* `poisson_core_le`: `e^{−K(1−e^{−u})} ≤ e^{−Ku}·e^{Ku²}` for `0 ≤ u ≤ 1`, `K ≥ 0`.
* `decay_iter`: if `D(k+1) ≤ q·D(k)` with `q ≥ 0` then `D(k) ≤ qᵏ·D(0)`.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

theorem pow_annihilate (x a : ℝ) (hx : Real.exp (-a) ≤ x) (u : ℕ) :
    Real.exp (-(u * a)) ≤ x ^ u := by
  rw [show -(u * a) = u * (-a) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hx u

theorem pow_core_le (x ε : ℝ) (hε : 0 ≤ ε) (u : ℕ) :
    (Real.exp (-x) + ε) ^ u ≤ Real.exp (-(u * x)) * Real.exp (u * ε * Real.exp x) := by
  have h1 : Real.exp (-x) + ε = Real.exp (-x) * (1 + ε * Real.exp x) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (Real.exp (-x)) ε, mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one]
  have h2 : 1 + ε * Real.exp x ≤ Real.exp (ε * Real.exp x) := by
    have := Real.add_one_le_exp (ε * Real.exp x); linarith
  have h3 : 0 ≤ 1 + ε * Real.exp x := by positivity
  rw [h1, mul_pow, show -(u * x) = u * (-x) by ring, Real.exp_nat_mul,
    show (u : ℝ) * ε * Real.exp x = u * (ε * Real.exp x) by ring, Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 u) (by positivity)

theorem atom_sq_le {ι : Type*} (S : Finset ι) (ν : ι → ℝ) (i₀ : ι) (hi : i₀ ∈ S) :
    ν i₀ ^ 2 ≤ ∑ i ∈ S, ν i ^ 2 :=
  Finset.single_le_sum (f := fun i => ν i ^ 2) (fun i _ => sq_nonneg (ν i)) hi

theorem one_sub_exp_neg_ge (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : u - u ^ 2 ≤ 1 - Real.exp (-u) := by
  have hab : |(-u)| ≤ 1 := by rw [abs_neg, abs_of_nonneg h0]; exact h1
  have h := abs_le.mp (Real.abs_exp_sub_one_sub_id_le hab)
  have : (-u) ^ 2 = u ^ 2 := by ring
  linarith [h.2]

theorem poisson_core_le (u K : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) (hK : 0 ≤ K) :
    Real.exp (-(K * (1 - Real.exp (-u)))) ≤ Real.exp (-(K * u)) * Real.exp (K * u ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := one_sub_exp_neg_ge u h0 h1
  nlinarith

theorem decay_iter (D : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q) (hD : ∀ k, D (k + 1) ≤ q * D k) (k : ℕ) :
    D k ≤ q ^ k * D 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc D (k + 1) ≤ q * D k := hD k
      _ ≤ q * (q ^ k * D 0) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (k + 1) * D 0 := by ring

end Erdos142Lean.KelleyMeka
