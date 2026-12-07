/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LatticeAlias

/-!
# Symmetric pairing for Gaussian cosets, and amortised octave costs (`BIGJUMP_GENERAL.md` §100)

* `exp_add_exp_neg_ge`: `2 ≤ e^a + e^{−a}`.
* `gauss_pair_ge`: `e^{−π‖c+y‖²} + e^{−π‖c−y‖²} ≥ 2·e^{−π‖c‖²}·e^{−π‖y‖²}`.
* `coset_ge`: for a finite symmetric `S` (`y ∈ S → −y ∈ S`),
  `Σ_S e^{−π‖c+y‖²} ≥ e^{−π‖c‖²}·Σ_S e^{−π‖y‖²}`. Applied to symmetric truncations of an
  annihilator lattice `L`, this gives `E_ν[γ₀] = ρ(c+L)/ρ(L) ≥ ρ(c)` with no alias term.
* `coset_ratio_ge`: the normalised form `ρ(c) ≤ Σ_S ρ(c+y) / Σ_S ρ(y)`.
* `sum_log_le`: `Σ_{i∈s} log J_i ≤ |s|·log(Σ J / |s|)` for positive `J` (AM–GM in log form).
* `mul_log_div_le`: `K·log(S/K) ≤ S/e` for `K, S > 0`.
-/

open Finset
open scoped RealInnerProductSpace

namespace Erdos142Lean.KelleyMeka

theorem exp_add_exp_neg_ge (a : ℝ) : 2 ≤ Real.exp a + Real.exp (-a) := by
  have h1 := Real.add_one_le_exp a
  have h2 := Real.add_one_le_exp (-a)
  linarith

theorem gauss_pair_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c y : E) :
    2 * (Real.exp (-(Real.pi * ‖c‖ ^ 2)) * Real.exp (-(Real.pi * ‖y‖ ^ 2))) ≤
      Real.exp (-(Real.pi * ‖c + y‖ ^ 2)) + Real.exp (-(Real.pi * ‖c - y‖ ^ 2)) := by
  set P := Real.exp (-(Real.pi * ‖c‖ ^ 2)) * Real.exp (-(Real.pi * ‖y‖ ^ 2)) with hP
  set i : ℝ := ⟪c, y⟫ with hi
  have h1 : Real.exp (-(Real.pi * ‖c + y‖ ^ 2)) = P * Real.exp (-(2 * Real.pi * i)) := by
    rw [norm_add_sq_real, hP, ← Real.exp_add, ← Real.exp_add, hi]; congr 1; ring
  have h2 : Real.exp (-(Real.pi * ‖c - y‖ ^ 2)) = P * Real.exp (-(-(2 * Real.pi * i))) := by
    rw [norm_sub_sq_real, hP, ← Real.exp_add, ← Real.exp_add, hi]; congr 1; ring
  have hPpos : 0 ≤ P := by positivity
  have h3 := exp_add_exp_neg_ge (-(2 * Real.pi * i))
  rw [h1, h2]
  nlinarith

theorem coset_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Finset E)
    (hS : ∀ y ∈ S, -y ∈ S) (c : E) :
    Real.exp (-(Real.pi * ‖c‖ ^ 2)) * ∑ y ∈ S, Real.exp (-(Real.pi * ‖y‖ ^ 2)) ≤
      ∑ y ∈ S, Real.exp (-(Real.pi * ‖c + y‖ ^ 2)) := by
  have hneg : ∑ y ∈ S, Real.exp (-(Real.pi * ‖c + y‖ ^ 2)) =
      ∑ y ∈ S, Real.exp (-(Real.pi * ‖c - y‖ ^ 2)) := by
    refine Finset.sum_nbij' (fun y => -y) (fun y => -y) (fun y hy => hS y hy)
      (fun y hy => hS y hy) (fun y _ => neg_neg y) (fun y _ => neg_neg y) ?_
    intro y _
    simp [sub_eq_add_neg]
  have hsum : ∑ y ∈ S, 2 * (Real.exp (-(Real.pi * ‖c‖ ^ 2)) * Real.exp (-(Real.pi * ‖y‖ ^ 2))) ≤
      ∑ y ∈ S, (Real.exp (-(Real.pi * ‖c + y‖ ^ 2)) + Real.exp (-(Real.pi * ‖c - y‖ ^ 2))) :=
    Finset.sum_le_sum fun y _ => gauss_pair_ge c y
  rw [Finset.sum_add_distrib, ← hneg, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

theorem coset_ratio_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset E) (hS : ∀ y ∈ S, -y ∈ S) (c : E)
    (hZ : 0 < ∑ y ∈ S, Real.exp (-(Real.pi * ‖y‖ ^ 2))) :
    Real.exp (-(Real.pi * ‖c‖ ^ 2)) ≤
      (∑ y ∈ S, Real.exp (-(Real.pi * ‖c + y‖ ^ 2))) /
        ∑ y ∈ S, Real.exp (-(Real.pi * ‖y‖ ^ 2)) := by
  rw [le_div_iff₀ hZ]
  exact coset_ge S hS c

theorem sum_log_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (J : ι → ℝ)
    (hJ : ∀ i ∈ s, 0 < J i) :
    ∑ i ∈ s, Real.log (J i) ≤ (s.card : ℝ) * Real.log ((∑ i ∈ s, J i) / s.card) := by
  have hK : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hT : 0 < ∑ i ∈ s, J i := Finset.sum_pos hJ hs
  set m := (∑ i ∈ s, J i) / s.card with hm
  have hmpos : 0 < m := div_pos hT hK
  have key : ∀ i ∈ s, Real.log (J i) - Real.log m ≤ J i / m - 1 := by
    intro i hi
    rw [← Real.log_div (hJ i hi).ne' hmpos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hJ i hi) hmpos)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hdiv : (∑ i ∈ s, J i) / m = s.card := by
    rw [hm]; field_simp
  rw [hdiv] at hsum
  linarith

theorem mul_log_div_le (K S : ℝ) (hK : 0 < K) (hS : 0 < S) :
    K * Real.log (S / K) ≤ S / Real.exp 1 := by
  have hx : 0 < S / K / Real.exp 1 := by positivity
  have h := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div (div_pos hS hK).ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  have h2 : Real.log (S / K) ≤ S / K / Real.exp 1 := by linarith
  calc K * Real.log (S / K) ≤ K * (S / K / Real.exp 1) := mul_le_mul_of_nonneg_left h2 hK.le
    _ = S / Real.exp 1 := by field_simp

end Erdos142Lean.KelleyMeka
