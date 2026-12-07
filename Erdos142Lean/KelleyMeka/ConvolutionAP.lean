/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.AlmostPeriodBarrier

/-!
# Convolution almost periods versus per-shift almost periods (`BIGJUMP_GENERAL.md` §77)

Croot–Sisask certifies almost periods one shift at a time. The density-increment step only
uses the convolution form `f ∗ τ ≈ f`. This file records the elementary facts that separate
the two:

* `sum_symm_sub_eq_second_diff`: for a symmetric weight `τ`, the convolution error is an
  average of second differences `(f(x+t) + f(x-t))/2 - f x`. First-order drift cancels, which
  is why the convolution form escapes the drift barrier of `AlmostPeriodBarrier.lean`.
* `abs_conv_sub_le_avg`: the convolution error is at most the average per-shift error (the
  converse fails; see BJ §77 numerics).
* `weight_ge_third_of_avg_ge_half`: for a mixture `∑ wᵢ bᵢ` with `|bᵢ| ≤ 1` and average at
  least `1/2`, the components with `|bᵢ| ≥ 1/4` carry weight at least `1/3`. Applied to Fourier
  transforms, this shows that the `1/2`-spectrum of a scale mixture is governed by its bulk
  scales, not its smallest scale.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

theorem sum_symm_sub_eq_second_diff {G : Type*} [AddCommGroup G] [Fintype G] (τ f : G → ℝ)
    (hτ : ∀ t, τ (-t) = τ t) (x : G) :
    ∑ t, τ t * (f (x + t) - f x) = ∑ t, τ t * ((f (x + t) + f (x - t)) / 2 - f x) := by
  have hneg : ∑ t, τ t * f (x - t) = ∑ t, τ t * f (x + t) := by
    exact Fintype.sum_equiv (Equiv.neg G) _ _ (fun t => by simp [hτ, sub_eq_add_neg])
  have e1 : ∑ t, τ t * ((f (x + t) + f (x - t)) / 2 - f x)
      = (∑ t, τ t * f (x + t) + ∑ t, τ t * f (x - t)) / 2 - ∑ t, τ t * f x := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e1, hneg]
  have : (∑ t, τ t * f (x + t) + ∑ t, τ t * f (x + t)) / 2 = ∑ t, τ t * f (x + t) := by ring
  rw [this, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem abs_conv_sub_le_avg {G : Type*} [AddCommGroup G] [Fintype G] (τ f : G → ℝ)
    (hτ : ∀ t, 0 ≤ τ t) (x : G) :
    |∑ t, τ t * (f (x + t) - f x)| ≤ ∑ t, τ t * |f (x + t) - f x| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [abs_mul, abs_of_nonneg (hτ t)]

theorem weight_ge_third_of_avg_ge_half {ι : Type*} (s : Finset ι) (w b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hb : ∀ i ∈ s, |b i| ≤ 1)
    (havg : 1 / 2 ≤ ∑ i ∈ s, w i * |b i|) :
    1 / 3 ≤ ∑ i ∈ s.filter (fun i => 1 / 4 ≤ |b i|), w i := by
  classical
  set F := s.filter (fun i => 1 / 4 ≤ |b i|)
  set N := s.filter (fun i => ¬ (1 / 4 ≤ |b i|))
  have hsplit : ∀ g : ι → ℝ, ∑ i ∈ s, g i = ∑ i ∈ F, g i + ∑ i ∈ N, g i := fun g =>
    (Finset.sum_filter_add_sum_filter_not s _ g).symm
  have hF : ∑ i ∈ F, w i * |b i| ≤ ∑ i ∈ F, w i := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := (Finset.mem_filter.mp hi).1
    calc w i * |b i| ≤ w i * 1 := mul_le_mul_of_nonneg_left (hb i hi') (hw i hi')
      _ = w i := mul_one _
  have hN : ∑ i ∈ N, w i * |b i| ≤ ∑ i ∈ N, w i * (1 / 4) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hm := Finset.mem_filter.mp hi
    exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hm.2)) (hw i hm.1)
  have h1 := hsplit (fun i => w i * |b i|)
  have h2 := hsplit w
  rw [← Finset.sum_mul] at hN
  linarith

end Erdos142Lean.KelleyMeka
