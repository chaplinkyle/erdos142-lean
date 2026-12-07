/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.PowerWindow

/-!
# The absorption contrapositive (generalised von Neumann pieces) and alias bookkeeping
(`BIGJUMP_GENERAL.md` §103)

* `ap3form`: `Λ(g₁,g₂,g₃) = Σ_x Σ_d g₁(x) g₂(x+d) g₃(x+d+d)`.
* `ap3form_add_sub`: `Λ(f+h) − Λ(f) = Λ(h,f+h,f+h) + Λ(f,h,f+h) + Λ(f,f,h)`; the hidden deficit
  is a sum of three forms, each with one copy of the band function `h`.
* `abs_sum_mul3_le`: `|Σ aᵢbᵢcᵢ| ≤ M·Σ|bᵢ||cᵢ|` when `|aᵢ| ≤ M` (the Fourier side of GvN).
* `spec_level`: `Hα³ ≤ 3·X·α²M` with `α, M > 0` gives `X ≥ Hα/(3M)`; the band has a Fourier
  coefficient at level `H/(3M)`, where `M` is the fine-scale L² concentration.
* `sum_sq_le_sup_mul_sum`: `Σ fᵢ² ≤ M·Σ fᵢ` for `0 ≤ fᵢ ≤ M`.
* `absorbed_gap`: for `0 ≤ x ≤ 1` and `1 − xᵛ ≤ η`, `xᵘ − xᵛ ≤ η`. A frequency captured at the
  coarse power is captured at every finer power, so it cannot carry the band.
* `alias_update`: `Σ_{k∈K} r_k·(Z·w_k) = Z·(1 + Σ_{k∈K∖0} r_k w_k)` when `r₀ = w₀ = 1`. This is the
  exact update `(1+e′) = (1+e)(1+A)` with `A = Σ_{k≠0} ρ′(k) ν̂_old(kγ′)`.
* `prod_one_add_le_exp`: `Π(1+Aⱼ) ≤ exp(Σ Aⱼ)` for `Aⱼ ≥ 0`.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

/-- The 3AP trilinear form on a finite additive group. -/
def ap3form {G : Type*} [AddCommGroup G] [Fintype G] (g₁ g₂ g₃ : G → ℝ) : ℝ :=
  ∑ x : G, ∑ d : G, g₁ x * g₂ (x + d) * g₃ (x + d + d)

theorem ap3form_add_sub {G : Type*} [AddCommGroup G] [Fintype G] (f h : G → ℝ) :
    ap3form (f + h) (f + h) (f + h) - ap3form f f f =
      ap3form h (f + h) (f + h) + ap3form f h (f + h) + ap3form f f h := by
  unfold ap3form
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Pi.add_apply]
  ring

theorem abs_sum_mul3_le {ι : Type*} (S : Finset ι) (a b c : ι → ℝ) (M : ℝ)
    (ha : ∀ i ∈ S, |a i| ≤ M) :
    |∑ i ∈ S, a i * b i * c i| ≤ M * ∑ i ∈ S, |b i| * |c i| := by
  calc |∑ i ∈ S, a i * b i * c i| ≤ ∑ i ∈ S, |a i * b i * c i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, M * (|b i| * |c i|) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (ha i hi) (by positivity)
    _ = M * ∑ i ∈ S, |b i| * |c i| := by rw [Finset.mul_sum]

theorem spec_level (H X α M : ℝ) (hα : 0 < α) (hM : 0 < M)
    (h : H * α ^ 3 ≤ 3 * X * (α ^ 2 * M)) : H * α / (3 * M) ≤ X := by
  rw [div_le_iff₀ (by positivity)]
  have hα2 : 0 < α ^ 2 := by positivity
  have : H * α ^ 3 = (H * α) * α ^ 2 := by ring
  have h' : (H * α) * α ^ 2 ≤ (X * (3 * M)) * α ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h' hα2

theorem sum_sq_le_sup_mul_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) (M : ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ f i) (hM : ∀ i ∈ S, f i ≤ M) :
    ∑ i ∈ S, f i ^ 2 ≤ M * ∑ i ∈ S, f i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hM i hi) (h0 i hi)

theorem absorbed_gap (x η : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (u v : ℕ)
    (hcap : 1 - x ^ v ≤ η) : x ^ u - x ^ v ≤ η := by
  have : x ^ u ≤ 1 := pow_le_one₀ h0 h1
  linarith

theorem alias_update {ι : Type*} [DecidableEq ι] (K : Finset ι) (k₀ : ι) (hk : k₀ ∈ K)
    (r w : ι → ℝ) (Z : ℝ) (hr : r k₀ = 1) (hw : w k₀ = 1) :
    ∑ k ∈ K, r k * (Z * w k) = Z * (1 + ∑ k ∈ K.erase k₀, r k * w k) := by
  rw [← Finset.add_sum_erase K _ hk, hr, hw, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ => by ring

theorem prod_one_add_le_exp {ι : Type*} (S : Finset ι) (A : ι → ℝ) (hA : ∀ j ∈ S, 0 ≤ A j) :
    ∏ j ∈ S, (1 + A j) ≤ Real.exp (∑ j ∈ S, A j) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod (fun j hj => by linarith [hA j hj]) fun j _ => ?_
  have := Real.add_one_le_exp (A j); linarith

end Erdos142Lean.KelleyMeka
