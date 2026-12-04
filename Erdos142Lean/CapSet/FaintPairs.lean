/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Faint and faint–strong pairs (`docs/BIGJUMP_GENERAL.md` §62)

Pair sums `∑ a(γ)² a(σγ)` for an injective `σ` (in the application `σγ = 2γ` on `ℤ/N`, `N` odd,
and `a = |μ̂_A|`).

* `sq_mul_le_cube`: `a² b ≤ (2a³ + b³)/3` for `a, b ≥ 0`.
* `faint_pair_sum_le`: pairs with both ends in `F` carry at most the `ℓ³` mass of `F`:
  `∑_{γ∈F, σγ∈F} a(γ)² a(σγ) ≤ ∑_{γ∈F} a(γ)³`.
* `faint_strong_le`: if `a(γ)² ≤ t` and `a(σγ) ≥ √t`, then `a(γ)² a(σγ) ≤ √t a(σγ)²`; summed,
  faint–strong pairs carry at most `√t` times the strong mass.
-/

namespace Erdos142Lean.CapSet.FaintPairs

open Finset Real

variable {ι : Type*} [DecidableEq ι]

theorem sq_mul_le_cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 * b ≤ (2 * a ^ 3 + b ^ 3) / 3 := by
  nlinarith [mul_nonneg (sq_nonneg (a - b)) (by linarith : (0 : ℝ) ≤ 2 * a + b)]

/-- Faint–faint pairs carry at most the `ℓ³` mass of the faint set. -/
theorem faint_pair_sum_le (F : Finset ι) (σ : ι → ι) (hσ : Set.InjOn σ F) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    ∑ i ∈ F.filter (fun i => σ i ∈ F), a i ^ 2 * a (σ i) ≤ ∑ i ∈ F, a i ^ 3 := by
  set P := F.filter (fun i => σ i ∈ F)
  have hPF : P ⊆ F := filter_subset _ _
  have h1 : ∑ i ∈ P, a i ^ 2 * a (σ i) ≤ ∑ i ∈ P, (2 * a i ^ 3 + a (σ i) ^ 3) / 3 :=
    sum_le_sum fun i _ => sq_mul_le_cube (ha i) (ha (σ i))
  have h2 : ∑ i ∈ P, a i ^ 3 ≤ ∑ i ∈ F, a i ^ 3 :=
    sum_le_sum_of_subset_of_nonneg hPF fun i _ _ => pow_nonneg (ha i) 3
  have h3 : ∑ i ∈ P, a (σ i) ^ 3 ≤ ∑ i ∈ F, a i ^ 3 := by
    rw [← sum_image (f := fun j => a j ^ 3) (fun x hx y hy hxy => hσ (hPF hx) (hPF hy) hxy)]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => pow_nonneg (ha i) 3
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    exact (mem_filter.1 hi).2
  have e : ∑ i ∈ P, (2 * a i ^ 3 + a (σ i) ^ 3) / 3 =
      (2 / 3) * ∑ i ∈ P, a i ^ 3 + (1 / 3) * ∑ i ∈ P, a (σ i) ^ 3 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; congr 1; ext i; ring
  linarith

omit [DecidableEq ι] in
/-- Faint–strong pairs: `∑ a(γ)² a(σγ) ≤ √t ∑ a(σγ)²` when `a(γ)² ≤ t ≤ a(σγ)²`. -/
theorem faint_strong_le (S : Finset ι) (σ : ι → ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {t : ℝ}
    (ht : 0 ≤ t) (hfaint : ∀ i ∈ S, a i ^ 2 ≤ t) (hstrong : ∀ i ∈ S, √t ≤ a (σ i)) :
    ∑ i ∈ S, a i ^ 2 * a (σ i) ≤ √t * ∑ i ∈ S, a (σ i) ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hs : √t * √t = t := mul_self_sqrt ht
  have hs0 : 0 ≤ √t := sqrt_nonneg t
  have h1 : a i ^ 2 * a (σ i) ≤ t * a (σ i) := mul_le_mul_of_nonneg_right (hfaint i hi) (ha _)
  have h2 : t * a (σ i) ≤ √t * a (σ i) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (hstrong i hi) (mul_nonneg hs0 (ha (σ i)))
    calc t * a (σ i) = √t * a (σ i) * √t := by rw [mul_right_comm, hs]
      _ ≤ √t * a (σ i) * a (σ i) := this
      _ = √t * a (σ i) ^ 2 := by ring
  linarith

end Erdos142Lean.CapSet.FaintPairs
