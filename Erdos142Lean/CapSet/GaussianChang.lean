/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Dimension-free spectral counting for Gaussian local Chang (`docs/BIGJUMP_GENERAL.md` §15)

* `sum_sum_mul_kernel_le`, `card_weight_le_of_sum`: the second-moment ("fat spectrum") bound.
  If `ξ μ ≤ ν` pointwise and `K ≥ 0`, then `ξ Σ_{x,y} μ(x)μ(y)K(x−y) ≤ (Σμ) sup_y Σ_x ν(x)K(x−y)`,
  and a weighted Markov inequality turns this into a bound on the weighted measure of the large
  spectrum. With Gaussian `ν` and Gaussian `K` the right side is `(1+R²)^{−k/2}`, with no other
  dependence on dimension.
* `exp_avg_le_avg_exp`, `avg_le_log_sum_exp_add`: Jensen and its finite Donsker–Varadhan form,
  `E_{ν|X} h ≤ log E_ν e^h + log(1/ν(X))` for any `h`. Linear `h` gives the level-1 bound
  `|m_X|² ≤ 2 log(1/ξ)` and quadratic `h` gives the level-2 bound, both dimension-free.
* `card_narrow_le`: `#{i : λᵢ ≤ e⁻²} ≤ Σᵢ (λᵢ − 1 − log λᵢ)`, which counts narrow directions.
-/

open Finset Real

namespace Erdos142Lean.CapSet.BigJump

/-- **Collision bound.** If `ξ μ ≤ ν` and `K ≥ 0`, then
`ξ Σ_{y,x} μ(y)μ(x)K(x − y) ≤ (Σ μ) · M` whenever `Σ_x ν(x)K(x − y) ≤ M` for all `y`. -/
theorem sum_sum_mul_kernel_le {G : Type*} [AddCommGroup G] [Fintype G] (μ ν K : G → ℝ)
    (ξ M : ℝ) (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x, 0 ≤ K x) (hμν : ∀ x, ξ * μ x ≤ ν x)
    (hM : ∀ y, ∑ x, ν x * K (x - y) ≤ M) :
    ξ * ∑ y, ∑ x, μ y * μ x * K (x - y) ≤ (∑ y, μ y) * M := by
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun y _ => ?_
  calc ξ * ∑ x, μ y * μ x * K (x - y) = μ y * ∑ x, (ξ * μ x) * K (x - y) := by
        rw [mul_sum, mul_sum]; refine sum_congr rfl fun x _ => ?_; ring
    _ ≤ μ y * ∑ x, ν x * K (x - y) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hμν x) (hK _)) (hμ y)
    _ ≤ μ y * M := mul_le_mul_of_nonneg_left (hM y) (hμ y)

/-- **Weighted Markov.** `t · Σ_{F ≥ t} w ≤ Σ w F` for `w, F ≥ 0`. -/
theorem card_weight_le_of_sum {ι : Type*} (s : Finset ι) (w F : ι → ℝ) (t : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hF : ∀ i, 0 ≤ F i) :
    t * ∑ i ∈ s.filter (fun i => t ≤ F i), w i ≤ ∑ i ∈ s, w i * F i := by
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left h (hw i)
  · exact mul_nonneg (hw i) (hF i)

/-- **Jensen.** For weights `ν ≥ 0` on `X` with positive total `Z`,
`Z · exp((Σ_X ν h)/Z) ≤ Σ_X ν e^h`. -/
theorem exp_avg_le_avg_exp {ι : Type*} (X : Finset ι) (ν h : ι → ℝ) (hν : ∀ i, 0 ≤ ν i)
    (hZ : 0 < ∑ i ∈ X, ν i) :
    (∑ i ∈ X, ν i) * exp ((∑ i ∈ X, ν i * h i) / ∑ i ∈ X, ν i) ≤ ∑ i ∈ X, ν i * exp (h i) := by
  set Z := ∑ i ∈ X, ν i
  have hw : ∀ i ∈ X, 0 ≤ ν i / Z := fun i _ => div_nonneg (hν i) hZ.le
  have h1 : ∑ i ∈ X, ν i / Z = 1 := by rw [← sum_div, div_self hZ.ne']
  have J := convexOn_exp.map_sum_le hw h1 (fun i _ => Set.mem_univ (h i))
  simp only [smul_eq_mul] at J
  have e1 : ∑ i ∈ X, ν i / Z * h i = (∑ i ∈ X, ν i * h i) / Z := by
    rw [sum_div]; refine sum_congr rfl fun i _ => ?_; ring
  have e2 : ∑ i ∈ X, ν i / Z * exp (h i) = (∑ i ∈ X, ν i * exp (h i)) / Z := by
    rw [sum_div]; refine sum_congr rfl fun i _ => ?_; ring
  rw [e1, e2] at J
  rwa [le_div_iff₀ hZ, mul_comm] at J

/-- **Finite Donsker–Varadhan.** For `ν ≥ 0` on a finite set `s ⊇ X` with `ξ = Σ_X ν > 0`:
`(Σ_X ν h)/ξ ≤ log(Σ_s ν e^h) + log(1/ξ)`. -/
theorem avg_le_log_sum_exp_add {ι : Type*} (s X : Finset ι) (hXs : X ⊆ s) (ν h : ι → ℝ)
    (hν : ∀ i, 0 ≤ ν i) (hξ : 0 < ∑ i ∈ X, ν i) :
    (∑ i ∈ X, ν i * h i) / (∑ i ∈ X, ν i) ≤
      log (∑ i ∈ s, ν i * exp (h i)) + log (1 / ∑ i ∈ X, ν i) := by
  set ξ := ∑ i ∈ X, ν i
  set a := (∑ i ∈ X, ν i * h i) / ξ
  have J := exp_avg_le_avg_exp X ν h hν hξ
  have hsub : ∑ i ∈ X, ν i * exp (h i) ≤ ∑ i ∈ s, ν i * exp (h i) :=
    sum_le_sum_of_subset_of_nonneg hXs fun i _ _ => mul_nonneg (hν i) (exp_pos _).le
  have hpos : 0 < ξ * exp a := mul_pos hξ (exp_pos a)
  have key : log (ξ * exp a) ≤ log (∑ i ∈ s, ν i * exp (h i)) :=
    log_le_log hpos (J.trans hsub)
  rw [log_mul hξ.ne' (exp_pos a).ne', log_exp] at key
  rw [one_div, log_inv]
  linarith

/-- **Narrow directions are few.** `#{i : λᵢ ≤ e⁻²} ≤ Σᵢ (λᵢ − 1 − log λᵢ)` for `λᵢ > 0`. -/
theorem card_narrow_le {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (hpos : ∀ i, 0 < lam i) :
    ((s.filter (fun i => lam i ≤ exp (-2))).card : ℝ) ≤
      ∑ i ∈ s, (lam i - 1 - log (lam i)) := by
  have hnn : ∀ i, 0 ≤ lam i - 1 - log (lam i) := fun i => by
    linarith [log_le_sub_one_of_pos (hpos i)]
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · have hl : log (lam i) ≤ -2 := by
      rw [← log_exp (-2)]; exact log_le_log (hpos i) h
    push_cast
    linarith [(hpos i).le]
  · exact hnn i

end Erdos142Lean.CapSet.BigJump
