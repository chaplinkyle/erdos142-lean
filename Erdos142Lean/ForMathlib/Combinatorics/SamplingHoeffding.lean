/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Hoeffding's inequality for uniform sampling, by counting

Let `S` be a finite set and `X` have mean zero on `S` with `|X| ≤ 1`. Among all `|S|^m`
samples `a ∈ S^m`, those with `∑ⱼ X (a j) ≥ λ` number at most `|S|^m exp(-λ²/(2m))`.

This is the concentration input of the Croot–Sisask almost-periodicity lemma, which is the
fourth step of the Kelley–Meka argument: for a function `f` and a set `A`, the average of
`f (x - aⱼ)` over a random sample `a ∈ A^m` is close to `(μ_A ∗ f)(x)` for most samples.

## Main results

* `Erdos142Lean.Sampling.sum_exp_sum_le`: `∑_a exp(t ∑ⱼ X (a j)) ≤ (|S| exp(t²/2))^m`.
* `Erdos142Lean.Sampling.card_sum_ge_le`: the one-sided Hoeffding bound.
* `Erdos142Lean.Sampling.card_abs_sum_ge_le`: the two-sided bound
  `#{a | |∑ⱼ X (a j)| ≥ λ} ≤ 2 |S|^m exp(-λ²/(2m))`.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, 1963.
* E. Croot, O. Sisask, *A probabilistic technique for finding almost-periods of convolutions*,
  GAFA 20 (2010).
-/

namespace Erdos142Lean.Sampling

open Finset Real

/-- Convexity of `exp`: for `|x| ≤ 1`, `exp (t x) ≤ (1+x)/2 · eᵗ + (1-x)/2 · e⁻ᵗ`. -/
lemma exp_mul_le (t : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    exp (t * x) ≤ (1 + x) / 2 * exp t + (1 - x) / 2 * exp (-t) := by
  have h1 := abs_le.1 hx
  have := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t))
    (show (0 : ℝ) ≤ (1 + x) / 2 by linarith) (show (0 : ℝ) ≤ (1 - x) / 2 by linarith)
    (by ring)
  simp only [smul_eq_mul] at this
  refine le_of_eq_of_le ?_ this
  congr 1; ring

variable {Ω : Type*}

/-- `∑_{ω ∈ S} exp (t X ω) ≤ |S| exp (t²/2)` for `X` of mean zero on `S` with `|X| ≤ 1`. -/
lemma sum_exp_le (S : Finset Ω) (X : Ω → ℝ) (hX : ∀ ω ∈ S, |X ω| ≤ 1)
    (hmean : ∑ ω ∈ S, X ω = 0) (t : ℝ) :
    ∑ ω ∈ S, exp (t * X ω) ≤ S.card * exp (t ^ 2 / 2) := by
  calc ∑ ω ∈ S, exp (t * X ω) ≤ ∑ ω ∈ S, ((1 + X ω) / 2 * exp t + (1 - X ω) / 2 * exp (-t)) :=
        Finset.sum_le_sum fun ω hω => exp_mul_le t (hX ω hω)
    _ = S.card * cosh t := by
        have h : ∀ ω, (1 + X ω) / 2 * exp t + (1 - X ω) / 2 * exp (-t) =
            (exp t + exp (-t)) / 2 + X ω * ((exp t - exp (-t)) / 2) := fun ω => by ring
        simp_rw [h]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmean, zero_mul, add_zero,
          Finset.sum_const, nsmul_eq_mul, Real.cosh_eq]
    _ ≤ S.card * exp (t ^ 2 / 2) := by gcongr; exact cosh_le_exp_half_sq t

/-- The samples `a : Fin m → Ω` with every `a j ∈ S`. -/
abbrev samples (S : Finset Ω) (m : ℕ) : Finset (Fin m → Ω) := Fintype.piFinset fun _ => S

/-- **Moment generating function of a sample sum.**
`∑_{a ∈ S^m} exp (t ∑ⱼ X (a j)) ≤ (|S| exp (t²/2))^m`. -/
theorem sum_exp_sum_le (S : Finset Ω) (X : Ω → ℝ) (hX : ∀ ω ∈ S, |X ω| ≤ 1)
    (hmean : ∑ ω ∈ S, X ω = 0) (t : ℝ) (m : ℕ) :
    ∑ a ∈ samples S m, exp (t * ∑ j, X (a j)) ≤ (S.card * exp (t ^ 2 / 2)) ^ m := by
  have h : ∑ a ∈ samples S m, exp (t * ∑ j, X (a j)) = (∑ ω ∈ S, exp (t * X ω)) ^ m := by
    rw [← Fin.prod_const, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Real.exp_sum]
  rw [h]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (exp_pos _).le)
    (sum_exp_le S X hX hmean t) m

/-- **Hoeffding's inequality for uniform sampling (one-sided).** If `X` has mean zero on `S`
and `|X| ≤ 1` there, then for `m > 0` and `λ ≥ 0`,
`#{a ∈ S^m | λ ≤ ∑ⱼ X (a j)} ≤ |S|^m exp(-λ²/(2m))`. -/
theorem card_sum_ge_le (S : Finset Ω) (X : Ω → ℝ) (hX : ∀ ω ∈ S, |X ω| ≤ 1)
    (hmean : ∑ ω ∈ S, X ω = 0) {m : ℕ} (hm : 0 < m) {l : ℝ} (hl : 0 ≤ l) :
    (((samples S m).filter fun a => l ≤ ∑ j, X (a j)).card : ℝ) ≤
      (S.card : ℝ) ^ m * exp (-(l ^ 2 / (2 * m))) := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set t : ℝ := l / m with ht
  have ht0 : 0 ≤ t := div_nonneg hl hmR.le
  have hmgf := sum_exp_sum_le S X hX hmean t m
  have hchern : (((samples S m).filter fun a => l ≤ ∑ j, X (a j)).card : ℝ) * exp (t * l) ≤
      ∑ a ∈ samples S m, exp (t * ∑ j, X (a j)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    calc ∑ _a ∈ (samples S m).filter (fun a => l ≤ ∑ j, X (a j)), exp (t * l)
        ≤ ∑ a ∈ (samples S m).filter (fun a => l ≤ ∑ j, X (a j)),
            exp (t * ∑ j, X (a j)) :=
          Finset.sum_le_sum fun a ha =>
            exp_le_exp.2 (mul_le_mul_of_nonneg_left (Finset.mem_filter.1 ha).2 ht0)
      _ ≤ ∑ a ∈ samples S m, exp (t * ∑ j, X (a j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => (exp_pos _).le
  have hpow : ((S.card : ℝ) * exp (t ^ 2 / 2)) ^ m =
      (S.card : ℝ) ^ m * exp (m * (t ^ 2 / 2)) := by
    rw [mul_pow, ← Real.exp_nat_mul]
  have key := hchern.trans (hmgf.trans_eq hpow)
  have hexp : exp (m * (t ^ 2 / 2)) = exp (-(l ^ 2 / (2 * m))) * exp (t * l) := by
    rw [← Real.exp_add]; congr 1; rw [ht]; field_simp; ring
  rw [hexp, ← mul_assoc] at key
  exact le_of_mul_le_mul_right key (exp_pos _)

/-- **Hoeffding's inequality for uniform sampling (two-sided).**
`#{a ∈ S^m | λ ≤ |∑ⱼ X (a j)|} ≤ 2 |S|^m exp(-λ²/(2m))`. -/
theorem card_abs_sum_ge_le (S : Finset Ω) (X : Ω → ℝ) (hX : ∀ ω ∈ S, |X ω| ≤ 1)
    (hmean : ∑ ω ∈ S, X ω = 0) {m : ℕ} (hm : 0 < m) {l : ℝ} (hl : 0 ≤ l) :
    (((samples S m).filter fun a => l ≤ |∑ j, X (a j)|).card : ℝ) ≤
      2 * ((S.card : ℝ) ^ m * exp (-(l ^ 2 / (2 * m)))) := by
  classical
  have h1 := card_sum_ge_le S X hX hmean hm hl
  have h2 := card_sum_ge_le S (fun ω => -X ω) (fun ω hω => by rw [abs_neg]; exact hX ω hω)
    (by rw [Finset.sum_neg_distrib, hmean, neg_zero]) hm hl
  have hsub : ((samples S m).filter fun a => l ≤ |∑ j, X (a j)|) ⊆
      ((samples S m).filter fun a => l ≤ ∑ j, X (a j)) ∪
        ((samples S m).filter fun a => l ≤ ∑ j, -X (a j)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_union, Finset.sum_neg_distrib] at ha ⊢
    rcases le_abs'.1 ha.2 with h | h
    · right; exact ⟨ha.1, by linarith⟩
    · left; exact ⟨ha.1, h⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc' : (((samples S m).filter fun a => l ≤ |∑ j, X (a j)|).card : ℝ) ≤
      ((samples S m).filter fun a => l ≤ ∑ j, X (a j)).card +
        ((samples S m).filter fun a => l ≤ ∑ j, -X (a j)).card := by exact_mod_cast hc
  linarith

end Erdos142Lean.Sampling
