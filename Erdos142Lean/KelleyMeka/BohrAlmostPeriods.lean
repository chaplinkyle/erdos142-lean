/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Smoothing
import Erdos142Lean.Bohr.Invariance

/-!
# A low-rank Bohr set of `L²` almost periods

Combining `L²` Croot–Sisask smoothing (`croot_sisask_smoothing` with `p = 2`) and Bohr
invariance of iterated averages (`Erdos142Lean.Bohr.bohr_invariance`, through Chang's lemma):
for `0 ≤ f ≤ 1` and nonempty `A` there are `T` with `|A|^(n+1) ≤ 2 |A - A|^n |T|` and `Λ` with
`ε'² |Λ| ≤ 2 log (N / |T|)` such that every `y ∈ B(Λ, ρ/(|Λ|+1))` satisfies
`‖μ_A ∗ f - μ_A ∗ f (· - y)‖₂ ≤ 4 k ε √(3N) + √((ρ² + 4 ε'^(2k)) N)`.

So the whole Bohr set consists of `L²` almost periods, and its rank is
`2 ε'⁻² log (N/|T|) ≤ 2 ε'⁻² (log (2/α) + n log K)` with `K = |A - A|/|A|`: polylogarithmic
when `n`, `ε'⁻¹` and `log K` are. This replaces the `4 τ⁻²` rank of
`Erdos142Lean.KelleyMeka.exists_bohr_almostPeriods`.

## Main results

* `Erdos142Lean.KelleyMeka.bohr_almostPeriods_L2`
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
lemma avgT_ofReal_iterate (T : Finset G) (g : G → ℝ) (k : ℕ) :
    (avgT T)^[k] (fun x => (g x : ℂ)) = fun x => ((avgTR T)^[k] g x : ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext x
    simp [avgT, avgTR]

/-- **A low-rank Bohr set of `L²` almost periods.** See the module docstring. -/
theorem bohr_almostPeriods_L2 [DecidableEq G] (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hsmall : 4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ (2 * ε) ^ (2 : ℝ))
    {ε' ρ : ℝ} (hε' : 0 < ε') (hρ : 0 ≤ ρ) (k : ℕ) :
    ∃ T : Finset G, (A.card : ℝ) ^ (n + 1) ≤ 2 * ((A - A).card : ℝ) ^ n * T.card ∧
      ∃ Λ : Finset (AddChar G ℂ), ε' ^ 2 * Λ.card ≤ 2 * log (Fintype.card G / T.card) ∧
        ∀ y ∈ bohr Λ (ρ / (Λ.card + 1)),
          (∑ x, |avgConv A f x - avgConv A f (x - y)| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
            2 * (k * ((3 * Fintype.card G) ^ (1 / 2 : ℝ) * (2 * ε))) +
              ((ρ ^ 2 + 4 * ε' ^ (2 * k)) * Fintype.card G) ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨T, hT1, hsm⟩ := croot_sisask_smoothing A hA f hf n hε (by norm_num) hsmall
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have hA0 : (0 : ℝ) < (A.card : ℝ) ^ (n + 1) := pow_pos (Nat.cast_pos.2 hA.card_pos) _
    simp at hT1; linarith
  set g := avgConv A f with hg
  obtain ⟨Λ, hcard, hinv⟩ := bohr_invariance T hTne (fun x => (g x : ℂ)) hε' hρ k
  refine ⟨T, hT1, Λ, hcard, fun y hy => ?_⟩
  set H := (avgTR T)^[k] g with hH
  have h2 := hinv y hy
  rw [avgT_ofReal_iterate] at h2
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
  have hg2 : ∑ x, g x ^ 2 ≤ Fintype.card G := by
    calc ∑ x, g x ^ 2 ≤ ∑ _x : G, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          have := avgConv_mem A hA f hf x
          nlinarith [this.1, this.2]
      _ = _ := by simp
  have hD2 : (∑ x, |H x - H (x - y)| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ((ρ ^ 2 + 4 * ε' ^ (2 * k)) * Fintype.card G) ^ (1 / 2 : ℝ) := by
    refine rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) ?_ (by norm_num)
    simp only [rpow_two, sq_abs]
    calc ∑ x, (H x - H (x - y)) ^ 2 ≤ (ρ ^ 2 + 4 * ε' ^ (2 * k)) * ∑ x, g x ^ 2 := h2
      _ ≤ _ := by gcongr
  have hD1 := hsm k
  have hD3 : (∑ x, |H (x - y) - g (x - y)| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      (∑ x, |g x - H x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    congr 1
    refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
    simp only [Equiv.subRight_apply]
    rw [abs_sub_comm]
  have hm1 := Real.Lp_add_le univ (fun x => g x - H x) (fun x => H x - H (x - y))
    (show (1 : ℝ) ≤ 2 by norm_num)
  have hm2 := Real.Lp_add_le univ (fun x => g x - H x + (H x - H (x - y)))
    (fun x => H (x - y) - g (x - y)) (show (1 : ℝ) ≤ 2 by norm_num)
  have heq : ∀ x, g x - g (x - y) = g x - H x + (H x - H (x - y)) + (H (x - y) - g (x - y)) :=
    fun x => by ring
  simp_rw [heq]
  rw [one_div] at hm1 hm2 hD1 hD2 hD3 ⊢
  linarith

end Erdos142Lean.KelleyMeka
