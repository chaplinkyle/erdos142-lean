/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.AlmostPeriodicLp

/-!
# Almost periods make a function close to its smoothing

If every `t ∈ T` is an `L^p` almost period of `g` (`∑ₓ |g x - g (x - t)|^p ≤ E`), then `g` is
`L^p`-close to its average over `T`: `∑ₓ |g x - (μ_T ∗ g)(x)|^p ≤ E` (`sum_sub_avgTR_le`), by
Jensen's inequality. Averaging over `T` is an `L^p` contraction (`sum_avgTR_le`), so by
Minkowski `‖g - (μ_T ∗)^k g‖_p ≤ k E^(1/p)` (`lp_sub_avgTR_iterate_le`).

With `croot_sisask_Lp` this gives `‖μ_A ∗ f - (μ_T ∗)^k (μ_A ∗ f)‖_p ≤ k (3N)^(1/p) 2ε`
(`croot_sisask_smoothing`). In the Bloom–Sisask argument the right-hand side is then nearly
invariant under a Bohr set of polylogarithmic rank (`Erdos142Lean.Bohr.bohr_invariance`).

## Main results

* `Erdos142Lean.KelleyMeka.sum_sub_avgTR_le`, `Erdos142Lean.KelleyMeka.sum_avgTR_le`
* `Erdos142Lean.KelleyMeka.lp_sub_avgTR_iterate_le`
* `Erdos142Lean.KelleyMeka.croot_sisask_smoothing`
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The average `(μ_T ∗ g)(x) = |T|⁻¹ ∑_{t ∈ T} g (x - t)` of a real function. -/
noncomputable def avgTR (T : Finset G) (g : G → ℝ) (x : G) : ℝ :=
  (∑ t ∈ T, g (x - t)) / T.card

omit [AddCommGroup G] [Fintype G] in
/-- Jensen: `|𝔼_{t ∈ T} D t|^p ≤ 𝔼_{t ∈ T} |D t|^p` for `p ≥ 1`. -/
lemma abs_avg_rpow_le (T : Finset G) (hT : T.Nonempty) (D : G → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    |(∑ t ∈ T, D t) / T.card| ^ p ≤ (∑ t ∈ T, |D t| ^ p) / T.card := by
  have hT0 : (0 : ℝ) < T.card := Nat.cast_pos.2 hT.card_pos
  have hj := (convexOn_rpow hp).map_sum_le (t := T) (w := fun _ => 1 / (T.card : ℝ))
    (p := fun t => |D t|) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp) (fun t _ => abs_nonneg (D t))
  simp only [smul_eq_mul] at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hj
  have h1 : |(∑ t ∈ T, D t) / T.card| ≤ 1 / T.card * ∑ t ∈ T, |D t| := by
    rw [abs_div, Nat.abs_cast, div_eq_mul_one_div, mul_comm]
    gcongr
    exact Finset.abs_sum_le_sum_abs _ _
  calc |(∑ t ∈ T, D t) / T.card| ^ p ≤ (1 / T.card * ∑ t ∈ T, |D t|) ^ p :=
        rpow_le_rpow (abs_nonneg _) h1 (by linarith)
    _ ≤ 1 / T.card * ∑ t ∈ T, |D t| ^ p := hj
    _ = _ := by ring

/-- If every `t ∈ T` has `∑ₓ |g x - g (x - t)|^p ≤ E`, then `∑ₓ |g x - (μ_T ∗ g)(x)|^p ≤ E`. -/
theorem sum_sub_avgTR_le (T : Finset G) (hT : T.Nonempty) (g : G → ℝ) {p E : ℝ}
    (hp : 1 ≤ p) (hE : ∀ t ∈ T, ∑ x, |g x - g (x - t)| ^ p ≤ E) :
    ∑ x, |g x - avgTR T g x| ^ p ≤ E := by
  have hT0 : (0 : ℝ) < T.card := Nat.cast_pos.2 hT.card_pos
  have hrw : ∀ x, g x - avgTR T g x = (∑ t ∈ T, (g x - g (x - t))) / T.card := fun x => by
    rw [avgTR, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp
  calc ∑ x, |g x - avgTR T g x| ^ p
      ≤ ∑ x, (∑ t ∈ T, |g x - g (x - t)| ^ p) / T.card := Finset.sum_le_sum fun x _ => by
        rw [hrw]; exact abs_avg_rpow_le T hT _ hp
    _ = (∑ t ∈ T, ∑ x, |g x - g (x - t)| ^ p) / T.card := by
        rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ (∑ _t ∈ T, E) / T.card := by gcongr with t ht; exact hE t ht
    _ = E := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp

/-- Averaging over `T` is an `L^p` contraction. -/
theorem sum_avgTR_le (T : Finset G) (hT : T.Nonempty) (u : G → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∑ x, |avgTR T u x| ^ p ≤ ∑ x, |u x| ^ p := by
  have hT0 : (0 : ℝ) < T.card := Nat.cast_pos.2 hT.card_pos
  calc ∑ x, |avgTR T u x| ^ p ≤ ∑ x, (∑ t ∈ T, |u (x - t)| ^ p) / T.card :=
        Finset.sum_le_sum fun x _ => abs_avg_rpow_le T hT _ hp
    _ = (∑ t ∈ T, ∑ x, |u (x - t)| ^ p) / T.card := by rw [← Finset.sum_div, Finset.sum_comm]
    _ = (∑ _t ∈ T, ∑ x, |u x| ^ p) / T.card := by
        congr 1
        exact Finset.sum_congr rfl fun t _ =>
          Fintype.sum_equiv (Equiv.subRight t) _ _ fun x => rfl
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp

omit [Fintype G] in
lemma avgTR_sub (T : Finset G) (u v : G → ℝ) (x : G) :
    avgTR T u x - avgTR T v x = avgTR T (fun y => u y - v y) x := by
  simp only [avgTR, Finset.sum_sub_distrib, sub_div]

/-- **Iterated smoothing.** If every `t ∈ T` has `∑ₓ |g x - g (x - t)|^p ≤ E` with `p ≥ 1`,
then `(∑ₓ |g x - (μ_T ∗)^k g x|^p)^(1/p) ≤ k E^(1/p)`. -/
theorem lp_sub_avgTR_iterate_le (T : Finset G) (hT : T.Nonempty) (g : G → ℝ) {p E : ℝ}
    (hp : 1 ≤ p) (hE : ∀ t ∈ T, ∑ x, |g x - g (x - t)| ^ p ≤ E) (k : ℕ) :
    (∑ x, |g x - (avgTR T)^[k] g x| ^ p) ^ (1 / p) ≤ k * E ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hE0 : 0 ≤ E := by
    obtain ⟨t, ht⟩ := hT
    exact (Finset.sum_nonneg fun _ _ => by positivity).trans (hE t ht)
  -- one step, applied to `(μ_T ∗)^j g`
  have hstep : ∀ j : ℕ, (∑ x, |(avgTR T)^[j] g x - (avgTR T)^[j + 1] g x| ^ p) ^ (1 / p) ≤
      E ^ (1 / p) := by
    intro j
    have hlin : ∀ (i : ℕ) (u v : G → ℝ) (x : G),
        (avgTR T)^[i] u x - (avgTR T)^[i] v x = (avgTR T)^[i] (fun y => u y - v y) x := by
      intro i
      induction i with
      | zero => intro u v x; rfl
      | succ i ih =>
        intro u v x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', avgTR_sub]
        congr 1
        funext y
        exact ih u v y
    have hcomm : ∀ x, (avgTR T)^[j] g x - (avgTR T)^[j + 1] g x =
        (avgTR T)^[j] (fun y => g y - avgTR T g y) x := fun x => by
      rw [Function.iterate_succ_apply, hlin]
    simp_rw [hcomm]
    have hcon : ∀ (i : ℕ) (u : G → ℝ),
        ∑ x, |(avgTR T)^[i] u x| ^ p ≤ ∑ x, |u x| ^ p := by
      intro i
      induction i with
      | zero => intro u; rfl
      | succ i ih =>
        intro u
        rw [Function.iterate_succ_apply']
        exact (sum_avgTR_le T hT _ hp).trans (ih u)
    refine rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) ?_ (by positivity)
    exact (hcon j _).trans (sum_sub_avgTR_le T hT g hp hE)
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, sub_self, abs_zero, Nat.cast_zero, zero_mul]
    rw [zero_rpow hp0.ne', Finset.sum_const_zero, zero_rpow (by positivity)]
  | succ k ih =>
    have hmink := Real.Lp_add_le univ (fun x => g x - (avgTR T)^[k] g x)
      (fun x => (avgTR T)^[k] g x - (avgTR T)^[k + 1] g x) hp
    calc (∑ x, |g x - (avgTR T)^[k + 1] g x| ^ p) ^ (1 / p)
        = (∑ x, |g x - (avgTR T)^[k] g x +
            ((avgTR T)^[k] g x - (avgTR T)^[k + 1] g x)| ^ p) ^ (1 / p) := by
          congr 1; exact Finset.sum_congr rfl fun x _ => by rw [sub_add_sub_cancel]
      _ ≤ _ := hmink
      _ ≤ k * E ^ (1 / p) + E ^ (1 / p) := add_le_add ih (hstep k)
      _ = ((k + 1 : ℕ) : ℝ) * E ^ (1 / p) := by push_cast; ring

/-- **Croot–Sisask smoothing.** Under the hypotheses of `croot_sisask_Lp` with `p ≥ 1`, there
is `T` with `|A|^(n+1) ≤ 2 |A - A|^n |T|` and, for every `k`,
`‖μ_A ∗ f - (μ_T ∗)^k (μ_A ∗ f)‖_p ≤ k (3N)^(1/p) 2ε`. -/
theorem croot_sisask_smoothing [DecidableEq G] (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (n : ℕ) {ε p : ℝ} (hε : 0 < ε) (hp : 1 ≤ p)
    (hsmall : 4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ (2 * ε) ^ p) :
    ∃ T : Finset G, (A.card : ℝ) ^ (n + 1) ≤ 2 * ((A - A).card : ℝ) ^ n * T.card ∧
      ∀ k : ℕ, (∑ x, |avgConv A f x - (avgTR T)^[k] (avgConv A f) x| ^ p) ^ (1 / p) ≤
        k * ((3 * Fintype.card G) ^ (1 / p) * (2 * ε)) := by
  obtain ⟨T, hT1, hT2⟩ := croot_sisask_Lp A hA f hf n hε (by linarith) hsmall
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have hA0 : (0 : ℝ) < (A.card : ℝ) ^ (n + 1) := pow_pos (Nat.cast_pos.2 hA.card_pos) _
    simp at hT1; linarith
  refine ⟨T, hT1, fun k => ?_⟩
  have h0 : (0 : ℝ) ≤ 2 * ε := by positivity
  have := lp_sub_avgTR_iterate_le T hTne (avgConv A f) hp hT2 k
  rwa [mul_rpow (by positivity) (rpow_nonneg h0 p), ← rpow_mul h0,
    mul_one_div_cancel (by linarith), rpow_one] at this

end Erdos142Lean.KelleyMeka
