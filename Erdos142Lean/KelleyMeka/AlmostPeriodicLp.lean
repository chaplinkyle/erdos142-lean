/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.AlmostPeriodic
import Mathlib.Analysis.MeanInequalities

/-!
# Kelley–Meka, step 4 (`L^p` form): Croot–Sisask almost periodicity in `L^p`

For `0 ≤ f ≤ 1`, a nonempty `A ⊆ G` and a real `p > 0`, there is a set `T` with
`|T| ≥ |A|^(n+1) / (2 |A - A|^n)` such that every `t ∈ T` satisfies
`∑ₓ |μ_A ∗ f (x) - μ_A ∗ f (x - t)|^p ≤ 3 N (2ε)^p`, provided
`4 exp(-(n+1) ε²/2) ≤ (2ε)^p`, i.e. `n ≳ ε⁻² (p log (1/ε) + 1)` samples.

It is derived from the `L^∞`-off-a-small-set form (`croot_sisask`): since `0 ≤ μ_A ∗ f ≤ 1`,
the bad points contribute at most `1` each, and there are at most `2 (2ε)^p N` of them.
By Minkowski's inequality `L^p` almost periods add (`IsLpAlmostPeriod.add`), so for `p ≥ 1`
every element of `k • T` is an `L^p` almost period with error `k (3N)^(1/p) 2ε`
(`croot_sisask_Lp_nsmul`). This is the shape used by Kelley–Meka and Bloom–Sisask
(`p ≍ log(1/α)`, `k ≍ log(1/α)`).

## Main results

* `Erdos142Lean.KelleyMeka.croot_sisask_Lp`
* `Erdos142Lean.KelleyMeka.IsLpAlmostPeriod.add`, `isLpAlmostPeriod_nsmul`
* `Erdos142Lean.KelleyMeka.croot_sisask_Lp_nsmul`

## References

* E. Croot, O. Sisask, *A probabilistic technique for finding almost-periods of convolutions*,
  GAFA 20 (2010).
* T. F. Bloom, O. Sisask, *An improvement to the Kelley–Meka bounds on three-term arithmetic
  progressions*, 2023.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Sampling
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
/-- `0 ≤ μ_A ∗ f ≤ 1` for `0 ≤ f ≤ 1` and nonempty `A`. -/
lemma avgConv_mem (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : G) : 0 ≤ avgConv A f x ∧ avgConv A f x ≤ 1 := by
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  refine ⟨div_nonneg (Finset.sum_nonneg fun b _ => (hf _).1) hA0.le, ?_⟩
  rw [avgConv, div_le_one hA0]
  calc ∑ b ∈ A, f (x - b) ≤ ∑ _b ∈ A, (1 : ℝ) := Finset.sum_le_sum fun b _ => (hf _).2
    _ = A.card := by simp

/-- **Croot–Sisask in `L^p`.** For `0 ≤ f ≤ 1`, nonempty `A`, `ε > 0`, `p > 0` and
`4 exp(-(n+1)ε²/2) ≤ (2ε)^p`, there is `T` with `|A|^(n+1) ≤ 2 |A - A|^n |T|` such that
`∑ₓ |μ_A ∗ f (x) - μ_A ∗ f (x - t)|^p ≤ 3 N (2ε)^p` for all `t ∈ T`. -/
theorem croot_sisask_Lp (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (n : ℕ) {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hsmall : 4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ (2 * ε) ^ p) :
    ∃ T : Finset G, (A.card : ℝ) ^ (n + 1) ≤ 2 * ((A - A).card : ℝ) ^ n * T.card ∧
      ∀ t ∈ T, ∑ x, |avgConv A f x - avgConv A f (x - t)| ^ p ≤
        3 * Fintype.card G * (2 * ε) ^ p := by
  classical
  have hη : 0 < (2 * ε) ^ p := rpow_pos_of_pos (by positivity) p
  obtain ⟨T, hT1, hT2⟩ := croot_sisask A hA f hf n hε.le hη hsmall
  refine ⟨T, hT1, fun t ht => ?_⟩
  set g := avgConv A f
  set D : G → ℝ := fun x => |g x - g (x - t)| with hD
  have hD1 : ∀ x, D x ≤ 1 := fun x => by
    have h1 := avgConv_mem A hA f hf x
    have h2 := avgConv_mem A hA f hf (x - t)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun x => 2 * ε ≤ D x)
    (fun x => D x ^ p)
  have hbad : ∑ x ∈ univ.filter (fun x => 2 * ε ≤ D x), D x ^ p ≤
      2 * (2 * ε) ^ p * Fintype.card G := by
    calc _ ≤ ∑ _x ∈ univ.filter (fun x => 2 * ε ≤ D x), (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => rpow_le_one (abs_nonneg _) (hD1 x) hp.le
      _ = ((univ.filter fun x => 2 * ε ≤ D x).card : ℝ) := by simp
      _ ≤ _ := hT2 t ht
  have hgood : ∑ x ∈ univ.filter (fun x => ¬ 2 * ε ≤ D x), D x ^ p ≤
      Fintype.card G * (2 * ε) ^ p := by
    calc _ ≤ ∑ _x ∈ univ.filter (fun x => ¬ 2 * ε ≤ D x), (2 * ε) ^ p :=
          Finset.sum_le_sum fun x hx => rpow_le_rpow (abs_nonneg _)
            (le_of_lt (not_le.1 (Finset.mem_filter.1 hx).2)) hp.le
      _ ≤ ∑ _x : G, (2 * ε) ^ p := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun _ _ _ => hη.le
      _ = _ := by simp
  have : ∑ x, D x ^ p ≤ 3 * Fintype.card G * (2 * ε) ^ p := by
    rw [← hsplit]; linarith
  exact this

/-- `t` is an `L^p` almost period of `g` with error `e`: `‖g - g(· - t)‖_p ≤ e`
(unnormalised `ℓ^p` norm). -/
def IsLpAlmostPeriod (g : G → ℝ) (p e : ℝ) (t : G) : Prop :=
  (∑ x, |g x - g (x - t)| ^ p) ^ (1 / p) ≤ e

omit [DecidableEq G] in
/-- **`L^p` almost periods add** (Minkowski). -/
theorem IsLpAlmostPeriod.add {g : G → ℝ} {p e₁ e₂ : ℝ} (hp : 1 ≤ p) {t u : G}
    (ht : IsLpAlmostPeriod g p e₁ t) (hu : IsLpAlmostPeriod g p e₂ u) :
    IsLpAlmostPeriod g p (e₁ + e₂) (t + u) := by
  unfold IsLpAlmostPeriod at *
  have hshift : ∑ x, |g (x - t) - g (x - t - u)| ^ p = ∑ x, |g x - g (x - u)| ^ p :=
    Fintype.sum_equiv (Equiv.subRight t) _ _ fun x => rfl
  have hmink := Real.Lp_add_le univ (fun x => g x - g (x - t))
    (fun x => g (x - t) - g (x - t - u)) hp
  rw [hshift] at hmink
  calc (∑ x, |g x - g (x - (t + u))| ^ p) ^ (1 / p)
      = (∑ x, |g x - g (x - t) + (g (x - t) - g (x - t - u))| ^ p) ^ (1 / p) := by
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        rw [sub_add_sub_cancel, sub_sub]
    _ ≤ _ := hmink
    _ ≤ e₁ + e₂ := add_le_add ht hu

omit [DecidableEq G] in
lemma isLpAlmostPeriod_zero (g : G → ℝ) {p : ℝ} (hp : 0 < p) : IsLpAlmostPeriod g p 0 0 := by
  unfold IsLpAlmostPeriod
  simp only [sub_zero, sub_self, abs_zero]
  rw [Real.zero_rpow hp.ne', Finset.sum_const_zero, Real.zero_rpow (by positivity)]

/-- Every element of `k • T` is an `L^p` almost period with error `k e`. -/
theorem isLpAlmostPeriod_nsmul {g : G → ℝ} {p e : ℝ} (hp : 1 ≤ p) {T : Finset G}
    (hT : ∀ t ∈ T, IsLpAlmostPeriod g p e t) (k : ℕ) :
    ∀ t ∈ k • T, IsLpAlmostPeriod g p (k * e) t := by
  induction k with
  | zero =>
    intro t ht
    rw [zero_nsmul, Finset.mem_zero] at ht
    subst ht
    simpa using isLpAlmostPeriod_zero g (by linarith : (0 : ℝ) < p)
  | succ k ih =>
    intro t ht
    rw [succ_nsmul, Finset.mem_add] at ht
    obtain ⟨u, hu, v, hv, rfl⟩ := ht
    have h := (ih u hu).add hp (hT v hv)
    unfold IsLpAlmostPeriod at h ⊢
    exact h.trans (le_of_eq (by push_cast; ring))

/-- **Croot–Sisask in `L^p` with iterated sumsets.** For `p ≥ 1`, under the hypotheses of
`croot_sisask_Lp`, there is `T` with `|A|^(n+1) ≤ 2 |A - A|^n |T|` such that every element
of `k • T` is an `L^p` almost period of `μ_A ∗ f` with error `k (3N)^(1/p) 2ε`. -/
theorem croot_sisask_Lp_nsmul (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (n : ℕ) {ε p : ℝ} (hε : 0 < ε) (hp : 1 ≤ p)
    (hsmall : 4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ (2 * ε) ^ p) (k : ℕ) :
    ∃ T : Finset G, (A.card : ℝ) ^ (n + 1) ≤ 2 * ((A - A).card : ℝ) ^ n * T.card ∧
      ∀ t ∈ k • T, IsLpAlmostPeriod (avgConv A f) p
        (k * ((3 * Fintype.card G) ^ (1 / p) * (2 * ε))) t := by
  obtain ⟨T, hT1, hT2⟩ := croot_sisask_Lp A hA f hf n hε (by linarith) hsmall
  refine ⟨T, hT1, isLpAlmostPeriod_nsmul hp (fun t ht => ?_) k⟩
  unfold IsLpAlmostPeriod
  have h0 : (0 : ℝ) ≤ 2 * ε := by positivity
  calc (∑ x, |avgConv A f x - avgConv A f (x - t)| ^ p) ^ (1 / p)
      ≤ (3 * Fintype.card G * (2 * ε) ^ p) ^ (1 / p) :=
        rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) (hT2 t ht) (by positivity)
    _ = (3 * Fintype.card G) ^ (1 / p) * (2 * ε) := by
        rw [mul_rpow (by positivity) (rpow_nonneg h0 p), ← rpow_mul h0,
          mul_one_div_cancel (by linarith), rpow_one]

end Erdos142Lean.KelleyMeka
