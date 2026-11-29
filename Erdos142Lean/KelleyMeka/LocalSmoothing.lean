/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.RelativeAlmostPeriodic
import Erdos142Lean.KelleyMeka.Smoothing

/-!
# Local smoothing by almost periods

The `k`-fold average `(μ_T ∗)^k g` is a convex combination of translates `g(· - τ)` with
`τ ∈ k • T`: `(μ_T ∗)^k g (x) = ∑_τ w_k(τ) g(x - τ)` with `w_k = (μ_T ∗)^k δ₀` a probability
weight supported on `k • T` (`avgTR_iterate_eq_sum`, `sum_wIter`, `wIter_support`). By Jensen,
on any region `Z`,
`∑_{z ∈ Z} |g z - (μ_T ∗)^k g z|^p ≤ max_{τ ∈ k • T} ∑_{z ∈ Z} |g z - g(z - τ)|^p`
(`sum_region_sub_iterate_le`). Combined with the local Croot–Sisask lemma this gives
`local_croot_sisask_smoothing`: inside a region `Z` whose `j • (S - S)`-translates stay in `Y`,
`μ_A ∗ f` is within `k (3|Y|)^(1/p) 2ε` in `L^p(Z)` of its `k`-fold average over a translate
of a set `X ⊆ S` with `|X| ≥ |S| / (2 (|A + S|/|A|)^(n+1))`.

## References

* T. F. Bloom, O. Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, Essent. Number Theory 2 (2023).
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The weights `w_k = (μ_T ∗)^k δ₀` of the `k`-fold average over `T`. -/
noncomputable def wIter (T : Finset G) (k : ℕ) : G → ℝ :=
  (avgTR T)^[k] fun x => if x = 0 then 1 else 0

omit [Fintype G] in
/-- One more averaging step. -/
lemma wIter_succ (T : Finset G) (k : ℕ) : wIter T (k + 1) = avgTR T (wIter T k) := by
  rw [wIter, Function.iterate_succ_apply']; rfl

/-- `(μ_T ∗)^k g (x) = ∑_τ w_k(τ) g(x - τ)`. -/
theorem avgTR_iterate_eq_sum (T : Finset G) (g : G → ℝ) (k : ℕ) (x : G) :
    (avgTR T)^[k] g x = ∑ τ, wIter T k τ * g (x - τ) := by
  classical
  induction k generalizing x with
  | zero => simp [wIter]
  | succ k ih =>
    rw [Function.iterate_succ_apply', wIter_succ]
    simp only [avgTR, ih]
    simp_rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun τ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [show x - s - τ = x - (τ + s) by abel]

omit [Fintype G] [DecidableEq G] in
/-- Averages of nonnegative functions are nonnegative. -/
lemma avgTR_nonneg (T : Finset G) {u : G → ℝ} (hu : ∀ x, 0 ≤ u x) (x : G) :
    0 ≤ avgTR T u x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => hu _) (Nat.cast_nonneg _)

omit [Fintype G] in
/-- The weights are nonnegative. -/
lemma wIter_nonneg (T : Finset G) (k : ℕ) (x : G) : 0 ≤ wIter T k x := by
  induction k generalizing x with
  | zero => simp only [wIter, Function.iterate_zero, id_eq]; split_ifs <;> norm_num
  | succ k ih =>
    rw [wIter_succ]
    exact avgTR_nonneg T ih x

/-- The weights sum to one. -/
lemma sum_wIter (T : Finset G) (hT : T.Nonempty) (k : ℕ) : ∑ x, wIter T k x = 1 := by
  induction k with
  | zero => simp [wIter]
  | succ k ih =>
    have hT0 : (0 : ℝ) < T.card := Nat.cast_pos.2 hT.card_pos
    rw [wIter_succ]
    simp only [avgTR]
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∀ s ∈ T, ∑ x, wIter T k (x - s) = 1 := fun s _ => by
      rw [← ih]; exact Fintype.sum_equiv (Equiv.subRight s) _ _ fun x => rfl
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one, div_self hT0.ne']

omit [Fintype G] in
/-- The weights are supported on `k • T`. -/
lemma wIter_support (T : Finset G) (k : ℕ) {x : G} (hx : wIter T k x ≠ 0) : x ∈ k • T := by
  induction k generalizing x with
  | zero =>
    simp only [wIter, Function.iterate_zero, id_eq, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hx
    simp [hx]
  | succ k ih =>
    rw [wIter_succ] at hx
    simp only [avgTR] at hx
    have hs : ∑ t ∈ T, wIter T k (x - t) ≠ 0 := fun h => hx (by rw [h, zero_div])
    obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    rw [succ_nsmul]
    exact Finset.mem_add.2 ⟨x - t, ih hne, t, ht, sub_add_cancel x t⟩

omit [Fintype G] in
/-- **Jensen for iterated averages on a region.** If every `τ ∈ k • T` has
`∑_{z ∈ Z} |g z - g(z - τ)|^p ≤ F` (`p ≥ 1`), then
`∑_{z ∈ Z} |g z - (μ_T ∗)^k g z|^p ≤ F`. -/
theorem sum_region_sub_iterate_le [Finite G] (T : Finset G) (hT : T.Nonempty) (g : G → ℝ) {p F : ℝ}
    (hp : 1 ≤ p) (k : ℕ) (Z : Finset G)
    (hF : ∀ τ ∈ k • T, ∑ z ∈ Z, |g z - g (z - τ)| ^ p ≤ F) :
    ∑ z ∈ Z, |g z - (avgTR T)^[k] g z| ^ p ≤ F := by
  have : Fintype G := Fintype.ofFinite G
  have hw0 := wIter_nonneg T k
  have hw1 := sum_wIter T hT k
  have hpt : ∀ z, |g z - (avgTR T)^[k] g z| ^ p ≤
      ∑ τ, wIter T k τ * |g z - g (z - τ)| ^ p := by
    intro z
    have hrw : g z - (avgTR T)^[k] g z = ∑ τ, wIter T k τ * (g z - g (z - τ)) := by
      rw [avgTR_iterate_eq_sum]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    have hj := (convexOn_rpow hp).map_sum_le (t := univ) (w := wIter T k)
      (p := fun τ => |g z - g (z - τ)|) (fun τ _ => hw0 τ) hw1
      (fun τ _ => Set.mem_Ici.2 (abs_nonneg _))
    simp only [smul_eq_mul] at hj
    calc |g z - (avgTR T)^[k] g z| ^ p
        ≤ (∑ τ, wIter T k τ * |g z - g (z - τ)|) ^ p := by
          refine rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
          rw [hrw]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun τ _ => by rw [abs_mul, abs_of_nonneg (hw0 τ)]
      _ ≤ _ := hj
  calc ∑ z ∈ Z, |g z - (avgTR T)^[k] g z| ^ p
      ≤ ∑ z ∈ Z, ∑ τ, wIter T k τ * |g z - g (z - τ)| ^ p :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = ∑ τ, wIter T k τ * ∑ z ∈ Z, |g z - g (z - τ)| ^ p := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ τ, wIter T k τ * F := by
        refine Finset.sum_le_sum fun τ _ => ?_
        by_cases hτ : wIter T k τ = 0
        · rw [hτ, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hF τ (wIter_support T k hτ)) (hw0 τ)
    _ = F := by rw [← Finset.sum_mul, hw1, one_mul]

omit [Fintype G] in
/-- **Local Croot–Sisask smoothing.** Let `A`, `S`, `Y` be nonempty, `0 ≤ f ≤ 1`, `ε > 0`,
`p ≥ 1` and `4 exp(-(n+1) ε²/2) ≤ (2ε)^p`. There are a nonempty `X ⊆ S` with
`|A|^(n+1) |S| ≤ 2 |A + S|^(n+1) |X|` and a shift `u` such that, for `T = X + u`, every `k` and
every region `Z` with `Z - j • (S - S) ⊆ Y` for `j ≤ k`,
`(∑_{z ∈ Z} |μ_A ∗ f (z) - (μ_T ∗)^k (μ_A ∗ f) (z)|^p)^(1/p) ≤ k (3|Y|)^(1/p) 2ε`. -/
theorem local_croot_sisask_smoothing [Finite G] (A S Y : Finset G) (hA : A.Nonempty)
    (hS : S.Nonempty)
    (hY : Y.Nonempty) (f : G → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (n : ℕ) {ε p : ℝ}
    (hε : 0 < ε) (hp : 1 ≤ p) (hsmall : 4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ (2 * ε) ^ p) :
    ∃ X ⊆ S, ∃ u : G, X.Nonempty ∧
      (A.card : ℝ) ^ (n + 1) * S.card ≤ 2 * ((A + S).card : ℝ) ^ (n + 1) * X.card ∧
      ∀ k : ℕ, ∀ Z : Finset G, (∀ z ∈ Z, ∀ j ≤ k, ∀ v ∈ j • (S - S), z - v ∈ Y) →
        (∑ z ∈ Z, |avgConv A f z - (avgTR (X.image (· + u)))^[k] (avgConv A f) z| ^ p) ^
          (1 / p) ≤ k * ((3 * Y.card) ^ (1 / p) * (2 * ε)) := by
  obtain ⟨X, hXS, hcount, hX⟩ := croot_sisask_rel_Lp_nsmul A S Y hA hS hY f hf n hε hp hsmall
  have hp0 : 0 < p := by linarith
  have hXne : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have hA0 : (0 : ℝ) < (A.card : ℝ) ^ (n + 1) := pow_pos (Nat.cast_pos.2 hA.card_pos) _
    have hS0 : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hcount
    nlinarith
  obtain ⟨x₀, hx₀⟩ := hXne
  refine ⟨X, hXS, -x₀, ⟨x₀, hx₀⟩, hcount, fun k Z hZ => ?_⟩
  set T := X.image (· + -x₀) with hT
  have hTne : T.Nonempty := ⟨x₀ + -x₀, Finset.mem_image_of_mem _ hx₀⟩
  have hTX : T ⊆ X - X := fun t ht => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.mem_sub.2 ⟨x, hx, x₀, hx₀, by abel⟩
  set E := (k : ℝ) * ((3 * Y.card) ^ (1 / p) * (2 * ε)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hF : ∀ τ ∈ k • T, ∑ z ∈ Z, |avgConv A f z - avgConv A f (z - τ)| ^ p ≤ E ^ p := by
    intro τ hτ
    have h1 := hX k τ (nsmul_subset_nsmul_of_subset hTX k hτ) Z hZ
    have h0 : 0 ≤ ∑ z ∈ Z, |avgConv A f z - avgConv A f (z - τ)| ^ p :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc _ = ((∑ z ∈ Z, |avgConv A f z - avgConv A f (z - τ)| ^ p) ^ (1 / p)) ^ p := by
          rw [one_div, Real.rpow_inv_rpow h0 hp0.ne']
      _ ≤ E ^ p := rpow_le_rpow (by positivity) h1 hp0.le
  have h2 := sum_region_sub_iterate_le T hTne (avgConv A f) hp k Z hF
  calc _ ≤ (E ^ p) ^ (1 / p) :=
        rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) h2 (by positivity)
    _ = E := by rw [one_div, Real.rpow_rpow_inv hE0 hp0.ne']

end Erdos142Lean.KelleyMeka
