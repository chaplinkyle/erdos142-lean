/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Facts behind Raghavan's Lemma 4.8, Croot–Sisask window, and Cotlar (`docs/BIGJUMP_GENERAL.md`)

* `exists_local_lp_ge` (when Case (2) of Lemma 4.8 is forced). The translates `t` carry probability
  weights `u t`, and each local measure `v t` is a probability vector (`μ_{B²+t}`). If the
  `u`-average of the local means of `f ≥ 0` is `≥ M`, then some local `L^p` norm
  `(∑ v t x f x ^ p)^{1/p}` is `≥ M` (`p ≥ 1`). With `M = 8σ`, this says: Case (2) holds whenever
  the `B²`-smoothed average `⟨f ∗ μ_{B²}, μ_C ∘ μ_C⟩` is at least `⟨f, μ_C ∘ μ_C⟩ / 16`.
* `box_sumset_card`, `box_doubling` (window = frame). For the box `B = [0, m)^d` in `ℕ^d`,
  `(2m − 1)^d ≤ |B + B|`, so for `m ≥ 2`, `3^d |B| ≤ 2^d |B + B|`, i.e. doubling `≥ (3/2)^d`
  (and `(2 − 1/m)^d → 2^d`). Taking the Croot–Sisask window equal to the frame therefore makes
  `log K ≥ d log(3/2)`.
* `local_lp_ge_peak` (Case (2) is forced for small windows). For the uniform measure on a window of
  `n` points, the local `L^p` norm is at least `f(x₀) n^{-1/p}` for any `x₀` in the window. Since
  `sup f ≥ ⟨f, μ_C ∘ μ_C⟩ = 2⁷σ`, Case (2) (`≥ 8σ`) holds as soon as `n ≤ 16^p`.
* `cotlar_split` (decay-aware Claim 1 of Sanders' L4.12). Split the Cotlar sum
  `∑ w_m b_m^L` (`b_m = |β̂′(m·Λ)|`) into the distinguished term `m₀`, the mid range
  `θ < b_m ≤ 1/3`, and the rest. Then the sum is at most
  `w_{m₀} + 3^{-L} w(mid) + θ^L ∑ w`. Sanders takes `θ = 1/3` (no mid range), which forces
  `L ≍ |Λ|`. If the mid range has weight `≤ 3^L` and `θ^L ∑ w ≤ 1`, then
  `L ≍ log w(mid) + |Λ|/log(1/θ)`
  suffices.

No improvement is claimed.
-/

namespace Erdos142Lean.KelleyMeka.SiftCase

open Finset
open scoped Pointwise

/-- **Some local `L^p` norm is at least the smoothed average.** -/
theorem exists_local_lp_ge {τ ι : Type*} (T : Finset τ) (s : Finset ι) (u : τ → ℝ)
    (v : τ → ι → ℝ) (f : ι → ℝ) {p M : ℝ} (hp : 1 ≤ p)
    (hu : ∀ t ∈ T, 0 ≤ u t) (hu1 : ∑ t ∈ T, u t = 1)
    (hv : ∀ t ∈ T, ∀ x ∈ s, 0 ≤ v t x) (hv1 : ∀ t ∈ T, ∑ x ∈ s, v t x = 1)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hM : M ≤ ∑ t ∈ T, u t * ∑ x ∈ s, v t x * f x) :
    ∃ t ∈ T, M ≤ (∑ x ∈ s, v t x * f x ^ p) ^ (1 / p) := by
  obtain ⟨t, ht, hge⟩ : ∃ t ∈ T, M ≤ ∑ x ∈ s, v t x * f x := by
    by_contra hc
    push Not at hc
    obtain ⟨t₀, ht₀, hpos⟩ : ∃ t ∈ T, 0 < u t := by
      by_contra h; push Not at h
      have : ∑ t ∈ T, u t ≤ 0 := sum_nonpos fun t ht => h t ht
      linarith
    have hlt : ∑ t ∈ T, u t * ∑ x ∈ s, v t x * f x < ∑ t ∈ T, u t * M := by
      refine sum_lt_sum (fun t ht => mul_le_mul_of_nonneg_left (hc t ht).le (hu t ht))
        ⟨t₀, ht₀, mul_lt_mul_of_pos_left (hc t₀ ht₀) hpos⟩
    rw [← sum_mul, hu1, one_mul] at hlt
    linarith
  refine ⟨t, ht, hge.trans ?_⟩
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow s (v t) f (hv t ht) (hv1 t ht) hf hp
  have h0 : 0 ≤ ∑ x ∈ s, v t x * f x :=
    sum_nonneg fun x hx => mul_nonneg (hv t ht x hx) (hf x hx)
  have hp0 : 0 < p := by linarith
  calc ∑ x ∈ s, v t x * f x = ((∑ x ∈ s, v t x * f x) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul h0, mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (∑ x ∈ s, v t x * f x ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hJ (by positivity)

/-- **Box sumset.** `[0, 2m − 1)^d ⊆ [0, m)^d + [0, m)^d`. -/
theorem box_sumset_card (d m : ℕ) (hm : 1 ≤ m) :
    (2 * m - 1) ^ d ≤ (Fintype.piFinset (fun _ : Fin d => range m) +
      Fintype.piFinset (fun _ : Fin d => range m)).card := by
  classical
  have hsub : Fintype.piFinset (fun _ : Fin d => range (2 * m - 1)) ⊆
      Fintype.piFinset (fun _ : Fin d => range m) +
        Fintype.piFinset (fun _ : Fin d => range m) := by
    intro z hz
    rw [Fintype.mem_piFinset] at hz
    rw [Finset.mem_add]
    refine ⟨fun i => min (z i) (m - 1), ?_, fun i => z i - min (z i) (m - 1), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]; intro i; rw [mem_range]; omega
    · rw [Fintype.mem_piFinset]; intro i; have := mem_range.1 (hz i); rw [mem_range]; omega
    · funext i; simp only [Pi.add_apply]; omega
  have h := card_le_card hsub
  rwa [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin] at h

/-- **Window = frame: box doubling `≥ (3/2)^d`.** -/
theorem box_doubling (d m : ℕ) (hm : 2 ≤ m) :
    3 ^ d * (Fintype.piFinset (fun _ : Fin d => range m)).card ≤
      2 ^ d * (Fintype.piFinset (fun _ : Fin d => range m) +
        Fintype.piFinset (fun _ : Fin d => range m)).card := by
  have h := box_sumset_card d m (by omega)
  rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin, ← mul_pow]
  calc (3 * m) ^ d ≤ (2 * (2 * m - 1)) ^ d := Nat.pow_le_pow_left (by omega) d
    _ = 2 ^ d * (2 * m - 1) ^ d := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-- **Local `L^p` norm on a window is at least a peak times `n^{-1/p}`.** -/
theorem local_lp_ge_peak {ι : Type*} (W : Finset ι) (f : ι → ℝ) {p : ℝ} (hp : 0 < p)
    (hf : ∀ x ∈ W, 0 ≤ f x) {x₀ : ι} (hx₀ : x₀ ∈ W) :
    f x₀ * ((W.card : ℝ) ^ (1 / p))⁻¹ ≤ (∑ x ∈ W, (W.card : ℝ)⁻¹ * f x ^ p) ^ (1 / p) := by
  have hn : (0 : ℝ) < W.card := by exact_mod_cast card_pos.2 ⟨x₀, hx₀⟩
  have h0 := hf x₀ hx₀
  have hsingle : (W.card : ℝ)⁻¹ * f x₀ ^ p ≤ ∑ x ∈ W, (W.card : ℝ)⁻¹ * f x ^ p :=
    single_le_sum (f := fun x => (W.card : ℝ)⁻¹ * f x ^ p)
      (fun x hx => mul_nonneg (inv_nonneg.2 hn.le) (Real.rpow_nonneg (hf x hx) _)) hx₀
  have hmono := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.2 hn.le) (Real.rpow_nonneg h0 _))
    hsingle (by positivity : (0 : ℝ) ≤ 1 / p)
  calc f x₀ * ((W.card : ℝ) ^ (1 / p))⁻¹ = ((W.card : ℝ)⁻¹ * f x₀ ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow (inv_nonneg.2 hn.le) (Real.rpow_nonneg h0 _), ← Real.rpow_mul h0,
          mul_one_div_cancel hp.ne', Real.rpow_one, Real.inv_rpow hn.le, mul_comm]
    _ ≤ _ := hmono

/-- **Decay-aware Cotlar split** (Claim 1 of Sanders' Lemma 4.12). -/
theorem cotlar_split {μ : Type*} [DecidableEq μ] (M : Finset μ) {m₀ : μ} (hm₀ : m₀ ∈ M)
    (w b : μ → ℝ) (L : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hw : ∀ m ∈ M, 0 ≤ w m)
    (hb : ∀ m ∈ M, 0 ≤ b m ∧ b m ≤ 1) (hnear : ∀ m ∈ M, m ≠ m₀ → b m ≤ 1 / 3) :
    ∑ m ∈ M, w m * b m ^ L ≤
      w m₀ + (1 / 3) ^ L * ∑ m ∈ (M.erase m₀).filter (fun m => θ < b m), w m +
        θ ^ L * ∑ m ∈ M, w m := by
  rw [← add_sum_erase M _ hm₀]
  have h0 : w m₀ * b m₀ ^ L ≤ w m₀ := by
    have := pow_le_one₀ (hb m₀ hm₀).1 (hb m₀ hm₀).2 (n := L)
    nlinarith [hw m₀ hm₀, pow_nonneg (hb m₀ hm₀).1 L]
  rw [← sum_filter_add_sum_filter_not (M.erase m₀) (fun m => θ < b m)]
  have h1 : ∑ m ∈ (M.erase m₀).filter (fun m => θ < b m), w m * b m ^ L ≤
      (1 / 3) ^ L * ∑ m ∈ (M.erase m₀).filter (fun m => θ < b m), w m := by
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    obtain ⟨hmE, -⟩ := mem_filter.1 hm
    obtain ⟨hne, hmM⟩ := mem_erase.1 hmE
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hb m hmM).1 (hnear m hmM hne) L)
      (hw m hmM)
  have h2 : ∑ m ∈ (M.erase m₀).filter (fun m => ¬ θ < b m), w m * b m ^ L ≤
      θ ^ L * ∑ m ∈ M, w m := by
    calc ∑ m ∈ (M.erase m₀).filter (fun m => ¬ θ < b m), w m * b m ^ L
        ≤ ∑ m ∈ (M.erase m₀).filter (fun m => ¬ θ < b m), θ ^ L * w m := by
          refine sum_le_sum fun m hm => ?_
          obtain ⟨hmE, hle⟩ := mem_filter.1 hm
          have hmM := (mem_erase.1 hmE).2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hb m hmM).1 (not_lt.1 hle) L)
            (hw m hmM)
      _ = θ ^ L * ∑ m ∈ (M.erase m₀).filter (fun m => ¬ θ < b m), w m := by rw [mul_sum]
      _ ≤ θ ^ L * ∑ m ∈ M, w m := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hθ L)
          exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (erase_subset _ _))
            fun m hm _ => hw m hm
  linarith

end Erdos142Lean.KelleyMeka.SiftCase
