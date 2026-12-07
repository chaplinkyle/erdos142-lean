/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.DepletedSlab

/-!
# Hybrid accounting: paid strip steps, cheap steps and costly Kelley–Meka steps

Round 54 (BJ §114). Step `j < K` shrinks the frame by `x_j = e^{-s_j}` and multiplies the density
by `g_j = e^{ℓ_j}`; the log-gains add up to at most `U = log (1/α)`. A paid or cheap step has
`s_j ≤ a + C₀ ℓ_j` (`a = log (1/λ₀)`); a costly KM step pays an extra `B` (in the polylog regime
`B = c log (1 + log u)`, the source of the `log log`).

* `hybrid_total`: `Σ s_j ≤ K a + C₀ U + |J| B` for the set `J` of costly steps;
* `hybrid_fraction`: if `|J| ≤ f K` then `Σ s_j ≤ K (a + f B) + C₀ U`;
* `hybrid_budget`: if `|J| B ≤ κ K` then `Σ s_j ≤ K (a + κ) + C₀ U`, so costly steps are harmless
  exactly when their number is `O(K / B)`;
* `paid_with_overhead`: a strip step of margin `m` bits (`2^{2m} ≤ x g²`) stays paid after an extra
  shrink by any factor `ω ≥ 2^{-2m}`;
* `strip_gain_ge`: a strip step of margin `m` on a box of mass `≤ 1` multiplies the density by
  at least `2^m`;
* `exists_small_increment`: (regular radius, discrete pigeonhole) a monotone profile rising by at
  most `D` over `n` steps has a step of rise `≤ D/n`;
* `soft_paid_of_sandwich`: a soft box between an inner box (paid) and an outer box of mass
  `≥ μ_W` is paid;
* `union_depleted_of_slabs`: slabs each holding at most `q` times their mass, with pairwise
  `μ`-overlap `P` (`Σ μ_i ≤ μ(U) + P`), give a union holding at most `q (μ(U) + P)`.
-/

namespace Erdos142Lean.KelleyMeka.HybridLedger

open Finset

theorem hybrid_total {K : ℕ} (s ℓ : ℕ → ℝ) (J : Finset ℕ) {a C₀ B U : ℝ} (hC₀ : 0 ≤ C₀)
    (hB : 0 ≤ B) (hstep : ∀ j ∈ range K, s j ≤ a + C₀ * ℓ j + (if j ∈ J then B else 0))
    (hU : ∑ j ∈ range K, ℓ j ≤ U) :
    ∑ j ∈ range K, s j ≤ K * a + C₀ * U + J.card * B := by
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_ite,
    sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hc : (((range K).filter (· ∈ J)).card : ℝ) ≤ J.card := by
    exact_mod_cast card_le_card fun j hj => (mem_filter.1 hj).2
  nlinarith [mul_le_mul_of_nonneg_left hU hC₀, mul_le_mul_of_nonneg_right hc hB]

theorem hybrid_fraction {K : ℕ} (s ℓ : ℕ → ℝ) (J : Finset ℕ) {a C₀ B U f : ℝ} (hC₀ : 0 ≤ C₀)
    (hB : 0 ≤ B) (hstep : ∀ j ∈ range K, s j ≤ a + C₀ * ℓ j + (if j ∈ J then B else 0))
    (hU : ∑ j ∈ range K, ℓ j ≤ U) (hf : (J.card : ℝ) ≤ f * K) :
    ∑ j ∈ range K, s j ≤ K * (a + f * B) + C₀ * U := by
  have h := hybrid_total s ℓ J hC₀ hB hstep hU
  nlinarith [mul_le_mul_of_nonneg_right hf hB]

theorem hybrid_budget {K : ℕ} (s ℓ : ℕ → ℝ) (J : Finset ℕ) {a C₀ B U κ : ℝ} (hC₀ : 0 ≤ C₀)
    (hB : 0 ≤ B) (hstep : ∀ j ∈ range K, s j ≤ a + C₀ * ℓ j + (if j ∈ J then B else 0))
    (hU : ∑ j ∈ range K, ℓ j ≤ U) (hJB : (J.card : ℝ) * B ≤ κ * K) :
    ∑ j ∈ range K, s j ≤ K * (a + κ) + C₀ * U := by
  have h := hybrid_total s ℓ J hC₀ hB hstep hU
  nlinarith

theorem paid_with_overhead {x ω g m : ℝ} (h : (2 : ℝ) ^ (2 * m) ≤ x * g ^ 2)
    (ho : (2 : ℝ) ^ (-(2 * m)) ≤ ω) : 1 ≤ x * ω * g ^ 2 := by
  have e : (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (-(2 * m)) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have h0 : 0 ≤ (2 : ℝ) ^ (-(2 * m)) := Real.rpow_nonneg (by norm_num) _
  have h1 : 0 ≤ (2 : ℝ) ^ (2 * m) := Real.rpow_nonneg (by norm_num) _
  calc (1 : ℝ) = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (-(2 * m)) := e.symm
    _ ≤ (x * g ^ 2) * ω := mul_le_mul h ho h0 (h1.trans h)
    _ = x * ω * g ^ 2 := by ring

theorem strip_gain_ge {μ g m : ℝ} (hμ1 : μ ≤ 1) (hg : 0 ≤ g)
    (h : (2 : ℝ) ^ (2 * m) ≤ g ^ 2 * μ) : (2 : ℝ) ^ m ≤ g := by
  have e : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have h2 : ((2 : ℝ) ^ m) ^ 2 ≤ g ^ 2 := by
    rw [← e]; exact h.trans (by nlinarith [sq_nonneg g])
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) hg two_ne_zero).1 h2

theorem exists_small_increment (f : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {D : ℝ} (h : f n - f 0 ≤ D) :
    ∃ k < n, f (k + 1) - f k ≤ D / n := by
  have hs : (range n).Nonempty := nonempty_range_iff.2 hn.ne'
  have hsum : ∑ k ∈ range n, (f (k + 1) - f k) ≤ ∑ _k ∈ range n, D / n := by
    rw [sum_range_sub, sum_const, card_range, nsmul_eq_mul]
    have : (n : ℝ) * (D / n) = D := by field_simp
    rw [this]; exact h
  obtain ⟨k, hk, hk'⟩ := exists_le_of_sum_le hs hsum
  exact ⟨k, mem_range.1 hk, hk'⟩

theorem soft_paid_of_sandwich {μW FW μp Fm : ℝ} (h : Real.sqrt μp ≤ Fm) (hμ : μW ≤ μp)
    (hF : Fm ≤ FW) : Real.sqrt μW ≤ FW :=
  (Real.sqrt_le_sqrt hμ).trans (h.trans hF)

theorem union_depleted_of_slabs {ι : Type*} (s : Finset ι) (F μ : ι → ℝ) {FU μU P q : ℝ}
    (hq : 0 ≤ q) (hU : FU ≤ ∑ i ∈ s, F i) (hslab : ∀ i ∈ s, F i ≤ q * μ i)
    (hbon : ∑ i ∈ s, μ i ≤ μU + P) : FU ≤ q * (μU + P) := by
  have h1 : ∑ i ∈ s, F i ≤ q * ∑ i ∈ s, μ i := by
    rw [mul_sum]; exact sum_le_sum hslab
  nlinarith [mul_le_mul_of_nonneg_left hbon hq]

end Erdos142Lean.KelleyMeka.HybridLedger
