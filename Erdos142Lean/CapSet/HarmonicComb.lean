/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Harmonic combs (BJ §52, Path 2)

Finite-sum skeleton of the comb window of `docs/BIGJUMP_GENERAL.md` §52.

* `exp_tail_le`, `comb_mass_le`: a periodic-Gaussian comb `θ_c(kλx)` on a Gaussian
  window of width `ρ` has relative mass `c (1 + 2 Σ_{m ≥ 1} e^{-β m²})`,
  `β = π c² + 2π² k² ρ²`, which lies in `[c, c (1 + 2 e^{-β}/(1 - e^{-β}))]`.
* `comb_numerator_ge`, `comb_ratio_ge`: spectral positivity lets us drop all
  but the single-harmonic terms of the numerator; the denominator is the comb mass.
* `product_births`, `exists_comb_births`, `births_threshold_eq`: in the product
  model, `O(√(L q d))` harmonics carry half the `ℓ¹` gain.
-/

namespace Erdos142Lean.CapSet.HarmonicComb

open Finset Real

/-- Gaussian tail of the comb Poisson sum: `Σ_{m=1}^{n} e^{-β m²} ≤ e^{-β}/(1 - e^{-β})`. -/
theorem exp_tail_le {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ∑ m ∈ range n, exp (-β * ((m : ℝ) + 1) ^ 2) ≤ exp (-β) / (1 - exp (-β)) := by
  set x := exp (-β) with hx
  have hx0 : 0 ≤ x := (exp_pos _).le
  have hx1 : x < 1 := by rw [hx]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ m : ℕ, exp (-β * ((m : ℝ) + 1) ^ 2) ≤ x * x ^ m := by
    intro m
    rw [← pow_succ', hx, ← exp_nat_mul]
    apply exp_le_exp.mpr
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    nlinarith [mul_nonneg (mul_nonneg hβ.le hm) (by linarith : (0:ℝ) ≤ m + 1)]
  have hgeom : ∑ m ∈ range n, x ^ m ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ (by linarith), mul_comm, mul_neg_geom_sum]
    linarith [pow_nonneg hx0 n]
  calc ∑ m ∈ range n, exp (-β * ((m : ℝ) + 1) ^ 2)
      ≤ ∑ m ∈ range n, x * x ^ m := sum_le_sum fun m _ => hterm m
    _ = x * ∑ m ∈ range n, x ^ m := by rw [mul_sum]
    _ ≤ x * (1 / (1 - x)) := mul_le_mul_of_nonneg_left hgeom hx0
    _ = x / (1 - x) := by ring

/-- Comb mass: `c ≤ c (1 + 2 Σ_{m=1}^{n} e^{-β m²}) ≤ c (1 + 2 e^{-β}/(1 - e^{-β}))`.
The comb is a constant-fraction (`≈ c`) sub-window. -/
theorem comb_mass_le {β c : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (n : ℕ) :
    c ≤ c * (1 + 2 * ∑ m ∈ range n, exp (-β * ((m : ℝ) + 1) ^ 2)) ∧
    c * (1 + 2 * ∑ m ∈ range n, exp (-β * ((m : ℝ) + 1) ^ 2)) ≤
      c * (1 + 2 * (exp (-β) / (1 - exp (-β)))) := by
  have hs : 0 ≤ ∑ m ∈ range n, exp (-β * ((m : ℝ) + 1) ^ 2) :=
    sum_nonneg fun _ _ => (exp_pos _).le
  refine ⟨?_, ?_⟩
  · nlinarith
  · have := exp_tail_le hβ n
    apply mul_le_mul_of_nonneg_left _ hc
    linarith

/-- Positivity: with nonnegative weights and nonnegative correlations, the full
numerator dominates the sum over any subfamily `S ⊆ I` (e.g. `0` and the single
harmonics). -/
theorem comb_numerator_ge {ι : Type*} (I S : Finset ι) (hSI : S ⊆ I) (w v : ι → ℝ)
    (hw : ∀ m ∈ I, 0 ≤ w m) (hv : ∀ m ∈ I, 0 ≤ v m) :
    ∑ m ∈ S, w m * v m ≤ ∑ m ∈ I, w m * v m :=
  sum_le_sum_of_subset_of_nonneg hSI fun m hm _ => mul_nonneg (hw m hm) (hv m hm)

/-- Comb ratio: if the numerator is at least `W₀ β₀ + G` and the comb mass is at most
`W₀ (1 + E)`, then the comb average is at least `(β₀ + G / W₀) / (1 + E)`. -/
theorem comb_ratio_ge {N D W₀ β₀ G E : ℝ} (hW : 0 < W₀) (hE : 0 ≤ E) (hD : 0 < D)
    (hN : W₀ * β₀ + G ≤ N) (hDle : D ≤ W₀ * (1 + E)) (hpos : 0 ≤ W₀ * β₀ + G) :
    (β₀ + G / W₀) / (1 + E) ≤ N / D := by
  have h1E : 0 < 1 + E := by linarith
  have hlhs : (β₀ + G / W₀) / (1 + E) = (W₀ * β₀ + G) / (W₀ * (1 + E)) := by
    field_simp
  rw [hlhs]
  calc (W₀ * β₀ + G) / (W₀ * (1 + E)) ≤ (W₀ * β₀ + G) / D :=
        div_le_div_of_nonneg_left hpos hD hDle
    _ ≤ N / D := div_le_div_of_nonneg_right hN hD.le

/-- Product model: if `Σ_S min(q a_j², a_j) ≥ L`, the directions with `a_j > θ` carry
`ℓ¹` mass at least `L - q |S| θ²`. -/
theorem product_births {ι : Type*} (S : Finset ι) (a : ι → ℝ) {q L θ : ℝ}
    (ha : ∀ j ∈ S, 0 ≤ a j) (hq : 0 ≤ q)
    (hL : L ≤ ∑ j ∈ S, min (q * a j ^ 2) (a j)) :
    L - q * S.card * θ ^ 2 ≤ ∑ j ∈ S.filter (fun j => θ < a j), a j := by
  classical
  rw [← sum_filter_add_sum_filter_not S (fun j => θ < a j)] at hL
  have h1 : ∑ j ∈ S.filter (fun j => θ < a j), min (q * a j ^ 2) (a j) ≤
      ∑ j ∈ S.filter (fun j => θ < a j), a j := sum_le_sum fun j _ => min_le_right _ _
  have h2 : ∑ j ∈ S.filter (fun j => ¬ θ < a j), min (q * a j ^ 2) (a j) ≤
      q * S.card * θ ^ 2 := by
    calc ∑ j ∈ S.filter (fun j => ¬ θ < a j), min (q * a j ^ 2) (a j)
        ≤ ∑ j ∈ S.filter (fun j => ¬ θ < a j), q * θ ^ 2 := by
          apply sum_le_sum
          intro j hj
          rw [mem_filter, not_lt] at hj
          have h0 := ha j hj.1
          have : a j ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ h0 hj.2 2
          exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left this hq)
      _ = (S.filter (fun j => ¬ θ < a j)).card * (q * θ ^ 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ S.card * (q * θ ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hq (sq_nonneg θ))
          exact_mod_cast card_filter_le _ _
      _ = q * S.card * θ ^ 2 := by ring
  linarith

/-- Births in the product model: if `Σ_S min(q a_j², a_j) ≥ L`, `q |S| θ² ≤ L/2`,
`θ > 0` and `k θ ≥ L/2`, then at most `k` directions carry `ℓ¹` mass `≥ L/2`. -/
theorem exists_comb_births {ι : Type*} (S : Finset ι) (a : ι → ℝ) {q L θ : ℝ} (k : ℕ)
    (ha : ∀ j ∈ S, 0 ≤ a j) (hq : 0 ≤ q)
    (hL : L ≤ ∑ j ∈ S, min (q * a j ^ 2) (a j))
    (hθ : q * S.card * θ ^ 2 ≤ L / 2) (hk : L / 2 ≤ k * θ) :
    ∃ J ⊆ S, J.card ≤ k ∧ L / 2 ≤ ∑ j ∈ J, a j := by
  classical
  set T := S.filter (fun j => θ < a j)
  have hT := product_births S a ha hq hL (θ := θ)
  by_cases hcard : T.card ≤ k
  · exact ⟨T, filter_subset _ _, hcard, by linarith⟩
  · rw [not_le] at hcard
    obtain ⟨J, hJT, hJc⟩ := exists_subset_card_eq hcard.le
    refine ⟨J, hJT.trans (filter_subset _ _), hJc.le, ?_⟩
    calc L / 2 ≤ k * θ := hk
      _ = ∑ _j ∈ J, θ := by rw [sum_const, nsmul_eq_mul, hJc]
      _ ≤ ∑ j ∈ J, a j := sum_le_sum fun j hj => ((mem_filter.mp (hJT hj)).2).le

/-- The threshold `θ = √(L/(2 q d))` gives `q d θ² = L/2` and `(L/2)/θ = √(L q d / 2)`,
so `⌈√(L q d / 2)⌉` births suffice. -/
theorem births_threshold_eq {L q d : ℝ} (hL : 0 < L) (hq : 0 < q) (hd : 0 < d) :
    q * d * sqrt (L / (2 * q * d)) ^ 2 = L / 2 ∧
    L / 2 / sqrt (L / (2 * q * d)) = sqrt (L * q * d / 2) := by
  have hpos : 0 < L / (2 * q * d) := by positivity
  refine ⟨?_, ?_⟩
  · rw [sq_sqrt hpos.le]; field_simp
  · have hs : 0 < sqrt (L / (2 * q * d)) := sqrt_pos.mpr hpos
    rw [div_eq_iff hs.ne', ← sqrt_mul (by positivity)]
    have : L * q * d / 2 * (L / (2 * q * d)) = (L / 2) ^ 2 := by field_simp
    rw [this, sqrt_sq (by positivity)]

end Erdos142Lean.CapSet.HarmonicComb
