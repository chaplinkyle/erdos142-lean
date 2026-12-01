/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.PieceSpectral

/-!
# `k`-fold stability of spectral moments (`docs/BIGJUMP_GENERAL.md` §23)

For a nonnegative spectral weight `a = ĝ ≥ 0` and `b = |μ̂_X|² ∈ [0, 1]`, the pairings
`T_j = ⟨(μ_X ∘ μ_X)^{∗j}, g⟩ = Σ a bʲ` are the moments of a positive measure.

* `sq_sum_wmul_le`, `moment_sq_le`: Cauchy–Schwarz, `T_{j+1}² ≤ T_j T_{j+2}` (**log-convexity**).
* `ratio_chain`, `pow_ratio_le`: for a positive log-convex sequence the ratios increase, so
  `T₀ T₁ᵏ ≤ T₀ᵏ T_k`.
* `single_step_drop`: **a drop across `k` steps forces a drop at the first step.** If
  `T_k ≤ (1 − ε) T₀` then `T₁ ≤ (1 − ε/k) T₀`.
* `sum_low_mul_le_drop`, `sum_high_mul_le_pow`: **stability is spectral invariance.** The
  `b`-weighted mass where `b ≤ β` is at most `(T₁ − T_{k+1})/(1 − βᵏ)`, and
  `T_{k+1} ≥ (1 − δ)ᵏ` times the `b`-weighted mass where `b ≥ 1 − δ`. So `T_{k+1} ≥ (1 − ε) T₁`
  holds, up to constants in `ε`, iff the `b`-weighted mass sits where `b ≥ 1 − O(ε/k)`.
-/

open Finset

namespace Erdos142Lean.CapSet.BigJump

/-- Cauchy–Schwarz: `(Σ w v)² ≤ (Σ w)(Σ w v²)` for `w ≥ 0`. -/
theorem sq_sum_wmul_le {ι : Type*} (s : Finset ι) (w v : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * v i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * v i ^ 2 := by
  have h := abs_sum_wmul_le s w (fun _ => 1) v hw
  simp only [one_mul, one_pow, mul_one] at h
  have h0 : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  have h1 : 0 ≤ ∑ i ∈ s, w i * v i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  calc (∑ i ∈ s, w i * v i) ^ 2 = |∑ i ∈ s, w i * v i| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt (∑ i ∈ s, w i) * Real.sqrt (∑ i ∈ s, w i * v i ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt h0, Real.sq_sqrt h1]

/-- **Log-convexity of spectral moments.** `T_{j+1}² ≤ T_j T_{j+2}` for `T_j = Σ a bʲ`,
`a, b ≥ 0`. -/
theorem moment_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) (j : ℕ) :
    (∑ i ∈ s, a i * b i ^ (j + 1)) ^ 2 ≤
      (∑ i ∈ s, a i * b i ^ j) * ∑ i ∈ s, a i * b i ^ (j + 2) := by
  have h := sq_sum_wmul_le s (fun i => a i * b i ^ j) b
    (fun i hi => mul_nonneg (ha i hi) (pow_nonneg (hb i hi) j))
  have e1 : ∀ i, a i * b i ^ j * b i = a i * b i ^ (j + 1) := fun i => by ring
  have e2 : ∀ i, a i * b i ^ j * b i ^ 2 = a i * b i ^ (j + 2) := fun i => by ring
  simp only [e1, e2] at h
  exact h

/-- For a positive log-convex sequence the ratios `T (j+1) / T j` increase:
`T j · T 1 ≤ T (j+1) · T 0`. -/
theorem ratio_chain (T : ℕ → ℝ) (hpos : ∀ j, 0 < T j)
    (hlc : ∀ j, T (j + 1) ^ 2 ≤ T j * T (j + 2)) : ∀ j, T j * T 1 ≤ T (j + 1) * T 0 := by
  intro j
  induction j with
  | zero => simp [mul_comm]
  | succ j ih =>
    have h1 : T j * (T (j + 1) * T 1) ≤ T j * (T (j + 2) * T 0) := by
      calc T j * (T (j + 1) * T 1) = T (j + 1) * (T j * T 1) := by ring
        _ ≤ T (j + 1) * (T (j + 1) * T 0) :=
            mul_le_mul_of_nonneg_left ih (hpos _).le
        _ = T (j + 1) ^ 2 * T 0 := by ring
        _ ≤ T j * T (j + 2) * T 0 := mul_le_mul_of_nonneg_right (hlc j) (hpos 0).le
        _ = T j * (T (j + 2) * T 0) := by ring
    exact le_of_mul_le_mul_left h1 (hpos j)

/-- `T₀ T₁ᵏ ≤ T₀ᵏ T_k` for a positive log-convex sequence. -/
theorem pow_ratio_le (T : ℕ → ℝ) (hpos : ∀ j, 0 < T j)
    (hlc : ∀ j, T (j + 1) ^ 2 ≤ T j * T (j + 2)) : ∀ k, T 0 * T 1 ^ k ≤ T 0 ^ k * T k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hc := ratio_chain T hpos hlc k
    calc T 0 * T 1 ^ (k + 1) = T 1 * (T 0 * T 1 ^ k) := by ring
      _ ≤ T 1 * (T 0 ^ k * T k) := mul_le_mul_of_nonneg_left ih (hpos 1).le
      _ = T 0 ^ k * (T k * T 1) := by ring
      _ ≤ T 0 ^ k * (T (k + 1) * T 0) :=
          mul_le_mul_of_nonneg_left hc (pow_nonneg (hpos 0).le k)
      _ = T 0 ^ (k + 1) * T (k + 1) := by ring

/-- **Single-step drop.** If a positive log-convex sequence drops by `1 − ε` over `k` steps, its
first step already drops by `1 − ε/k`. -/
theorem single_step_drop (T : ℕ → ℝ) (hpos : ∀ j, 0 < T j)
    (hlc : ∀ j, T (j + 1) ^ 2 ≤ T j * T (j + 2)) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε1 : ε ≤ 1)
    (hdrop : T k ≤ (1 - ε) * T 0) : T 1 ≤ (1 - ε / k) * T 0 := by
  have hT0 := hpos 0
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hpow := pow_ratio_le T hpos hlc k
  have h1 : T 1 ^ k ≤ (1 - ε) * T 0 ^ k := by
    have : T 0 * T 1 ^ k ≤ T 0 * ((1 - ε) * T 0 ^ k) := by
      calc T 0 * T 1 ^ k ≤ T 0 ^ k * T k := hpow
        _ ≤ T 0 ^ k * ((1 - ε) * T 0) := mul_le_mul_of_nonneg_left hdrop (pow_nonneg hT0.le k)
        _ = T 0 * ((1 - ε) * T 0 ^ k) := by ring
    exact le_of_mul_le_mul_left this hT0
  by_contra hlt
  push Not at hlt
  have hek : ε / k ≤ 1 := by
    rw [div_le_one hkR]; exact hε1.trans (by exact_mod_cast hk)
  have hbase : 0 ≤ (1 - ε / k) * T 0 := mul_nonneg (by linarith) hT0.le
  have h2 : ((1 - ε / k) * T 0) ^ k < T 1 ^ k := pow_lt_pow_left₀ hlt hbase hk.ne'
  have hb : 1 - ε ≤ (1 - ε / k) ^ k := by
    have := one_add_mul_le_pow (a := -(ε / k)) (by linarith) k
    have e : (1 : ℝ) + k * -(ε / k) = 1 - ε := by field_simp; ring
    rw [e, ← sub_eq_add_neg] at this
    exact this
  have h3 : (1 - ε) * T 0 ^ k ≤ ((1 - ε / k) * T 0) ^ k := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hb (pow_nonneg hT0.le k)
  linarith

/-- **Low-spectrum mass is paid by the drop.** With `0 ≤ b ≤ 1`, the `b`-weighted mass where
`b ≤ β` satisfies `(1 − βᵏ) Σ_{b ≤ β} a b ≤ Σ a b − Σ a b^{k+1}`. -/
theorem sum_low_mul_le_drop {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (k : ℕ)
    {β : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    (1 - β ^ k) * ∑ i ∈ s with b i ≤ β, a i * b i ≤
      ∑ i ∈ s, a i * b i - ∑ i ∈ s, a i * b i ^ (k + 1) := by
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hab : 0 ≤ a i * b i := mul_nonneg (ha i hi) (hb0 i hi)
  have e : a i * b i - a i * b i ^ (k + 1) = a i * b i * (1 - b i ^ k) := by ring
  rw [e]
  split_ifs with h
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by linarith [pow_le_pow_left₀ (hb0 i hi) h k]) hab
  · exact mul_nonneg hab (by linarith [pow_le_one₀ (hb0 i hi) (hb1 i hi) (n := k)])

/-- **High-spectrum mass gives stability.** `(1 − δ)ᵏ Σ_{b ≥ 1−δ} a b ≤ Σ a b^{k+1}` for
`a, b ≥ 0` and `δ ≤ 1`. -/
theorem sum_high_mul_le_pow {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (k : ℕ)
    {δ : ℝ} (hδ : δ ≤ 1) (ha : ∀ i ∈ s, 0 ≤ a i) (hb0 : ∀ i ∈ s, 0 ≤ b i) :
    (1 - δ) ^ k * ∑ i ∈ s with 1 - δ ≤ b i, a i * b i ≤ ∑ i ∈ s, a i * b i ^ (k + 1) := by
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun i hi => ?_
  have hab : 0 ≤ a i * b i := mul_nonneg (ha i hi) (hb0 i hi)
  have e : a i * b i ^ (k + 1) = a i * b i * b i ^ k := by ring
  rw [e]
  split_ifs with h
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h k) hab
  · exact mul_nonneg hab (pow_nonneg (hb0 i hi) k)

end Erdos142Lean.CapSet.BigJump
