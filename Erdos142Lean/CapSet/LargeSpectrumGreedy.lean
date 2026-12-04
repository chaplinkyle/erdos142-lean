/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Greedy large-spectrum extraction (`docs/BIGJUMP_GENERAL.md` §61, round 1 on (BH″))

Abstract, finitary half of the §61 argument. The analytic input, Bloom's weighted
large-spectrum theorem (Bloom 2016, Theorem 4.1), is **not** formalised; it enters as the
hypothesis `hext` ("every sub-weight of `S` has a piece of relative mass `≥ c` and dimension
`≤ d₀`"). `dim` is any subadditive size function on finsets, e.g. the `{0,±1}`-spanning dimension.

* `greedy_cover`: `k` greedy rounds leave at most `(1 - c)ᵏ` of the mass, at dimension `≤ k d₀`.
* `exists_window`: if `m ≥ 2κ` and `c m k ≥ 2κ`, some piece of dimension `≤ k d₀` has mass `≥ κ`.
* `mass_lt_of_no_window`: **level-mass bound.** If no piece of dimension `≤ D` has mass `κ`
  and `2 d₀ ≤ D`, then `m < 2κ` or `m c D < 4 κ d₀`.
* `bloom_constant`: with Bloom's parameters `c = 2⁻¹² √t`, `d₀ = 2¹⁴ ℒ / √t` the second
  alternative reads `m < 2²⁸ κ ℒ / (t D)`.
* `pair_sum_le`, `pair_sum_le_of_le`: the two pair-sum estimates for `∑ a² b`.
-/

namespace Erdos142Lean.CapSet.LargeSpectrumGreedy

open Finset Real

variable {ι : Type*} [DecidableEq ι]

/-- `k` greedy rounds of an extraction oracle of relative yield `c` and dimension `d₀`. -/
theorem greedy_cover (w : ι → ℝ) (dim : Finset ι → ℕ) (hdim0 : dim ∅ = 0)
    (hsub : ∀ X Y, dim (X ∪ Y) ≤ dim X + dim Y) (S : Finset ι) (c : ℝ) (hc1 : c ≤ 1)
    (d₀ : ℕ) (hext : ∀ R ⊆ S, ∃ X ⊆ R, c * ∑ i ∈ R, w i ≤ ∑ i ∈ X, w i ∧ dim X ≤ d₀)
    (k : ℕ) :
    ∃ U ⊆ S, dim U ≤ k * d₀ ∧ ∑ i ∈ S \ U, w i ≤ (1 - c) ^ k * ∑ i ∈ S, w i := by
  induction k with
  | zero => exact ⟨∅, empty_subset _, by simp [hdim0], by simp⟩
  | succ k ih =>
    obtain ⟨U, hUS, hUd, hUm⟩ := ih
    obtain ⟨X, hXR, hXm, hXd⟩ := hext (S \ U) sdiff_subset
    refine ⟨U ∪ X, union_subset hUS (hXR.trans sdiff_subset), ?_, ?_⟩
    · calc dim (U ∪ X) ≤ dim U + dim X := hsub U X
        _ ≤ k * d₀ + d₀ := by omega
        _ = (k + 1) * d₀ := by ring
    · have hset : S \ (U ∪ X) = (S \ U) \ X := by ext; simp [and_assoc]
      have hsplit := sum_sdiff hXR (f := w)
      rw [hset]
      have h1 : 0 ≤ 1 - c := by linarith
      calc ∑ i ∈ (S \ U) \ X, w i = ∑ i ∈ S \ U, w i - ∑ i ∈ X, w i := by linarith
        _ ≤ (1 - c) * ∑ i ∈ S \ U, w i := by linarith
        _ ≤ (1 - c) * ((1 - c) ^ k * ∑ i ∈ S, w i) := mul_le_mul_of_nonneg_left hUm h1
        _ = (1 - c) ^ (k + 1) * ∑ i ∈ S, w i := by ring

/-- Enough greedy rounds produce a piece of mass `≥ κ`. -/
theorem exists_window (w : ι → ℝ) (dim : Finset ι → ℕ) (hdim0 : dim ∅ = 0)
    (hsub : ∀ X Y, dim (X ∪ Y) ≤ dim X + dim Y) (S : Finset ι) (c : ℝ) (hc : 0 < c)
    (hc1 : c ≤ 1) (d₀ : ℕ)
    (hext : ∀ R ⊆ S, ∃ X ⊆ R, c * ∑ i ∈ R, w i ≤ ∑ i ∈ X, w i ∧ dim X ≤ d₀)
    (κ : ℝ) (hκ : 0 ≤ κ) (hm : 2 * κ ≤ ∑ i ∈ S, w i) (k : ℕ)
    (hk : 2 * κ ≤ c * (∑ i ∈ S, w i) * k) :
    ∃ U ⊆ S, dim U ≤ k * d₀ ∧ κ ≤ ∑ i ∈ U, w i := by
  obtain ⟨U, hUS, hUd, hUm⟩ := greedy_cover w dim hdim0 hsub S c hc1 d₀ hext k
  refine ⟨U, hUS, hUd, ?_⟩
  set m := ∑ i ∈ S, w i
  have hsplit := sum_sdiff hUS (f := w)
  have hm0 : 0 ≤ m := by linarith
  have hck : 0 ≤ c * k := by positivity
  -- `(1 - c)ᵏ (1 + c k) ≤ 1`
  have hb : 1 + (k : ℝ) * c ≤ (1 + c) ^ k := one_add_mul_le_pow (by linarith) k
  have hq : (1 - c) ^ k * (1 + c) ^ k ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hp0 : 0 ≤ (1 - c) ^ k := pow_nonneg (by linarith) k
  have hkey : (1 - c) ^ k * (1 + c * k) ≤ 1 := by nlinarith
  have hfin : (1 - c) ^ k * m ≤ m - κ := by
    have h2 : m ≤ (m - κ) * (1 + c * k) := by nlinarith
    have hpos : 0 < 1 + c * k := by linarith
    have : (1 - c) ^ k * m * (1 + c * k) ≤ (m - κ) * (1 + c * k) := by nlinarith
    exact le_of_mul_le_mul_right this hpos
  linarith

/-- **Level-mass bound** from the absence of a low-dimensional window. -/
theorem mass_lt_of_no_window (w : ι → ℝ) (dim : Finset ι → ℕ) (hdim0 : dim ∅ = 0)
    (hsub : ∀ X Y, dim (X ∪ Y) ≤ dim X + dim Y) (S : Finset ι) (c : ℝ) (hc : 0 < c)
    (hc1 : c ≤ 1) (d₀ : ℕ)
    (hext : ∀ R ⊆ S, ∃ X ⊆ R, c * ∑ i ∈ R, w i ≤ ∑ i ∈ X, w i ∧ dim X ≤ d₀)
    (κ : ℝ) (hκ : 0 < κ) (D : ℕ) (hd : 2 * d₀ ≤ D)
    (hno : ∀ U ⊆ S, dim U ≤ D → ∑ i ∈ U, w i < κ) :
    ∑ i ∈ S, w i < 2 * κ ∨ (∑ i ∈ S, w i) * (c * D) < 4 * κ * d₀ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hm, hmD⟩ := hcon
  set m := ∑ i ∈ S, w i
  have hm0 : 0 < m := by linarith
  set k := ⌈2 * κ / (c * m)⌉₊
  have hcm : 0 < c * m := by positivity
  have hk1 : 2 * κ / (c * m) ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < 2 * κ / (c * m) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk : 2 * κ ≤ c * m * k := by
    rw [div_le_iff₀ hcm] at hk1; linarith
  obtain ⟨U, hUS, hUd, hUm⟩ :=
    exists_window w dim hdim0 hsub S c hc hc1 d₀ hext κ hκ.le hm k hk
  have hdimD : k * d₀ ≤ D := by
    have hd' : (2 : ℝ) * d₀ ≤ D := by exact_mod_cast hd
    have h1 : 2 * κ / (c * m) * d₀ ≤ D / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hcm]; nlinarith
    have h2 : (k : ℝ) * d₀ ≤ D := by
      have : (k : ℝ) * d₀ ≤ (2 * κ / (c * m) + 1) * d₀ :=
        mul_le_mul_of_nonneg_right hk2.le (Nat.cast_nonneg _)
      nlinarith
    exact_mod_cast h2
  exact absurd hUm (not_le.mpr (hno U hUS (hUd.trans hdimD)))

/-- Bloom's parameters `c = 2⁻¹² √t`, `d₀ = 2¹⁴ ℒ / √t` turn `4 κ d₀ / (c D)` into
`2²⁸ κ ℒ / (t D)`. -/
theorem bloom_constant (κ L t D : ℝ) (ht : 0 < t) (hD : 0 < D) :
    4 * κ * (2 ^ 14 * L / √t) / (2⁻¹ ^ 12 * √t * D) = 2 ^ 28 * κ * L / (t * D) := by
  have hs : 0 < √t := sqrt_pos.mpr ht
  have hss : √t * √t = t := mul_self_sqrt ht.le
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have h2 : (2 : ℝ)⁻¹ ^ 12 * 2 ^ 12 = 1 := by norm_num
  calc 4 * κ * (2 ^ 14 * L / √t) * (t * D)
      = 4 * κ * 2 ^ 14 * L * (t / √t) * D := by ring
    _ = 4 * κ * 2 ^ 14 * L * √t * D := by rw [div_sqrt]
    _ = 2 ^ 28 * κ * L * (2⁻¹ ^ 12 * √t * D) := by ring

omit [DecidableEq ι] in
/-- Pair sum, Cauchy–Schwarz form: `∑ a² b ≤ s ‖a‖₂ ‖b‖₂` when `0 ≤ a ≤ s`, `b ≥ 0`. -/
theorem pair_sum_le (I : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i)
    (hb : ∀ i ∈ I, 0 ≤ b i) (s : ℝ) (hs0 : 0 ≤ s) (hs : ∀ i ∈ I, a i ≤ s) :
    ∑ i ∈ I, a i ^ 2 * b i ≤ s * (√(∑ i ∈ I, a i ^ 2) * √(∑ i ∈ I, b i ^ 2)) := by
  calc ∑ i ∈ I, a i ^ 2 * b i ≤ ∑ i ∈ I, s * (a i * b i) := by
        refine sum_le_sum fun i hi => ?_
        have := mul_le_mul_of_nonneg_right (hs i hi) (mul_nonneg (ha i hi) (hb i hi))
        nlinarith
    _ = s * ∑ i ∈ I, a i * b i := by rw [mul_sum]
    _ ≤ s * (√(∑ i ∈ I, a i ^ 2) * √(∑ i ∈ I, b i ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt I a b) hs0

omit [DecidableEq ι] in
/-- Pair sum, sup form: `∑ a² b ≤ s ∑ a²` when `b ≤ s`. -/
theorem pair_sum_le_of_le (I : Finset ι) (a b : ι → ℝ) (s : ℝ) (hs : ∀ i ∈ I, b i ≤ s) :
    ∑ i ∈ I, a i ^ 2 * b i ≤ s * ∑ i ∈ I, a i ^ 2 := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => by nlinarith [hs i hi, sq_nonneg (a i)]

end Erdos142Lean.CapSet.LargeSpectrumGreedy
