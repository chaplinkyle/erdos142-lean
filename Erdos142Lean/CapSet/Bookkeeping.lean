/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Bookkeeping lemmas for iterating the deficiency dichotomy

Two elementary averaging facts used when the "no denser slice" branch of the dichotomy in
`CapturedDeficiency.lean` is iterated:

* `card_low_mul_le` (Markov for an upper-bounded function): if `g ≤ c` everywhere and `g` has
  sum `S` over `N` points, the number of points where `g < S/N - β` is at most
  `N (c - S/N)/(c - S/N + β)`.
  Under "no coset has density above `(1+δ)α`" this says that cosets with density below
  `(1-β')α` are a fraction at most `δ/(δ+β')`: the density stays in a band on almost all cosets.
* `exists_le_of_weighted_mean` (weighted averaging restricted to a good set): if
  `∑ wᵢ ρᵢ ≤ R ∑ wᵢ` with `w, ρ ≥ 0`, and a set `G` carries weight `≥ θ ∑ w > 0`, then some `i ∈ G`
  with `wᵢ > 0` has `ρᵢ ≤ R/θ`.

Together: a coset triple can be chosen with relative 3AP density `≤ ((1 - D)/(1 - D_K))/θ` *and*
all three densities in the band, losing only the factor `θ` (paper composition; see the route
document, ninth round).
-/

namespace Erdos142Lean.Bookkeeping

open Finset

/-- **Markov for an upper-bounded function.** -/
theorem card_low_mul_le {ι : Type*} (s : Finset ι) (g : ι → ℝ) (c β : ℝ)
    (hc : ∀ i ∈ s, g i ≤ c) :
    (#(s.filter fun i => g i < (∑ j ∈ s, g j) / #s - β) : ℝ) *
        (c - (∑ j ∈ s, g j) / #s + β) ≤ #s * (c - (∑ j ∈ s, g j) / #s) := by
  set m := (∑ j ∈ s, g j) / #s
  set B := s.filter fun i => g i < m - β
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [B, hs]
  have hpos : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have htot : ∑ i ∈ s, (c - g i) = #s * (c - m) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp only [m]; field_simp
  have hB : ∑ i ∈ B, (c - g i) ≤ ∑ i ∈ s, (c - g i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i hi _ => by linarith [hc i hi])
  have hlow : (#B : ℝ) * (c - m + β) ≤ ∑ i ∈ B, (c - g i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    have := (Finset.mem_filter.1 hi).2; linarith
  linarith

/-- **Weighted averaging restricted to a good set.** -/
theorem exists_le_of_weighted_mean {ι : Type*} (s G : Finset ι) (w ρ : ι → ℝ) (R θ : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hρ : ∀ i ∈ s, 0 ≤ ρ i) (hGs : G ⊆ s)
    (hmean : ∑ i ∈ s, w i * ρ i ≤ R * ∑ i ∈ s, w i)
    (hθ : 0 < θ) (hG : θ * ∑ i ∈ s, w i ≤ ∑ i ∈ G, w i) (hpos : 0 < ∑ i ∈ s, w i) :
    ∃ i ∈ G, 0 < w i ∧ ρ i ≤ R / θ := by
  by_contra hno
  push Not at hno
  have hGpos : 0 < ∑ i ∈ G, w i := lt_of_lt_of_le (mul_pos hθ hpos) hG
  obtain ⟨i₀, hi₀, hwi₀⟩ : ∃ i ∈ G, 0 < w i := by
    by_contra h; push Not at h
    have : ∑ i ∈ G, w i ≤ 0 := Finset.sum_nonpos h
    linarith
  -- on `G`, `w ρ ≥ (R/θ) w`, strictly where `w > 0`
  have hstrict : (R / θ) * ∑ i ∈ G, w i < ∑ i ∈ G, w i * ρ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩
    · rcases (hw i (hGs hi)).lt_or_eq with h | h
      · have := hno i hi h; nlinarith
      · rw [← h]; simp
    · have := hno i₀ hi₀ hwi₀; nlinarith
  have hsub : ∑ i ∈ G, w i * ρ i ≤ ∑ i ∈ s, w i * ρ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hGs
      (fun i hi _ => mul_nonneg (hw i hi) (hρ i hi))
  have hR : 0 ≤ R := by
    by_contra hR; push Not at hR
    have h1 : 0 ≤ ∑ i ∈ s, w i * ρ i :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hρ i hi)
    nlinarith
  have : R * ∑ i ∈ s, w i ≤ (R / θ) * ∑ i ∈ G, w i := by
    have h2 : R * ∑ i ∈ s, w i = (R / θ) * (θ * ∑ i ∈ s, w i) := by field_simp
    rw [h2]; exact mul_le_mul_of_nonneg_left hG (div_nonneg hR hθ.le)
  linarith

end Erdos142Lean.Bookkeeping
