/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# The Roth floor on a carried frame, as a Fourier inequality (`docs/BIGJUMP_GENERAL.md` §121)

For probability measures `f` (the set, normalised on the frame) and `μ` (the frame) on `ℤ/N`
(`N` odd), the 3AP functional is `Λ(g) = (1/N) ∑_ξ ĝ(ξ)² ĝ(−2ξ)`. With `a = f̂`, `b = μ̂`,
`σ ξ = −2ξ` (a bijection of the nonzero frequencies), and `a 0 = b 0 = 1`:

* `cubic_diff_le`: if `‖a ξ − b ξ‖ ≤ κ` on `s` and `σ` maps `s` to `s`, then
  `‖∑_s (a² a∘σ − b² b∘σ)‖ ≤ κ ∑_s ((‖a‖ + ‖b‖)‖a∘σ‖ + ‖b‖²)`.
* `exists_coeff_ge_of_cubic_gap`: hence some `ξ ∈ s` has `‖a ξ − b ξ‖ ≥ D / S`, where `D` is the
  gap of the cubic sums and `S` the weight. **This is the floor**: `κ_top ≥ N |Λ(μ) − Λ(f)| / S`.
* `cubic_weight_le`: if `σ` is injective on `s`, `S ≤ (3/2)(∑ ‖a‖² + ∑ ‖b‖²)`; by Parseval this
  is `(3/2) N (∑ f² + ∑ μ²)`, so `κ_top ≥ (2/3) |Λ(μ) − Λ(f)| / (∑ f² + ∑ μ²)`.
  For `μ` uniform on a frame `K` and `A ⊆ K` of relative density `α` this reads
  `κ_top ≥ (2/3) Δ τ_K α / (1 + α)`, where `Δ = 1 − Λ(f)/Λ(μ)` is the relative 3AP deficit and
  `τ_K = |K| Λ(μ)` is the frame's own 3AP density.
* `floor_ge_of_density`: the floor is `≥ κ₀` once `α_F ≥ 3κ₀/(Δ τ_K)` (the easy phase).
* `floor_supply`: if that floor is at least `κ₀` (e.g. `u⁻⁴`), there is a coefficient `≥ κ₀`.

Diagnostic; no improvement is claimed.
-/

namespace Erdos142Lean.KelleyMeka.FloorSupply

open Finset

variable {ι : Type*}

/-- One term of the cubic telescoping. -/
theorem cubic_term_le (a b a' b' : ℂ) {κ : ℝ} (h : ‖a - b‖ ≤ κ) (h' : ‖a' - b'‖ ≤ κ) :
    ‖a ^ 2 * a' - b ^ 2 * b'‖ ≤ κ * ((‖a‖ + ‖b‖) * ‖a'‖ + ‖b‖ ^ 2) := by
  have e : a ^ 2 * a' - b ^ 2 * b' = (a - b) * (a + b) * a' + b ^ 2 * (a' - b') := by ring
  rw [e]
  have hκ : 0 ≤ κ := (norm_nonneg _).trans h
  calc ‖(a - b) * (a + b) * a' + b ^ 2 * (a' - b')‖
      ≤ ‖a - b‖ * ‖a + b‖ * ‖a'‖ + ‖b‖ ^ 2 * ‖a' - b'‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, norm_mul, norm_pow]
    _ ≤ κ * (‖a‖ + ‖b‖) * ‖a'‖ + ‖b‖ ^ 2 * κ := by
        gcongr
        · exact norm_add_le _ _
    _ = κ * ((‖a‖ + ‖b‖) * ‖a'‖ + ‖b‖ ^ 2) := by ring

/-- **Stability of the cubic sum.** -/
theorem cubic_diff_le (s : Finset ι) (a b : ι → ℂ) (σ : ι → ι) {κ : ℝ}
    (hσ : ∀ ξ ∈ s, σ ξ ∈ s) (hκ : ∀ ξ ∈ s, ‖a ξ - b ξ‖ ≤ κ) :
    ‖∑ ξ ∈ s, (a ξ ^ 2 * a (σ ξ) - b ξ ^ 2 * b (σ ξ))‖ ≤
      κ * ∑ ξ ∈ s, ((‖a ξ‖ + ‖b ξ‖) * ‖a (σ ξ)‖ + ‖b ξ‖ ^ 2) := by
  rw [mul_sum]
  exact (norm_sum_le _ _).trans
    (sum_le_sum fun ξ hξ => cubic_term_le _ _ _ _ (hκ ξ hξ) (hκ _ (hσ ξ hξ)))

/-- **The floor.** A gap `D` between the cubic sums forces a coefficient difference `≥ D/S`. -/
theorem exists_coeff_ge_of_cubic_gap (s : Finset ι) (a b : ι → ℂ) (σ : ι → ι)
    (hσ : ∀ ξ ∈ s, σ ξ ∈ s) {D : ℝ}
    (hD : D ≤ ‖∑ ξ ∈ s, (a ξ ^ 2 * a (σ ξ) - b ξ ^ 2 * b (σ ξ))‖)
    (hS : 0 < ∑ ξ ∈ s, ((‖a ξ‖ + ‖b ξ‖) * ‖a (σ ξ)‖ + ‖b ξ‖ ^ 2)) :
    ∃ ξ ∈ s, D / ∑ ξ ∈ s, ((‖a ξ‖ + ‖b ξ‖) * ‖a (σ ξ)‖ + ‖b ξ‖ ^ 2) ≤ ‖a ξ - b ξ‖ := by
  set S := ∑ ξ ∈ s, ((‖a ξ‖ + ‖b ξ‖) * ‖a (σ ξ)‖ + ‖b ξ‖ ^ 2)
  by_contra hcon
  push Not at hcon
  have hs : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with h | h
    · simp [S, h] at hS
    · exact h
  obtain ⟨ξ₀, hξ₀, hmax⟩ := s.exists_max_image (fun ξ => ‖a ξ - b ξ‖) hs
  have hlt := hcon ξ₀ hξ₀
  have hle := cubic_diff_le s a b σ hσ (fun ξ hξ => hmax ξ hξ)
  have : D ≤ ‖a ξ₀ - b ξ₀‖ * S := hD.trans hle
  have h2 : ‖a ξ₀ - b ξ₀‖ * S < D / S * S := mul_lt_mul_of_pos_right hlt hS
  rw [div_mul_cancel₀ _ hS.ne'] at h2
  linarith

/-- **The weight is at most `(3/2)` times the two `ℓ²` masses** when `σ` is injective on `s`. -/
theorem cubic_weight_le (s : Finset ι) (a b : ι → ℂ) (σ : ι → ι) (hσ : ∀ ξ ∈ s, σ ξ ∈ s)
    (hinj : Set.InjOn σ s) :
    ∑ ξ ∈ s, ((‖a ξ‖ + ‖b ξ‖) * ‖a (σ ξ)‖ + ‖b ξ‖ ^ 2) ≤
      3 / 2 * (∑ ξ ∈ s, ‖a ξ‖ ^ 2 + ∑ ξ ∈ s, ‖b ξ‖ ^ 2) := by
  classical
  have himg : s.image σ = s :=
    eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨ξ, hξ, rfl⟩ := mem_image.1 hy; exact hσ ξ hξ)
      (card_image_of_injOn hinj).ge
  have hperm : ∑ ξ ∈ s, ‖a (σ ξ)‖ ^ 2 = ∑ ξ ∈ s, ‖a ξ‖ ^ 2 := by
    rw [← sum_image (f := fun ξ => ‖a ξ‖ ^ 2) hinj, himg]
  have hterm : ∀ ξ ∈ s, (‖a ξ‖ + ‖b ξ‖) * ‖a (σ ξ)‖ + ‖b ξ‖ ^ 2 ≤
      ‖a ξ‖ ^ 2 / 2 + ‖a (σ ξ)‖ ^ 2 + 3 / 2 * ‖b ξ‖ ^ 2 := by
    intro ξ _
    nlinarith [sq_nonneg (‖a ξ‖ - ‖a (σ ξ)‖), sq_nonneg (‖b ξ‖ - ‖a (σ ξ)‖)]
  calc _ ≤ ∑ ξ ∈ s, (‖a ξ‖ ^ 2 / 2 + ‖a (σ ξ)‖ ^ 2 + 3 / 2 * ‖b ξ‖ ^ 2) := sum_le_sum hterm
    _ = (∑ ξ ∈ s, ‖a ξ‖ ^ 2) / 2 + ∑ ξ ∈ s, ‖a (σ ξ)‖ ^ 2 + 3 / 2 * ∑ ξ ∈ s, ‖b ξ‖ ^ 2 := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum]
    _ = _ := by rw [hperm]; ring

/-- **Floor ⟹ slab supply.** If the (positive) cubic gap beats `κ₀` times the weight bound
`(3/2)(∑‖a‖² + ∑‖b‖²)`, some coefficient difference is `≥ κ₀`. -/
theorem floor_supply (s : Finset ι) (a b : ι → ℂ) (σ : ι → ι) (hσ : ∀ ξ ∈ s, σ ξ ∈ s)
    (hinj : Set.InjOn σ s) {κ₀ : ℝ}
    (hpos : 0 < ‖∑ ξ ∈ s, (a ξ ^ 2 * a (σ ξ) - b ξ ^ 2 * b (σ ξ))‖)
    (hgap : κ₀ * (3 / 2 * (∑ ξ ∈ s, ‖a ξ‖ ^ 2 + ∑ ξ ∈ s, ‖b ξ‖ ^ 2)) ≤
      ‖∑ ξ ∈ s, (a ξ ^ 2 * a (σ ξ) - b ξ ^ 2 * b (σ ξ))‖) :
    ∃ ξ ∈ s, κ₀ ≤ ‖a ξ - b ξ‖ := by
  set G := ‖∑ ξ ∈ s, (a ξ ^ 2 * a (σ ξ) - b ξ ^ 2 * b (σ ξ))‖
  set S := ∑ ξ ∈ s, ((‖a ξ‖ + ‖b ξ‖) * ‖a (σ ξ)‖ + ‖b ξ‖ ^ 2)
  set W := 3 / 2 * (∑ ξ ∈ s, ‖a ξ‖ ^ 2 + ∑ ξ ∈ s, ‖b ξ‖ ^ 2)
  have hW := cubic_weight_le s a b σ hσ hinj
  have hs : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with h | h
    · simp [G, h] at hpos
    · exact h
  obtain ⟨ξ₀, hξ₀, hmax⟩ := s.exists_max_image (fun ξ => ‖a ξ - b ξ‖) hs
  have hle : G ≤ ‖a ξ₀ - b ξ₀‖ * S := cubic_diff_le s a b σ hσ (fun ξ hξ => hmax ξ hξ)
  have hSpos : 0 < S := by
    by_contra h; push Not at h
    have : ‖a ξ₀ - b ξ₀‖ * S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h
    linarith
  obtain ⟨ξ, hξ, hge⟩ := exists_coeff_ge_of_cubic_gap s a b σ hσ (le_refl G) hSpos
  refine ⟨ξ, hξ, ?_⟩
  have hWpos : 0 < W := hSpos.trans_le hW
  have h1 : κ₀ ≤ G / W := by rw [le_div_iff₀ hWpos]; exact hgap
  have h2 : G / W ≤ G / S := div_le_div_of_nonneg_left hpos.le hSpos hW
  linarith

/-- **The phase threshold.** The normalised floor `(2/3) Δ τ α/(1 + α)` (relative deficit `Δ`,
frame 3AP density `τ`, relative density `α ≤ 1`) is at least `κ₀` as soon as `3κ₀ ≤ Δ τ α`, i.e.
`α_F ≥ 3κ₀/(Δ τ_K)`. Note the frame factor `τ_K`, which halves with each narrow slab direction. -/
theorem floor_ge_of_density {Δ τ α κ₀ : ℝ} (hκ : 0 ≤ κ₀) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h : 3 * κ₀ ≤ Δ * τ * α) : κ₀ ≤ 2 / 3 * (Δ * τ * α) / (1 + α) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : κ₀ * (1 + α) ≤ κ₀ * 2 := mul_le_mul_of_nonneg_left (by linarith) hκ
  linarith

end Erdos142Lean.KelleyMeka.FloorSupply
