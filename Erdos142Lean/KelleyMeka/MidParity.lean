/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.FloorSupply

/-!
# The frame's own 3AP density: midpoint-parity classes (`docs/BIGJUMP_GENERAL.md` §122)

For a Bohr frame `K = B_Γ(ρ) ⊆ ℤ/N` (`N` odd, `ρ < 1/4`), write `a_γ(x)` for the centred
representative of `γ x` (so `|a_γ(x)| ≤ ρN`). The midpoint `y = 2⁻¹(x + z)` has `γ y` with a
representative `c` satisfying `N ∣ 2c − (a + b)`; it lies in the arc iff such a `c` has `|c| ≤ ρN`.

* `mid_arc_iff`: if `4R < N`, `|a|, |b| ≤ R`, then a lift `c` with `|c| ≤ R` and `N ∣ 2c − (a + b)`
  exists iff `a ≡ b (mod 2)`. So `2⁻¹(x + z) ∈ K` iff `x`, `z` lie in the same **midpoint-parity
  class** `K_ε`, `ε = (a_γ(x) mod 2)_γ` (all directions at once, since `K` is an intersection).
* `card_same_class`: `#{(x, z) ∈ K² : ε x = ε z} = ∑_ε |K_ε|²`. Hence the frame's 3AP density is
  exactly `τ_K = ∑_ε (|K_ε|/|K|)²`.
* `two_class_sq`: with two classes, `k₀² + k₁² = n²/2 + (k₀ − k₁)²/2`: **one slab direction
  halves `τ` up to the boundary term `(k₀ − k₁)²/(2n²)`**.
* `sum_sq_ge_of_classes`: `∑_ε |K_ε|² ≥ |K|²/#classes`, so `τ_K ≥ 2^{−d}` with `d = |Γ|`
  (Cauchy–Schwarz); and `sum_sq_le_max_mul`: `∑ |K_ε|² ≤ (max |K_ε|) |K|`.

* `exists_class_coeff_ge` (**class floor**, ends in `K_ε`, middle in `K`): with `a, b` the set's
  and the class frame's coefficients on `K_ε` and `c, d` those on `K`, a cubic gap `D` between
  `∑ a² c∘σ` and `∑ b² d∘σ` forces `max(‖a ξ − b ξ‖, ‖c(σξ) − d(σξ)‖) ≥ D/S`. The class frame has
  `τ = 1` exactly (every same-class pair has its midpoint in `K`), so the `τ_K` factor is gone;
  the weight `S` still carries `∑ ‖a‖² = N/|A ∩ K_ε|`.

Classical (the `2^{-d}` doubling of Bohr sets); no improvement is claimed.
-/

namespace Erdos142Lean.KelleyMeka.MidParity

open Finset

/-- **Midpoint in the arc iff same parity.** -/
theorem mid_arc_iff {N R a b : ℤ} (h4 : 4 * R < N) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    (∃ c : ℤ, |c| ≤ R ∧ N ∣ 2 * c - (a + b)) ↔ 2 ∣ a + b := by
  constructor
  · rintro ⟨c, hc, hdvd⟩
    have hlt : |2 * c - (a + b)| < N := by
      have h1 : |2 * c - (a + b)| ≤ 2 * |c| + |a| + |b| := by
        calc |2 * c - (a + b)| ≤ |2 * c| + |a + b| := abs_sub _ _
          _ ≤ 2 * |c| + (|a| + |b|) := by
              rw [abs_mul, abs_two]; exact add_le_add le_rfl (abs_add_le _ _)
          _ = _ := by ring
      linarith
    have h0 : 2 * c - (a + b) = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hlt
    exact ⟨c, by linarith⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_, ⟨0, by rw [← hc]; ring⟩⟩
    have : |2 * c| ≤ |a| + |b| := by rw [← hc]; exact abs_add_le _ _
    rw [abs_mul, abs_two] at this
    linarith

/-- **Same-class pairs.** -/
theorem card_same_class {α ε : Type*} [DecidableEq ε] (K : Finset α)
    (cls : α → ε) :
    ((K ×ˢ K).filter (fun p => cls p.1 = cls p.2)).card =
      ∑ e ∈ K.image cls, (K.filter (fun x => cls x = e)).card ^ 2 := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun p => cls p.1) (t := K.image cls)]
  · refine sum_congr rfl fun e _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext ⟨x, z⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hz⟩, hxz⟩, he⟩
      exact ⟨⟨hx, he⟩, hz, hxz ▸ he⟩
    · rintro ⟨⟨hx, he⟩, hz, he'⟩
      exact ⟨⟨⟨hx, hz⟩, he.trans he'.symm⟩, he⟩
  · intro p hp
    exact mem_image_of_mem cls (mem_product.1 (mem_filter.1 hp).1).1

/-- **Two classes: halving up to the boundary term.** -/
theorem two_class_sq (k₀ k₁ : ℝ) :
    k₀ ^ 2 + k₁ ^ 2 = (k₀ + k₁) ^ 2 / 2 + (k₀ - k₁) ^ 2 / 2 := by ring

/-- **Lower bound `τ ≥ 1/#classes`** (Cauchy–Schwarz). -/
theorem sum_sq_ge_of_classes {ε : Type*} (E : Finset ε) (k : ε → ℝ) :
    (∑ e ∈ E, k e) ^ 2 ≤ E.card * ∑ e ∈ E, k e ^ 2 :=
  sq_sum_le_card_mul_sum_sq

/-- **Upper bound `τ ≤ max share`.** -/
theorem sum_sq_le_max_mul {ε : Type*} (E : Finset ε) (k : ε → ℝ) (hk : ∀ e ∈ E, 0 ≤ k e)
    {M : ℝ} (hM : ∀ e ∈ E, k e ≤ M) : ∑ e ∈ E, k e ^ 2 ≤ M * ∑ e ∈ E, k e := by
  rw [mul_sum]
  exact sum_le_sum fun e he => by rw [sq]; exact mul_le_mul_of_nonneg_right (hM e he) (hk e he)

/-- **The class floor.** -/
theorem exists_class_coeff_ge {ι : Type*} (s : Finset ι) (a b c d : ι → ℂ) (σ : ι → ι) {D : ℝ}
    (hD : D ≤ ‖∑ ξ ∈ s, (a ξ ^ 2 * c (σ ξ) - b ξ ^ 2 * d (σ ξ))‖)
    (hS : 0 < ∑ ξ ∈ s, ((‖a ξ‖ + ‖b ξ‖) * ‖c (σ ξ)‖ + ‖b ξ‖ ^ 2)) :
    ∃ ξ ∈ s, D / ∑ ξ ∈ s, ((‖a ξ‖ + ‖b ξ‖) * ‖c (σ ξ)‖ + ‖b ξ‖ ^ 2) ≤
      max ‖a ξ - b ξ‖ ‖c (σ ξ) - d (σ ξ)‖ := by
  set S := ∑ ξ ∈ s, ((‖a ξ‖ + ‖b ξ‖) * ‖c (σ ξ)‖ + ‖b ξ‖ ^ 2)
  by_contra hcon
  push Not at hcon
  have hs : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with h | h
    · simp [S, h] at hS
    · exact h
  obtain ⟨ξ₀, hξ₀, hmax⟩ := s.exists_max_image
    (fun ξ => max ‖a ξ - b ξ‖ ‖c (σ ξ) - d (σ ξ)‖) hs
  set κ := max ‖a ξ₀ - b ξ₀‖ ‖c (σ ξ₀) - d (σ ξ₀)‖
  have hle : ‖∑ ξ ∈ s, (a ξ ^ 2 * c (σ ξ) - b ξ ^ 2 * d (σ ξ))‖ ≤ κ * S := by
    rw [mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun ξ hξ =>
      FloorSupply.cubic_term_le _ _ _ _ ((le_max_left _ _).trans (hmax ξ hξ))
        ((le_max_right _ _).trans (hmax ξ hξ)))
  have h2 : κ * S < D / S * S := mul_lt_mul_of_pos_right (hcon ξ₀ hξ₀) hS
  rw [div_mul_cancel₀ _ hS.ne'] at h2
  linarith

end Erdos142Lean.KelleyMeka.MidParity
