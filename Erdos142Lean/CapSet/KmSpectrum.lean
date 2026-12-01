/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Sifting

/-!
# The Kelley–Meka spectrum and the coherent spectrum `Γ` (`docs/BIGJUMP_GENERAL.md` §29)

Kelley–Meka apply Chang's lemma to the large spectrum of one sifted set (`siftSet A s`, or a
Croot–Sisask set of almost periods, which is again a sift). The coherent spectrum
`Γ_θ = {ĝ ≥ θ ĝ(0)}` of `g = (1_A ∘ 1_A)^p` is the *average* sifted spectrum:

* `sum_pairs_siftSet_weight`: **dependent random choice with weights.** For every `w : G → ℝ`,
  `∑_s ∑_{a, b ∈ A_s} w(b − a) = N ∑_x w(x) (1_A ∘ 1_A)(x)^p`. With `w = Re ψ` for a character
  `ψ` the left side is `∑_s |∑_{x ∈ A_s} ψ(x)|²` (`sum_normSq_siftSet`), so the shift-average of
  the sifted Fourier mass at `ψ` is `N ĝ(ψ)`.
* `sum_normSq_siftSet`: the character form.
* `sum_weight_le_of_markov`: **robust frequencies.** If `∑ X ≤ θ ∑ Y` (`X ≥ 0`), the
  `Y`-weight of the indices with `X ≥ τY` is at most `(θ/τ) ∑ Y`. With `X_s = |1̂_{A_s}(ψ)|²`,
  `Y_s = |A_s|²`: a frequency outside `Γ_θ` is in the `√τ`-spectrum of at most a `θ/τ` share
  of the sifts (weighted by `|A_s|²`).
* `card_mul_le_of_mixture`: **Chang for mixtures.** If each sift satisfies a dissociated-set
  energy bound `∑_{γ ∈ Δ} x_a(γ) ≤ K_a` and every `γ ∈ Δ` has average `∑_a w_a x_a(γ) ≥ θ`, then
  `θ|Δ| ≤ ∑_a w_a K_a`. With Chang's bound `K_a ≲ log(1/μ(A_a))` this gives
  `dim span Γ_θ ≲ θ⁻¹ pL`.
* `sum_mul_mul_le_split`: **`L²` almost periods on `Γ`.** If `0 ≤ c ≤ 4`, `c ≤ ε` on `Γ`,
  `0 ≤ a ≤ θ` off `Γ` and `b ≥ 0`, then `∑ a b c ≤ ε ∑_{Γ} a b + 4θ ∑_{Γᶜ} b`.
-/

open Finset Erdos142Lean.Fourier Erdos142Lean.KelleyMeka

namespace Erdos142Lean.CapSet.BigJump

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Dependent random choice with an arbitrary weight on differences.** -/
theorem sum_pairs_siftSet_weight (A : Finset G) (p : ℕ) (w : G → ℝ) :
    ∑ s : Fin p → G, ∑ a ∈ siftSet A s, ∑ b ∈ siftSet A s, w (b - a) =
      Fintype.card G * ∑ x, w x * autocorrR (indR A) x ^ p := by
  have key : ∀ x : G, ∑ s : Fin p → G, ∑ a ∈ siftSet A s, ∑ b ∈ siftSet A s,
      (if b - a ∈ ({x} : Finset G) then (1 : ℝ) else 0)
        = Fintype.card G * autocorrR (indR A) x ^ p := by
    intro x
    rw [sum_pairs_siftSet, Finset.sum_singleton]
  calc ∑ s : Fin p → G, ∑ a ∈ siftSet A s, ∑ b ∈ siftSet A s, w (b - a)
      = ∑ s : Fin p → G, ∑ a ∈ siftSet A s, ∑ b ∈ siftSet A s, ∑ x,
          w x * (if b - a ∈ ({x} : Finset G) then (1 : ℝ) else 0) := by
        refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        simp [Finset.mem_singleton]
    _ = ∑ x, w x * ∑ s : Fin p → G, ∑ a ∈ siftSet A s, ∑ b ∈ siftSet A s,
          (if b - a ∈ ({x} : Finset G) then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        symm
        rw [Finset.sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ x, w x * (Fintype.card G * autocorrR (indR A) x ^ p) := by simp_rw [key]
    _ = Fintype.card G * ∑ x, w x * autocorrR (indR A) x ^ p := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun x _ => ?_
        ring

/-- **Character form.** The shift-average of the sifted Fourier mass at `ψ` is `N ĝ(ψ)`. -/
theorem sum_normSq_siftSet (A : Finset G) (p : ℕ) (ψ : AddChar G ℂ) :
    ∑ s : Fin p → G, ‖∑ x ∈ siftSet A s, ψ x‖ ^ 2 =
      Fintype.card G * ∑ x, (ψ x).re * autocorrR (indR A) x ^ p := by
  rw [← sum_pairs_siftSet_weight A p (fun x => (ψ x).re)]
  refine sum_congr rfl fun s _ => ?_
  have h : ∀ X : Finset G, ‖∑ x ∈ X, ψ x‖ ^ 2 = ∑ a ∈ X, ∑ b ∈ X, (ψ (b - a)).re := by
    intro X
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : ∀ a b : G, (ψ (b - a)).re = (ψ b).re * (ψ a).re + (ψ b).im * (ψ a).im := by
      intro a b
      have hn : ‖ψ a‖ = 1 := AddChar.norm_apply ψ a
      have hsub : ψ (b - a) = ψ b * (starRingEnd ℂ) (ψ a) := by
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
      rw [hsub]
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    simp_rw [hre, Complex.re_sum, Complex.im_sum, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm (s := X) (t := X) (f := fun a b => (ψ b).re * (ψ a).re)]
    rw [Finset.sum_comm (s := X) (t := X) (f := fun a b => (ψ b).im * (ψ a).im)]
  exact h _

/-- **Robust frequencies (weighted Markov).** -/
theorem sum_weight_le_of_markov {ι : Type*} (s : Finset ι) (X Y : ι → ℝ) {θ τ : ℝ}
    (hτ : 0 < τ) (hX : ∀ i ∈ s, 0 ≤ X i)
    (hsum : ∑ i ∈ s, X i ≤ θ * ∑ i ∈ s, Y i) :
    ∑ i ∈ s.filter (fun i => τ * Y i ≤ X i), Y i ≤ θ / τ * ∑ i ∈ s, Y i := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
  have h1 : ∑ i ∈ s.filter (fun i => τ * Y i ≤ X i), τ * Y i
      ≤ ∑ i ∈ s.filter (fun i => τ * Y i ≤ X i), X i :=
    Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2
  have h2 : ∑ i ∈ s.filter (fun i => τ * Y i ≤ X i), X i ≤ ∑ i ∈ s, X i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => hX i hi
  rw [← Finset.mul_sum] at h1
  linarith

/-- **Chang for mixtures.** -/
theorem card_mul_le_of_mixture {α ι : Type*} (S : Finset ι) (Δ : Finset α) (w : ι → ℝ)
    (x : ι → α → ℝ) (K : ι → ℝ) {θ : ℝ} (hw : ∀ a ∈ S, 0 ≤ w a)
    (hK : ∀ a ∈ S, ∑ γ ∈ Δ, x a γ ≤ K a) (havg : ∀ γ ∈ Δ, θ ≤ ∑ a ∈ S, w a * x a γ) :
    θ * Δ.card ≤ ∑ a ∈ S, w a * K a := by
  calc θ * Δ.card = ∑ _γ ∈ Δ, θ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ γ ∈ Δ, ∑ a ∈ S, w a * x a γ := Finset.sum_le_sum havg
    _ = ∑ a ∈ S, w a * ∑ γ ∈ Δ, x a γ := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ a ∈ S, w a * K a :=
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hK a ha) (hw a ha)

/-- **`L²` almost periods on `Γ`.** -/
theorem sum_mul_mul_le_split {α : Type*} [DecidableEq α] (s Γ : Finset α) (a b c : α → ℝ) {ε θ : ℝ}
    (ha : ∀ γ ∈ s, 0 ≤ a γ) (hb : ∀ γ ∈ s, 0 ≤ b γ) (hc0 : ∀ γ ∈ s, 0 ≤ c γ)
    (hc4 : ∀ γ ∈ s, c γ ≤ 4) (hcΓ : ∀ γ ∈ s, γ ∈ Γ → c γ ≤ ε)
    (haΓ : ∀ γ ∈ s, γ ∉ Γ → a γ ≤ θ) :
    ∑ γ ∈ s, a γ * b γ * c γ ≤
      ε * ∑ γ ∈ s.filter (· ∈ Γ), a γ * b γ + 4 * θ * ∑ γ ∈ s.filter (· ∉ Γ), b γ := by
  rw [← Finset.sum_filter_add_sum_filter_not s (· ∈ Γ)]
  gcongr
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ hγ => ?_
    obtain ⟨hs, hΓ⟩ := Finset.mem_filter.1 hγ
    have := mul_le_mul_of_nonneg_left (hcΓ γ hs hΓ) (mul_nonneg (ha γ hs) (hb γ hs))
    linarith
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ hγ => ?_
    obtain ⟨hs, hΓ⟩ := Finset.mem_filter.1 hγ
    have h1 : a γ * c γ ≤ θ * 4 :=
      mul_le_mul (haΓ γ hs hΓ) (hc4 γ hs) (hc0 γ hs) ((ha γ hs).trans (haΓ γ hs hΓ))
    nlinarith [hb γ hs]

end Erdos142Lean.CapSet.BigJump
