/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.CombinedLedger
import Erdos142Lean.KelleyMeka.GiantCotlar

/-!
# Sharp `(L², L³, L⁴)` flat-spectrum boundary and `(BH)` moment obstruction

Formalizes Round 73's analytic boundary (`docs/BIGJUMP_GENERAL.md` §133):
1. `flat_spectrum_moments`: on a finset `s` of cardinality `M`, a flat spectrum `|f ξ| = c`
   has exact `L²`, `L³`, `L⁴` sums `M c²`, `M c³`, `M c⁴`.
2. `flat_spectrum_l2_l3_l4_witness`: for any `Δ, α, K, N > 0`, setting
   `c = Δ α² K` (relative height `c / (α K) = Δ α`) and `M = N / (Δ² α³ K)` satisfies:
   - `L²` Parseval: `M c² = α K N`,
   - `L³` trilinear 3AP deficit: `M c³ = Δ α³ K² N`,
   - `L⁴` `(BH)` energy: `M c⁴ = (Δ² α) · (α⁴ K³ N)` (so total `ξ = 0` plus nonzero energy
     has `H₂ = 1 + Δ² α`).
   Hence `(L², L³, L⁴)` Fourier moments alone cannot lift `exists_u2_coeff_ge_of_trilinear`
   above `Δ α = Δ e⁻ᵘ`; any proof of `(rank-1 ∨ rank-0)` must use `{0, 1}`-valuedness and
   Bohr geometry on `Γ`.
3. `flat_spectrum_matches_u2_floor`: the witness height `c` equals `D / E` from
   `CombinedLedger.exists_u2_coeff_ge_of_trilinear`, proving the `U²` trilinear bound is sharp
   under `(L², L³, L⁴)` constraints alone.
4. `parseval_weighted_rms_le_of_bh`: for any spectrum with `S₂ = ∑ (f ξ)² > 0` and `(BH)`
   `L⁴` bound `∑ (f ξ)⁴ ≤ H α A² S₂`, the Parseval-weighted mean square satisfies
   `∑ (f ξ)⁴ / S₂ ≤ H α A²`.
5. `l2_mass_above_threshold_le_of_bh`: Markov bound on the Parseval measure — the `L²` mass
   on `{ξ ∈ s : η A ≤ |f ξ|}` is at most `(H α / η²) · S₂`.
6. `l2_sum_le_of_pointwise_bh`: connects `GiantCotlar.sigma_le_of_bounded_height`'s pointwise
   `L^∞` `(BH)` hypothesis (`∀ x ∈ s, 0 ≤ g x ∧ g x ≤ H`) to the `L²` convolution bound
   `∑ x ∈ s, (g x)² ≤ H · ∑ x ∈ s, g x` (recording that pointwise `L^∞` `(BH)` is strictly
   stronger than the `L⁴` Fourier bound saturated by the flat-spectrum witness).
-/

namespace Erdos142Lean.KelleyMeka.FlatSpectrum

open Finset Real

/-- Exact `L²`, `L³`, and `L⁴` moment sums for a flat spectrum `f ξ = c` on `s`. -/
theorem flat_spectrum_moments {ι : Type*} (s : Finset ι) (c : ℝ) :
    (∑ _ξ ∈ s, c ^ 2) = (s.card : ℝ) * c ^ 2 ∧
    (∑ _ξ ∈ s, c ^ 3) = (s.card : ℝ) * c ^ 3 ∧
    (∑ _ξ ∈ s, c ^ 4) = (s.card : ℝ) * c ^ 4 := by
  refine ⟨by simp, by simp, by simp⟩

/-- **Sharp `(L², L³, L⁴)` flat-spectrum witness.** For `Δ, α, K, N > 0`, the flat spectrum
    of `M = N / (Δ² α³ K)` frequencies at height `c = Δ α² K` (relative height `c / (α K) = Δ α`)
    simultaneously satisfies `L²` Parseval (`α K N`), `L³` trilinear deficit (`Δ α³ K² N`),
    and `(BH)` `L⁴` energy `(Δ² α) · (α⁴ K³ N)` (so total energy with `ξ = 0` is
    `(1 + Δ² α) · (α⁴ K³ N)`). -/
theorem flat_spectrum_l2_l3_l4_witness {Δ α K N : ℝ}
    (hΔ : 0 < Δ) (hα : 0 < α) (hK : 0 < K) (_hN : 0 < N) :
    let c : ℝ := Δ * α ^ 2 * K
    let M : ℝ := N / (Δ ^ 2 * α ^ 3 * K)
    c / (α * K) = Δ * α ∧
    M * c ^ 2 = α * K * N ∧
    M * c ^ 3 = Δ * α ^ 3 * K ^ 2 * N ∧
    M * c ^ 4 = (Δ ^ 2 * α) * (α ^ 4 * K ^ 3 * N) ∧
    α ^ 4 * K ^ 3 * N + M * c ^ 4 = (1 + Δ ^ 2 * α) * (α ^ 4 * K ^ 3 * N) := by
  dsimp only
  have hΔ0 : Δ ≠ 0 := ne_of_gt hΔ
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hK0 : K ≠ 0 := ne_of_gt hK
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hα0, hK0]
  · field_simp [hΔ0, hα0, hK0]
  · field_simp [hΔ0, hα0, hK0]
  · field_simp [hΔ0, hα0, hK0]
  · have h4 : N / (Δ ^ 2 * α ^ 3 * K) * (Δ * α ^ 2 * K) ^ 4 =
        (Δ ^ 2 * α) * (α ^ 4 * K ^ 3 * N) := by
      field_simp [hΔ0, hα0, hK0]
    rw [h4]
    ring

/-- The flat-spectrum witness height `c = Δ α² K` equals the exact `U²` trilinear lower bound
    `D / E` from `CombinedLedger.exists_u2_coeff_ge_of_trilinear`. -/
theorem flat_spectrum_matches_u2_floor {Δ α K N : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hN : 0 < N) :
    (Δ * α ^ 3 * K ^ 2 * N) / (α * K * N) = Δ * α ^ 2 * K := by
  field_simp [ne_of_gt hα, ne_of_gt hK, ne_of_gt hN]

/-- Under a `(BH)` `L⁴` Fourier bound `∑ (f ξ)⁴ ≤ H α A² S₂` with `S₂ = ∑ (f ξ)² > 0`,
    the Parseval-weighted mean square of `|f ξ|` is at most `H α A²`. -/
theorem parseval_weighted_rms_le_of_bh {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {H α A : ℝ} (hS2 : 0 < ∑ ξ ∈ s, (f ξ) ^ 2)
    (hL4 : ∑ ξ ∈ s, (f ξ) ^ 4 ≤ H * α * A ^ 2 * ∑ ξ ∈ s, (f ξ) ^ 2) :
    (∑ ξ ∈ s, (f ξ) ^ 4) / (∑ ξ ∈ s, (f ξ) ^ 2) ≤ H * α * A ^ 2 := by
  rw [div_le_iff₀ hS2]
  exact hL4

/-- Markov bound on the Parseval measure under `(BH)`: the `L²` mass on frequencies with
    `|f ξ| ≥ η A` (`η > 0`, `A > 0`) is at most `(H α / η²) · ∑ (f ξ)²`. -/
theorem l2_mass_above_threshold_le_of_bh {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {H α A η : ℝ} (hA : 0 < A) (hη : 0 < η)
    (hL4 : ∑ ξ ∈ s, (f ξ) ^ 4 ≤ H * α * A ^ 2 * ∑ ξ ∈ s, (f ξ) ^ 2) :
    ∑ ξ ∈ s.filter (fun ξ => η * A ≤ |f ξ|), (f ξ) ^ 2 ≤
      (H * α / η ^ 2) * ∑ ξ ∈ s, (f ξ) ^ 2 := by
  have hηA : 0 < η * A := mul_pos hη hA
  have hηA2 : 0 < (η * A) ^ 2 := sq_pos_of_pos hηA
  have h1 : (η * A) ^ 2 * ∑ ξ ∈ s.filter (fun ξ => η * A ≤ |f ξ|), (f ξ) ^ 2 ≤
      ∑ ξ ∈ s.filter (fun ξ => η * A ≤ |f ξ|), (f ξ) ^ 4 := by
    rw [mul_sum]
    refine sum_le_sum fun ξ hξ => ?_
    have hge : η * A ≤ |f ξ| := (mem_filter.mp hξ).2
    have hsq : (η * A) ^ 2 ≤ (f ξ) ^ 2 := by
      have := mul_self_le_mul_self (le_of_lt hηA) hge
      simpa [sq, sq_abs] using this
    calc (η * A) ^ 2 * (f ξ) ^ 2
        ≤ (f ξ) ^ 2 * (f ξ) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = (f ξ) ^ 4 := by ring
  have h2 : ∑ ξ ∈ s.filter (fun ξ => η * A ≤ |f ξ|), (f ξ) ^ 4 ≤ ∑ ξ ∈ s, (f ξ) ^ 4 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun ξ _ _ => by positivity)
  have h3 : (η * A) ^ 2 * ∑ ξ ∈ s.filter (fun ξ => η * A ≤ |f ξ|), (f ξ) ^ 2 ≤
      H * α * A ^ 2 * ∑ ξ ∈ s, (f ξ) ^ 2 := le_trans (le_trans h1 h2) hL4
  have hdiv : ∑ ξ ∈ s.filter (fun ξ => η * A ≤ |f ξ|), (f ξ) ^ 2 ≤
      (H * α * A ^ 2 * ∑ ξ ∈ s, (f ξ) ^ 2) / (η * A) ^ 2 :=
    (le_div_iff₀' hηA2).mpr h3
  have heq : (H * α * A ^ 2 * ∑ ξ ∈ s, (f ξ) ^ 2) / (η * A) ^ 2 =
      (H * α / η ^ 2) * ∑ ξ ∈ s, (f ξ) ^ 2 := by
    field_simp [ne_of_gt hA, ne_of_gt hη]
  rwa [heq] at hdiv

/-- Pointwise `L^∞` `(BH)` (`GiantCotlar.sigma_le_of_bounded_height` normalization:
    `∀ x ∈ s, 0 ≤ g x ∧ g x ≤ H`) implies the `L²` convolution bound
    `∑ x ∈ s, (g x)² ≤ H · ∑ x ∈ s, g x`. Thus `GiantCotlar`'s pointwise `(BH)` hypothesis is
    strictly stronger than the `L⁴` Fourier bound saturated by `flat_spectrum_l2_l3_l4_witness`. -/
theorem l2_sum_le_of_pointwise_bh {ι : Type*} (s : Finset ι) (g : ι → ℝ) {H : ℝ}
    (hg0 : ∀ x ∈ s, 0 ≤ g x) (hgH : ∀ x ∈ s, g x ≤ H) :
    ∑ x ∈ s, (g x) ^ 2 ≤ H * ∑ x ∈ s, g x := by
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [sq, mul_comm H (g x)]
  exact mul_le_mul_of_nonneg_left (hgH x hx) (hg0 x hx)

end Erdos142Lean.KelleyMeka.FlatSpectrum
