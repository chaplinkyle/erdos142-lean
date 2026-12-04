/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.DenseModel

/-!
# From a moved-centre count deficit to the centre-dependent paid step (`BIGJUMP_GENERAL.md` §75)

The global 3AP count against a moved-centre triple measure is a weighted sum of local counts
`cᵢ` at centres `yᵢ` (weights `wᵢ`), with local expectations `eᵢ`. Pigeonholing over centres
costs only a factor `2` in the deficit, with no shared shift:

* `heavy_deficit`: if `Σ wᵢcᵢ ≤ (1−η) Σ wᵢeᵢ`, then centres with a local deficit
  `cᵢ ≤ (1−η/2)eᵢ` carry at least `η/2` of the expected mass.
* `exists_deficit_centre`: in particular some centre with `wᵢeᵢ > 0` has a local deficit.
* `weighted_sum_le_of_forall`: the converse of `exists_of_weighted_sum_le`.
* `localFreqPaidTranslateAt_of_deficitCentres`: **bridge.** A global moved-centre deficit, plus
  a per-centre step "local deficit ⟹ local increment on `yᵢ − Pᵢ`, with frequencies `Λᵢ` of
  that centre's own choosing", gives `LocalFreqPaidTranslateAt`, hence (§74) the `1/6` bound.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr

/-- **Pigeonholing over centres (Markov).** A global deficit `η` forces centres with local
deficit `η/2` to carry `η/2` of the expected mass. -/
theorem heavy_deficit {ι : Type*} (s : Finset ι) (w e c : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (he : ∀ i ∈ s, 0 ≤ e i) (hc : ∀ i ∈ s, 0 ≤ c i) {η : ℝ} (hη : 0 ≤ η)
    (h : ∑ i ∈ s, w i * c i ≤ (1 - η) * ∑ i ∈ s, w i * e i) :
    η / 2 * ∑ i ∈ s, w i * e i ≤
      ∑ i ∈ s.filter (fun i => c i ≤ (1 - η / 2) * e i), w i * e i := by
  classical
  have hse := sum_filter_add_sum_filter_not s (fun i => c i ≤ (1 - η / 2) * e i)
    (fun i => w i * e i)
  have hsc := sum_filter_add_sum_filter_not s (fun i => c i ≤ (1 - η / 2) * e i)
    (fun i => w i * c i)
  have hnd : (1 - η / 2) * ∑ i ∈ s.filter (fun i => ¬ c i ≤ (1 - η / 2) * e i), w i * e i ≤
      ∑ i ∈ s.filter (fun i => ¬ c i ≤ (1 - η / 2) * e i), w i * c i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mem_filter] at hi
    have hlt : (1 - η / 2) * e i < c i := lt_of_not_ge hi.2
    nlinarith [mul_le_mul_of_nonneg_left hlt.le (hw i hi.1)]
  have hdc : 0 ≤ ∑ i ∈ s.filter (fun i => c i ≤ (1 - η / 2) * e i), w i * c i :=
    sum_nonneg fun i hi => mul_nonneg (hw i (mem_filter.1 hi).1) (hc i (mem_filter.1 hi).1)
  have hde : 0 ≤ ∑ i ∈ s.filter (fun i => c i ≤ (1 - η / 2) * e i), w i * e i :=
    sum_nonneg fun i hi => mul_nonneg (hw i (mem_filter.1 hi).1) (he i (mem_filter.1 hi).1)
  rw [← hse] at h ⊢
  rw [← hsc] at h
  nlinarith [mul_nonneg hη hde]

/-- Some centre with positive expected mass has a local deficit. -/
theorem exists_deficit_centre {ι : Type*} (s : Finset ι) (w e c : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (he : ∀ i ∈ s, 0 ≤ e i) (hc : ∀ i ∈ s, 0 ≤ c i) {η : ℝ}
    (hη : 0 < η) (hpos : 0 < ∑ i ∈ s, w i * e i)
    (h : ∑ i ∈ s, w i * c i ≤ (1 - η) * ∑ i ∈ s, w i * e i) :
    ∃ i ∈ s, 0 < w i * e i ∧ c i ≤ (1 - η / 2) * e i := by
  classical
  have hh := heavy_deficit s w e c hw he hc hη.le h
  have hD : 0 < ∑ i ∈ s.filter (fun i => c i ≤ (1 - η / 2) * e i), w i * e i := by
    have : 0 < η / 2 * ∑ i ∈ s, w i * e i := by positivity
    linarith
  obtain ⟨i, hi, hpi⟩ : ∃ i ∈ s.filter (fun i => c i ≤ (1 - η / 2) * e i), 0 < w i * e i := by
    by_contra hn
    push Not at hn
    exact absurd hD (not_lt.mpr (sum_nonpos hn))
  rw [mem_filter] at hi
  exact ⟨i, hi.1, hpi, hi.2⟩

/-- Converse of `exists_of_weighted_sum_le`: a pointwise ratio bound averages. -/
theorem weighted_sum_le_of_forall {ι : Type*} (s : Finset ι) (c m n : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) {K : ℝ} (h : ∀ i ∈ s, K * m i ≤ n i) :
    K * ∑ i ∈ s, c i * m i ≤ ∑ i ∈ s, c i * n i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  nlinarith [mul_le_mul_of_nonneg_left (h i hi) (hc i hi)]

section Steps

universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]

open Classical in
/-- **Bridge: moved-centre deficit + per-centre increment ⟹ `LocalFreqPaidTranslateAt`.**
The hypothesis supplies, for each admissible `A`, moved centres `yᵢ` with weights `wᵢ`, local
counts `cᵢ`, local expectations `eᵢ`, a global deficit `η > 0`, and the per-centre step:
every centre with a local deficit and `eᵢ > 0` has an increment on its own `yᵢ − Pᵢ`. -/
theorem localFreqPaidTranslateAt_of_deficitCentres {α g lam₀ M δmin D T : ℝ}
    (H : ∀ (Γ : Finset (AddChar G ℂ)) (ρ : AddChar G ℂ → ℝ) (A : Finset G) (x : G),
      (∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 1) → A ⊆ (bohrW Γ ρ).image (x + ·) →
      ThreeAPFree (A : Set G) → α * (bohrW Γ ρ).card ≤ A.card → (Γ.card : ℝ) ≤ D →
      T ≤ (bohrW Γ ρ).card →
      ∃ (n : ℕ) (y : Fin n → G) (w e c : Fin n → ℝ) (η : ℝ), 0 < η ∧
        (∀ i, 0 ≤ w i ∧ 0 ≤ e i ∧ 0 ≤ c i) ∧ 0 < ∑ i, w i * e i ∧
        ∑ i, w i * c i ≤ (1 - η) * ∑ i, w i * e i ∧
        ∀ i, 0 < e i → c i ≤ (1 - η / 2) * e i →
          ∃ (Λ : Finset (AddChar G ℂ)) (δ : AddChar G ℂ → ℝ) (θ : ℝ),
            Disjoint Γ Λ ∧ (Λ.card : ℝ) ≤ M ∧ (∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) ∧
            lam₀ ≤ θ ∧ 0 < θ ∧ θ ≤ 1 ∧
            (0 : ℝ) < (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card ∧
            (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) *
                (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card ≤
              ((A.filter fun a => y i - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ)) :
    LocalFreqPaidTranslateAt G α g lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨n, y, w, e, c, η, hη, hnn, hpos, hdef, hstep⟩ := H Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨i, -, hwe, hci⟩ := exists_deficit_centre univ w e c (fun i _ => (hnn i).1)
    (fun i _ => (hnn i).2.1) (fun i _ => (hnn i).2.2) hη hpos hdef
  have hei : 0 < e i := by
    rcases (hnn i).1.lt_or_eq with hw | hw
    · exact pos_of_mul_pos_right hwe hw.le
    · rw [← hw, zero_mul] at hwe; exact absurd hwe (lt_irrefl 0)
  obtain ⟨Λ, δ, θ, h1, h2, h3, hlam, hθ0, hθ1, hP, hinc⟩ := hstep i hei hci
  refine ⟨1, fun _ => (y i, 1), fun _ => Λ, fun _ => δ, fun _ => θ,
    fun _ => ⟨h1, h2, h3, hlam, hθ0, hθ1, zero_le_one⟩, ?_, ?_⟩
  · simpa using hP
  · simpa using hinc

end Steps

end Erdos142Lean.KelleyMeka
