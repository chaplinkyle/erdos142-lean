/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LowerTail
import Erdos142Lean.KelleyMeka.HybridKM
import Erdos142Lean.Bohr.Weighted

/-!
# Where the deficit sits, slab gains, and the strength of constant-rank paid steps

Round 56 (BJ §116).

* `slab_gain`: the complement of a slab of mass `t` holding a share `q ≤ 1` has density gain
  `≥ 1 + (1 - q) t`. Any depletion gives a gain; `q ≤ ½` is only needed for the paid form.
* `slab_paid_pow`: the slab box is paid at exponent `C₀` (volume `1 - t ≥ gain^{-C₀}`) iff
  `(1 - t)^{C₀ - 1} ≤ (1 - q t)^{C₀}`; at `t = 0.2` this allows `q ≤ 0.528, 0.691, 0.771` for
  `C₀ = 2, 3, 4`.
* `deficit_eq_sum_filter`: the deficit `Σ (m - f)⁺` is carried by the region `D = {f < m}`.
* `deficit_region_depleted`: if `d ≥ (½ + c) m(D)` then `D` holds at most `(½ - c) m(D)`.
* `deficit_region_of_coeff`: a band coefficient `κ` gives `D = {f < m}` with `m(D) ≥ κ/2` and
  `F(D) ≤ m(D) - κ/2` (a constant depletion when `κ` is constant).
* `excess_le_cap`: a ratio cap `f ≤ Λ m` bounds the excess by `(Λ - 1) m(E)`, `E = {m < f}`.
* `cap_concentrates_deficit`: with a cap, `(Λ - 1) m(D) + d ≤ (Λ - 1) Σ m`: a spread-out excess
  forces the deficit onto a region of small frame mass.
* `exists_dense_piece`: a cover of a box by pieces keeps the density on some piece.
* `centred_box_eq`: a slab whose complement is an arc centred at the frame's phase centre leaves
  the box `y + B_{Γ∪{γ}}(ρ)`, a width-vector Bohr set with the old widths unchanged.
* `km_card_lt_exp_sq_of_const_rank`: paid steps with `M ≤ 10¹⁶` new frequencies (constant rank)
  give `|G| < exp(10⁶⁰ (1 + log(1/λ₀) + C₀) u²)`, an exponent `1/2` bound of Behrend strength.
-/

namespace Erdos142Lean.KelleyMeka.AlignTail

open Finset Real

variable {ι : Type*}

theorem slab_gain {t q : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hq : q ≤ 1) :
    1 + (1 - q) * t ≤ (1 - q * t) / (1 - t) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hq) (mul_nonneg ht0 ht0)]

theorem slab_paid_pow {t q : ℝ} (C₀ : ℕ) (hC : 1 ≤ C₀) (ht1 : t < 1)
    (h : (1 - t) ^ (C₀ - 1) ≤ (1 - q * t) ^ C₀) :
    1 ≤ ((1 - q * t) / (1 - t)) ^ C₀ * (1 - t) := by
  have hp : 0 < 1 - t := by linarith
  obtain ⟨k, rfl⟩ : ∃ k, C₀ = k + 1 := ⟨C₀ - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  rw [div_pow, pow_succ (1 - t) k, div_mul_eq_mul_div, mul_div_mul_right _ _ hp.ne',
    le_div_iff₀ (by positivity), one_mul]
  exact h

theorem deficit_eq_sum_filter (s : Finset ι) (m f : ι → ℝ) :
    ∑ i ∈ s, max (m i - f i) 0 = ∑ i ∈ s with f i < m i, (m i - f i) := by
  classical
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact max_eq_left (by linarith)
  · push Not at h; exact max_eq_right (by linarith)

theorem deficit_region_depleted (s : Finset ι) (m f : ι → ℝ) {c : ℝ}
    (h : (1 / 2 + c) * ∑ i ∈ s with f i < m i, m i ≤ ∑ i ∈ s, max (m i - f i) 0) :
    ∑ i ∈ s with f i < m i, f i ≤ (1 / 2 - c) * ∑ i ∈ s with f i < m i, m i := by
  rw [deficit_eq_sum_filter, sum_sub_distrib] at h
  linarith

/-- **A band coefficient gives a depleted deficit region.** If the first coefficient of
`f - m` has size `≥ κ`, the region `D = {f < m}` has frame mass `≥ κ/2` and holds at most
`m(D) - κ/2` of the set. -/
theorem deficit_region_of_coeff (s : Finset ι) (m f : ι → ℝ) (z : ι → ℂ) {κ : ℝ}
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hbal : ∑ i ∈ s, m i = ∑ i ∈ s, f i) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hκ : κ ≤ ‖∑ i ∈ s, ((f i - m i : ℝ) : ℂ) * z i‖) :
    κ / 2 ≤ ∑ i ∈ s with f i < m i, m i ∧
      ∑ i ∈ s with f i < m i, f i ≤ ∑ i ∈ s with f i < m i, m i - κ / 2 := by
  have h1 := LowerTail.coeff_le_two_deficit s m f z hz hbal
  have h2 := deficit_eq_sum_filter s m f
  rw [sum_sub_distrib] at h2
  have hF : 0 ≤ ∑ i ∈ s with f i < m i, f i := sum_nonneg fun i hi => hf i (mem_filter.1 hi).1
  constructor <;> linarith

theorem excess_le_cap (s : Finset ι) (m f : ι → ℝ) {Λ : ℝ} (hcap : ∀ i ∈ s, f i ≤ Λ * m i) :
    ∑ i ∈ s, max (f i - m i) 0 ≤ (Λ - 1) * ∑ i ∈ s with m i < f i, m i := by
  have := deficit_eq_sum_filter s f m
  rw [this, mul_sum]
  exact sum_le_sum fun i hi => by have := hcap i (mem_filter.1 hi).1; linarith

theorem cap_concentrates_deficit (s : Finset ι) (m f : ι → ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hcap : ∀ i ∈ s, f i ≤ Λ * m i)
    (hbal : ∑ i ∈ s, m i = ∑ i ∈ s, f i) :
    (Λ - 1) * ∑ i ∈ s with f i < m i, m i + ∑ i ∈ s, max (m i - f i) 0 ≤
      (Λ - 1) * ∑ i ∈ s, m i := by
  classical
  have hE := excess_le_cap s m f hcap
  rw [← LowerTail.deficit_eq_excess s m f hbal] at hE
  have hdisj : Disjoint (s.filter fun i => f i < m i) (s.filter fun i => m i < f i) :=
    disjoint_filter.2 fun i _ h1 h2 => lt_asymm h1 h2
  have hsub : (s.filter fun i => f i < m i) ∪ (s.filter fun i => m i < f i) ⊆ s :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hU : ∑ i ∈ s with f i < m i, m i + ∑ i ∈ s with m i < f i, m i ≤ ∑ i ∈ s, m i := by
    rw [← sum_union hdisj]
    exact sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => hm i hi
  nlinarith [mul_le_mul_of_nonneg_left hU (by linarith : (0 : ℝ) ≤ Λ - 1)]

theorem exists_dense_piece (s : Finset ι) (F μ : ι → ℝ) {g : ℝ}
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hF : ∀ i ∈ s, μ i = 0 → F i ≤ 0) (hpos : 0 < ∑ i ∈ s, μ i)
    (h : g * ∑ i ∈ s, μ i ≤ ∑ i ∈ s, F i) : ∃ i ∈ s, 0 < μ i ∧ g * μ i ≤ F i := by
  by_contra H
  push Not at H
  have hne : ∃ i ∈ s, 0 < μ i := by
    by_contra H'
    push Not at H'
    have : ∑ i ∈ s, μ i ≤ 0 := sum_nonpos fun i hi => H' i hi
    linarith
  have hlt : ∑ i ∈ s, F i < ∑ i ∈ s, g * μ i := by
    refine sum_lt_sum (fun i hi => ?_) ?_
    · rcases (hμ i hi).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]; exact hF i hi h0.symm
      · exact (H i hi h0).le
    · obtain ⟨i, hi, h0⟩ := hne
      exact ⟨i, hi, H i hi h0⟩
  rw [← mul_sum] at hlt
  linarith

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **A centred slab box is a width-vector Bohr set.** Cutting the frame `y + B_Γ(ρ)` down to
the arc `‖γ(x - y) - 1‖ ≤ ρ γ`, centred at the frame's own phase centre, gives exactly
`y + B_{Γ ∪ {γ}}(ρ)`: the old widths are unchanged, so no shrink of the old radii is needed. -/
theorem centred_box_eq [DecidableEq G] [DecidableEq (AddChar G ℂ)] (Γ : Finset (AddChar G ℂ))
    (γ : AddChar G ℂ) (ρ : AddChar G ℂ → ℝ) (y : G) :
    (Erdos142Lean.Bohr.bohrW (insert γ Γ) ρ).image (y + ·) =
      ((Erdos142Lean.Bohr.bohrW Γ ρ).image (y + ·)).filter
        (fun x => ‖γ (x - y) - 1‖ ≤ ρ γ) := by
  ext x
  simp only [mem_image, mem_filter, Erdos142Lean.Bohr.mem_bohrW, forall_mem_insert]
  constructor
  · rintro ⟨z, ⟨hγ, hΓ⟩, rfl⟩
    exact ⟨⟨z, hΓ, rfl⟩, by simpa using hγ⟩
  · rintro ⟨⟨z, hΓ, rfl⟩, hγ⟩
    exact ⟨z, ⟨by simpa using hγ, hΓ⟩, rfl⟩

/-- **Constant-rank paid steps have Behrend strength.** With at most `10¹⁶` new frequencies per
paid step (`a = 0`), `|G| < exp(10⁶⁰ (1 + log(1/λ₀) + C₀) u²)`, so a `3AP`-free set of density
`α` needs `log |G| ≲ log²(1/α)`, i.e. `α ≤ exp(-c √(log |G|))`. -/
theorem km_card_lt_exp_sq_of_const_rank (ℓ M J C₀ : ℕ) (hJ0 : 0 < J) {lam lam₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hM : (M : ℝ) ≤ 10 ^ 16)
    (hJ : (J : ℝ) ≤ 72002 * (((kmIt ℓ + 1) * M : ℕ) : ℝ))
    (hlam : lam₀ ≤ lam) (hlam1 : lam ≤ 1)
    (hsup : KmStepSupplyPaid (G := G) ℓ M ((kmIt ℓ + 1) * M) J C₀ lam)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) <
      exp (10 ^ 60 * (1 + log (1 / lam₀) + C₀) * ((ℓ : ℝ) + 1) ^ 2) := by
  have h := km_card_lt_exp_of_paid_supply 0 ℓ M J C₀ hJ0 hlam₀ (by simpa using hM) hJ hlam
    hlam1 hsup A hA hdens
  simpa using h

end Erdos142Lean.KelleyMeka.AlignTail
