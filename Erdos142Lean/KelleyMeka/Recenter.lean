/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bourgain.Incr

/-!
# Recentring a dense set at two scales

The localised Kelley–Meka step (`Erdos142Lean.KelleyMeka.localized_increment_step`) needs a
3-AP-free `A ⊆ B(Γ, ρ)` together with a dense piece `A' ⊆ A ∩ B(Γ, σ)` at a much smaller,
**centred** scale. Starting from `A ⊆ B(Γ, ρ)` of density `α` with `B(Γ, ρ)` regular, either
`A` already has density `≥ (1 + c₀)α` on a translate of `B(Γ, σ)` or of `B(Γ, σ₂)` (a direct
density increment), or some single translate `x` has density `≥ (1 - δ)α` on `x + B(Γ, σ)` and
`≥ α/2` on `x + B(Γ, σ₂)` (`recenter_or_increment`). Shifting by `-x` then centres both.
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Bohr Erdos142Lean.Bourgain

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- **Few low values.** If `f ≤ H` on `U` and `∑_U f ≥ S₀`, then the set where `f < Lo`
has `(H - Lo) · #{x ∈ U | f x < Lo} ≤ H |U| - S₀`. -/
lemma card_low_le (U : Finset G) (f : G → ℝ) {H Lo S₀ : ℝ}
    (hH : ∀ x ∈ U, f x ≤ H) (hS : S₀ ≤ ∑ x ∈ U, f x) :
    (H - Lo) * ((U.filter fun x => f x < Lo).card : ℝ) ≤ H * U.card - S₀ := by
  have h : ∑ x ∈ U, f x ≤ ∑ x ∈ U, (H - (H - Lo) * (if f x < Lo then (1 : ℝ) else 0)) := by
    refine Finset.sum_le_sum fun x hx => ?_
    split_ifs with h
    · linarith
    · linarith [hH x hx]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    nsmul_eq_mul] at h
  linarith

omit [DecidableEq G] in
/-- Translates of `B(Γ, σ)` meeting `A ⊆ B(Γ, ρ)` are centred in `B(Γ, ρ + σ)`. -/
lemma cnt_eq_zero_of_not_mem (Γ : Finset (AddChar G ℂ)) {ρ σ : ℝ} [DecidableEq G]
    (A : Finset G) (hAB : A ⊆ bohr Γ ρ) {x : G} (hx : x ∉ bohr Γ (ρ + σ)) :
    cnt A (bohr Γ σ) x = 0 := by
  rw [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hxb
  apply hx
  have := sub_mem_bohr (hAB hxb) hb
  rwa [add_sub_cancel_right] at this

/-- `∑_{x ∈ B(Γ, ρ + σ)} #(A ∩ (x + B(Γ, σ))) = |B(Γ, σ)| |A|` for `A ⊆ B(Γ, ρ)`. -/
lemma sum_cnt_bohr (Γ : Finset (AddChar G ℂ)) {ρ σ : ℝ} (A : Finset G) (hAB : A ⊆ bohr Γ ρ) :
    ∑ x ∈ bohr Γ (ρ + σ), (cnt A (bohr Γ σ) x : ℝ) = (bohr Γ σ).card * A.card := by
  rw [← sum_cnt A (bohr Γ σ)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_)
  rw [cnt_eq_zero_of_not_mem Γ A hAB hx, Nat.cast_zero]

/-- Bound on the number of translates where the count is low, assuming no increment. -/
lemma card_low_cnt_le (Γ : Finset (AddChar G ℂ)) {ρ σ σ₀ κ c₀ θ : ℝ} (A : Finset G)
    (hAB : A ⊆ bohr Γ ρ) (hσ₀ : σ₀ ≤ σ) (hρ : 0 ≤ ρ) (hσ₀0 : 0 ≤ σ₀)
    (hreg : ((bohr Γ (ρ + σ)).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card) (hκ : 0 ≤ κ)
    (hno : ∀ x, (cnt A (bohr Γ σ₀) x : ℝ) <
      (1 + c₀) * ((A.card : ℝ) / (bohr Γ ρ).card) * (bohr Γ σ₀).card) :
    (1 + c₀ - θ) * (((bohr Γ (ρ + σ)).filter fun x => (cnt A (bohr Γ σ₀) x : ℝ) <
      θ * ((A.card : ℝ) / (bohr Γ ρ).card) * (bohr Γ σ₀).card).card : ℝ) ≤
      (c₀ + κ) * (bohr Γ (ρ + σ)).card := by
  set U := bohr Γ (ρ + σ)
  set α := (A.card : ℝ) / (bohr Γ ρ).card with hα
  set b := ((bohr Γ σ₀).card : ℝ) with hb
  have hb0 : 0 < b := Nat.cast_pos.2 (bohr_nonempty Γ hσ₀0).card_pos
  have hB0 : (0 : ℝ) < (bohr Γ ρ).card := Nat.cast_pos.2 (bohr_nonempty Γ hρ).card_pos
  have hα0 : 0 ≤ α := by positivity
  have hsum : ∑ x ∈ bohr Γ (ρ + σ₀), (cnt A (bohr Γ σ₀) x : ℝ) = b * A.card :=
    sum_cnt_bohr Γ A hAB
  have hsum' : b * A.card ≤ ∑ x ∈ U, (cnt A (bohr Γ σ₀) x : ℝ) := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (bohr_mono (by linarith))
      fun _ _ _ => Nat.cast_nonneg _
  have h := card_low_le U (fun x => (cnt A (bohr Γ σ₀) x : ℝ))
    (H := (1 + c₀) * α * b) (Lo := θ * α * b) (fun x _ => (hno x).le) hsum'
  have hA : (A.card : ℝ) = α * (bohr Γ ρ).card := by rw [hα]; field_simp
  have hU : (U.card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card := hreg
  have hUge : ((bohr Γ ρ).card : ℝ) ≤ U.card := by
    exact_mod_cast Finset.card_le_card (bohr_mono (by
      have := hσ₀0.trans hσ₀; linarith))
  -- `(1 + c₀) α b |U| - b |A| ≤ (c₀ + κ) α b |U|`
  have key : (1 + c₀) * α * b * U.card - b * A.card ≤ (c₀ + κ) * α * b * U.card := by
    rw [hA]
    have : (U.card : ℝ) ≤ (bohr Γ ρ).card + κ * (bohr Γ ρ).card := by linarith
    have h2 : (U.card : ℝ) - (bohr Γ ρ).card ≤ κ * U.card := by nlinarith
    have hαb : 0 ≤ α * b := mul_nonneg hα0 hb0.le
    nlinarith [mul_le_mul_of_nonneg_left h2 hαb]
  have e : (1 + c₀) * α * b - θ * α * b = (1 + c₀ - θ) * (α * b) := by ring
  rw [e] at h
  by_cases hαb : α = 0
  · have := hno 0
    rw [hαb, mul_zero, zero_mul] at this
    exact absurd this (not_lt.2 (Nat.cast_nonneg _))
  have hαb0 : 0 < α * b := mul_pos (lt_of_le_of_ne hα0 (Ne.symm hαb)) hb0
  have : (1 + c₀ - θ) * ((U.filter fun x => (cnt A (bohr Γ σ₀) x : ℝ) < θ * α * b).card : ℝ) *
      (α * b) ≤ (c₀ + κ) * U.card * (α * b) := by nlinarith
  exact le_of_mul_le_mul_right this hαb0

/-- **Recentring or increment.** Let `A ⊆ B(Γ, ρ)` be nonempty with density `α`,
`|B(Γ, ρ + σ)| ≤ (1 + κ)|B(Γ, ρ)|`, `0 ≤ σ₂ ≤ σ`, and
`(c₀ + κ)/(c₀ + δ) + 2(c₀ + κ) < 1` (`c₀, δ > 0`, `κ ≥ 0`). Then either some translate of
`B(Γ, σ)` or of `B(Γ, σ₂)` meets `A` in density `≥ (1 + c₀)α`, or some `x` has
`#{b ∈ B(Γ, σ) | x + b ∈ A} ≥ (1 - δ)α|B(Γ, σ)|` and
`#{b ∈ B(Γ, σ₂) | x + b ∈ A} ≥ (α/2)|B(Γ, σ₂)|`. -/
theorem recenter_or_increment (Γ : Finset (AddChar G ℂ)) {ρ σ σ₂ κ c₀ δ : ℝ} (hρ : 0 ≤ ρ)
    (hσ₂ : 0 ≤ σ₂) (hσσ : σ₂ ≤ σ) (A : Finset G) (hAB : A ⊆ bohr Γ ρ)
    (hreg : ((bohr Γ (ρ + σ)).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card) (hκ : 0 ≤ κ)
    (hc₀ : 0 < c₀) (hδ : 0 < δ) (hnum : (c₀ + κ) / (c₀ + δ) + 2 * (c₀ + κ) < 1) :
    (∃ x, (1 + c₀) * ((A.card : ℝ) / (bohr Γ ρ).card) * (bohr Γ σ).card ≤
        cnt A (bohr Γ σ) x) ∨
      (∃ x, (1 + c₀) * ((A.card : ℝ) / (bohr Γ ρ).card) * (bohr Γ σ₂).card ≤
        cnt A (bohr Γ σ₂) x) ∨
      ∃ x, (1 - δ) * ((A.card : ℝ) / (bohr Γ ρ).card) * (bohr Γ σ).card ≤ cnt A (bohr Γ σ) x ∧
        1 / 2 * ((A.card : ℝ) / (bohr Γ ρ).card) * (bohr Γ σ₂).card ≤ cnt A (bohr Γ σ₂) x := by
  by_contra hcon
  simp only [not_or, not_exists, not_le, not_and] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hσ : 0 ≤ σ := hσ₂.trans hσσ
  set U := bohr Γ (ρ + σ)
  set α := (A.card : ℝ) / (bohr Γ ρ).card with hα
  have hU0 : (0 : ℝ) < U.card := Nat.cast_pos.2 (bohr_nonempty Γ (by linarith)).card_pos
  have b1 := card_low_cnt_le Γ A hAB le_rfl hρ hσ hreg hκ (θ := 1 - δ) h1
  have b2 := card_low_cnt_le Γ A hAB hσσ hρ hσ₂ hreg hκ (θ := 1 / 2) h2
  set B1 := U.filter fun x => (cnt A (bohr Γ σ) x : ℝ) < (1 - δ) * α * (bohr Γ σ).card
  set B2 := U.filter fun x => (cnt A (bohr Γ σ₂) x : ℝ) < 1 / 2 * α * (bohr Γ σ₂).card
  have hcover : U ⊆ B1 ∪ B2 := by
    intro x hx
    by_cases hq : (1 - δ) * α * (bohr Γ σ).card ≤ cnt A (bohr Γ σ) x
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h3 x hq⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, not_le.1 hq⟩)
  have hcard : (U.card : ℝ) ≤ B1.card + B2.card := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hb1 : (B1.card : ℝ) ≤ (c₀ + κ) / (c₀ + δ) * U.card := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have : (1 + c₀ - (1 - δ)) = c₀ + δ := by ring
    rw [this] at b1; linarith
  have hb2 : (B2.card : ℝ) ≤ 2 * (c₀ + κ) * U.card := by
    have : (0 : ℝ) ≤ B2.card := Nat.cast_nonneg _
    nlinarith
  have := mul_lt_mul_of_pos_right hnum hU0
  nlinarith

end Erdos142Lean.KelleyMeka
