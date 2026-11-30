/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bohr.Basic

/-!
# Bohr sets with a radius for each frequency

`bohrW Γ ρ = {x : ‖γ x - 1‖ ≤ ρ γ for all γ ∈ Γ}`. The size bound
`∏_{γ ∈ Γ} (ρ γ / 11)² · |G| ≤ |bohrW Γ ρ|` is the per-frequency form of `card_bohr_ge`: each
frequency costs only its own radius. This is the size bound needed for "telescoping radii"
(old frequencies keep a constant radius, only new ones are narrow), see `docs/ROUTE_TO_1_5.md`.

## Main results

* `Erdos142Lean.Bohr.card_univ_le_bohrW`
* `Erdos142Lean.Bohr.card_bohrW_ge`
-/

namespace Erdos142Lean.Bohr

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The Bohr set with radius `ρ γ` at the frequency `γ`. -/
noncomputable def bohrW (Γ : Finset (AddChar G ℂ)) (ρ : AddChar G ℂ → ℝ) : Finset G := by
  classical exact univ.filter fun x => ∀ γ ∈ Γ, ‖γ x - 1‖ ≤ ρ γ

lemma mem_bohrW {Γ : Finset (AddChar G ℂ)} {ρ : AddChar G ℂ → ℝ} {x : G} :
    x ∈ bohrW Γ ρ ↔ ∀ γ ∈ Γ, ‖γ x - 1‖ ≤ ρ γ := by
  classical
  unfold bohrW; simp

/-- A constant radius gives the usual Bohr set. -/
lemma bohrW_const (Γ : Finset (AddChar G ℂ)) (r : ℝ) : bohrW Γ (fun _ => r) = bohr Γ r := by
  ext x; rw [mem_bohrW, mem_bohr]

/-- Discretisation of `γ x - 1` into squares of side `s γ`. -/
noncomputable def cellW (Γ : Finset (AddChar G ℂ)) (s : AddChar G ℂ → ℝ) (x : G) :
    Γ → ℤ × ℤ :=
  fun γ => (⌊((γ.1 x).re - 1) / s γ.1⌋, ⌊(γ.1 x).im / s γ.1⌋)

/-- **Covering bound, per-frequency radii.**
`|G| ≤ ∏_{γ ∈ Γ} (2⌈4/ρ γ⌉ + 1)² · |bohrW Γ ρ|`. -/
theorem card_univ_le_bohrW (Γ : Finset (AddChar G ℂ)) {ρ : AddChar G ℂ → ℝ}
    (hρ : ∀ γ ∈ Γ, 0 < ρ γ) :
    Fintype.card G ≤ (∏ γ ∈ Γ, (2 * ⌈4 / ρ γ⌉.toNat + 1) ^ 2) * (bohrW Γ ρ).card := by
  classical
  set s : AddChar G ℂ → ℝ := fun γ => ρ γ / 2 with hs
  have hs0 : ∀ γ : Γ, 0 < s γ.1 := fun γ => by simp only [hs]; linarith [hρ γ.1 γ.2]
  set T : Γ → Finset (ℤ × ℤ) := fun γ =>
    Finset.Icc (-⌈2 / s γ.1⌉) ⌈2 / s γ.1⌉ ×ˢ Finset.Icc (-⌈2 / s γ.1⌉) ⌈2 / s γ.1⌉
  set t : Finset (Γ → ℤ × ℤ) := Fintype.piFinset T
  have hmaps : ∀ x ∈ (univ : Finset G), cellW Γ s x ∈ t := by
    intro x _
    simp only [t, Fintype.mem_piFinset]
    intro γ
    have h2 : ‖γ.1 x - 1‖ ≤ 2 := by
      calc ‖γ.1 x - 1‖ ≤ ‖γ.1 x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_char, norm_one]; norm_num
    simp only [T, cellW, Finset.mem_product]
    constructor
    · apply floor_bound (hs0 γ)
      calc |(γ.1 x).re - 1| = |(γ.1 x - 1).re| := by simp
        _ ≤ ‖γ.1 x - 1‖ := Complex.abs_re_le_norm _
        _ ≤ 2 := h2
    · apply floor_bound (hs0 γ)
      calc |(γ.1 x).im| = |(γ.1 x - 1).im| := by simp
        _ ≤ ‖γ.1 x - 1‖ := Complex.abs_im_le_norm _
        _ ≤ 2 := h2
  have hfib : ∀ c ∈ t, ((univ : Finset G).filter fun x => cellW Γ s x = c).card ≤
      (bohrW Γ ρ).card := by
    intro c _
    set F := (univ : Finset G).filter fun x => cellW Γ s x = c
    rcases F.eq_empty_or_nonempty with hF | ⟨x₀, hx₀⟩
    · rw [hF]; exact Nat.zero_le _
    · have hsub : F.image (fun x => x - x₀) ⊆ bohrW Γ ρ := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        rw [mem_bohrW]
        intro γ hγ
        have hxc := (Finset.mem_filter.mp hx).2
        have hx₀c := (Finset.mem_filter.mp hx₀).2
        have hcell := congrFun (hxc.trans hx₀c.symm) ⟨γ, hγ⟩
        simp only [cellW, Prod.mk.injEq] at hcell
        have hsγ := hs0 ⟨γ, hγ⟩
        have h1 := sub_lt_of_floor_eq hsγ hcell.1
        have h2 := sub_lt_of_floor_eq hsγ hcell.2
        rw [norm_char_sub]
        have : ‖γ x - γ x₀‖ < 2 * s γ := by
          calc ‖γ x - γ x₀‖ ≤ |(γ x - γ x₀).re| + |(γ x - γ x₀).im| :=
                Complex.norm_le_abs_re_add_abs_im _
            _ < s γ + s γ := by
                rw [Complex.sub_re, Complex.sub_im]
                have e : (γ x).re - 1 - ((γ x₀).re - 1) = (γ x).re - (γ x₀).re := by ring
                rw [e] at h1
                linarith
            _ = 2 * s γ := by ring
        have e2 : 2 * s γ = ρ γ := by simp only [hs]; ring
        linarith
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ (sub_left_injective)] at this
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  have htcard : t.card = ∏ γ ∈ Γ, (2 * ⌈4 / ρ γ⌉.toNat + 1) ^ 2 := by
    simp only [t, Fintype.card_piFinset, T, Finset.card_product, Int.card_Icc]
    rw [← Finset.prod_coe_sort Γ (fun γ => (2 * ⌈4 / ρ γ⌉.toNat + 1) ^ 2)]
    refine Finset.prod_congr rfl fun γ _ => ?_
    have e : 2 / s γ.1 = 4 / ρ γ.1 := by simp only [hs]; field_simp; norm_num
    rw [e, ← sq]
    congr 1
    have h0 : 0 ≤ ⌈4 / ρ γ.1⌉ := Int.ceil_nonneg (by have := hρ γ.1 γ.2; positivity)
    omega
  calc ∑ c ∈ t, ((univ : Finset G).filter fun x => cellW Γ s x = c).card
      ≤ ∑ _c ∈ t, (bohrW Γ ρ).card := Finset.sum_le_sum hfib
    _ = t.card * (bohrW Γ ρ).card := by rw [Finset.sum_const, smul_eq_mul]
    _ = _ := by rw [htcard]

/-- **Size lower bound, per-frequency radii.** If `0 < ρ γ ≤ 1` for `γ ∈ Γ`, then
`∏_{γ ∈ Γ} (ρ γ / 11)² · |G| ≤ |bohrW Γ ρ|`. -/
theorem card_bohrW_ge (Γ : Finset (AddChar G ℂ)) {ρ : AddChar G ℂ → ℝ}
    (hρ : ∀ γ ∈ Γ, 0 < ρ γ) (hρ1 : ∀ γ ∈ Γ, ρ γ ≤ 1) :
    (∏ γ ∈ Γ, (ρ γ / 11) ^ 2) * (Fintype.card G : ℝ) ≤ ((bohrW Γ ρ).card : ℝ) := by
  classical
  have h := card_univ_le_bohrW Γ hρ
  have hR : (Fintype.card G : ℝ) ≤
      (∏ γ ∈ Γ, ((2 * ⌈4 / ρ γ⌉.toNat + 1 : ℕ) : ℝ) ^ 2) * (bohrW Γ ρ).card := by
    exact_mod_cast h
  have hc : ∀ γ ∈ Γ, ((2 * ⌈4 / ρ γ⌉.toNat + 1 : ℕ) : ℝ) ≤ 11 / ρ γ := by
    intro γ hγ
    have hρ0 := hρ γ hγ
    have h0 : (0 : ℝ) ≤ 4 / ρ γ := by positivity
    have h1 : ((⌈4 / ρ γ⌉.toNat : ℕ) : ℝ) < 4 / ρ γ + 1 := by
      have : ((⌈4 / ρ γ⌉.toNat : ℕ) : ℝ) = ((⌈4 / ρ γ⌉ : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.ceil_nonneg h0)]
      rw [this]; exact Int.ceil_lt_add_one _
    have h2 : (1 : ℝ) ≤ 1 / ρ γ := by rw [le_div_iff₀ hρ0]; linarith [hρ1 γ hγ]
    push_cast
    have : 11 / ρ γ = 8 / ρ γ + 3 * (1 / ρ γ) := by field_simp; norm_num
    rw [this]
    have : 2 * (4 / ρ γ) = 8 / ρ γ := by ring
    linarith
  have hprod : (∏ γ ∈ Γ, ((2 * ⌈4 / ρ γ⌉.toNat + 1 : ℕ) : ℝ) ^ 2) ≤
      ∏ γ ∈ Γ, (11 / ρ γ) ^ 2 :=
    Finset.prod_le_prod (fun γ _ => by positivity)
      (fun γ hγ => pow_le_pow_left₀ (by positivity) (hc γ hγ) _)
  have hB : (0 : ℝ) ≤ (bohrW Γ ρ).card := by positivity
  have h3 : (Fintype.card G : ℝ) ≤ (∏ γ ∈ Γ, (11 / ρ γ) ^ 2) * (bohrW Γ ρ).card :=
    hR.trans (mul_le_mul_of_nonneg_right hprod hB)
  have h4 : (∏ γ ∈ Γ, (ρ γ / 11) ^ 2) * (∏ γ ∈ Γ, (11 / ρ γ) ^ 2) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun γ hγ => ?_
    have := (hρ γ hγ).ne'
    rw [← mul_pow, show ρ γ / 11 * (11 / ρ γ) = 1 by field_simp, one_pow]
  calc (∏ γ ∈ Γ, (ρ γ / 11) ^ 2) * (Fintype.card G : ℝ)
      ≤ (∏ γ ∈ Γ, (ρ γ / 11) ^ 2) * ((∏ γ ∈ Γ, (11 / ρ γ) ^ 2) * ((bohrW Γ ρ).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (Finset.prod_nonneg fun γ _ => by positivity)
    _ = ((bohrW Γ ρ).card : ℝ) := by rw [← mul_assoc, h4, one_mul]

end Erdos142Lean.Bohr
