/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bohr.Weighted

/-!
# Width-vector Bohr sets: covering, intersection volume, doubling, regularity

Width-vector Bohr sets `bohrW Γ ρ` (one width per frequency, as in Bloom 2016 §7) are defined in
`Bohr/Weighted.lean`. This file adds the geometry needed by the volume ledger
(`docs/BIGJUMP_GENERAL.md` §65).

* `card_le_mul_cells`: covering a set `S` by cells of the frequencies `Λ`.
* `card_bohrW_inter_ge` (**volume lemma**):
  `∏_{χ ∈ Λ} (δ χ/11)² · |B_Γ(ρ/2)| ≤ |B_Γ(ρ) ∩ B_Λ(δ)|`.
* `card_bohrW_two_mul_le` (**doubling**): `|B_Γ(2ρ)| ≤ 81^{|Γ|} |B_Γ(ρ)|`.
* `card_bohrW_le_pow`, `card_bohrW_le_of_shrink`: `|B_Γ(ρ)| ≤ 81^{|Γ|k} |B_Γ(θρ)|` if
  `2^{-k} ≤ θ`.
* `exists_regular_scaleW` (**regularity**, pigeonhole form): some scale `1 + j/J`, `j < J`, has
  `|B_Γ((1+(j+1)/J)ρ)| ≤ (81^{|Γ|})^{1/J} |B_Γ((1+j/J)ρ)|`.

Standard (Bourgain 1999; Tao–Vu ch. 4; Bloom 2016 §7); the proofs reuse the grid argument of
`card_univ_le_bohrW`.
-/

namespace Erdos142Lean.Bohr

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma bohrW_mono {Γ : Finset (AddChar G ℂ)} {ρ ρ' : AddChar G ℂ → ℝ}
    (h : ∀ γ ∈ Γ, ρ γ ≤ ρ' γ) : bohrW Γ ρ ⊆ bohrW Γ ρ' := by
  intro x hx
  rw [mem_bohrW] at hx ⊢
  exact fun γ hγ => (hx γ hγ).trans (h γ hγ)

lemma zero_mem_bohrW {Γ : Finset (AddChar G ℂ)} {ρ : AddChar G ℂ → ℝ}
    (hρ : ∀ γ ∈ Γ, 0 ≤ ρ γ) : (0 : G) ∈ bohrW Γ ρ := by
  rw [mem_bohrW]
  intro γ hγ
  simpa using hρ γ hγ

lemma bohrW_nonempty {Γ : Finset (AddChar G ℂ)} {ρ : AddChar G ℂ → ℝ}
    (hρ : ∀ γ ∈ Γ, 0 ≤ ρ γ) : (bohrW Γ ρ).Nonempty := ⟨0, zero_mem_bohrW hρ⟩

omit [Fintype G] in
/-- **Covering by cells.** If every `x ∈ S` has `‖χ x - 1‖ ≤ R χ` on `Λ`, and differences of
points of `S` that are `δ`-close on `Λ` lie in `T`, then
`|S| ≤ ∏_{χ ∈ Λ} (2⌈2Rχ/δχ⌉ + 1)² · |T|`. -/
theorem card_le_mul_cells (S T : Finset G) (Λ : Finset (AddChar G ℂ))
    {δ R : AddChar G ℂ → ℝ} (hδ : ∀ χ ∈ Λ, 0 < δ χ) (hR0 : ∀ χ ∈ Λ, 0 ≤ R χ)
    (hR : ∀ x ∈ S, ∀ χ ∈ Λ, ‖χ x - 1‖ ≤ R χ)
    (hT : ∀ x ∈ S, ∀ x₀ ∈ S, (∀ χ ∈ Λ, ‖χ x - χ x₀‖ ≤ δ χ) → x - x₀ ∈ T) :
    S.card ≤ (∏ χ ∈ Λ, (2 * ⌈2 * R χ / δ χ⌉.toNat + 1) ^ 2) * T.card := by
  classical
  set s : AddChar G ℂ → ℝ := fun χ => δ χ / 2 with hs
  have hs0 : ∀ χ : Λ, 0 < s χ.1 := fun χ => by simp only [hs]; linarith [hδ χ.1 χ.2]
  set Tc : Λ → Finset (ℤ × ℤ) := fun χ =>
    Finset.Icc (-⌈R χ.1 / s χ.1⌉) ⌈R χ.1 / s χ.1⌉ ×ˢ
      Finset.Icc (-⌈R χ.1 / s χ.1⌉) ⌈R χ.1 / s χ.1⌉
  set t : Finset (Λ → ℤ × ℤ) := Fintype.piFinset Tc
  have hmaps : ∀ x ∈ S, cellW Λ s x ∈ t := by
    intro x hx
    simp only [t, Fintype.mem_piFinset]
    intro χ
    have h2 := hR x hx χ.1 χ.2
    simp only [Tc, cellW, Finset.mem_product]
    constructor
    · apply floor_bound (hs0 χ)
      calc |(χ.1 x).re - 1| = |(χ.1 x - 1).re| := by simp
        _ ≤ ‖χ.1 x - 1‖ := Complex.abs_re_le_norm _
        _ ≤ R χ.1 := h2
    · apply floor_bound (hs0 χ)
      calc |(χ.1 x).im| = |(χ.1 x - 1).im| := by simp
        _ ≤ ‖χ.1 x - 1‖ := Complex.abs_im_le_norm _
        _ ≤ R χ.1 := h2
  have hfib : ∀ c ∈ t, (S.filter fun x => cellW Λ s x = c).card ≤ T.card := by
    intro c _
    set F := S.filter fun x => cellW Λ s x = c
    rcases F.eq_empty_or_nonempty with hF | ⟨x₀, hx₀⟩
    · rw [hF]; exact Nat.zero_le _
    · have hsub : F.image (fun x => x - x₀) ⊆ T := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        have hxS := (Finset.mem_filter.mp hx).1
        have hx₀S := (Finset.mem_filter.mp hx₀).1
        refine hT x hxS x₀ hx₀S fun χ hχ => ?_
        have hxc := (Finset.mem_filter.mp hx).2
        have hx₀c := (Finset.mem_filter.mp hx₀).2
        have hcell := congrFun (hxc.trans hx₀c.symm) ⟨χ, hχ⟩
        simp only [cellW, Prod.mk.injEq] at hcell
        have hsχ := hs0 ⟨χ, hχ⟩
        have h1 := sub_lt_of_floor_eq hsχ hcell.1
        have h2 := sub_lt_of_floor_eq hsχ hcell.2
        have : ‖χ x - χ x₀‖ < 2 * s χ := by
          calc ‖χ x - χ x₀‖ ≤ |(χ x - χ x₀).re| + |(χ x - χ x₀).im| :=
                Complex.norm_le_abs_re_add_abs_im _
            _ < s χ + s χ := by
                rw [Complex.sub_re, Complex.sub_im]
                have e : (χ x).re - 1 - ((χ x₀).re - 1) = (χ x).re - (χ x₀).re := by ring
                rw [e] at h1
                linarith
            _ = 2 * s χ := by ring
        have e2 : 2 * s χ = δ χ := by simp only [hs]; ring
        linarith
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ (sub_left_injective)] at this
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have htcard : t.card ≤ ∏ χ ∈ Λ, (2 * ⌈2 * R χ / δ χ⌉.toNat + 1) ^ 2 := by
    simp only [t, Fintype.card_piFinset, Tc, Finset.card_product, Int.card_Icc]
    rw [← Finset.prod_coe_sort Λ (fun χ => (2 * ⌈2 * R χ / δ χ⌉.toNat + 1) ^ 2)]
    refine Finset.prod_le_prod' fun χ _ => ?_
    have e : R χ.1 / s χ.1 = 2 * R χ.1 / δ χ.1 := by
      simp only [hs]; have := (hδ χ.1 χ.2).ne'; field_simp
    rw [e, ← sq]
    apply Nat.pow_le_pow_left
    have h0 : 0 ≤ ⌈2 * R χ.1 / δ χ.1⌉ :=
      Int.ceil_nonneg (div_nonneg (by linarith [hR0 χ.1 χ.2]) (hδ χ.1 χ.2).le)
    omega
  calc ∑ c ∈ t, (S.filter fun x => cellW Λ s x = c).card
      ≤ ∑ _c ∈ t, T.card := Finset.sum_le_sum hfib
    _ = t.card * T.card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ htcard

/-- `2⌈4/δ⌉ + 1 ≤ 11/δ` for `0 < δ ≤ 1`. -/
lemma cells_le_eleven {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((2 * ⌈2 * 2 / δ⌉.toNat + 1 : ℕ) : ℝ) ≤ 11 / δ := by
  have h0 : (0 : ℝ) ≤ 2 * 2 / δ := by positivity
  have h1 : ((⌈2 * 2 / δ⌉.toNat : ℕ) : ℝ) < 2 * 2 / δ + 1 := by
    have : ((⌈2 * 2 / δ⌉.toNat : ℕ) : ℝ) = ((⌈2 * 2 / δ⌉ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.ceil_nonneg h0)]
    rw [this]; exact Int.ceil_lt_add_one _
  have h2 : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  push_cast
  have : 11 / δ = 8 / δ + 3 * (1 / δ) := by field_simp; norm_num
  rw [this]
  have : 2 * (2 * 2 / δ) = 8 / δ := by ring
  linarith

/-- **Volume lemma for width vectors.** For `0 < δ ≤ 1` on `Λ` and `ρ ≥ 0` on `Γ`,
`∏_{χ ∈ Λ} (δ χ/11)² · |B_Γ(ρ/2)| ≤ |B_Γ(ρ) ∩ B_Λ(δ)|`. -/
theorem card_bohrW_inter_ge [DecidableEq G] (Γ Λ : Finset (AddChar G ℂ))
    {ρ δ : AddChar G ℂ → ℝ} (hδ : ∀ χ ∈ Λ, 0 < δ χ) (hδ1 : ∀ χ ∈ Λ, δ χ ≤ 1) :
    (∏ χ ∈ Λ, (δ χ / 11) ^ 2) * ((bohrW Γ (fun γ => ρ γ / 2)).card : ℝ) ≤
      ((bohrW Γ ρ ∩ bohrW Λ δ).card : ℝ) := by
  have hc := card_le_mul_cells (bohrW Γ (fun γ => ρ γ / 2)) (bohrW Γ ρ ∩ bohrW Λ δ) Λ
    (R := fun _ => 2) hδ (fun _ _ => by norm_num)
    (fun x _ χ _ => by
      calc ‖χ x - 1‖ ≤ ‖χ x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_char, norm_one]; norm_num)
    (by
      intro x hx x₀ hx₀ hclose
      rw [mem_bohrW] at hx hx₀
      rw [Finset.mem_inter, mem_bohrW, mem_bohrW]
      constructor
      · intro γ hγ
        rw [norm_char_sub]
        calc ‖γ x - γ x₀‖ = ‖(γ x - 1) - (γ x₀ - 1)‖ := by ring_nf
          _ ≤ ‖γ x - 1‖ + ‖γ x₀ - 1‖ := norm_sub_le _ _
          _ ≤ ρ γ / 2 + ρ γ / 2 := add_le_add (hx γ hγ) (hx₀ γ hγ)
          _ = ρ γ := by ring
      · intro χ hχ
        rw [norm_char_sub]
        exact hclose χ hχ)
  have hR : ((bohrW Γ (fun γ => ρ γ / 2)).card : ℝ) ≤
      (∏ χ ∈ Λ, ((2 * ⌈2 * 2 / δ χ⌉.toNat + 1 : ℕ) : ℝ) ^ 2) *
        (bohrW Γ ρ ∩ bohrW Λ δ).card := by
    exact_mod_cast hc
  have hprod : (∏ χ ∈ Λ, ((2 * ⌈2 * 2 / δ χ⌉.toNat + 1 : ℕ) : ℝ) ^ 2) ≤
      ∏ χ ∈ Λ, (11 / δ χ) ^ 2 :=
    Finset.prod_le_prod (fun χ _ => by positivity)
      (fun χ hχ => pow_le_pow_left₀ (by positivity) (cells_le_eleven (hδ χ hχ) (hδ1 χ hχ)) _)
  have hB : (0 : ℝ) ≤ (bohrW Γ ρ ∩ bohrW Λ δ).card := by positivity
  have h3 := hR.trans (mul_le_mul_of_nonneg_right hprod hB)
  have h4 : (∏ χ ∈ Λ, (δ χ / 11) ^ 2) * (∏ χ ∈ Λ, (11 / δ χ) ^ 2) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun χ hχ => ?_
    have := (hδ χ hχ).ne'
    rw [← mul_pow, show δ χ / 11 * (11 / δ χ) = 1 by field_simp, one_pow]
  calc (∏ χ ∈ Λ, (δ χ / 11) ^ 2) * ((bohrW Γ (fun γ => ρ γ / 2)).card : ℝ)
      ≤ (∏ χ ∈ Λ, (δ χ / 11) ^ 2) *
          ((∏ χ ∈ Λ, (11 / δ χ) ^ 2) * ((bohrW Γ ρ ∩ bohrW Λ δ).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (Finset.prod_nonneg fun χ _ => by positivity)
    _ = _ := by rw [← mul_assoc, h4, one_mul]

/-- **Doubling for width vectors.** `|B_Γ(2ρ)| ≤ 81^{|Γ|} |B_Γ(ρ)|` for `ρ > 0` on `Γ`. -/
theorem card_bohrW_two_mul_le (Γ : Finset (AddChar G ℂ)) {ρ : AddChar G ℂ → ℝ}
    (hρ : ∀ γ ∈ Γ, 0 < ρ γ) :
    (bohrW Γ (fun γ => 2 * ρ γ)).card ≤ 81 ^ Γ.card * (bohrW Γ ρ).card := by
  classical
  have hc := card_le_mul_cells (bohrW Γ (fun γ => 2 * ρ γ)) (bohrW Γ ρ) Γ
    (R := fun γ => 2 * ρ γ) hρ (fun γ hγ => by linarith [hρ γ hγ])
    (fun x hx γ hγ => (mem_bohrW.mp hx) γ hγ)
    (by
      intro x _ x₀ _ hclose
      rw [mem_bohrW]
      intro γ hγ
      rw [norm_char_sub]
      exact hclose γ hγ)
  have he : ∀ γ ∈ Γ, (2 * ⌈2 * (2 * ρ γ) / ρ γ⌉.toNat + 1) ^ 2 = 81 := by
    intro γ hγ
    have := (hρ γ hγ).ne'
    rw [show 2 * (2 * ρ γ) / ρ γ = ((4 : ℕ) : ℝ) by field_simp; norm_num, Int.ceil_natCast]
    rfl
  rwa [Finset.prod_congr rfl he, Finset.prod_const] at hc

/-- **Dyadic chain.** `|B_Γ(ρ)| ≤ 81^{|Γ| k} |B_Γ(ρ/2^k)|`. -/
theorem card_bohrW_le_pow (Γ : Finset (AddChar G ℂ)) {ρ : AddChar G ℂ → ℝ}
    (hρ : ∀ γ ∈ Γ, 0 < ρ γ) (k : ℕ) :
    (bohrW Γ ρ).card ≤ 81 ^ (Γ.card * k) * (bohrW Γ (fun γ => ρ γ / 2 ^ k)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : ∀ γ ∈ Γ, 0 < ρ γ / 2 ^ (k + 1) := fun γ hγ => by
      have := hρ γ hγ; positivity
    have hd := card_bohrW_two_mul_le Γ hpos
    have e : (fun γ => 2 * (ρ γ / 2 ^ (k + 1))) = fun γ => ρ γ / 2 ^ k := by
      funext γ; rw [pow_succ]; field_simp
    rw [e] at hd
    calc (bohrW Γ ρ).card ≤ 81 ^ (Γ.card * k) * (bohrW Γ (fun γ => ρ γ / 2 ^ k)).card := ih
      _ ≤ 81 ^ (Γ.card * k) * (81 ^ Γ.card * (bohrW Γ (fun γ => ρ γ / 2 ^ (k + 1))).card) :=
          Nat.mul_le_mul_left _ hd
      _ = 81 ^ (Γ.card * (k + 1)) * (bohrW Γ (fun γ => ρ γ / 2 ^ (k + 1))).card := by
          rw [mul_add, pow_add]; ring

/-- **Shrinking cost.** If `2^{-k} ≤ θ`, then `|B_Γ(ρ)| ≤ 81^{|Γ| k} |B_Γ(θρ)|`. -/
theorem card_bohrW_le_of_shrink (Γ : Finset (AddChar G ℂ)) {ρ : AddChar G ℂ → ℝ}
    (hρ : ∀ γ ∈ Γ, 0 < ρ γ) {θ : ℝ} {k : ℕ} (hk : (1 / 2 : ℝ) ^ k ≤ θ) :
    (bohrW Γ ρ).card ≤ 81 ^ (Γ.card * k) * (bohrW Γ (fun γ => θ * ρ γ)).card := by
  refine (card_bohrW_le_pow Γ hρ k).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  refine bohrW_mono fun γ hγ => ?_
  have := hρ γ hγ
  calc ρ γ / 2 ^ k = (1 / 2) ^ k * ρ γ := by rw [one_div_pow]; ring
    _ ≤ θ * ρ γ := mul_le_mul_of_nonneg_right hk this.le

/-- **Regular scale for width vectors** (pigeonhole form). For `J ≥ 1` some `j < J` has
`|B_Γ((1+(j+1)/J)ρ)| ≤ (81^{|Γ|})^{1/J} |B_Γ((1+j/J)ρ)|`. -/
theorem exists_regular_scaleW (Γ : Finset (AddChar G ℂ)) {ρ : AddChar G ℂ → ℝ}
    (hρ : ∀ γ ∈ Γ, 0 < ρ γ) {J : ℕ} (hJ : 0 < J) :
    ∃ j < J, ((bohrW Γ (fun γ => (1 + (j + 1 : ℕ) / J) * ρ γ)).card : ℝ) ≤
      ((81 : ℝ) ^ Γ.card) ^ ((J : ℝ)⁻¹) * (bohrW Γ (fun γ => (1 + j / J) * ρ γ)).card := by
  set a : ℕ → ℝ := fun j => ((bohrW Γ (fun γ => (1 + j / J) * ρ γ)).card : ℝ)
  have hpos : ∀ j ≤ J, 0 < a j := by
    intro j _
    simp only [a]
    exact_mod_cast (bohrW_nonempty fun γ hγ => by have := hρ γ hγ; positivity).card_pos
  have hJR : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  have hK : a J ≤ (81 : ℝ) ^ Γ.card * a 0 := by
    simp only [a]
    rw [div_self hJR, Nat.cast_zero, zero_div, add_zero]
    have e1 : (fun γ => (1 + 1) * ρ γ) = fun γ => 2 * ρ γ := by funext γ; ring
    have e2 : (fun γ => (1 : ℝ) * ρ γ) = ρ := by funext γ; ring
    rw [e1, e2]
    exact_mod_cast card_bohrW_two_mul_le Γ hρ
  obtain ⟨j, hj, h⟩ := exists_ratio_le a hJ hpos hK
  exact ⟨j, hj, h⟩

end Erdos142Lean.Bohr
