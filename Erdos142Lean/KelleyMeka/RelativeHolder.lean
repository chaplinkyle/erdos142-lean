/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.HolderLifting
import Erdos142Lean.KelleyMeka.Holder
import Erdos142Lean.Bohr.Basic

/-!
# Kelley–Meka, step 1 relative to a Bohr set

The relative form of `Erdos142Lean.KelleyMeka.holder_balancedAutocorr`. Let `A ⊆ B = B(Γ, ρ)` be
3-AP-free with `α = |A|/|B|`, let `A' ⊆ A ∩ B(Γ, σ)`, and put `F = 1_A - α 1_B`,
`B' = B(Γ, σ')`. Assume `|B(Γ, ρ + 2σ)| ≤ (1 + κ)|B|` and `|B(Γ, σ' + 2σ)| ≤ (1 + κ')|B'|`.

* The only 3-APs `a + c = 2b` with `b ∈ A'` are trivial, so `∑_{c ∈ 2·A'} (1_A ∗ 1_A)(c) = |A'|`.
* By regularity, `(1_A ∗ 1_B)(c) ≥ |A| - κ|B|` and `(1_B ∗ 1_B)(c) ≤ |B|` for `c ∈ 2·A'`, so
  `∑_{c ∈ 2·A'} (F ∗ F)(c) ≤ -|A'| E` with `E = α|A| - 1 - 2ακ|B|`.
* `(1_{B'} ∘ 1_{B'})(c) ≥ (1 - κ')|B'|` on `2·A'`, and the Hölder lifting
  (`Erdos142Lean.KelleyMeka.relative_holder_lift`) gives (`relative_threeAP_holder`)
  `(1 - κ')|B'| (|A'| E)^(2m+2) ≤ |A'|^(2m+1) ∑ₓ (1_{B'} ∘ 1_{B'})(x) (F ∘ F)(x)^(2m+2)`.

Normalised (`relative_balancedAutocorr_pow_ge`): if `κ ≤ α/8`, `κ' ≤ 1/2` and `α|A| ≥ 4`, then
`∑ₓ ν(x) f(x)^(2m+2) ≥ |B'||A'|/2^(2m+3)` for `ν = 1_{B'} ∘ 1_{B'}` (total mass `|B'|²`) and
`f = (|B|/|A|²)(F ∘ F)`; that is,
`‖f‖_{L^(2m+2)(ν/|B'|²)} ≥ (|A'|/|B'|)^(1/(2m+2)) / 2^(1+1/(2m+2))`,
which is `≥ 1/8` once `2m + 2 ≥ log₂(|B'|/|A'|)`.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Fourier Erdos142Lean.Bohr

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [AddCommGroup G] in
/-- If `S ⊆ D ⊆ D⁺` and an injective `g` maps `D` into `D⁺`, then
`#{y ∈ S | g y ∈ D} ≥ |S| - (|D⁺| - |D|)`. -/
lemma card_filter_map_mem_ge (S D Dp : Finset G) (g : G → G) (hg : Function.Injective g)
    (hSD : S ⊆ D) (hDDp : D ⊆ Dp) (hmap : ∀ y ∈ D, g y ∈ Dp) :
    (S.card : ℝ) - ((Dp.card : ℝ) - D.card) ≤ ((S.filter fun y => g y ∈ D).card : ℝ) := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun y => g y ∈ D)
  have hbad : (S.filter fun y => ¬ g y ∈ D).card ≤ (Dp \ D).card := by
    rw [← Finset.card_image_of_injective _ hg]
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hyS, hyD⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_sdiff.2 ⟨hmap y (hSD hyS), hyD⟩
  rw [Finset.card_sdiff_of_subset hDDp] at hbad
  have h1 : ((S.filter fun y => ¬ g y ∈ D).card : ℝ) ≤ (Dp.card : ℝ) - D.card := by
    have := Finset.card_le_card hDDp
    rw [← Nat.cast_sub this]; exact_mod_cast hbad
  have h2 : ((S.filter fun y => g y ∈ D).card : ℝ) +
      ((S.filter fun y => ¬ g y ∈ D).card : ℝ) = S.card := by exact_mod_cast hsplit
  linarith

omit [AddCommGroup G] in
/-- `∑_y 1_S(y) 1_D(g y) = #{y ∈ S | g y ∈ D}`. -/
lemma sum_indR_mul_indR (S D : Finset G) (g : G → G) :
    ∑ y, indR S y * indR D (g y) = ((S.filter fun y => g y ∈ D).card : ℝ) := by
  simp only [indR, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_boole]

omit [DecidableEq G] in
/-- `(a - α b) ∗ (a - α b) = a ∗ a - 2α (a ∗ b) + α² (b ∗ b)`. -/
lemma convR_sub_smul (a b : G → ℝ) (α : ℝ) (c : G) :
    convR (fun x => a x - α * b x) c =
      convR a c - 2 * α * ∑ y, a y * b (c - y) + α ^ 2 * convR b c := by
  have hsym : ∑ y, b y * a (c - y) = ∑ y, a y * b (c - y) :=
    Fintype.sum_equiv (Equiv.subLeft c) _ _ fun y => by
      simp only [Equiv.subLeft_apply, sub_sub_cancel]; ring
  simp only [convR]
  have : ∀ y, (a y - α * b y) * (a (c - y) - α * b (c - y)) =
      a y * a (c - y) - α * (a y * b (c - y)) - α * (b y * a (c - y)) +
        α ^ 2 * (b y * b (c - y)) := fun y => by ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsym]
  ring

/-- **Relative Hölder step for 3-AP-free sets.** See the module docstring. -/
theorem relative_threeAP_holder (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ σ' κ κ' : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ) (hA'A : A' ⊆ A)
    (hA'σ : A' ⊆ bohr Γ σ)
    (hreg : ((bohr Γ (ρ + 2 * σ)).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card)
    (hreg' : ((bohr Γ (σ' + 2 * σ)).card : ℝ) ≤ (1 + κ') * (bohr Γ σ').card) (m : ℕ)
    (hpos : 0 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card - 1 -
      2 * ((A.card : ℝ) / (bohr Γ ρ).card) * κ * (bohr Γ ρ).card) :
    (1 - κ') * (bohr Γ σ').card * ((A'.card : ℝ) * ((A.card : ℝ) / (bohr Γ ρ).card * A.card -
        1 - 2 * ((A.card : ℝ) / (bohr Γ ρ).card) * κ * (bohr Γ ρ).card)) ^ (2 * m + 2) ≤
      (A'.card : ℝ) ^ (2 * m + 1) * ∑ x, autocorrR (indR (bohr Γ σ')) x *
        autocorrR (fun y => indR A y - (A.card : ℝ) / (bohr Γ ρ).card * indR (bohr Γ ρ) y) x ^
          (2 * m + 2) := by
  set B := bohr Γ ρ with hB
  set B' := bohr Γ σ' with hB'
  set α : ℝ := (A.card : ℝ) / B.card with hα
  set F : G → ℝ := fun y => indR A y - α * indR B y with hF
  set E := α * A.card - 1 - 2 * α * κ * B.card with hE
  set C := A'.image fun x => x + x with hC
  have hCcard : C.card = A'.card := Finset.card_image_of_injective _ hinj
  have hB0 : (0 : ℝ) < B.card := Nat.cast_pos.2 (bohr_nonempty Γ hρ).card_pos
  have hα0 : 0 ≤ α := by positivity
  have hCσ : ∀ c ∈ C, c ∈ bohr Γ (2 * σ) := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
    rw [two_mul]; exact add_mem_bohr (hA'σ hb) (hA'σ hb)
  -- the 3-AP count
  have h3 : ∑ c ∈ C, convR (indR A) c = A'.card := by
    rw [hC, Finset.sum_image fun x _ y _ h => hinj h]
    rw [Finset.sum_congr rfl fun b hb => convR_indR_double A hA (hA'A hb)]
    simp
  -- regularity estimates
  have hX : ∀ c ∈ C, (A.card : ℝ) - κ * B.card ≤ ∑ y, indR A y * indR B (c - y) := by
    intro c hc
    rw [sum_indR_mul_indR]
    have h := card_filter_map_mem_ge A B (bohr Γ (ρ + 2 * σ)) (fun y => c - y)
      (sub_right_injective) hAB (bohr_mono (by linarith)) fun y hy => by
        have := sub_mem_bohr (hCσ c hc) hy
        rwa [add_comm] at this
    have h0 := Finset.card_le_card (bohr_mono (Γ := Γ) (show ρ ≤ ρ + 2 * σ by linarith))
    linarith
  have hBB : ∀ c, convR (indR B) c ≤ B.card := by
    intro c
    rw [convR, sum_indR_mul_indR]
    exact_mod_cast Finset.card_filter_le _ _
  have hν : ∀ c ∈ C, (1 - κ') * B'.card ≤ autocorrR (indR B') c := by
    intro c hc
    rw [autocorrR, sum_indR_mul_indR]
    have h := card_filter_map_mem_ge B' B' (bohr Γ (σ' + 2 * σ)) (fun y => y + c)
      (add_left_injective c) subset_rfl (bohr_mono (by linarith)) fun y hy =>
        add_mem_bohr hy (hCσ c hc)
    linarith
  -- the balanced sum
  have hsum : ∑ c ∈ C, convR F c ≤ -(A'.card * E) := by
    have hexp : ∑ c ∈ C, convR F c = ∑ c ∈ C, convR (indR A) c -
        2 * α * ∑ c ∈ C, ∑ y, indR A y * indR B (c - y) + α ^ 2 * ∑ c ∈ C, convR (indR B) c := by
      rw [hF]
      simp_rw [convR_sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hXs : (C.card : ℝ) * ((A.card : ℝ) - κ * B.card) ≤
        ∑ c ∈ C, ∑ y, indR A y * indR B (c - y) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hX
    have hBs : ∑ c ∈ C, convR (indR B) c ≤ C.card * B.card := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun c _ => hBB c
    have hαB : α * B.card = A.card := by rw [hα]; field_simp
    rw [hexp, h3]
    rw [hCcard] at hXs hBs
    have e1 : α ^ 2 * ((A'.card : ℝ) * B.card) = α * A.card * A'.card := by
      rw [← hαB]; ring
    have e2 := mul_le_mul_of_nonneg_left hXs (by positivity : (0 : ℝ) ≤ 2 * α)
    have e3 := mul_le_mul_of_nonneg_left hBs (by positivity : (0 : ℝ) ≤ α ^ 2)
    rw [hE]
    nlinarith
  have habs : (A'.card : ℝ) * E ≤ |∑ c ∈ C, convR F c| := by
    rw [abs_of_nonpos (by nlinarith [mul_nonneg (Nat.cast_nonneg A'.card) hpos])]
    linarith
  have hlift := relative_holder_lift (indR B') F
    (fun x => by unfold indR; split_ifs <;> norm_num) C hν m
  rw [hCcard] at hlift
  have hW : 0 ≤ ∑ x, autocorrR (indR B') x * autocorrR F x ^ (2 * m + 2) :=
    sum_autocorrR_mul_pow_nonneg F _ _
  rcases le_or_gt ((1 - κ') * B'.card) 0 with hτ | hτ
  · have : 0 ≤ ((A'.card : ℝ) * E) ^ (2 * m + 2) := by positivity
    have : 0 ≤ (A'.card : ℝ) ^ (2 * m + 1) *
        ∑ x, autocorrR (indR B') x * autocorrR F x ^ (2 * m + 2) := by positivity
    nlinarith
  calc (1 - κ') * B'.card * ((A'.card : ℝ) * E) ^ (2 * m + 2)
      ≤ (1 - κ') * B'.card * |∑ c ∈ C, convR F c| ^ (2 * m + 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) habs _) hτ.le
    _ ≤ _ := hlift


/-- **Relative large balanced moment.** See the module docstring. -/
theorem relative_balancedAutocorr_pow_ge (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ σ' κ κ' : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ) (hA'A : A' ⊆ A)
    (hA'σ : A' ⊆ bohr Γ σ)
    (hreg : ((bohr Γ (ρ + 2 * σ)).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card)
    (hreg' : ((bohr Γ (σ' + 2 * σ)).card : ℝ) ≤ (1 + κ') * (bohr Γ σ').card) (m : ℕ)
    (hκ : κ ≤ (A.card : ℝ) / (bohr Γ ρ).card / 8) (hκ' : κ' ≤ 1 / 2)
    (hdense : 4 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card) (hA' : A'.Nonempty) :
    (bohr Γ σ').card * A'.card / 2 ^ (2 * m + 3) ≤
      ∑ x, autocorrR (indR (bohr Γ σ')) x *
        ((bohr Γ ρ).card / (A.card : ℝ) ^ 2 * autocorrR (fun y => indR A y -
          (A.card : ℝ) / (bohr Γ ρ).card * indR (bohr Γ ρ) y) x) ^ (2 * m + 2) := by
  set B := bohr Γ ρ with hB
  set B' := bohr Γ σ' with hB'
  set α : ℝ := (A.card : ℝ) / B.card with hα
  set F : G → ℝ := fun y => indR A y - α * indR B y with hF
  set W := ∑ x, autocorrR (indR B') x * autocorrR F x ^ (2 * m + 2) with hW
  have hB0 : (0 : ℝ) < B.card := Nat.cast_pos.2 (bohr_nonempty Γ hρ).card_pos
  have hA0 : (0 : ℝ) < A.card := by
    rcases (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card).lt_or_eq with h | h
    · exact h
    · rw [← h] at hdense; simp at hdense; linarith
  have hα0 : 0 < α := by positivity
  have hA'0 : (0 : ℝ) < A'.card := Nat.cast_pos.2 hA'.card_pos
  have hαB : α * B.card = A.card := by rw [hα]; field_simp
  set E := α * A.card - 1 - 2 * α * κ * B.card with hE
  have hEge : α * A.card / 2 ≤ E := by
    have : 2 * α * κ * B.card ≤ α * A.card / 4 := by
      have h1 : κ * B.card ≤ A.card / 8 := by
        have := mul_le_mul_of_nonneg_right hκ hB0.le
        have e : α / 8 * B.card = A.card / 8 := by rw [← hαB]; ring
        linarith
      nlinarith
    rw [hE]; nlinarith
  have hthm := relative_threeAP_holder hinj Γ hρ hσ A A' hA hAB hA'A hA'σ hreg hreg' m
    (by linarith [hEge, show 0 < α * A.card from by positivity])
  rw [← hE, ← hW] at hthm
  set K := 2 * m + 2 with hK
  have hB'0 : (0 : ℝ) ≤ B'.card := Nat.cast_nonneg _
  have hc : (B.card : ℝ) / (A.card : ℝ) ^ 2 = 1 / (α * A.card) := by
    rw [hα]; field_simp
  have hrw : ∑ x, autocorrR (indR B') x * (B.card / (A.card : ℝ) ^ 2 * autocorrR F x) ^ K =
      (1 / (α * A.card)) ^ K * W := by
    rw [hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hc, mul_pow]; ring
  rw [hrw]
  have hαA : 0 < α * A.card := by positivity
  -- from `hthm`: `(1/2)|B'| (|A'| α|A|/2)^K ≤ |A'|^(K-1) W`
  have h1 : (1 / 2) * B'.card * ((A'.card : ℝ) * (α * A.card / 2)) ^ K ≤
      (A'.card : ℝ) ^ (2 * m + 1) * W := by
    refine le_trans ?_ hthm
    have hE0 : 0 ≤ α * A.card / 2 := by positivity
    have := pow_le_pow_left₀ (mul_nonneg hA'0.le hE0) (mul_le_mul_of_nonneg_left hEge hA'0.le) K
    have h2 : (1 / 2 : ℝ) * B'.card ≤ (1 - κ') * B'.card :=
      mul_le_mul_of_nonneg_right (by linarith) hB'0
    calc (1 / 2) * B'.card * ((A'.card : ℝ) * (α * A.card / 2)) ^ K
        ≤ (1 - κ') * B'.card * ((A'.card : ℝ) * (α * A.card / 2)) ^ K :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by nlinarith)
  have h3 : ((A'.card : ℝ) * (α * A.card / 2)) ^ K =
      (A'.card : ℝ) ^ (2 * m + 1) * A'.card * ((α * A.card) ^ K / 2 ^ K) := by
    rw [mul_pow, div_pow, hK, pow_succ]
  rw [h3] at h1
  have hp1 : (0 : ℝ) < (A'.card : ℝ) ^ (2 * m + 1) := by positivity
  have h4 : (1 / 2) * B'.card * (A'.card * ((α * A.card) ^ K / 2 ^ K)) ≤ W := by
    have : (A'.card : ℝ) ^ (2 * m + 1) * ((1 / 2) * B'.card * (A'.card *
        ((α * A.card) ^ K / 2 ^ K))) ≤ (A'.card : ℝ) ^ (2 * m + 1) * W := by
      linarith [h1]
    exact le_of_mul_le_mul_left this hp1
  have h2K : (2 : ℝ) ^ (2 * m + 3) = 2 * 2 ^ K := by rw [hK, pow_succ]; ring
  rw [h2K]
  calc (B'.card : ℝ) * A'.card / (2 * 2 ^ K)
      = (1 / (α * A.card)) ^ K * ((1 / 2) * B'.card * (A'.card *
          ((α * A.card) ^ K / 2 ^ K))) := by
        rw [one_div_pow]
        field_simp
    _ ≤ (1 / (α * A.card)) ^ K * W := mul_le_mul_of_nonneg_left h4 (by positivity)

end Erdos142Lean.KelleyMeka
