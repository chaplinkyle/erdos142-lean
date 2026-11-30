/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.RelativeSiftStep

/-!
# Kelley–Meka steps 1–3 with a deficit hypothesis

The relative steps of `TwoScaleLifting`, `RelativeStep2` and `RelativeSiftStep` use the
regularity of `B = B(Γ, ρ)` only through `|A ∩ (B - x)| ≥ |A| - κ|B|` for small `x`. Here that
bound is a hypothesis `|A ∩ (B - x)| ≥ |A| - δ`, so that `δ` may be relative to `|A|`
(as in Raghavan's radius control, arXiv:2603.27045, where an `L^∞` bound on the density of `A`
in translates of a smaller Bohr set gives `δ = O(κ|A|)`).
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Fourier Erdos142Lean.Bohr

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Relative 3-AP count with a deficit hypothesis: for a 3-AP-free `A ⊆ B` with
`|A ∩ (B - x)| ≥ |A| - δ` for small `x`, the balanced
function `F = 1_A - α 1_B` has `|Σ_{c ∈ 2·A'} (F ∗ F)(c)| ≥ |A'| · E`. -/
theorem relative_count_abs_ge_d (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ δ : ℝ} (hρ : 0 ≤ ρ) (_hσ : 0 ≤ σ)
    (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (_hAB : A ⊆ bohr Γ ρ) (hA'A : A' ⊆ A)
    (hA'σ : A' ⊆ bohr Γ σ)
    (hdef : ∀ x ∈ bohr Γ (2 * σ),
      (A.card : ℝ) - δ ≤ ∑ y, indR A y * indR (bohr Γ ρ) (y + x))
    (hpos : 0 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card - 1 -
      2 * ((A.card : ℝ) / (bohr Γ ρ).card) * δ) :
    (A'.card : ℝ) * ((A.card : ℝ) / (bohr Γ ρ).card * A.card - 1 -
        2 * ((A.card : ℝ) / (bohr Γ ρ).card) * δ) ≤
      |∑ c ∈ A'.image (fun x => x + x), convR (fun y => indR A y -
        (A.card : ℝ) / (bohr Γ ρ).card * indR (bohr Γ ρ) y) c| := by
  set B := bohr Γ ρ with hB
  set α : ℝ := (A.card : ℝ) / B.card with hα
  set F : G → ℝ := fun y => indR A y - α * indR B y with hF
  set E := α * A.card - 1 - 2 * α * δ with hE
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
  have hX : ∀ c ∈ C, (A.card : ℝ) - δ ≤ ∑ y, indR A y * indR B (c - y) := by
    intro c hc
    refine (hdef (-c) (neg_mem_bohr (hCσ c hc))).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    have e : y + -c = -(c - y) := by abel
    unfold indR
    rw [e]
    by_cases h : c - y ∈ B
    · rw [if_pos h, if_pos (neg_mem_bohr h)]
    · rw [if_neg h, if_neg fun h' => h (by simpa using neg_mem_bohr h')]
  have hBB : ∀ c, convR (indR B) c ≤ B.card := by
    intro c
    rw [convR, sum_indR_mul_indR]
    exact_mod_cast Finset.card_filter_le _ _
  -- the balanced sum
  have hsum : ∑ c ∈ C, convR F c ≤ -(A'.card * E) := by
    have hexp : ∑ c ∈ C, convR F c = ∑ c ∈ C, convR (indR A) c -
        2 * α * ∑ c ∈ C, ∑ y, indR A y * indR B (c - y) + α ^ 2 * ∑ c ∈ C, convR (indR B) c := by
      rw [hF]
      simp_rw [convR_sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hXs : (C.card : ℝ) * ((A.card : ℝ) - δ) ≤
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
  exact habs

/-- **Two-scale relative Hölder step.** If `D₂ + 2·A' ⊆ D₁`, the 3-AP deficit of `A` lifts
to the product of the `1_{D₁}∘1_{D₁}`- and `1_{D₂}∘1_{D₂}`-weighted moments of `F ∘ F`. -/
theorem relative_threeAP_holder₂_d (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ δ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ) (hA'A : A' ⊆ A)
    (hA'σ : A' ⊆ bohr Γ σ)
    (hdef : ∀ x ∈ bohr Γ (2 * σ),
      (A.card : ℝ) - δ ≤ ∑ y, indR A y * indR (bohr Γ ρ) (y + x))
    (hpos : 0 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card - 1 -
      2 * ((A.card : ℝ) / (bohr Γ ρ).card) * δ)
    (D₁ D₂ : Finset G) (hD : ∀ b ∈ A', ∀ y ∈ D₂, y + (b + b) ∈ D₁) (m : ℕ) :
    ((D₂.card : ℝ) * ((A'.card : ℝ) * ((A.card : ℝ) / (bohr Γ ρ).card * A.card - 1 -
        2 * ((A.card : ℝ) / (bohr Γ ρ).card) * δ)) ^ (2 * m + 2)) ^ 2 ≤
      ((A'.card : ℝ) ^ (2 * m + 1)) ^ 2 *
        ((∑ x, autocorrR (indR D₁) x * autocorrR (fun y => indR A y -
            (A.card : ℝ) / (bohr Γ ρ).card * indR (bohr Γ ρ) y) x ^ (2 * m + 2)) *
          ∑ x, autocorrR (indR D₂) x * autocorrR (fun y => indR A y -
            (A.card : ℝ) / (bohr Γ ρ).card * indR (bohr Γ ρ) y) x ^ (2 * m + 2)) := by
  have habs := relative_count_abs_ge_d hinj Γ hρ hσ A A' hA hAB hA'A hA'σ hdef hpos
  set F : G → ℝ := fun y => indR A y - (A.card : ℝ) / (bohr Γ ρ).card * indR (bohr Γ ρ) y
    with hF
  set E := (A.card : ℝ) / (bohr Γ ρ).card * A.card - 1 -
    2 * ((A.card : ℝ) / (bohr Γ ρ).card) * δ with hE
  set C := A'.image fun x => x + x with hC
  have hCcard : C.card = A'.card := Finset.card_image_of_injective _ hinj
  set K := 2 * m + 2 with hK
  have hev : Even K := ⟨m + 1, by rw [hK]; ring⟩
  set X : G → ℝ := fun c => ∑ y, indR D₂ y * indR D₁ (y + c) with hX
  have hX0 : ∀ c, 0 ≤ X c := fun c => Finset.sum_nonneg fun y _ => by
    unfold indR; split_ifs <;> norm_num
  have hXC : ∀ c ∈ C, (D₂.card : ℝ) = X c := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
    simp only [hX]
    rw [sum_indR_mul_indR, Finset.filter_true_of_mem fun y hy => hD b hb y hy]
  have h1 : |∑ c ∈ C, convR F c| ^ K ≤ (C.card : ℝ) ^ (2 * m + 1) * ∑ c ∈ C, |convR F c| ^ K :=
    calc |∑ c ∈ C, convR F c| ^ K ≤ (∑ c ∈ C, |convR F c|) ^ K :=
          pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) _
      _ ≤ _ := pow_sum_le_card_mul_sum_pow (fun _ _ => abs_nonneg _) _
  have h2 : (D₂.card : ℝ) * ∑ c ∈ C, |convR F c| ^ K ≤ ∑ c, X c * convR F c ^ K := by
    rw [Finset.mul_sum]
    calc ∑ c ∈ C, (D₂.card : ℝ) * |convR F c| ^ K = ∑ c ∈ C, X c * convR F c ^ K :=
          Finset.sum_congr rfl fun c hc => by rw [hXC c hc, hev.pow_abs]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ =>
          mul_nonneg (hX0 c) (hev.pow_nonneg _)
  have h3 := sq_sum_cross_mul_convR_pow_le (indR D₁) (indR D₂) F K
  have hS0 : 0 ≤ ∑ c, X c * convR F c ^ K := Finset.sum_nonneg fun c _ =>
    mul_nonneg (hX0 c) (hev.pow_nonneg _)
  have hE0 : 0 ≤ (A'.card : ℝ) * E := mul_nonneg (Nat.cast_nonneg _) hpos
  have h4 : (D₂.card : ℝ) * ((A'.card : ℝ) * E) ^ K ≤
      (A'.card : ℝ) ^ (2 * m + 1) * ∑ c, X c * convR F c ^ K := by
    rw [hCcard] at h1
    calc (D₂.card : ℝ) * ((A'.card : ℝ) * E) ^ K
        ≤ (D₂.card : ℝ) * |∑ c ∈ C, convR F c| ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE0 habs _) (Nat.cast_nonneg _)
      _ ≤ (D₂.card : ℝ) * ((A'.card : ℝ) ^ (2 * m + 1) * ∑ c ∈ C, |convR F c| ^ K) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (A'.card : ℝ) ^ (2 * m + 1) * ((D₂.card : ℝ) * ∑ c ∈ C, |convR F c| ^ K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc ((D₂.card : ℝ) * ((A'.card : ℝ) * E) ^ K) ^ 2
      ≤ ((A'.card : ℝ) ^ (2 * m + 1) * ∑ c, X c * convR F c ^ K) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h4 2
    _ = ((A'.card : ℝ) ^ (2 * m + 1)) ^ 2 * (∑ c, X c * convR F c ^ K) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Normalised two-scale step.** Under the density hypotheses, one of the two weighted
normalised moments is large: `≥ |D₁|·|A'|/2^K` for `D₁`, or `≥ |D₂|²|A'|/(|D₁| 2^K)`
for `D₂`, where `K = 2m + 2`. The loss is `|A'|/|D₁|`, not exponential in rank. -/
theorem relative_balancedAutocorr_pow_ge₂_d (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ δ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ) (hA'A : A' ⊆ A)
    (hA'σ : A' ⊆ bohr Γ σ)
    (hdef : ∀ x ∈ bohr Γ (2 * σ),
      (A.card : ℝ) - δ ≤ ∑ y, indR A y * indR (bohr Γ ρ) (y + x))
    (hδ : δ ≤ (A.card : ℝ) / 8)
    (hdense : 4 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card) (hA' : A'.Nonempty)
    (D₁ D₂ : Finset G) (hD₁ : D₁.Nonempty) (hD₂ : D₂.Nonempty)
    (hD : ∀ b ∈ A', ∀ y ∈ D₂, y + (b + b) ∈ D₁) (m : ℕ) :
    (D₁.card : ℝ) * A'.card / 2 ^ (2 * m + 2) ≤
        ∑ x, autocorrR (indR D₁) x * ((bohr Γ ρ).card / (A.card : ℝ) ^ 2 *
          autocorrR (fun y => indR A y - (A.card : ℝ) / (bohr Γ ρ).card * indR (bohr Γ ρ) y) x) ^
            (2 * m + 2) ∨
      (D₂.card : ℝ) ^ 2 * A'.card / (D₁.card * 2 ^ (2 * m + 2)) ≤
        ∑ x, autocorrR (indR D₂) x * ((bohr Γ ρ).card / (A.card : ℝ) ^ 2 *
          autocorrR (fun y => indR A y - (A.card : ℝ) / (bohr Γ ρ).card * indR (bohr Γ ρ) y) x) ^
            (2 * m + 2) := by
  set B := bohr Γ ρ with hB
  set α : ℝ := (A.card : ℝ) / B.card with hα
  set F : G → ℝ := fun y => indR A y - α * indR B y with hF
  set K := 2 * m + 2 with hK
  have hB0 : (0 : ℝ) < B.card := Nat.cast_pos.2 (bohr_nonempty Γ hρ).card_pos
  have hA0 : (0 : ℝ) < A.card := by
    rcases (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card).lt_or_eq with h | h
    · exact h
    · rw [← h] at hdense; simp at hdense; linarith
  have hα0 : 0 < α := by positivity
  have hαB : α * B.card = A.card := by rw [hα]; field_simp
  set t := α * A.card with ht
  have ht0 : 0 < t := by positivity
  set E := α * A.card - 1 - 2 * α * δ with hE
  have hEge : t / 2 ≤ E := by
    have : 2 * α * δ ≤ α * A.card / 4 := by nlinarith
    rw [hE]; nlinarith
  have hthm := relative_threeAP_holder₂_d hinj Γ hρ hσ A A' hA hAB hA'A hA'σ hdef
    (by linarith) D₁ D₂ hD m
  rw [← hE] at hthm
  set W₁ := ∑ x, autocorrR (indR D₁) x * autocorrR F x ^ K with hW₁
  set W₂ := ∑ x, autocorrR (indR D₂) x * autocorrR F x ^ K with hW₂
  have hc : (B.card : ℝ) / (A.card : ℝ) ^ 2 = 1 / t := by rw [ht, hα]; field_simp
  have hM : ∀ D : Finset G, ∑ x, autocorrR (indR D) x * (B.card / (A.card : ℝ) ^ 2 *
      autocorrR F x) ^ K = (1 / t) ^ K * ∑ x, autocorrR (indR D) x * autocorrR F x ^ K := by
    intro D
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hc, mul_pow]; ring
  rw [hM D₁, hM D₂, ← hW₁, ← hW₂]
  set M₁ := (1 / t) ^ K * W₁ with hM₁
  set M₂ := (1 / t) ^ K * W₂ with hM₂
  have hWM₁ : W₁ = t ^ K * M₁ := by
    rw [hM₁, ← mul_assoc, ← mul_pow, mul_one_div_cancel ht0.ne', one_pow, one_mul]
  have hWM₂ : W₂ = t ^ K * M₂ := by
    rw [hM₂, ← mul_assoc, ← mul_pow, mul_one_div_cancel ht0.ne', one_pow, one_mul]
  have hW₁0 : 0 ≤ W₁ := sum_autocorrR_mul_pow_nonneg F _ _
  have hW₂0 : 0 ≤ W₂ := sum_autocorrR_mul_pow_nonneg F _ _
  clear_value M₁ M₂ W₁ W₂ E t K F α B
  subst hK
  have hM₁0 : 0 ≤ M₁ := by rw [hM₁]; exact mul_nonneg (pow_nonneg (by positivity) _) hW₁0
  have hM₂0 : 0 ≤ M₂ := by rw [hM₂]; exact mul_nonneg (pow_nonneg (by positivity) _) hW₂0
  have ha0 : (0 : ℝ) < A'.card := Nat.cast_pos.2 hA'.card_pos
  have hd₁0 : (0 : ℝ) < D₁.card := Nat.cast_pos.2 hD₁.card_pos
  have hd₂0 : (0 : ℝ) < D₂.card := Nat.cast_pos.2 hD₂.card_pos
  have hlow : ((D₂.card : ℝ) * ((A'.card : ℝ) * (t / 2)) ^ (2 * m + 2)) ^ 2 ≤
      ((D₂.card : ℝ) * ((A'.card : ℝ) * E) ^ (2 * m + 2)) ^ 2 := by
    have hat : 0 ≤ (A'.card : ℝ) * (t / 2) := mul_nonneg ha0.le (by linarith)
    refine pow_le_pow_left₀ (mul_nonneg hd₂0.le (pow_nonneg hat _)) ?_ 2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hat
      (mul_le_mul_of_nonneg_left hEge ha0.le) _) hd₂0.le
  have hkey := hlow.trans hthm
  rw [hWM₁, hWM₂] at hkey
  have hP : 0 < ((A'.card : ℝ) ^ (2 * m + 1)) ^ 2 * (t ^ (2 * m + 2)) ^ 2 :=
    mul_pos (pow_pos (pow_pos ha0 _) _) (pow_pos (pow_pos ht0 _) _)
  have hprod : (D₂.card : ℝ) ^ 2 * (A'.card : ℝ) ^ 2 / (2 ^ (2 * m + 2)) ^ 2 ≤ M₁ * M₂ := by
    have e1 : ((D₂.card : ℝ) * ((A'.card : ℝ) * (t / 2)) ^ (2 * m + 2)) ^ 2 =
        ((A'.card : ℝ) ^ (2 * m + 1)) ^ 2 * (t ^ (2 * m + 2)) ^ 2 *
          ((D₂.card : ℝ) ^ 2 * (A'.card : ℝ) ^ 2 / (2 ^ (2 * m + 2)) ^ 2) := by
      clear * -
      simp only [div_pow, mul_pow]
      field_simp
      ring
    have e2 : ((A'.card : ℝ) ^ (2 * m + 1)) ^ 2 * (t ^ (2 * m + 2) * M₁ * (t ^ (2 * m + 2) * M₂)) =
        ((A'.card : ℝ) ^ (2 * m + 1)) ^ 2 * (t ^ (2 * m + 2)) ^ 2 * (M₁ * M₂) := by ring
    rw [e1, e2] at hkey
    exact le_of_mul_le_mul_left hkey hP
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 : M₁ * M₂ < (D₁.card : ℝ) * (A'.card : ℝ) / 2 ^ (2 * m + 2) *
      ((D₂.card : ℝ) ^ 2 * (A'.card : ℝ) / ((D₁.card : ℝ) * 2 ^ (2 * m + 2))) :=
    mul_lt_mul'' h1 h2 hM₁0 hM₂0
  have e3 : (D₁.card : ℝ) * (A'.card : ℝ) / 2 ^ (2 * m + 2) *
      ((D₂.card : ℝ) ^ 2 * (A'.card : ℝ) / ((D₁.card : ℝ) * 2 ^ (2 * m + 2))) =
        (D₂.card : ℝ) ^ 2 * (A'.card : ℝ) ^ 2 / (2 ^ (2 * m + 2)) ^ 2 := by
    clear * - hd₁0
    field_simp
  linarith

/-- **Relative step 2 and level-set preparation.** Let `A ⊆ B = B(Γ, ρ)` with
`α = |A|/|B|`, `c = |B|/|A|²`, `F = 1_A - α1_B`, `B` regular to scale `τ` with `2κ/α ≤ ε/8`,
and `ν = l ∘ l` (`l ≥ 0`) supported in `B(Γ, τ)`. If `∑ν|c(F ∘ F)|^K ≥ (∑ν)ε^K` and the
unbalancing parameters hold, then with `Z = c(1_A ∘ 1_A)` and `T = {Z ≤ 1 + ε/8}`:
`∑νZ^p ≥ (∑ν)((1 + ε/4)^p - (1 + ε/8)^p)` and `∑ν 1_T (1_A ∘ 1_A)^p ≤ ηₛ∑ν(1_A ∘ 1_A)^p`,
which is the input of `exists_relSift`. -/
theorem relative_unbalance_sift_d (Γ : Finset (AddChar G ℂ)) {ρ τ δ ε α c : ℝ} (_hτ : 0 ≤ τ)
    (hε : 0 < ε) (A : Finset G) (hA : A.Nonempty) (hAB : A ⊆ bohr Γ ρ)
    (hα : α = (A.card : ℝ) / (bohr Γ ρ).card) (hc : c = ((bohr Γ ρ).card : ℝ) / A.card ^ 2)
    (hdef : ∀ x ∈ bohr Γ (τ),
      (A.card : ℝ) - δ ≤ ∑ y, indR A y * indR (bohr Γ ρ) (y + x))
    (hη : 2 * δ / A.card ≤ ε / 8)
    (l : G → ℝ) (hl : ∀ x, 0 ≤ l x) (hsupp : ∀ x, autocorrR l x ≠ 0 → x ∈ bohr Γ τ)
    {K k p : ℕ} (hK : 1 ≤ K) (hKk : K ≤ k) (hk : Odd k) (hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4)
    (hW : 0 < ∑ x, autocorrR l x)
    (hmom : (∑ x, autocorrR l x) * ε ^ K ≤ ∑ x, autocorrR l x *
      |c * autocorrR (fun y => indR A y - α * indR (bohr Γ ρ) y) x| ^ K)
    (hkp : 2 * k ≤ p) (hp : 64 * ((1 + ε / 4) ^ (2 * k) + 1) * (1 + ε / 4) ^ p ≤
      (ε / 2) ^ (2 * k) * (1 + 3 * ε / 8) ^ p)
    {ηs : ℝ} (hηs : 0 ≤ ηs) (hpar : (1 + ε / 8) ^ p ≤ ηs * ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) :
    (∑ x, autocorrR l x) * ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p) ≤
        ∑ x, autocorrR l x * (c * autocorrR (indR A) x) ^ p ∧
      ∑ x, autocorrR l x * ((if x ∈ univ.filter (fun x => c * autocorrR (indR A) x ≤ 1 + ε / 8)
          then (1 : ℝ) else 0) * autocorrR (indR A) x ^ p) ≤
        ηs * ∑ x, autocorrR l x * autocorrR (indR A) x ^ p := by
  classical
  have hB0 : (0 : ℝ) < (bohr Γ ρ).card := by
    obtain ⟨a, ha⟩ := hA; exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, hAB ha⟩)
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  have hAleB : (A.card : ℝ) ≤ (bohr Γ ρ).card := by exact_mod_cast Finset.card_le_card hAB
  have hreg2 : ∀ x, autocorrR l x ≠ 0 →
      (A.card : ℝ) - δ ≤ ∑ y, indR A y * indR (bohr Γ ρ) (y + x) ∧
      (A.card : ℝ) - δ ≤ ∑ y, indR A y * indR (bohr Γ ρ) (y + -x) :=
    fun x hx => ⟨hdef x (hsupp x hx), hdef (-x) (neg_mem_bohr (hsupp x hx))⟩
  generalize hBdef : bohr Γ ρ = B at *
  have hc0 : 0 < c := by rw [hc]; positivity
  set ν : G → ℝ := autocorrR l with hν
  have hν0 : ∀ x, 0 ≤ ν x := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hl y) (hl _)
  set Z : G → ℝ := fun x => c * autocorrR (indR A) x with hZ
  set F : G → ℝ := fun y => indR A y - α * indR B y with hF
  have hid : ∀ x, c * autocorrR F x = Z x -
      (∑ y, indR A y * indR B (y + x) + ∑ y, indR A y * indR B (y + -x)) / A.card +
        autocorrR (indR B) x / B.card := by
    intro x
    rw [hF, autocorrR_sub_smul, sum_indR_swap A B x, hZ, hc, hα]
    field_simp
    ring
  have hAA := fun x => sum_indR_mul_indR_add_mem A A x
  have hBB := fun x => sum_indR_mul_indR_add_mem B B x
  have hAB1 := fun x => sum_indR_mul_indR_add_mem A B x
  have hZ0 : ∀ x, 0 ≤ Z x := fun x => mul_nonneg hc0.le (hAA x).1
  have hflow : ∀ x, -2 ≤ c * autocorrR F x := by
    intro x
    rw [hid]
    have h1 : (∑ y, indR A y * indR B (y + x) + ∑ y, indR A y * indR B (y + -x)) / A.card ≤ 2 :=
      by rw [div_le_iff₀ hA0]; linarith [(hAB1 x).2, (hAB1 (-x)).2]
    have h2 : 0 ≤ autocorrR (indR B) x / B.card := div_nonneg (hBB x).1 hB0.le
    linarith [hZ0 x]
  set η := 2 * δ / A.card with hηdef
  have hfsupp : ∀ x, ν x ≠ 0 → c * autocorrR F x ≤ Z x - 1 + η := by
    intro x hx
    obtain ⟨g1, g2⟩ := hreg2 x hx
    rw [hid]
    have h2 : autocorrR (indR B) x / B.card ≤ 1 := by
      rw [div_le_one hB0]; exact (hBB x).2
    have h1 : 2 - η ≤
        (∑ y, indR A y * indR B (y + x) + ∑ y, indR A y * indR B (y + -x)) / A.card := by
      rw [hηdef, le_div_iff₀ hA0]
      have : 2 * δ / A.card * A.card = 2 * δ := by field_simp
      nlinarith
    linarith
  set W := ∑ x, ν x with hWdef
  have hmom' : W * (ε / 2) ^ K ≤ ∑ x, ν x * |c / 2 * autocorrR F x| ^ K := by
    have e : ∀ x, ν x * |c / 2 * autocorrR F x| ^ K =
        ν x * |c * autocorrR F x| ^ K / 2 ^ K := fun x => by
      rw [show c / 2 * autocorrR F x = c * autocorrR F x / 2 by ring, abs_div, div_pow]
      simp
      ring
    simp_rw [e, ← Finset.sum_div, div_pow]
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    exact hmom
  have hp' : 64 * ((1 + ε / 2 / 2) ^ (2 * k) + 1) * (1 + ε / 2 / 2) ^ p ≤
      (ε / 2) ^ (2 * k) * (1 + 3 * (ε / 2) / 4) ^ p := by
    rw [show ε / 2 / 2 = ε / 4 by ring, show 3 * (ε / 2) / 4 = 3 * ε / 8 by ring]; exact hp
  have hunb := relative_unbalancing l F hl (c := c / 2) (ε := ε / 2)
    (by positivity) (by positivity) hK hKk hk hk4 hW
    (fun x => by linarith [hflow x]) hmom' hkp hp'
  rw [show ε / 2 / 2 = ε / 4 by ring] at hunb
  set θ := 1 + ε / 8 with hθ
  set T := univ.filter (fun x => c * autocorrR (indR A) x ≤ θ) with hT
  have hpt : ∀ x, ν x * (1 + c / 2 * autocorrR F x) ^ p ≤
      ν x * ((if x ∈ T then (1 : ℝ) else 0) * θ ^ p) +
        ν x * ((if x ∈ T then (0 : ℝ) else 1) * Z x ^ p) := by
    intro x
    by_cases hx : ν x = 0
    · simp [hx]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hν0 x)
    have hY0 : 0 ≤ 1 + c / 2 * autocorrR F x := by
      have := hflow x; linarith
    have hYle : 1 + c / 2 * autocorrR F x ≤ (Z x + 1 + η) / 2 := by
      have := hfsupp x hx; linarith
    by_cases hxT : x ∈ T
    · simp only [hxT, if_true, one_mul, zero_mul, add_zero]
      refine pow_le_pow_left₀ hY0 ?_ p
      have : Z x ≤ θ := (Finset.mem_filter.1 hxT).2
      linarith
    · simp only [hxT, if_false, zero_mul, one_mul, zero_add]
      refine pow_le_pow_left₀ hY0 ?_ p
      have : θ < Z x := by
        rw [hT, Finset.mem_filter] at hxT; push Not at hxT; exact hxT (Finset.mem_univ _)
      linarith
  have hsplit : W * (1 + ε / 4) ^ p ≤ W * θ ^ p +
      ∑ x, ν x * ((if x ∈ T then (0 : ℝ) else 1) * Z x ^ p) := by
    refine hunb.trans ((Finset.sum_le_sum fun x _ => hpt x).trans ?_)
    rw [Finset.sum_add_distrib]
    have h1 : ∑ x, ν x * ((if x ∈ T then (1 : ℝ) else 0) * θ ^ p) ≤ W * θ ^ p := by
      rw [hWdef, Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hν0 x)
      have : 0 ≤ θ ^ p := pow_nonneg (by positivity) _
      split_ifs <;> linarith
    linarith
  have hR : ∀ x, ν x * ((if x ∈ T then (0 : ℝ) else 1) * Z x ^ p) ≤ ν x * Z x ^ p := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ (hν0 x)
    have := pow_nonneg (hZ0 x) p
    split_ifs <;> linarith
  have hlowZ : W * ((1 + ε / 4) ^ p - θ ^ p) ≤ ∑ x, ν x * Z x ^ p := by
    have := Finset.sum_le_sum fun x (_ : x ∈ univ) => hR x
    linarith
  have hTZ : ∑ x, ν x * ((if x ∈ T then (1 : ℝ) else 0) * Z x ^ p) ≤ W * θ ^ p := by
    rw [hWdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hν0 x)
    by_cases hxT : x ∈ T
    · simp only [hxT, if_true, one_mul]
      exact pow_le_pow_left₀ (hZ0 x) (Finset.mem_filter.1 hxT).2 p
    · simp only [hxT, if_false, zero_mul]; exact pow_nonneg (by positivity) _
  have hZp : ∀ x, Z x ^ p = c ^ p * autocorrR (indR A) x ^ p := fun x => by rw [hZ, mul_pow]
  refine ⟨hlowZ, ?_⟩
  have hcp : 0 < c ^ p := pow_pos hc0 p
  refine le_of_mul_le_mul_left ?_ hcp
  have e1 : c ^ p * ∑ x, ν x * ((if x ∈ T then (1 : ℝ) else 0) * autocorrR (indR A) x ^ p) =
      ∑ x, ν x * ((if x ∈ T then (1 : ℝ) else 0) * Z x ^ p) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [hZp]; ring
  have e2 : c ^ p * (ηs * ∑ x, ν x * autocorrR (indR A) x ^ p) =
      ηs * ∑ x, ν x * Z x ^ p := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hZp]; ring
  rw [e1, e2]
  calc _ ≤ W * θ ^ p := hTZ
    _ ≤ ηs * (W * ((1 + ε / 4) ^ p - θ ^ p)) := by
        have := mul_le_mul_of_nonneg_left hpar hW.le; nlinarith
    _ ≤ ηs * ∑ x, ν x * Z x ^ p := mul_le_mul_of_nonneg_left hlowZ hηs

/-- **Relative steps 2–3 from a moment bound.** For a weight `1_D ∘ 1_D` with
`D ⊆ B(Γ, s₀)`, `2s₀ ≤ τ`, `B = B(Γ, ρ)` regular to scale `τ`, and
`∑(1_D ∘ 1_D)(c(F ∘ F))^K ≥ |D|²ε^K` (`K` even), some sifted set `A_s^D ⊆ D` has
`|A_s^D| > |D| α^p ((1 + ε/4)^p - (1 + ε/8)^p)/4` and fewer than `4ηₛ|A_s^D|²` pairs whose
difference lies in `T = {c(1_A ∘ 1_A) ≤ 1 + ε/8}`. -/
theorem relative_sift_of_moment_d (Γ : Finset (AddChar G ℂ)) {ρ τ s₀ δ ε α c : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) (A : Finset G) (hA : A.Nonempty) (hAB : A ⊆ bohr Γ ρ)
    (hα : α = (A.card : ℝ) / (bohr Γ ρ).card) (hc : c = ((bohr Γ ρ).card : ℝ) / A.card ^ 2)
    (hdef : ∀ x ∈ bohr Γ (τ),
      (A.card : ℝ) - δ ≤ ∑ y, indR A y * indR (bohr Γ ρ) (y + x))
    (hη : 2 * δ / A.card ≤ ε / 8)
    (D : Finset G) (hD : D ⊆ bohr Γ s₀) (hs₀ : s₀ + s₀ ≤ τ) (hDne : D.Nonempty)
    {K k p : ℕ} (hK : 1 ≤ K) (hKe : Even K) (hKk : K ≤ k) (hk : Odd k)
    (hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4)
    (hmom : (D.card : ℝ) ^ 2 * ε ^ K ≤ ∑ x, autocorrR (indR D) x *
      (c * autocorrR (fun y => indR A y - α * indR (bohr Γ ρ) y) x) ^ K)
    (hkp : 2 * k ≤ p) (hp : 64 * ((1 + ε / 4) ^ (2 * k) + 1) * (1 + ε / 4) ^ p ≤
      (ε / 2) ^ (2 * k) * (1 + 3 * ε / 8) ^ p)
    {ηs : ℝ} (hηs : 0 < ηs) (hpar : (1 + ε / 8) ^ p ≤ ηs * ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) :
    ∃ s : Fin p → G,
      (D.card : ℝ) * (α ^ p * ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) / 4 <
          (relSift A D s).card ∧
        ∑ a ∈ relSift A D s, ∑ b ∈ relSift A D s,
          (if b - a ∈ univ.filter (fun x => c * autocorrR (indR A) x ≤ 1 + ε / 8)
            then (1 : ℝ) else 0) < 4 * ηs * ((relSift A D s).card : ℝ) ^ 2 := by
  have hW : (0 : ℝ) < ∑ x, autocorrR (indR D) x := by
    rw [sum_autocorrR_indR]; exact pow_pos (Nat.cast_pos.2 hDne.card_pos) 2
  have hsupp : ∀ x, autocorrR (indR D) x ≠ 0 → x ∈ bohr Γ τ := fun x hx =>
    bohr_mono hs₀ (autocorrR_indR_ne_zero_mem Γ D hD hx)
  have hmom' : (∑ x, autocorrR (indR D) x) * ε ^ K ≤ ∑ x, autocorrR (indR D) x *
      |c * autocorrR (fun y => indR A y - α * indR (bohr Γ ρ) y) x| ^ K := by
    rw [sum_autocorrR_indR]; simp_rw [hKe.pow_abs]; exact hmom
  obtain ⟨h1, h2⟩ := relative_unbalance_sift_d Γ hτ hε A hA hAB hα hc hdef hη (indR D)
    (fun x => by unfold indR; split_ifs <;> norm_num) hsupp hK hKk hk hk4 hW hmom' hkp hp hηs.le
    hpar
  obtain ⟨s, hs1, hs2⟩ := exists_relSift A D _ p hηs hA hDne h2
  refine ⟨s, lt_of_le_of_lt ?_ hs1, hs2⟩
  have hB0 : (0 : ℝ) < (bohr Γ ρ).card := by
    obtain ⟨a, ha⟩ := hA; exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, hAB ha⟩)
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  have hD0 : (0 : ℝ) < D.card := Nat.cast_pos.2 hDne.card_pos
  have hc0 : 0 < c := by rw [hc]; positivity
  rw [sum_autocorrR_indR] at h1
  have e : ∑ x, autocorrR (indR D) x * (c * autocorrR (indR A) x) ^ p =
      c ^ p * ∑ x, autocorrR (indR D) x * autocorrR (indR A) x ^ p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [mul_pow]; ring
  rw [e] at h1
  set Q := ∑ x, autocorrR (indR D) x * autocorrR (indR A) x ^ p
  set R := (1 + ε / 4) ^ p - (1 + ε / 8) ^ p
  have hcA : c ^ p * (A.card : ℝ) ^ p * α ^ p = 1 := by
    rw [← mul_pow, ← mul_pow, hc, hα]; field_simp; simp
  rw [le_div_iff₀ (by positivity)]
  have : (D.card : ℝ) * (α ^ p * R) / 4 * (4 * (A.card : ℝ) ^ p * D.card) =
      (D.card : ℝ) ^ 2 * R * (α ^ p * (A.card : ℝ) ^ p) := by ring
  rw [this]
  have hαA : α ^ p * (A.card : ℝ) ^ p * c ^ p = 1 := by linarith [hcA]
  have hpos : 0 < α ^ p * (A.card : ℝ) ^ p := by
    by_contra h; push Not at h; nlinarith [pow_pos hc0 p]
  calc (D.card : ℝ) ^ 2 * R * (α ^ p * (A.card : ℝ) ^ p)
      ≤ c ^ p * Q * (α ^ p * (A.card : ℝ) ^ p) := mul_le_mul_of_nonneg_right h1 hpos.le
    _ = Q * (α ^ p * (A.card : ℝ) ^ p * c ^ p) := by ring
    _ = Q := by rw [hαA, mul_one]

/-- **Relative steps 1–3 (sifting relative to a Bohr set).** For a 3-AP-free `A ⊆ B(Γ, ρ)`
with `B(Γ, ρ)` regular to scale `4(σ' + σ)`, and `A' ⊆ A ∩ B(Γ, σ)`, there is a halved Bohr
set `D = B(Γ^{1/2}, ρ')`, `ρ' ∈ {σ', σ' + σ}`, and a shift vector `s` such that `A_s^D ⊆ D` has
relative density `> α^p((1 + ε/4)^p - (1 + ε/8)^p)/4` in `D` and few differences in the
level set `T`. The moment input needs only `ε^K ≤ (|A'|/|B(Γ, σ' + σ)|)/2^K`. -/
theorem relative_sift_step_d (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ σ' δ ε : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (hε : 0 < ε) (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ)
    (hA'A : A' ⊆ A) (hA'σ : A' ⊆ bohr Γ σ) (hA' : A'.Nonempty)
    (hdef : ∀ x ∈ bohr Γ (4 * (σ' + σ)),
      (A.card : ℝ) - δ ≤ ∑ y, indR A y * indR (bohr Γ ρ) (y + x))
    (hδ : δ ≤ (A.card : ℝ) / 8)
    (hdense : 4 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card)
    (hη : 2 * δ / A.card ≤ ε / 8) (m : ℕ)
    (hεK : ε ^ (2 * m + 2) ≤ (A'.card : ℝ) / (bohr Γ (σ' + σ)).card / 2 ^ (2 * m + 2))
    {k p : ℕ} (hKk : 2 * m + 2 ≤ k) (hk : Odd k) (hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4)
    (hkp : 2 * k ≤ p) (hp : 64 * ((1 + ε / 4) ^ (2 * k) + 1) * (1 + ε / 4) ^ p ≤
      (ε / 2) ^ (2 * k) * (1 + 3 * ε / 8) ^ p)
    {ηs : ℝ} (hηs : 0 < ηs) (hpar : (1 + ε / 8) ^ p ≤ ηs * ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) :
    ∃ ρ', (ρ' = σ' ∨ ρ' = σ' + σ) ∧ ∃ s : Fin p → G,
      ((bohr (halveChars hinj Γ) ρ').card : ℝ) * (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
          ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) / 4 <
          (relSift A (bohr (halveChars hinj Γ) ρ') s).card ∧
        ∑ a ∈ relSift A (bohr (halveChars hinj Γ) ρ') s,
          ∑ b ∈ relSift A (bohr (halveChars hinj Γ) ρ') s,
          (if b - a ∈ univ.filter (fun x => ((bohr Γ ρ).card : ℝ) / A.card ^ 2 *
              autocorrR (indR A) x ≤ 1 + ε / 8) then (1 : ℝ) else 0) <
            4 * ηs * ((relSift A (bohr (halveChars hinj Γ) ρ') s).card : ℝ) ^ 2 := by
  set Γh := halveChars hinj Γ with hΓh
  have hsum : 0 ≤ σ' + σ := by linarith
  have hreg2 : ∀ x ∈ bohr Γ (2 * σ),
      (A.card : ℝ) - δ ≤ ∑ y, indR A y * indR (bohr Γ ρ) (y + x) :=
    fun x hx => hdef x (bohr_mono (by linarith) hx)
  have hD : ∀ b ∈ A', ∀ y ∈ bohr Γh σ', y + (b + b) ∈ bohr Γh (σ' + σ) := fun b hb y hy =>
    add_mem_bohr hy ((add_self_mem_bohr_halve hinj Γ σ b).2 (hA'σ hb))
  have hne₁ : (bohr Γh (σ' + σ)).Nonempty := bohr_nonempty _ hsum
  have hne₂ : (bohr Γh σ').Nonempty := bohr_nonempty _ hσ'
  have h := relative_balancedAutocorr_pow_ge₂_d hinj Γ hρ hσ A A' hA hAB hA'A hA'σ hreg2 hδ hdense
    hA' (bohr Γh (σ' + σ)) (bohr Γh σ') hne₁ hne₂ hD m
  have c₁ : ((bohr Γh (σ' + σ)).card : ℝ) = (bohr Γ (σ' + σ)).card := by
    rw [hΓh, card_bohr_halve]
  have p₁ : (0 : ℝ) < (bohr Γ (σ' + σ)).card := c₁ ▸ Nat.cast_pos.2 hne₁.card_pos
  have hA0 : (0 : ℝ) < A.card := by
    obtain ⟨a, ha⟩ := hA'; exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, hA'A ha⟩)
  have hAne : A.Nonempty := hA'.mono hA'A
  have hK2 : (0 : ℝ) < 2 ^ (2 * m + 2) := by positivity
  have hτ : 0 ≤ 4 * (σ' + σ) := by linarith
  have key : ∀ r, 0 ≤ r → r ≤ σ' + σ →
      ((bohr Γh r).card : ℝ) ^ 2 * ε ^ (2 * m + 2) ≤ ∑ x, autocorrR (indR (bohr Γh r)) x *
        (((bohr Γ ρ).card : ℝ) / A.card ^ 2 * autocorrR (fun y => indR A y -
          (A.card : ℝ) / (bohr Γ ρ).card * indR (bohr Γ ρ) y) x) ^ (2 * m + 2) →
      ∃ s : Fin p → G,
        ((bohr Γh r).card : ℝ) * (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
            ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) / 4 < (relSift A (bohr Γh r) s).card ∧
          ∑ a ∈ relSift A (bohr Γh r) s, ∑ b ∈ relSift A (bohr Γh r) s,
            (if b - a ∈ univ.filter (fun x => ((bohr Γ ρ).card : ℝ) / A.card ^ 2 *
                autocorrR (indR A) x ≤ 1 + ε / 8) then (1 : ℝ) else 0) <
              4 * ηs * ((relSift A (bohr Γh r) s).card : ℝ) ^ 2 := by
    intro r hr hrs hm
    have hsub : bohr Γh r ⊆ bohr Γ (σ' + σ + (σ' + σ)) :=
      (bohr_halve_subset hinj Γ r).trans (bohr_mono (by linarith))
    exact relative_sift_of_moment_d Γ hτ hε A hAne hAB rfl rfl hdef hη (bohr Γh r) hsub
      (by linarith) (bohr_nonempty _ hr) (by omega) ⟨m + 1, by ring⟩ hKk hk hk4 hm hkp hp hηs hpar
  rcases h with h | h
  · refine ⟨σ' + σ, Or.inr rfl, key _ hsum le_rfl (le_trans ?_ h)⟩
    rw [c₁]
    have := mul_le_mul_of_nonneg_left hεK (sq_nonneg ((bohr Γ (σ' + σ)).card : ℝ))
    calc _ ≤ ((bohr Γ (σ' + σ)).card : ℝ) ^ 2 *
          ((A'.card : ℝ) / (bohr Γ (σ' + σ)).card / 2 ^ (2 * m + 2)) := this
      _ = _ := by field_simp
  · refine ⟨σ', Or.inl rfl, key _ hσ' (by linarith) (le_trans ?_ h)⟩
    rw [c₁]
    have := mul_le_mul_of_nonneg_left hεK (sq_nonneg ((bohr Γh σ').card : ℝ))
    calc _ ≤ ((bohr Γh σ').card : ℝ) ^ 2 *
          ((A'.card : ℝ) / (bohr Γ (σ' + σ)).card / 2 ^ (2 * m + 2)) := this
      _ = _ := by field_simp

end Erdos142Lean.KelleyMeka
