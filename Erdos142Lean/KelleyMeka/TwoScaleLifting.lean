/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.RelativeHolder

/-!
# Two-scale Hölder lifting

The single-weight relative Hölder step loses a factor `|B'|/|A'|`, exponential in the rank.
Here we use two weights `1_{D₁}∘1_{D₁}` and `1_{D₂}∘1_{D₂}` with `D₂ + 2·A' ⊆ D₁`, and a
Cauchy–Schwarz over `G^k`, so the only loss is `|A'|/|D₁|`.
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Fourier Erdos142Lean.Bohr

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- Two-weight change of variables: a double sum of `l₂ s · l₁ s' · A (s' - s)^k` is the sum
of the cross-correlation of `l₂, l₁` against `A^k`. -/
lemma sum_sum_mul_pow_sub₂ (l₁ l₂ A : G → ℝ) (k : ℕ) :
    ∑ s, ∑ s', l₂ s * l₁ s' * A (s' - s) ^ k =
      ∑ x, (∑ y, l₂ y * l₁ (y + x)) * A x ^ k := by
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Fintype.sum_equiv (Equiv.subRight s) _ _ fun s' => by
    simp only [Equiv.subRight_apply, add_sub_cancel]

omit [DecidableEq G] in
/-- Physical-side expansion of the cross-weighted `k`-th moment of `F ∗ F` as a sum over
`G^k` of a product of two factors (one per weight). -/
lemma sum_cross_mul_convR_pow_eq (l₁ l₂ F : G → ℝ) (k : ℕ) :
    ∑ c, (∑ y, l₂ y * l₁ (y + c)) * convR F c ^ k =
      ∑ w : Fin k → G, (∑ s, l₁ s * ∏ i, F (s - w i)) * (∑ t, l₂ t * ∏ i, F (w i - t)) := by
  rw [← sum_sum_mul_pow_sub₂]
  have hin : ∀ s t, ∑ w, F (s - w) * F (w - t) = convR F (s - t) := by
    intro s t
    rw [convR]
    exact Fintype.sum_equiv (Equiv.subLeft s) _ _ fun w => by
      simp only [Equiv.subLeft_apply]; congr 2; abel
  simp_rw [Finset.sum_mul_sum]
  conv_rhs => arg 2; ext w; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hin, sum_pow_eq_sum_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]; ring

omit [DecidableEq G] in
/-- **Two-weight Hölder lifting.** The squared cross-weighted moment of `F ∗ F` is at most
the product of the two autocorrelation-weighted moments of `F ∘ F`. -/
theorem sq_sum_cross_mul_convR_pow_le (l₁ l₂ F : G → ℝ) (k : ℕ) :
    (∑ c, (∑ y, l₂ y * l₁ (y + c)) * convR F c ^ k) ^ 2 ≤
      (∑ x, autocorrR l₁ x * autocorrR F x ^ k) * ∑ x, autocorrR l₂ x * autocorrR F x ^ k := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun w : Fin k → G => ∑ s, l₁ s * ∏ i, F (s - w i)) (fun w => ∑ t, l₂ t * ∏ i, F (w i - t))
  rw [sum_P_sq, sum_Q_sq, ← sum_cross_mul_convR_pow_eq] at cs
  exact cs

/-- Relative 3-AP count: for a 3-AP-free `A` in a regular Bohr set, the balanced
function `F = 1_A - α 1_B` has `|Σ_{c ∈ 2·A'} (F ∗ F)(c)| ≥ |A'| · E`. -/
theorem relative_count_abs_ge (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ κ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ) (hA'A : A' ⊆ A)
    (hA'σ : A' ⊆ bohr Γ σ)
    (hreg : ((bohr Γ (ρ + 2 * σ)).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card)
    (hpos : 0 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card - 1 -
      2 * ((A.card : ℝ) / (bohr Γ ρ).card) * κ * (bohr Γ ρ).card) :
    (A'.card : ℝ) * ((A.card : ℝ) / (bohr Γ ρ).card * A.card - 1 -
        2 * ((A.card : ℝ) / (bohr Γ ρ).card) * κ * (bohr Γ ρ).card) ≤
      |∑ c ∈ A'.image (fun x => x + x), convR (fun y => indR A y -
        (A.card : ℝ) / (bohr Γ ρ).card * indR (bohr Γ ρ) y) c| := by
  set B := bohr Γ ρ with hB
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
  exact habs

/-- **Two-scale relative Hölder step.** If `D₂ + 2·A' ⊆ D₁`, the 3-AP deficit of `A` lifts
to the product of the `1_{D₁}∘1_{D₁}`- and `1_{D₂}∘1_{D₂}`-weighted moments of `F ∘ F`. -/
theorem relative_threeAP_holder₂ (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ κ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ) (hA'A : A' ⊆ A)
    (hA'σ : A' ⊆ bohr Γ σ)
    (hreg : ((bohr Γ (ρ + 2 * σ)).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card)
    (hpos : 0 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card - 1 -
      2 * ((A.card : ℝ) / (bohr Γ ρ).card) * κ * (bohr Γ ρ).card)
    (D₁ D₂ : Finset G) (hD : ∀ b ∈ A', ∀ y ∈ D₂, y + (b + b) ∈ D₁) (m : ℕ) :
    ((D₂.card : ℝ) * ((A'.card : ℝ) * ((A.card : ℝ) / (bohr Γ ρ).card * A.card - 1 -
        2 * ((A.card : ℝ) / (bohr Γ ρ).card) * κ * (bohr Γ ρ).card)) ^ (2 * m + 2)) ^ 2 ≤
      ((A'.card : ℝ) ^ (2 * m + 1)) ^ 2 *
        ((∑ x, autocorrR (indR D₁) x * autocorrR (fun y => indR A y -
            (A.card : ℝ) / (bohr Γ ρ).card * indR (bohr Γ ρ) y) x ^ (2 * m + 2)) *
          ∑ x, autocorrR (indR D₂) x * autocorrR (fun y => indR A y -
            (A.card : ℝ) / (bohr Γ ρ).card * indR (bohr Γ ρ) y) x ^ (2 * m + 2)) := by
  have habs := relative_count_abs_ge hinj Γ hρ hσ A A' hA hAB hA'A hA'σ hreg hpos
  set F : G → ℝ := fun y => indR A y - (A.card : ℝ) / (bohr Γ ρ).card * indR (bohr Γ ρ) y
    with hF
  set E := (A.card : ℝ) / (bohr Γ ρ).card * A.card - 1 -
    2 * ((A.card : ℝ) / (bohr Γ ρ).card) * κ * (bohr Γ ρ).card with hE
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
theorem relative_balancedAutocorr_pow_ge₂ (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ κ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ) (hA'A : A' ⊆ A)
    (hA'σ : A' ⊆ bohr Γ σ)
    (hreg : ((bohr Γ (ρ + 2 * σ)).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card)
    (hκ : κ ≤ (A.card : ℝ) / (bohr Γ ρ).card / 8)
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
  set E := α * A.card - 1 - 2 * α * κ * B.card with hE
  have hEge : t / 2 ≤ E := by
    have h1 : κ * B.card ≤ A.card / 8 := by
      have := mul_le_mul_of_nonneg_right hκ hB0.le
      have e : α / 8 * B.card = A.card / 8 := by rw [← hαB]; ring
      linarith
    have : 2 * α * κ * B.card ≤ α * A.card / 4 := by nlinarith
    rw [hE]; nlinarith
  have hthm := relative_threeAP_holder₂ hinj Γ hρ hσ A A' hA hAB hA'A hA'σ hreg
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

end Erdos142Lean.KelleyMeka
