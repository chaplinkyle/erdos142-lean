/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bourgain.Incr

/-!
# One step of the Bohr-set density increment (Bourgain)

Let `G` be a finite abelian group (of odd order where needed) and write
`cnt A E v = |A ∩ (v + E)|` for translate counts. This file proves one full step of
Bourgain's density increment for 3-AP-free sets relative to regular Bohr sets.

Combinatorial ingredients (no Fourier analysis):

## Main results

* `sum_cnt_ge`: `∑_{v ∈ X} |A ∩ (v + E)| ≥ |A ∩ X⁻| |E|` when `X⁻ - E ⊆ X`;
* `exists_dense_two_scales`: either `A` gains density on a translate of `E₁` or of `E₂`, or a
  single translate `x + E₁`, `x + E₂` carries almost the full density at both scales;
* `pair_count_ge`: either `A` gains density on a translate of `D`, or there are at least
  `α²|X||D|/4` pairs `(x, z) ∈ A²` with `x + z ∈ D`.

Halving and the pair-count identity (odd order):

* `two_nsmul_injective`, `threeAPFree_halve`, `cnt_image_two_nsmul`;
* `threeAPSum_ind_eq_sum_cnt`: `threeAPSum(1_A, 1_E, 1_A) = ∑_{x ∈ A} |A ∩ (-x + 2·E)|`.

Regular Bohr sets: `IsRegularRadius Γ ρ δ κ` means `|B(Γ, ρ + δ)| ≤ (1 + κ)|B(Γ, ρ)|`;
`exists_isRegularRadius` produces such radii in every dyadic range.

The step:

* `halving_increment_or_large_coeff`: a halving increment, or a large Fourier coefficient of
  the balanced function of the small-scale piece;
* `increment_of_large_coeff`: a large coefficient gives an increment on a Bohr set of rank one
  more;
* `bourgain_step`: rank `d → d + 1`, radius `ρ → ≥ ρ/(128 J³)`, relative density
  `α → ≥ α + a²/4096`, preserving 3-AP-freeness and regularity.

## References

* J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9 (1999), no. 5,
  968–984.
-/

namespace Erdos142Lean.Bourgain

open Finset Erdos142Lean.Fourier Erdos142Lean.Bohr

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/- ### Averages of translate counts -/

omit [Fintype G] in
/-- `∑_{v ∈ X} |A ∩ (v + E)| ≥ |A ∩ X⁻| · |E|` whenever `a - e ∈ X` for `a ∈ X⁻`, `e ∈ E`. -/
lemma sum_cnt_ge (A X Xm E : Finset G) (hX : ∀ a ∈ Xm, ∀ e ∈ E, a - e ∈ X) :
    (A ∩ Xm).card * E.card ≤ ∑ v ∈ X, cnt A E v := by
  have h1 : ∑ v ∈ X, cnt A E v = ∑ e ∈ E, (X.filter fun v => v + e ∈ A).card := by
    simp only [cnt, Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e he => ?_
  refine Finset.card_le_card_of_injOn (fun a => a - e) ?_ ?_
  · intro a ha
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe] at ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨hX a ha.2 e he, by simpa using ha.1⟩
  · intro a _ b _ hab; simpa using hab

omit [Fintype G] [AddCommGroup G] in
/-- `|A ∩ X⁻| ≥ |A| - (|X| - |X⁻|)` for `A, X⁻ ⊆ X`. -/
lemma card_inter_ge (A X Xm : Finset G) (hAX : A ⊆ X) (hXm : Xm ⊆ X) :
    (A.card : ℝ) - (X.card - Xm.card) ≤ (A ∩ Xm).card := by
  have h : A.card ≤ (A ∩ Xm).card + (X \ Xm).card := by
    calc A.card ≤ (A ∩ Xm ∪ X \ Xm).card := by
          apply Finset.card_le_card
          intro a ha
          by_cases h : a ∈ Xm
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hAX ha, h⟩)
      _ ≤ _ := Finset.card_union_le _ _
  have h2 : ((X \ Xm).card : ℝ) ≤ X.card - Xm.card := by
    have := Finset.card_sdiff_add_card_inter X Xm
    rw [Finset.inter_eq_right.mpr hXm] at this
    have : ((X \ Xm).card : ℝ) + Xm.card = X.card := by exact_mod_cast this
    linarith
  have : (A.card : ℝ) ≤ (A ∩ Xm).card + (X \ Xm).card := by exact_mod_cast h
  linarith

omit [Fintype G] in
/-- Markov bound for the set of translates on which `A` is sparse: if `cnt A E ≤ β|E|` on `X`
and `cnt A E < τ|E|` on `bad ⊆ X`, then `(β - τ)|bad| ≥ β|X| - ∑_{v∈X} cnt A E v / |E|`. -/
lemma card_bad_le (A X E : Finset G) (_hE : E.Nonempty) {β τ : ℝ}
    (hup : ∀ v ∈ X, (cnt A E v : ℝ) ≤ β * E.card) :
    (∑ v ∈ X, (cnt A E v : ℝ)) ≤
      τ * E.card * (X.filter fun v => (cnt A E v : ℝ) < τ * E.card).card +
      β * E.card * (X.card - (X.filter fun v => (cnt A E v : ℝ) < τ * E.card).card) := by
  set bad := X.filter fun v => (cnt A E v : ℝ) < τ * E.card
  have hsplit := Finset.sum_filter_add_sum_filter_not X
    (fun v => (cnt A E v : ℝ) < τ * E.card) (fun v => (cnt A E v : ℝ))
  have h1 : ∑ v ∈ bad, (cnt A E v : ℝ) ≤ τ * E.card * bad.card := by
    have := Finset.sum_le_card_nsmul bad (fun v => (cnt A E v : ℝ)) (τ * E.card)
      (fun v hv => (Finset.mem_filter.mp hv).2.le)
    rw [nsmul_eq_mul] at this; linarith
  have h2 : ∑ v ∈ X.filter (fun v => ¬ (cnt A E v : ℝ) < τ * E.card), (cnt A E v : ℝ) ≤
      β * E.card * (X.filter (fun v => ¬ (cnt A E v : ℝ) < τ * E.card)).card := by
    have := Finset.sum_le_card_nsmul (X.filter (fun v => ¬ (cnt A E v : ℝ) < τ * E.card))
      (fun v => (cnt A E v : ℝ)) (β * E.card)
      (fun v hv => hup v (Finset.mem_filter.mp hv).1)
    rw [nsmul_eq_mul] at this; linarith
  have h3 := Finset.card_filter_add_card_filter_not (s := X)
    (fun v => (cnt A E v : ℝ) < τ * E.card)
  have h3' : ((X.filter (fun v => ¬ (cnt A E v : ℝ) < τ * E.card)).card : ℝ) =
      X.card - bad.card := by
    have : (bad.card : ℝ) + (X.filter (fun v => ¬ (cnt A E v : ℝ) < τ * E.card)).card =
        X.card := by exact_mod_cast h3
    linarith
  rw [h3'] at h2
  linarith

omit [Fintype G] in
/-- **Two scales at once (Bourgain's Lemma 3.4).** Let `A ⊆ X`, `α = |A|/|X| > 0`, `0 < ε`,
`X⁻ ⊆ X` with `X⁻ - Eᵢ ⊆ X` and `|X| - |X⁻| ≤ εα|X|/4`. Then either `A` has density
`> (1+ε)α` on a translate of `E₁` or of `E₂`, or some `x ∈ X` has
`|A ∩ (x + Eᵢ)| ≥ (1 - 2ε) α |Eᵢ|` for both `i`. -/
theorem exists_dense_two_scales (A X Xm E₁ E₂ : Finset G) (hAX : A ⊆ X) (hXm : Xm ⊆ X)
    (hA : A.Nonempty)
    (hE₁ : E₁.Nonempty) (hE₂ : E₂.Nonempty) {ε : ℝ} (hε : 0 < ε)
    (hX₁ : ∀ a ∈ Xm, ∀ e ∈ E₁, a - e ∈ X) (hX₂ : ∀ a ∈ Xm, ∀ e ∈ E₂, a - e ∈ X)
    (hreg : (X.card : ℝ) - Xm.card ≤ ε * ((A.card : ℝ) / X.card) / 4 * X.card) :
    (∃ v, (1 + ε) * ((A.card : ℝ) / X.card) * E₁.card < cnt A E₁ v) ∨
    (∃ v, (1 + ε) * ((A.card : ℝ) / X.card) * E₂.card < cnt A E₂ v) ∨
    ∃ x ∈ X, (1 - 2 * ε) * ((A.card : ℝ) / X.card) * E₁.card ≤ cnt A E₁ x ∧
      (1 - 2 * ε) * ((A.card : ℝ) / X.card) * E₂.card ≤ cnt A E₂ x := by
  set α : ℝ := (A.card : ℝ) / X.card with hα
  have hXpos : (0 : ℝ) < X.card := by
    exact_mod_cast (Finset.card_pos.mpr (hA.mono hAX))
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hαpos : 0 < α := div_pos hApos hXpos
  have hAc : (A.card : ℝ) = α * X.card := by rw [hα]; field_simp
  by_contra hcon
  simp only [not_or, not_exists, not_and, not_le, not_lt] at hcon
  obtain ⟨hup₁, hup₂, hgood⟩ := hcon
  -- bad sets have size `≤ 5|X|/12`
  have key : ∀ E : Finset G, E.Nonempty → (∀ a ∈ Xm, ∀ e ∈ E, a - e ∈ X) →
      (∀ v, (cnt A E v : ℝ) ≤ (1 + ε) * α * E.card) →
      ((X.filter fun v => (cnt A E v : ℝ) < (1 - 2 * ε) * α * E.card).card : ℝ) ≤
        5 / 12 * X.card := by
    intro E hE hXE hup
    have hEpos : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
    have hlow := sum_cnt_ge A X Xm E hXE
    have hlowR : ((A ∩ Xm).card : ℝ) * E.card ≤ ∑ v ∈ X, (cnt A E v : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hlow
      rwa [Nat.cast_mul, Nat.cast_sum] at this
    have hint := card_inter_ge A X Xm hAX hXm
    have hupp := card_bad_le A X E hE (β := (1 + ε) * α) (τ := (1 - 2 * ε) * α)
      (fun v _ => hup v)
    set b := ((X.filter fun v => (cnt A E v : ℝ) < (1 - 2 * ε) * α * E.card).card : ℝ)
    -- combine
    have h1 : (α * X.card - ε * α / 4 * X.card) * E.card ≤
        (1 - 2 * ε) * α * E.card * b + (1 + ε) * α * E.card * (X.card - b) := by
      have : (α * X.card - ε * α / 4 * X.card) ≤ (A ∩ Xm).card := by
        rw [hAc] at hint; linarith
      nlinarith
    have h2 : α * E.card * (3 * ε * b) ≤ α * E.card * (5 / 4 * ε * X.card) := by nlinarith
    have h3 : 3 * ε * b ≤ 5 / 4 * ε * X.card :=
      le_of_mul_le_mul_left h2 (mul_pos hαpos hEpos)
    nlinarith
  have hb₁ := key E₁ hE₁ hX₁ hup₁
  have hb₂ := key E₂ hE₂ hX₂ hup₂
  -- a common good point
  set bad₁ := X.filter fun v => (cnt A E₁ v : ℝ) < (1 - 2 * ε) * α * E₁.card
  set bad₂ := X.filter fun v => (cnt A E₂ v : ℝ) < (1 - 2 * ε) * α * E₂.card
  have hunion : ((bad₁ ∪ bad₂).card : ℝ) < X.card := by
    have : ((bad₁ ∪ bad₂).card : ℝ) ≤ bad₁.card + bad₂.card := by
      exact_mod_cast Finset.card_union_le _ _
    linarith
  have hsub : bad₁ ∪ bad₂ ⊆ X :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  obtain ⟨x, hxX, hxbad⟩ : ∃ x ∈ X, x ∉ bad₁ ∪ bad₂ := by
    by_contra h; push Not at h
    have : X ⊆ bad₁ ∪ bad₂ := h
    have := Finset.card_le_card this
    have : (X.card : ℝ) ≤ (bad₁ ∪ bad₂).card := by exact_mod_cast this
    linarith
  simp only [Finset.mem_union, bad₁, bad₂, Finset.mem_filter, not_or, not_and, not_lt] at hxbad
  exact absurd (hgood x hxX (hxbad.1 hxX)) (not_lt.mpr (hxbad.2 hxX))

omit [Fintype G] in
/-- **Pair count (Bourgain's Lemma 3.3, combinatorial form).** Let `A ⊆ X` with `X = -X`,
`α = |A|/|X| > 0`, `X⁻ ⊆ X` with `X⁻ - D ⊆ X` and `|X| - |X⁻| ≤ α²|X|/16`, `D ≠ ∅`. Then
either `A` has density `> α(1 + α/8)` on a translate of `D`, or
`∑_{x ∈ A} |A ∩ (-x + D)| ≥ α² |X| |D| / 4`. -/
theorem pair_count_ge (A X Xm D : Finset G) (hAX : A ⊆ X) (hXm : Xm ⊆ X) (hA : A.Nonempty)
    (hsymm : ∀ x ∈ X, -x ∈ X) (hD : D.Nonempty) (hXD : ∀ a ∈ Xm, ∀ e ∈ D, a - e ∈ X)
    (hreg : (X.card : ℝ) - Xm.card ≤ ((A.card : ℝ) / X.card) ^ 2 / 16 * X.card) :
    (∃ v, ((A.card : ℝ) / X.card) * (1 + ((A.card : ℝ) / X.card) / 8) * D.card < cnt A D v) ∨
    ((A.card : ℝ) / X.card) ^ 2 * X.card * D.card / 4 ≤ ∑ x ∈ A, (cnt A D (-x) : ℝ) := by
  set α : ℝ := (A.card : ℝ) / X.card with hα
  have hXpos : (0 : ℝ) < X.card := by
    exact_mod_cast (Finset.card_pos.mpr (hA.mono hAX))
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hαpos : 0 < α := div_pos hApos hXpos
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one hXpos]; exact_mod_cast Finset.card_le_card hAX
  have hAc : (A.card : ℝ) = α * X.card := by rw [hα]; field_simp
  have hDpos : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  by_cases hinc : ∃ v, α * (1 + α / 8) * D.card < cnt A D v
  · exact Or.inl hinc
  right
  push Not at hinc
  -- the sparse translates
  set bad := X.filter fun v => (cnt A D v : ℝ) < α / 2 * D.card
  have hlow := sum_cnt_ge A X Xm D hXD
  have hlowR : ((A ∩ Xm).card : ℝ) * D.card ≤ ∑ v ∈ X, (cnt A D v : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hlow
    rwa [Nat.cast_mul, Nat.cast_sum] at this
  have hint := card_inter_ge A X Xm hAX hXm
  have hupp := card_bad_le A X D hD (β := α * (1 + α / 8)) (τ := α / 2) (fun v _ => hinc v)
  have hb : (bad.card : ℝ) ≤ 3 / 8 * α * X.card := by
    have h0 : (α * X.card - α ^ 2 / 16 * X.card) ≤ (A ∩ Xm).card := by
      rw [hAc] at hint; linarith
    have h1 : (α * X.card - α ^ 2 / 16 * X.card) * D.card ≤
        α / 2 * D.card * bad.card + α * (1 + α / 8) * D.card * (X.card - bad.card) := by
      nlinarith
    have h2 : α * D.card * ((1 / 2 + α / 8) * bad.card) ≤
        α * D.card * (3 / 16 * α * X.card) := by nlinarith
    have h3 : (1 / 2 + α / 8) * bad.card ≤ 3 / 16 * α * X.card :=
      le_of_mul_le_mul_left h2 (mul_pos hαpos hDpos)
    have : (0 : ℝ) ≤ bad.card := Nat.cast_nonneg _
    nlinarith
  -- points `x ∈ A` with `-x` not sparse
  set good := A.filter fun x => -x ∉ bad
  have hgood : (A.card : ℝ) - bad.card ≤ good.card := by
    have h1 : (A.filter fun x => -x ∈ bad).card ≤ bad.card := by
      refine Finset.card_le_card_of_injOn (fun x => -x) ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x _ y _ h; simpa using h
    have h2 := Finset.card_filter_add_card_filter_not (s := A) (fun x => -x ∈ bad)
    have : ((A.filter fun x => -x ∈ bad).card : ℝ) + good.card = A.card := by
      exact_mod_cast h2
    have : ((A.filter fun x => -x ∈ bad).card : ℝ) ≤ bad.card := by exact_mod_cast h1
    linarith
  have hsum : ∑ x ∈ good, (cnt A D (-x) : ℝ) ≤ ∑ x ∈ A, (cnt A D (-x) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)
  have hgood2 : (good.card : ℝ) * (α / 2 * D.card) ≤ ∑ x ∈ good, (cnt A D (-x) : ℝ) := by
    have := Finset.card_nsmul_le_sum good (fun x => (cnt A D (-x) : ℝ)) (α / 2 * D.card) ?_
    · rw [nsmul_eq_mul] at this; exact this
    intro x hx
    obtain ⟨hxA, hxb⟩ := Finset.mem_filter.mp hx
    have hxX : -x ∈ X := hsymm x (hAX hxA)
    by_contra hlt; push Not at hlt
    exact hxb (Finset.mem_filter.mpr ⟨hxX, hlt⟩)
  have : (5 / 8 * α * X.card) ≤ good.card := by rw [hAc] at hgood; linarith
  have hfin : 5 / 8 * α * X.card * (α / 2 * D.card) ≤ ∑ x ∈ A, (cnt A D (-x) : ℝ) := by
    have := mul_le_mul_of_nonneg_right this (by nlinarith : (0 : ℝ) ≤ α / 2 * D.card)
    linarith
  have h0 : 0 ≤ α ^ 2 * X.card * D.card := by
    have := mul_pos (mul_pos (pow_pos hαpos 2) hXpos) hDpos; exact this.le
  have hrw : 5 / 8 * α * X.card * (α / 2 * D.card) = 5 / 16 * (α ^ 2 * X.card * D.card) := by
    ring
  linarith only [hfin, hrw, h0]

/- ### Translates, halving and the pair-count identity -/

omit [Fintype G] in
/-- A translate-and-restrict `{s ∈ E | v + s ∈ A}` of a 3-AP-free set is 3-AP-free. -/
lemma threeAPFree_filter_add {A : Finset G} (hA : ThreeAPFree (A : Set G)) (E : Finset G)
    (v : G) : ThreeAPFree ((E.filter fun s => v + s ∈ A : Finset G) : Set G) := by
  intro x hx y hy z hz hxyz
  have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
  have hz' := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  have h : v + x + (v + z) = v + y + (v + y) := by
    calc v + x + (v + z) = (v + v) + (x + z) := by abel
      _ = (v + v) + (y + y) := by rw [hxyz]
      _ = v + y + (v + y) := by abel
  exact add_left_cancel (hA hx' hy' hz' h)

omit [DecidableEq G] in
/-- In a group of odd order, doubling is injective. -/
lemma two_nsmul_injective (hodd : Odd (Fintype.card G)) :
    Function.Injective (fun z : G => 2 • z) := by
  intro x y h
  apply negTwo_injective hodd
  simp only [negTwo_apply]
  simp only at h
  rw [h]

omit [Fintype G] [DecidableEq G] in
/-- `2 • (x + y) = 2 • x + 2 • y`, the doubling map is additive. -/
lemma two_nsmul_add (x y : G) : 2 • (x + y) = 2 • x + 2 • y := smul_add 2 x y

/-- In a group of odd order, the halving preimage `{z | 2z ∈ A}` of a 3-AP-free set is
3-AP-free. -/
lemma threeAPFree_halve (hodd : Odd (Fintype.card G)) {A : Finset G}
    (hA : ThreeAPFree (A : Set G)) :
    ThreeAPFree ((univ.filter fun z => 2 • z ∈ A : Finset G) : Set G) := by
  intro x hx y hy z hz hxyz
  have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
  have hz' := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  have h : 2 • x + 2 • z = 2 • y + 2 • y := by
    rw [← two_nsmul_add, hxyz, two_nsmul_add]
  exact two_nsmul_injective hodd (hA hx' hy' hz' h)

/-- Doubling preserves cardinalities in odd order. -/
lemma card_image_two_nsmul (hodd : Odd (Fintype.card G)) (E : Finset G) :
    (E.image fun z => 2 • z).card = E.card :=
  Finset.card_image_of_injective _ (two_nsmul_injective hodd)

/-- **Halving transfer.** `|A ∩ (2w + 2·E)| = |{z | 2z ∈ A} ∩ (w + E)|` in odd order. -/
lemma cnt_image_two_nsmul (hodd : Odd (Fintype.card G)) (A E : Finset G) (w : G) :
    cnt A (E.image fun z => 2 • z) (2 • w) = cnt (univ.filter fun z => 2 • z ∈ A) E w := by
  unfold cnt
  rw [Finset.filter_image, Finset.card_image_of_injective _ (two_nsmul_injective hodd)]
  congr 1
  apply Finset.filter_congr
  intro e _
  simp

/-- **Pair count as a 3-AP count.** In odd order,
`threeAPSum(1_A, 1_E, 1_A) = ∑_{x ∈ A} |A ∩ (-x + 2·E)|`. -/
theorem threeAPSum_ind_eq_sum_cnt (hodd : Odd (Fintype.card G)) (A E : Finset G) :
    threeAPSum (ind A) (ind E) (ind A) = ∑ x ∈ A, (cnt A (E.image fun z => 2 • z) (-x) : ℂ) := by
  rw [threeAPSum_eq_sum_xy]
  have h : ∀ x, ∑ y, ind A x * ind E y * ind A (2 • y - x) =
      if x ∈ A then (cnt A (E.image fun z => 2 • z) (-x) : ℂ) else 0 := by
    intro x
    by_cases hx : x ∈ A
    · rw [if_pos hx]
      unfold cnt
      rw [Finset.filter_image, Finset.card_image_of_injective _ (two_nsmul_injective hodd),
        Finset.natCast_card_filter]
      simp only [ind, if_pos hx, one_mul, ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [show 2 • y - x = -x + 2 • y by abel]
    · rw [if_neg hx]
      simp [ind, hx]
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_ite_mem, Finset.univ_inter]

/-- The Fourier coefficient of `1_A - α 1_B` is the twisted sum of the balanced function. -/
lemma fhat_ind_sub_eq (A B : Finset G) (α : ℝ) (ψ : AddChar G ℂ) :
    fhat (ind A - (α : ℂ) • ind B) ψ = ∑ x, (balF A B α x : ℂ) * ψ x := by
  unfold fhat
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ind, balF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

omit [DecidableEq G] in
/-- Doubling maps `B(Γ, r)` into `B(Γ, 2r)`. -/
lemma two_nsmul_mem_bohr {Γ : Finset (AddChar G ℂ)} {r : ℝ} {x : G} (hx : x ∈ bohr Γ r) :
    2 • x ∈ bohr Γ (2 * r) := by
  rw [two_nsmul, two_mul]; exact add_mem_bohr hx hx

/- ### Regular Bohr sets -/

/-- `B(Γ, ρ)` is **regular with slack `δ` and constant `κ`** if
`|B(Γ, ρ + δ)| ≤ (1 + κ) |B(Γ, ρ)|`. -/
def IsRegularRadius (Γ : Finset (AddChar G ℂ)) (ρ δ κ : ℝ) : Prop :=
  ((bohr Γ (ρ + δ)).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card

omit [DecidableEq G] in
/-- Regularity is monotone in the slack and in the constant. -/
lemma IsRegularRadius.mono {Γ : Finset (AddChar G ℂ)} {ρ δ δ' κ κ' : ℝ}
    (h : IsRegularRadius Γ ρ δ κ)
    (hδ : δ' ≤ δ) (hκ : κ ≤ κ') : IsRegularRadius Γ ρ δ' κ' := by
  unfold IsRegularRadius at h ⊢
  have h1 : ((bohr Γ (ρ + δ')).card : ℝ) ≤ (bohr Γ (ρ + δ)).card := by
    exact_mod_cast Finset.card_le_card (bohr_mono (by linarith))
  have h2 : (1 + κ) * ((bohr Γ ρ).card : ℝ) ≤ (1 + κ') * (bohr Γ ρ).card :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  linarith

omit [DecidableEq G] in
/-- **Existence of regular radii.** If `9|Γ| ≤ κ J` with `0 < κ ≤ 1`, every `ρ > 0` admits
`ρ₁ ∈ [ρ, 2ρ)` such that `B(Γ, ρ₁)` is regular with slack `ρ₁/(2J)` and constant `κ`. -/
theorem exists_isRegularRadius (Γ : Finset (AddChar G ℂ)) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ1 : κ ≤ 1)
    {J : ℕ} (hJ : 0 < J) (hΓJ : 9 * (Γ.card : ℝ) ≤ κ * J) :
    ∃ ρ₁ : ℝ, ρ ≤ ρ₁ ∧ ρ₁ < 2 * ρ ∧ IsRegularRadius Γ ρ₁ (ρ₁ / (2 * J)) κ := by
  classical
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hdJ : 9 * Γ.card ≤ J := by
    have : (9 * Γ.card : ℝ) ≤ J := by nlinarith
    exact_mod_cast this
  obtain ⟨ρ₁, h1, h2, h3⟩ := exists_regular_radius' Γ hρ hJ hdJ
  refine ⟨ρ₁, h1, h2, IsRegularRadius.mono h3 ?_ ?_⟩
  · rw [div_le_div_iff₀ (by positivity) hJR]; nlinarith
  · rw [div_le_iff₀ hJR]; linarith

/- ### Real arithmetic -/


/-- `n/x ≥ (n/b)(1 - κ)` whenever `x ≤ (1 + κ) b`. -/
lemma div_ge_of_le_mul {n b x κ : ℝ} (hn : 0 ≤ n) (hb : 0 < b) (hx : 0 < x)
    (hκ1 : κ ≤ 1) (hxb : x ≤ (1 + κ) * b) : n / b * (1 - κ) ≤ n / x := by
  rw [le_div_iff₀ hx]
  have h1 : n / b * (1 - κ) * x ≤ n / b * (1 - κ) * ((1 + κ) * b) :=
    mul_le_mul_of_nonneg_left hxb (mul_nonneg (div_nonneg hn hb.le) (by linarith))
  have h2 : n / b * (1 - κ) * ((1 + κ) * b) = n * (1 - κ ^ 2) := by field_simp; ring
  nlinarith

/-- Arithmetic for `bourgain_step`. -/
lemma step_aux_a {a α αX : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (haα : a ≤ α)
    (hX : α * (1 - a ^ 2 / 8192) ≤ αX) : α + a ^ 2 / 4096 ≤ (1 + a / 2048) * αX := by
  have hα : 0 < α := lt_of_lt_of_le ha haα
  have h1 : (1 + a / 2048) * (α * (1 - a ^ 2 / 8192)) ≤ (1 + a / 2048) * αX :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have h2 : a ^ 2 ≤ a := by nlinarith
  have h3 : a ^ 3 ≤ a := by nlinarith
  have h4 : α * a ≥ a ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hα.le, mul_le_mul_of_nonneg_left h3 hα.le]

/-- Arithmetic for `bourgain_step`. -/
lemma step_aux_c0 {a α αX : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (haα : a ≤ α)
    (hX : α * (1 - a ^ 2 / 8192) ≤ αX) : α * (1 - a / 512) ≤ (1 - 2 * (a / 2048)) * αX := by
  have hα : 0 < α := lt_of_lt_of_le ha haα
  have h1 : (1 - 2 * (a / 2048)) * (α * (1 - a ^ 2 / 8192)) ≤ (1 - 2 * (a / 2048)) * αX :=
    mul_le_mul_of_nonneg_left hX (by linarith)
  have h2 : a ^ 2 ≤ a := by nlinarith
  have h3 : a ^ 3 ≤ a := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hα.le, mul_le_mul_of_nonneg_left h3 hα.le]

/-- Arithmetic for `bourgain_step`. -/
lemma step_aux_c1 {a α t : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (haα : a ≤ α) (hα1 : α ≤ 1)
    (ht : α * (1 - a / 512) * (1 - a ^ 2 / 8192) ≤ t) : α + a ^ 2 / 4096 ≤ t * (1 + t / 8) := by
  have hα : 0 < α := lt_of_lt_of_le ha haα
  have h2 : a ^ 2 ≤ a := by nlinarith
  have hl : α * (1 - a / 256) ≤ α * (1 - a / 512) * (1 - a ^ 2 / 8192) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hα.le, mul_pos hα ha]
  have ht' : α * (1 - a / 256) ≤ t := hl.trans ht
  have hlow : 0 ≤ α * (1 - a / 256) := by nlinarith
  have hmono : α * (1 - a / 256) * (1 + α * (1 - a / 256) / 8) ≤ t * (1 + t / 8) := by
    nlinarith
  nlinarith [mul_pos hα ha, mul_le_mul_of_nonneg_left haα hα.le]

/-- Arithmetic for `bourgain_step`. -/
lemma step_aux_c2 {a α t : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (haα : a ≤ α)
    (ht : α * (1 - a / 512) ≤ t) : α + a ^ 2 / 4096 ≤ t * (1 + a / 128) := by
  have hα : 0 < α := lt_of_lt_of_le ha haα
  have h1 : α * (1 - a / 512) * (1 + a / 128) ≤ t * (1 + a / 128) :=
    mul_le_mul_of_nonneg_right ht (by positivity)
  nlinarith [mul_pos hα ha, mul_le_mul_of_nonneg_left haα ha.le, mul_pos (mul_pos hα ha) ha]


/- ### From pair counts to increments -/

/-- Real inequality behind `halving_increment_or_large_coeff`. -/
lemma coeff_bound_aux {a κ n₁ x e₁ n₂ e₂ T : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hκ : κ ≤ a ^ 2 / 128) (hx : x ≤ (1 + κ) * e₁) (hxpos : 0 < x) (hn₁ : a / 2 * e₁ ≤ n₁)
    (he₁ : 64 / a ^ 2 ≤ e₁) (hn₂ : 0 ≤ n₂) (he₂ : 0 < e₂)
    (hT : (n₁ / x) ^ 2 * x * e₂ / 4 ≤ T) :
    a * n₂ / 16 ≤ (n₂ / e₂ * T - n₂) / n₁ := by
  have he₁pos : 0 < e₁ := lt_of_lt_of_le (by positivity) he₁
  have hn₁pos : 0 < n₁ := lt_of_lt_of_le (by positivity) hn₁
  have hκ1 : κ ≤ 1 / 128 := by nlinarith
  have hx2 : x ≤ 129 / 128 * e₁ := by nlinarith
  have hae : a ^ 2 * e₁ ≥ 64 := by
    rw [div_le_iff₀ (by positivity)] at he₁; linarith
  have hsq : 16 * e₁ ≤ n₁ ^ 2 := by
    have h1 : (a / 2 * e₁) ^ 2 ≤ n₁ ^ 2 := pow_le_pow_left₀ (by positivity) hn₁ 2
    nlinarith
  have hkey : a * n₁ * x + 16 * x ≤ 4 * n₁ ^ 2 := by
    have h1 : a * n₁ * x ≤ 129 / 128 * n₁ * (a * e₁) := by
      have := mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ a * n₁)
      linarith
    have h2 : a * e₁ ≤ 2 * n₁ := by linarith
    have h3 : 129 / 128 * n₁ * (a * e₁) ≤ 129 / 128 * n₁ * (2 * n₁) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have hT' : n₁ ^ 2 * e₂ / (4 * x) ≤ T := by
    have : (n₁ / x) ^ 2 * x * e₂ / 4 = n₁ ^ 2 * e₂ / (4 * x) := by field_simp
    linarith
  have hnum : n₂ * (a * n₁ / 16) ≤ n₂ / e₂ * T - n₂ := by
    have h1 : n₂ / e₂ * (n₁ ^ 2 * e₂ / (4 * x)) ≤ n₂ / e₂ * T :=
      mul_le_mul_of_nonneg_left hT' (by positivity)
    have h2 : n₂ / e₂ * (n₁ ^ 2 * e₂ / (4 * x)) = n₂ * (n₁ ^ 2 / (4 * x)) := by
      field_simp
    have h3 : a * n₁ / 16 + 1 ≤ n₁ ^ 2 / (4 * x) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h4 : n₂ * (a * n₁ / 16 + 1) ≤ n₂ * (n₁ ^ 2 / (4 * x)) :=
      mul_le_mul_of_nonneg_left h3 hn₂
    nlinarith
  rw [le_div_iff₀ hn₁pos]; nlinarith

/-- Real inequality behind `increment_of_large_coeff`. -/
lemma increment_aux {a κ ε n₂ e₂ s W Φ c : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hκ : κ ≤ a ^ 2 / 8192) (hεa : ε ≤ a / 128) (hn₂ : a / 2 * e₂ ≤ n₂)
    (he₂ : 0 < e₂) (hs : 0 < s) (hW1 : e₂ ≤ W) (hW2 : W ≤ (1 + κ) * e₂)
    (hΦ : a * n₂ / 16 ≤ Φ) :
    0 < s * (Φ - 2 * ε * n₂) / 2 - s * (W - e₂) ∧
    ((n₂ / e₂ * s + (s * (Φ - 2 * ε * n₂) / 2 - s * (W - e₂)) / W ≤ c) →
      n₂ / e₂ * (1 + a / 128) * s ≤ c) := by
  have hn₂pos : 0 < n₂ := lt_of_lt_of_le (by positivity) hn₂
  have hWpos : 0 < W := lt_of_lt_of_le he₂ hW1
  have hκ0 : κ ≤ a / 8192 := by nlinarith
  have hκe : κ * e₂ ≤ a * n₂ / 4096 := by
    have : κ * e₂ ≤ a ^ 2 / 8192 * e₂ := mul_le_mul_of_nonneg_right hκ he₂.le
    nlinarith
  have hZ : s * n₂ * a / 64 ≤ s * (Φ - 2 * ε * n₂) / 2 - s * (W - e₂) := by
    have h1 : 2 * ε * n₂ ≤ a * n₂ / 64 := by nlinarith
    have h2 : W - e₂ ≤ κ * e₂ := by linarith
    have h3 : s * (W - e₂) ≤ s * (a * n₂ / 4096) :=
      mul_le_mul_of_nonneg_left (h2.trans hκe) hs.le
    have h4 : s * (3 * a * n₂ / 64) ≤ s * (Φ - 2 * ε * n₂) :=
      mul_le_mul_of_nonneg_left (by linarith) hs.le
    nlinarith [mul_pos (mul_pos hs hn₂pos) ha]
  refine ⟨lt_of_lt_of_le (by positivity) hZ, fun hc => ?_⟩
  have hdiv : s * n₂ * a / 64 / W ≤ (s * (Φ - 2 * ε * n₂) / 2 - s * (W - e₂)) / W :=
    div_le_div_of_nonneg_right hZ hWpos.le
  have hW2' : W ≤ 2 * e₂ := by nlinarith
  have hdiv2 : n₂ / e₂ * (a / 128) * s ≤ s * n₂ * a / 64 / W := by
    rw [le_div_iff₀ hWpos]
    have : n₂ / e₂ * (a / 128) * s * W ≤ n₂ / e₂ * (a / 128) * s * (2 * e₂) :=
      mul_le_mul_of_nonneg_left hW2' (by positivity)
    have h2 : n₂ / e₂ * (a / 128) * s * (2 * e₂) = s * n₂ * a / 64 := by field_simp; ring
    linarith
  nlinarith

/-- **Halving increment or large relative coefficient.** Let `G` have odd order,
`E₁ = B(Γ, r₁)`, `E₂ = B(Γ, r₂)` and `X = B(Γ, r₁ + 2r₂)`, with `|X| ≤ (1 + κ)|E₁|`,
`κ ≤ a²/128`. Let `A₂ ⊆ A₁ ⊆ E₁`, `A₂ ⊆ E₂`, `A₁` 3-AP-free with `|A₁| ≥ a|E₁|/2` and
`|E₁| ≥ 64/a²`. Then either the halving preimage `{z | 2z ∈ A₁}` has density
`> α(1 + α/8)` (`α = |A₁|/|X|`) on a translate of `E₂`, or some character `ψ` has
`‖∑ (1_{A₂} - α₂ 1_{E₂}) ψ‖ ≥ a|A₂|/16` with `α₂ = |A₂|/|E₂|`. -/
theorem halving_increment_or_large_coeff (hodd : Odd (Fintype.card G))
    (Γ : Finset (AddChar G ℂ)) {r₁ r₂ a κ : ℝ} (hr₂ : 0 ≤ r₂) (ha : 0 < a) (ha1 : a ≤ 1)
    (hκ : κ ≤ a ^ 2 / 128) (hreg : IsRegularRadius Γ r₁ (2 * r₂) κ)
    (A₁ A₂ : Finset G) (hA₁ : A₁ ⊆ bohr Γ r₁) (hA₂₁ : A₂ ⊆ A₁) (hA₂ : A₂ ⊆ bohr Γ r₂)
    (hfree : ThreeAPFree (A₁ : Set G))
    (hd₁ : a / 2 * (bohr Γ r₁).card ≤ A₁.card) (hsize : 64 / a ^ 2 ≤ (bohr Γ r₁).card) :
    (∃ w, ((A₁.card : ℝ) / (bohr Γ (r₁ + 2 * r₂)).card) *
        (1 + ((A₁.card : ℝ) / (bohr Γ (r₁ + 2 * r₂)).card) / 8) * (bohr Γ r₂).card <
        cnt (univ.filter fun z => 2 • z ∈ A₁) (bohr Γ r₂) w) ∨
    ∃ ψ : AddChar G ℂ, a * A₂.card / 16 ≤
      ‖∑ x, (balF A₂ (bohr Γ r₂) ((A₂.card : ℝ) / (bohr Γ r₂).card) x : ℂ) * ψ x‖ := by
  unfold IsRegularRadius at hreg
  obtain ⟨E₁, hE₁⟩ : ∃ E, E = bohr Γ r₁ := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E, E = bohr Γ r₂ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ E, E = bohr Γ (r₁ + 2 * r₂) := ⟨_, rfl⟩
  rw [← hE₁] at hA₁ hd₁ hsize hreg
  rw [← hE₂] at hA₂ ⊢
  rw [← hX] at hreg ⊢
  have hE₁X : E₁ ⊆ X := by rw [hE₁, hX]; exact bohr_mono (by linarith)
  have hE₂ne : E₂.Nonempty := by rw [hE₂]; exact bohr_nonempty Γ hr₂
  have hE₁pos : (0 : ℝ) < E₁.card := lt_of_lt_of_le (by positivity) hsize
  have hA₁pos : (0 : ℝ) < A₁.card := lt_of_lt_of_le (by positivity) hd₁
  have hA₁ne : A₁.Nonempty := Finset.card_pos.mp (by exact_mod_cast hA₁pos)
  have hE₁Xc : (E₁.card : ℝ) ≤ X.card := by exact_mod_cast Finset.card_le_card hE₁X
  have hXpos : (0 : ℝ) < X.card := lt_of_lt_of_le hE₁pos hE₁Xc
  have hE₂pos : (0 : ℝ) < E₂.card := by exact_mod_cast hE₂ne.card_pos
  obtain ⟨D, hD⟩ : ∃ D, D = E₂.image fun z => 2 • z := ⟨_, rfl⟩
  have hDcard : D.card = E₂.card := by rw [hD]; exact card_image_two_nsmul hodd E₂
  have hDne : D.Nonempty := by rw [hD]; exact hE₂ne.image _
  have hXD : ∀ u ∈ E₁, ∀ e ∈ D, u - e ∈ X := by
    intro u hu e he
    rw [hD] at he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    rw [hX]; rw [hE₁] at hu; rw [hE₂] at hy
    exact sub_mem_bohr hu (two_nsmul_mem_bohr hy)
  have hsymm : ∀ x ∈ X, -x ∈ X := by rw [hX]; intro x hx; exact neg_mem_bohr hx
  have hreg' : (X.card : ℝ) - E₁.card ≤ ((A₁.card : ℝ) / X.card) ^ 2 / 16 * X.card := by
    have hR : ((A₁.card : ℝ) / X.card) ^ 2 / 16 * X.card = (A₁.card : ℝ) ^ 2 / (16 * X.card) := by
      field_simp
    rw [hR, le_div_iff₀ (by positivity)]
    have hκ1 : κ ≤ 1 := by nlinarith
    have h1 : (X.card : ℝ) - E₁.card ≤ κ * E₁.card := by linarith
    have h2 : (X.card : ℝ) ≤ 2 * E₁.card := by nlinarith
    have h3 : (0 : ℝ) ≤ κ * E₁.card := by linarith
    calc ((X.card : ℝ) - E₁.card) * (16 * X.card)
        ≤ (κ * E₁.card) * (16 * (2 * E₁.card)) :=
          mul_le_mul h1 (by linarith) (by positivity) h3
      _ = 32 * κ * (E₁.card : ℝ) ^ 2 := by ring
      _ ≤ a ^ 2 / 4 * (E₁.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (a / 2 * E₁.card) ^ 2 := by ring
      _ ≤ (A₁.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hd₁ 2
  rcases pair_count_ge A₁ X E₁ D (hA₁.trans hE₁X) hE₁X hA₁ne hsymm hDne hXD hreg' with
    ⟨v, hv⟩ | hsum
  · left
    obtain ⟨u, hu⟩ := negTwo_surjective hodd v
    refine ⟨-u, ?_⟩
    have h2u : 2 • (-u) = v := by rw [smul_neg]; simpa using hu
    rw [← cnt_image_two_nsmul hodd, h2u, ← hD, ← hDcard]
    exact hv
  · right
    obtain ⟨ψ, hψ⟩ := exists_large_relative_coeff A₁ A₂ E₂ hfree hA₁ne hA₂₁
      (((A₂.card : ℝ) / E₂.card : ℝ) : ℂ)
    refine ⟨ψ, ?_⟩
    rw [fhat_ind_sub_eq] at hψ
    have hT : threeAPSum (ind A₁) (ind E₂) (ind A₁) = ((∑ x ∈ A₁, cnt A₁ D (-x) : ℕ) : ℂ) := by
      rw [threeAPSum_ind_eq_sum_cnt hodd, hD]; push_cast; rfl
    rw [hT, Complex.norm_natCast, Complex.norm_of_nonneg (by positivity)] at hψ
    have hsum' : ((A₁.card : ℝ) / X.card) ^ 2 * X.card * E₂.card / 4 ≤
        ((∑ x ∈ A₁, cnt A₁ D (-x) : ℕ) : ℝ) := by
      push_cast; rw [← hDcard]; exact hsum
    have := coeff_bound_aux ha ha1 hκ hreg hXpos hd₁ hsize (Nat.cast_nonneg A₂.card) hE₂pos
      hsum'
    linarith

/-- **Increment from a large coefficient.** Let `A₂ ⊆ E₂ = B(Γ, r₂)` with `|A₂| ≥ a|E₂|/2`,
`B(Γ, r₂)` regular with slack `ε` and constant `κ ≤ a²/8192`, `0 < ε ≤ a/128`, and `ψ` with
`‖∑ (1_{A₂} - α₂ 1_{E₂}) ψ‖ ≥ a|A₂|/16`. Then `A₂` has density `≥ α₂(1 + a/128)` on a translate
of `S = B(Γ ∪ {ψ}, ε)`. -/
theorem increment_of_large_coeff (Γ : Finset (AddChar G ℂ)) (ψ : AddChar G ℂ)
    {r₂ ε a κ : ℝ} (hr₂ : 0 ≤ r₂) (hε : 0 < ε) (ha : 0 < a) (ha1 : a ≤ 1)
    (hεa : ε ≤ a / 128) (hκ : κ ≤ a ^ 2 / 8192) (hreg : IsRegularRadius Γ r₂ ε κ)
    (A₂ : Finset G) (hA₂ : A₂ ⊆ bohr Γ r₂) (hd₂ : a / 2 * (bohr Γ r₂).card ≤ A₂.card)
    (hΦ : a * A₂.card / 16 ≤
      ‖∑ x, (balF A₂ (bohr Γ r₂) ((A₂.card : ℝ) / (bohr Γ r₂).card) x : ℂ) * ψ x‖) :
    ∃ y, ((A₂.card : ℝ) / (bohr Γ r₂).card) * (1 + a / 128) * (bohr (insert ψ Γ) ε).card ≤
      cnt A₂ (bohr (insert ψ Γ) ε) y := by
  unfold IsRegularRadius at hreg
  have he₂ : (0 : ℝ) < (bohr Γ r₂).card := by exact_mod_cast (bohr_nonempty Γ hr₂).card_pos
  have hs : (0 : ℝ) < (bohr (insert ψ Γ) ε).card := by
    exact_mod_cast (bohr_nonempty _ hε.le).card_pos
  have hW1 : ((bohr Γ r₂).card : ℝ) ≤ (bohr Γ (r₂ + ε)).card := by
    exact_mod_cast Finset.card_le_card (bohr_mono (by linarith))
  obtain ⟨hZ, himp⟩ := increment_aux (c := 0) ha ha1 hκ hεa hd₂ he₂ hs hW1 hreg hΦ
  obtain ⟨y, hy⟩ := exists_increment_on_bohr_set Γ ψ hr₂ A₂ hA₂ hZ
  obtain ⟨-, himp'⟩ := increment_aux (c := (cnt A₂ (bohr (insert ψ Γ) ε) y : ℝ)) ha ha1 hκ hεa
    hd₂ he₂ hs hW1 hreg hΦ
  exact ⟨y, himp' hy⟩

/- ### The density-increment step -/

/-- Radius bookkeeping for `bourgain_step`. -/
lemma step_radius_aux {a ρ r₂ J : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hρ1 : ρ ≤ 1)
    (hJ1 : 1 ≤ J) (hJa : 73728 ≤ a ^ 2 * J) (hr₂ : ρ ≤ 32 * J ^ 2 * r₂) :
    ρ / (128 * J ^ 3) ≤ min (r₂ / (2 * J)) (a / 128) / 2 := by
  have hJ0 : 0 < J := by linarith
  have hJ2 : J ≤ J ^ 2 := by nlinarith
  have hJ3 : J ^ 2 ≤ J ^ 3 := by
    have : J ^ 3 = J ^ 2 * J := by ring
    rw [this]; nlinarith
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine le_min ?_ ?_
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ρ * (4 * J) ≤ 32 * J ^ 2 * r₂ * (4 * J) := mul_le_mul_of_nonneg_right hr₂ (by positivity)
    nlinarith
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have haJ : 2 ≤ a * J := by nlinarith
    have : a * J ≤ a * J ^ 3 := mul_le_mul_of_nonneg_left (hJ2.trans hJ3) ha.le
    nlinarith

omit [DecidableEq G] in
/-- **One step of Bourgain's density increment.** Let `G` have odd order, `0 < a ≤ 1`, and
`J` with `9(|Γ| + 1) ≤ a² J / 8192`. Let `0 < ρ ≤ 1` with `B(Γ, ρ)` regular (slack `ρ/(2J)`,
constant `a²/8192`), and let `A ⊆ B(Γ, ρ)` be 3-AP-free of relative density `α ≥ a`. If
`64/a² ≤ (ρ/(44J))^(2|Γ|) |G|`, then there are `Γ'` with `|Γ'| ≤ |Γ| + 1`, a radius
`ρ' ∈ [ρ/(128 J³), ρ]` with `B(Γ', ρ')` regular in the same sense, and a 3-AP-free
`A' ⊆ B(Γ', ρ')` of relative density at least `α + a²/4096`. -/
theorem bourgain_step (hodd : Odd (Fintype.card G)) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {J : ℕ} (hJ : 0 < J) (Γ : Finset (AddChar G ℂ))
    (hΓJ : 9 * ((Γ.card : ℝ) + 1) ≤ a ^ 2 / 8192 * J) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hreg : IsRegularRadius Γ ρ (ρ / (2 * J)) (a ^ 2 / 8192))
    (A : Finset G) (hAB : A ⊆ bohr Γ ρ) (hfree : ThreeAPFree (A : Set G))
    (hdens : a * (bohr Γ ρ).card ≤ A.card)
    (hsize : 64 / a ^ 2 ≤ (ρ / (44 * J)) ^ (2 * Γ.card) * Fintype.card G) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (A' : Finset G), Γ'.card ≤ Γ.card + 1 ∧
      ρ / (128 * J ^ 3) ≤ ρ' ∧ ρ' ≤ ρ ∧ IsRegularRadius Γ' ρ' (ρ' / (2 * J)) (a ^ 2 / 8192) ∧
      A' ⊆ bohr Γ' ρ' ∧ ThreeAPFree (A' : Set G) ∧
      ((A.card : ℝ) / (bohr Γ ρ).card + a ^ 2 / 4096) * (bohr Γ' ρ').card ≤ A'.card := by
  classical
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have ha2 : a ^ 2 ≤ a := by nlinarith
  have hκ0 : (0 : ℝ) ≤ a ^ 2 / 8192 := by positivity
  have hκ1 : a ^ 2 / 8192 ≤ 1 := by nlinarith
  have hΓJ' : 9 * (Γ.card : ℝ) ≤ a ^ 2 / 8192 * J := by linarith
  -- the radii `r₁`, `r₂`
  obtain ⟨r₁, hr₁l, hr₁u, hreg₁⟩ :=
    exists_isRegularRadius Γ (ρ := ρ / (2 * J) / 2) (by positivity) hκ1 hJ hΓJ'
  have hr₁ : 0 < r₁ := lt_of_lt_of_le (by positivity) hr₁l
  obtain ⟨r₂, hr₂l, hr₂u, hreg₂⟩ :=
    exists_isRegularRadius Γ (ρ := r₁ / (2 * J) / 4) (by positivity) hκ1 hJ hΓJ'
  have hr₂ : 0 < r₂ := lt_of_lt_of_le (by positivity) hr₂l
  have h1 : ρ ≤ 4 * J * r₁ := by
    rw [div_div, div_le_iff₀ (by positivity)] at hr₁l; linarith
  have h2 : 2 * J * r₁ ≤ ρ := by
    have : r₁ < ρ / (2 * J) := by linarith
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  have h3 : r₁ ≤ 8 * J * r₂ := by
    rw [div_div, div_le_iff₀ (by positivity)] at hr₂l; linarith
  have h4 : 4 * J * r₂ ≤ r₁ := by
    have : r₂ < r₁ / (2 * J) / 2 := by linarith
    rw [div_div, lt_div_iff₀ (by positivity)] at this; linarith
  have hr₁ρ : r₁ ≤ ρ := by nlinarith only [hJ1, hr₁, h2]
  have hr₂r₁ : r₂ ≤ r₁ := by nlinarith only [hJ1, hr₂, h4]
  have hρr₂ : ρ ≤ 32 * J ^ 2 * r₂ := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * J)
    linarith only [this, h1]
  have hr₂ρ : r₂ ≤ ρ := hr₂r₁.trans hr₁ρ
  have hr₁1 : r₁ ≤ 1 := hr₁ρ.trans hρ1
  have hJ2 : (J : ℝ) ≤ J ^ 2 := by nlinarith only [hJ1]
  have hJ3' : (J : ℝ) ^ 2 ≤ J ^ 3 := by
    have : (J : ℝ) ^ 3 = J ^ 2 * J := by ring
    rw [this]; nlinarith only [hJ1]
  have hJ3 : 4 * J ≤ 128 * (J : ℝ) ^ 3 := by nlinarith only [hJ1, hJ2, hJ3']
  have hrad₁ : ρ / (128 * J ^ 3) ≤ r₁ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [h1, hJ3, hr₁]
  have hrad₂ : ρ / (128 * J ^ 3) ≤ r₂ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hρr₂, hJ1, hJ2, hJ3', hr₂]
  have hreg₁' : IsRegularRadius Γ r₁ (2 * r₂) (a ^ 2 / 8192) := by
    refine hreg₁.mono ?_ le_rfl
    rw [le_div_iff₀ (by positivity)]; linarith only [h4]
  -- densities
  have hBpos : (0 : ℝ) < (bohr Γ ρ).card := by exact_mod_cast (bohr_nonempty Γ hρ.le).card_pos
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (A.card : ℝ) / (bohr Γ ρ).card := ⟨_, rfl⟩
  rw [← hα]
  have haα : a ≤ α := by rw [hα, le_div_iff₀ hBpos]; exact hdens
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one hBpos]; exact_mod_cast Finset.card_le_card hAB
  have hApos : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hdens
  have hAne : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hApos)
  -- the two scales
  obtain ⟨X, hX⟩ : ∃ X, X = bohr Γ (ρ + ρ / (2 * J)) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ ρ / (2 * J) := by positivity
  have hBX : bohr Γ ρ ⊆ X := by rw [hX]; exact bohr_mono (by linarith)
  have hXc : (X.card : ℝ) ≤ (1 + a ^ 2 / 8192) * (bohr Γ ρ).card := by rw [hX]; exact hreg
  have hXpos : (0 : ℝ) < X.card :=
    lt_of_lt_of_le hBpos (by exact_mod_cast Finset.card_le_card hBX)
  have hX₁ : ∀ u ∈ bohr Γ ρ, ∀ e ∈ bohr Γ r₁, u - e ∈ X := by
    intro u hu e he; rw [hX]
    exact bohr_mono (by linarith) (sub_mem_bohr hu he)
  have hX₂ : ∀ u ∈ bohr Γ ρ, ∀ e ∈ bohr Γ r₂, u - e ∈ X := by
    intro u hu e he; rw [hX]
    exact bohr_mono (by linarith) (sub_mem_bohr hu he)
  have hregX : (X.card : ℝ) - (bohr Γ ρ).card ≤
      a / 2048 * ((A.card : ℝ) / X.card) / 4 * X.card := by
    have : a / 2048 * ((A.card : ℝ) / X.card) / 4 * X.card = a / 2048 * A.card / 4 := by
      field_simp
    rw [this]
    have : a / 2048 * (a * (bohr Γ ρ).card) / 4 ≤ a / 2048 * A.card / 4 := by
      have := mul_le_mul_of_nonneg_left hdens (by positivity : (0 : ℝ) ≤ a / 2048)
      linarith
    have heq : a / 2048 * (a * (bohr Γ ρ).card) / 4 = a ^ 2 / 8192 * (bohr Γ ρ).card := by ring
    linarith
  have hαX : α * (1 - a ^ 2 / 8192) ≤ (A.card : ℝ) / X.card := by
    rw [hα]; exact div_ge_of_le_mul (Nat.cast_nonneg _) hBpos hXpos hκ1 hXc
  have hη : (0 : ℝ) < a / 2048 := by positivity
  have htwo := exists_dense_two_scales (ε := a / 2048) A X (bohr Γ ρ) (bohr Γ r₁) (bohr Γ r₂)
    (hAB.trans hBX) hBX hAne (bohr_nonempty Γ hr₁.le) (bohr_nonempty Γ hr₂.le) hη hX₁ hX₂ hregX
  rcases htwo with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨x, -, hx₁, hx₂⟩
  · -- increment on a translate of `B(Γ, r₁)`
    refine ⟨Γ, r₁, (bohr Γ r₁).filter fun s => v + s ∈ A, Nat.le_succ _, hrad₁, hr₁ρ, hreg₁,
      Finset.filter_subset _ _, threeAPFree_filter_add hfree _ _, ?_⟩
    have hk := step_aux_a ha ha1 haα hαX
    have : (α + a ^ 2 / 4096) * (bohr Γ r₁).card ≤
        (1 + a / 2048) * ((A.card : ℝ) / X.card) * (bohr Γ r₁).card :=
      mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
    exact this.trans hv.le
  · -- increment on a translate of `B(Γ, r₂)`
    refine ⟨Γ, r₂, (bohr Γ r₂).filter fun s => v + s ∈ A, Nat.le_succ _, hrad₂, hr₂ρ, hreg₂,
      Finset.filter_subset _ _, threeAPFree_filter_add hfree _ _, ?_⟩
    have hk := step_aux_a ha ha1 haα hαX
    have : (α + a ^ 2 / 4096) * (bohr Γ r₂).card ≤
        (1 + a / 2048) * ((A.card : ℝ) / X.card) * (bohr Γ r₂).card :=
      mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
    exact this.trans hv.le
  · -- recentre at `x`
    obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = (bohr Γ r₁).filter fun s => x + s ∈ A := ⟨_, rfl⟩
    obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = (bohr Γ r₂).filter fun s => x + s ∈ A := ⟨_, rfl⟩
    have hA₁c : (A₁.card : ℝ) = cnt A (bohr Γ r₁) x := by rw [hA₁]; rfl
    have hA₂c : (A₂.card : ℝ) = cnt A (bohr Γ r₂) x := by rw [hA₂]; rfl
    have hA₁sub : A₁ ⊆ bohr Γ r₁ := by rw [hA₁]; exact Finset.filter_subset _ _
    have hA₂sub : A₂ ⊆ bohr Γ r₂ := by rw [hA₂]; exact Finset.filter_subset _ _
    have hA₂₁ : A₂ ⊆ A₁ := by
      rw [hA₁, hA₂]; exact Finset.filter_subset_filter _ (bohr_mono hr₂r₁)
    have hfree₁ : ThreeAPFree (A₁ : Set G) := by rw [hA₁]; exact threeAPFree_filter_add hfree _ _
    have hc0 := step_aux_c0 ha ha1 haα hαX
    have hE₁pos : (0 : ℝ) < (bohr Γ r₁).card := by
      exact_mod_cast (bohr_nonempty Γ hr₁.le).card_pos
    have hE₂pos : (0 : ℝ) < (bohr Γ r₂).card := by
      exact_mod_cast (bohr_nonempty Γ hr₂.le).card_pos
    have hlow₁ : α * (1 - a / 512) * (bohr Γ r₁).card ≤ A₁.card := by
      rw [hA₁c]; exact (mul_le_mul_of_nonneg_right hc0 (Nat.cast_nonneg _)).trans hx₁
    have hlow₂ : α * (1 - a / 512) * (bohr Γ r₂).card ≤ A₂.card := by
      rw [hA₂c]; exact (mul_le_mul_of_nonneg_right hc0 (Nat.cast_nonneg _)).trans hx₂
    have hhalf : a / 2 ≤ α * (1 - a / 512) := by nlinarith only [haα, ha, ha1]
    have hd₁ : a / 2 * (bohr Γ r₁).card ≤ A₁.card :=
      (mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)).trans hlow₁
    have hd₂ : a / 2 * (bohr Γ r₂).card ≤ A₂.card :=
      (mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)).trans hlow₂
    have hsize₁ : 64 / a ^ 2 ≤ (bohr Γ r₁).card := by
      refine hsize.trans ((mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans
        (card_bohr_ge Γ hr₁ hr₁1))
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h1]
    have hα₁ : α * (1 - a / 512) ≤ (A₁.card : ℝ) / (bohr Γ r₁).card := by
      rw [le_div_iff₀ hE₁pos]; exact hlow₁
    have hα₂ : α * (1 - a / 512) ≤ (A₂.card : ℝ) / (bohr Γ r₂).card := by
      rw [le_div_iff₀ hE₂pos]; exact hlow₂
    have hκ128 : a ^ 2 / 8192 ≤ a ^ 2 / 128 := by have := sq_nonneg a; linarith only [this]
    rcases halving_increment_or_large_coeff hodd Γ hr₂.le ha ha1 hκ128 hreg₁' A₁ A₂
      hA₁sub hA₂₁ hA₂sub hfree₁ hd₁ hsize₁ with ⟨w, hw⟩ | ⟨ψ, hψ⟩
    · -- halving increment on a translate of `B(Γ, r₂)`
      refine ⟨Γ, r₂, (bohr Γ r₂).filter fun s => w + s ∈ univ.filter fun z => 2 • z ∈ A₁,
        Nat.le_succ _, hrad₂, hr₂ρ, hreg₂, Finset.filter_subset _ _,
        threeAPFree_filter_add (threeAPFree_halve hodd hfree₁) _ _, ?_⟩
      have hX'c : ((bohr Γ (r₁ + 2 * r₂)).card : ℝ) ≤ (1 + a ^ 2 / 8192) * (bohr Γ r₁).card :=
        hreg₁'
      have hX'pos : (0 : ℝ) < (bohr Γ (r₁ + 2 * r₂)).card := by
        exact_mod_cast (bohr_nonempty Γ (by linarith)).card_pos
      have ht := div_ge_of_le_mul (Nat.cast_nonneg A₁.card) hE₁pos hX'pos hκ1 hX'c
      have ht' : α * (1 - a / 512) * (1 - a ^ 2 / 8192) ≤
          (A₁.card : ℝ) / (bohr Γ (r₁ + 2 * r₂)).card :=
        (mul_le_mul_of_nonneg_right hα₁ (by linarith)).trans ht
      have hk := step_aux_c1 ha ha1 haα hα1 ht'
      exact (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)).trans hw.le
    · -- increment on a translate of `B(Γ ∪ {ψ}, ε)`
      obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = min (r₂ / (2 * J)) (a / 128) / 2 := ⟨_, rfl⟩
      have he₀pos : 0 < e₀ := by rw [he₀]; positivity
      have hins : 9 * ((insert ψ Γ).card : ℝ) ≤ a ^ 2 / 8192 * J := by
        have : ((insert ψ Γ).card : ℝ) ≤ Γ.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
        linarith
      obtain ⟨ε, hεl, hεu, hreg₃⟩ := exists_isRegularRadius (insert ψ Γ) he₀pos hκ1 hJ hins
      have hεpos : 0 < ε := lt_of_lt_of_le he₀pos hεl
      have hε2 : ε ≤ r₂ / (2 * J) := by
        have := min_le_left (r₂ / (2 * J)) (a / 128); linarith
      have hεa : ε ≤ a / 128 := by
        have := min_le_right (r₂ / (2 * J)) (a / 128); linarith
      have hreg₂' : IsRegularRadius Γ r₂ ε (a ^ 2 / 8192) := hreg₂.mono hε2 le_rfl
      obtain ⟨y, hy⟩ := increment_of_large_coeff Γ ψ hr₂.le hεpos ha ha1 hεa le_rfl hreg₂' A₂
        hA₂sub hd₂ hψ
      refine ⟨insert ψ Γ, ε, (bohr (insert ψ Γ) ε).filter fun s => y + s ∈ A₂,
        Finset.card_insert_le _ _, ?_, ?_, hreg₃, Finset.filter_subset _ _,
        threeAPFree_filter_add (hfree₁.mono (Finset.coe_subset.mpr hA₂₁)) _ _, ?_⟩
      · -- radius lower bound
        refine le_trans ?_ hεl
        rw [he₀]
        have hJa : 73728 ≤ a ^ 2 * (J : ℝ) := by
          have : (0 : ℝ) ≤ Γ.card := Nat.cast_nonneg _
          linarith
        exact step_radius_aux ha ha1 hρ1 hJ1 hJa hρr₂
      · have : r₂ / (2 * J) ≤ r₂ := div_le_self hr₂.le (by linarith)
        linarith
      · have hk := step_aux_c2 ha ha1 haα hα₂
        exact (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)).trans hy

end Erdos142Lean.Bourgain
