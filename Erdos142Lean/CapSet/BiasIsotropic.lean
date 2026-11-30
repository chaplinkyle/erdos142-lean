/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.Isotropic
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finiteness

/-!
# A biased quadratic form has a large totally singular subspace

For a quadratic form `Q` on a finite `ZMod 3`-space `W`, let `z = #{x | Q x = 0}`. The bias
`3 z - |W|` is controlled by totally singular subspaces: there is a totally singular `U` with
`|3 z - |W|| ≤ 18 |U|`. Equivalently, a form whose zero count deviates from `|W|/3` by `ε |W|`
vanishes on a subspace of codimension `≤ log₃ (6/ε)`; this is the "rank control" that the
standard Gauss-sum bound `|3z - |W|| ≤ 2 |W| 3^{-rank/2}` expresses.

The proof is elementary (no characters): pick a non-zero isotropic `v ∈ S`, put
`P = S ∩ ker (polar v)` and `S'` a complement of `v` in `P`. Then
`3 z_S - |S| = 3 (3 z_{S'} - |S'|)`
(on `S \ P` every line `x + 𝔽₃ v` contains exactly one zero; on `P`, `Q` is constant along `v`),
and `U' ⊔ ⟨v⟩` is totally singular. Induct on the dimension; anisotropic spaces have
dimension `≤ 2` (`exists_zero_of_three_le`).

## Main results

* `Erdos142Lean.Isotropic.bias_le_card_totallySingular`
* `Erdos142Lean.Isotropic.exists_totallySingular_of_bias`
-/

namespace Erdos142Lean.Isotropic

open Finset Module

variable {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [FiniteDimensional (ZMod 3) W]
  [Fintype W]
variable (Q : QuadraticForm (ZMod 3) W)

omit [FiniteDimensional (ZMod 3) W] [Fintype W] in
lemma map_add_smul_of_isotropic {v : W} (hv : Q v = 0) (x : W) (t : ZMod 3) :
    Q (x + t • v) = Q x + t * QuadraticMap.polar Q v x := by
  rw [map_add', QuadraticMap.map_smul, hv, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_comm]
  simp

lemma zmod3_sq_of_ne : ∀ {a : ZMod 3}, a ≠ 0 → a * a = 1 := by decide

open Classical in
omit [FiniteDimensional (ZMod 3) W] in
/-- **One reduction step.** -/
lemma bias_step (S : Submodule (ZMod 3) W) {v : W} (hvS : v ∈ S) (hv0 : v ≠ 0) (hQv : Q v = 0)
    (C : Submodule (ZMod 3) W) (hC : IsCompl (Submodule.span (ZMod 3) {v}) C) :
    let S' := (S ⊓ LinearMap.ker (Q.polarBilin v)) ⊓ C
    (3 * (#(univ.filter fun x => x ∈ S ∧ Q x = 0) : ℤ) - #(univ.filter fun x => x ∈ S)) =
      3 * (3 * (#(univ.filter fun x => x ∈ S' ∧ Q x = 0) : ℤ) -
        #(univ.filter fun x => x ∈ S')) := by
  intro S'
  set ℓ := Q.polarBilin v with hℓ
  have hℓv : ℓ v = 0 := by
    simp only [hℓ, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQv]; simp
  have hℓapp : ∀ x, ℓ x = QuadraticMap.polar Q v x := fun x => rfl
  have hmemS' : ∀ x, x ∈ S' ↔ x ∈ S ∧ ℓ x = 0 ∧ x ∈ C := by
    intro x; exact and_assoc
  have hvC : v ∉ C := by
    intro h
    have : v ∈ Submodule.span (ZMod 3) {v} ⊓ C :=
      Submodule.mem_inf.2 ⟨Submodule.mem_span_singleton_self v, h⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at this
    exact hv0 this
  -- (a) off `P`: exactly one zero on each line `x + 𝔽₃ v`
  have ha : 3 * #(univ.filter fun x => (x ∈ S ∧ ℓ x ≠ 0) ∧ Q x = 0) =
      #(univ.filter fun x => x ∈ S ∧ ℓ x ≠ 0) := by
    rw [show 3 * #(univ.filter fun x => (x ∈ S ∧ ℓ x ≠ 0) ∧ Q x = 0) =
      #((univ.filter fun x => (x ∈ S ∧ ℓ x ≠ 0) ∧ Q x = 0) ×ˢ (univ : Finset (ZMod 3))) by
        rw [card_product, card_univ, ZMod.card, mul_comm]]
    refine card_bij (fun p _ => p.1 + p.2 • v) ?_ ?_ ?_
    · rintro ⟨x, t⟩ hp
      simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨S.add_mem hp.1.1.1 (S.smul_mem t hvS), ?_⟩
      rw [map_add, map_smul, hℓv, smul_zero, add_zero]; exact hp.1.1.2
    · rintro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ heq
      simp only [mem_product, mem_filter, mem_univ, true_and] at h₁ h₂
      simp only at heq
      have hl : ℓ x₁ = ℓ x₂ := by
        have := congrArg ℓ heq
        simpa only [map_add, map_smul, hℓv, smul_zero, add_zero] using this
      have hq := congrArg Q heq
      rw [map_add_smul_of_isotropic Q hQv, map_add_smul_of_isotropic Q hQv, h₁.1.2, h₂.1.2,
        ← hℓapp, ← hℓapp, hl, zero_add, zero_add] at hq
      have ht : t₁ = t₂ := by
        have h3 := congrArg (· * ℓ x₂) hq
        simp only [mul_assoc, zmod3_sq_of_ne h₂.1.1.2, mul_one] at h3
        exact h3
      subst ht
      simp only [Prod.mk.injEq, and_true]
      exact add_right_cancel heq
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨(y - (Q y * ℓ y) • v, Q y * ℓ y), ?_, ?_⟩
      · simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
        refine ⟨⟨S.sub_mem hy.1 (S.smul_mem _ hvS), ?_⟩, ?_⟩
        · rw [map_sub, map_smul, hℓv, smul_zero, sub_zero]; exact hy.2
        · rw [sub_eq_add_neg, ← neg_smul, map_add_smul_of_isotropic Q hQv, ← hℓapp]
          rw [neg_mul, mul_assoc, zmod3_sq_of_ne hy.2, mul_one, add_neg_cancel]
      · simp
  -- (b) on `P`: `P ≅ S' × 𝔽₃` via `(s, t) ↦ s + t v`, and `Q` is constant along `v`
  have hb : ∀ (R : W → Prop) [DecidablePred R]
      (hR : ∀ (s : W) (t : ZMod 3), s ∈ S' → (R (s + t • v) ↔ R s)),
      #(univ.filter fun x => (x ∈ S ∧ ℓ x = 0) ∧ R x) =
        3 * #(univ.filter fun x => x ∈ S' ∧ R x) := by
    intro R _ hR
    rw [show 3 * #(univ.filter fun x => x ∈ S' ∧ R x) =
      #((univ.filter fun x => x ∈ S' ∧ R x) ×ˢ (univ : Finset (ZMod 3))) by
        rw [card_product, card_univ, ZMod.card, mul_comm]]
    symm
    refine card_bij (fun p _ => p.1 + p.2 • v) ?_ ?_ ?_
    · rintro ⟨s, t⟩ hp
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hp ⊢
      obtain ⟨hs, hRs⟩ := hp
      have hs' := (hmemS' s).1 hs
      refine ⟨⟨S.add_mem hs'.1 (S.smul_mem t hvS), ?_⟩, (hR s t hs).2 hRs⟩
      rw [map_add, map_smul, hℓv, smul_zero, add_zero]; exact hs'.2.1
    · rintro ⟨s₁, t₁⟩ h₁ ⟨s₂, t₂⟩ h₂ heq
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at h₁ h₂
      simp only at heq
      have hc₁ := ((hmemS' s₁).1 h₁.1).2.2
      have hc₂ := ((hmemS' s₂).1 h₂.1).2.2
      have hdiff : s₁ - s₂ = (t₂ - t₁) • v := by
        rw [sub_smul, sub_eq_sub_iff_add_eq_add, heq, add_comm]
      have hmem : s₁ - s₂ ∈ Submodule.span (ZMod 3) {v} ⊓ C :=
        Submodule.mem_inf.2 ⟨hdiff ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v),
          C.sub_mem hc₁ hc₂⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
      subst hmem
      rw [sub_self, eq_comm, smul_eq_zero] at hdiff
      rcases hdiff with h | h
      · rw [sub_eq_zero] at h; rw [h]
      · exact absurd h hv0
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      have hyt : y ∈ Submodule.span (ZMod 3) {v} ⊔ C := by rw [hC.sup_eq_top]; trivial
      obtain ⟨a, ha', c, hc, rfl⟩ := Submodule.mem_sup.1 hyt
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha'
      have hcS : c ∈ S := by
        have := S.sub_mem hy.1.1 (S.smul_mem t hvS)
        rwa [add_sub_cancel_left] at this
      have hcl : ℓ c = 0 := by
        have := hy.1.2
        rwa [map_add, map_smul, hℓv, smul_zero, zero_add] at this
      have hcS' : c ∈ S' := (hmemS' c).2 ⟨hcS, hcl, hc⟩
      refine ⟨(c, t), ?_, by simp [add_comm]⟩
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
      refine ⟨hcS', ?_⟩
      have := (hR c t hcS').1
      rw [add_comm] at hy
      exact this hy.2
  have hb1 := hb (fun _ => True) (fun _ _ _ => Iff.rfl)
  have hb2 := hb (fun x => Q x = 0) (fun s t hs => by
    rw [map_add_smul_of_isotropic Q hQv, ← hℓapp, ((hmemS' s).1 hs).2.1, mul_zero, add_zero])
  simp only [and_true] at hb1
  -- (c) split `S` along `ℓ = 0`
  have hsplitS := card_filter_add_card_filter_not (s := univ.filter fun x => x ∈ S)
    (fun x => ℓ x = 0)
  have hsplitZ := card_filter_add_card_filter_not
    (s := univ.filter fun x => x ∈ S ∧ Q x = 0) (fun x => ℓ x = 0)
  simp only [filter_filter] at hsplitS hsplitZ
  have e1 : (univ.filter fun x => (x ∈ S ∧ Q x = 0) ∧ ℓ x = 0) =
      univ.filter fun x => (x ∈ S ∧ ℓ x = 0) ∧ Q x = 0 := by
    ext x; simp only [mem_filter, mem_univ, true_and]; tauto
  have e2 : (univ.filter fun x => (x ∈ S ∧ Q x = 0) ∧ ¬ ℓ x = 0) =
      univ.filter fun x => (x ∈ S ∧ ℓ x ≠ 0) ∧ Q x = 0 := by
    ext x; simp only [mem_filter, mem_univ, true_and, ne_eq]; tauto
  have e3 : (univ.filter fun x => x ∈ S ∧ ¬ ℓ x = 0) = univ.filter fun x => x ∈ S ∧ ℓ x ≠ 0 := rfl
  rw [e1, e2] at hsplitZ
  rw [e3] at hsplitS
  have hb1' : #(univ.filter fun x => x ∈ S ∧ ℓ x = 0) = 3 * #(univ.filter fun x => x ∈ S') := by
    convert hb1 using 2
  have hb2' : #(univ.filter fun x => (x ∈ S ∧ ℓ x = 0) ∧ Q x = 0) =
      3 * #(univ.filter fun x => x ∈ S' ∧ Q x = 0) := by
    exact hb2
  have ha' : (3 : ℤ) * #(univ.filter fun x => (x ∈ S ∧ ℓ x ≠ 0) ∧ Q x = 0) =
      #(univ.filter fun x => x ∈ S ∧ ℓ x ≠ 0) := by exact_mod_cast ha
  have hZ : (#(univ.filter fun x => (x ∈ S ∧ ℓ x = 0) ∧ Q x = 0) : ℤ) +
      #(univ.filter fun x => (x ∈ S ∧ ℓ x ≠ 0) ∧ Q x = 0) =
      #(univ.filter fun x => x ∈ S ∧ Q x = 0) := by exact_mod_cast hsplitZ
  have hS : (#(univ.filter fun x => x ∈ S ∧ ℓ x = 0) : ℤ) +
      #(univ.filter fun x => x ∈ S ∧ ℓ x ≠ 0) = #(univ.filter fun x => x ∈ S) := by
    exact_mod_cast hsplitS
  have hb1z : (#(univ.filter fun x => x ∈ S ∧ ℓ x = 0) : ℤ) =
      3 * #(univ.filter fun x => x ∈ S') := by exact_mod_cast hb1'
  have hb2z : (#(univ.filter fun x => (x ∈ S ∧ ℓ x = 0) ∧ Q x = 0) : ℤ) =
      3 * #(univ.filter fun x => x ∈ S' ∧ Q x = 0) := by exact_mod_cast hb2'
  linear_combination (-3) * hZ + hS + 3 * hb2z - hb1z + ha'


omit [FiniteDimensional (ZMod 3) W] [Fintype W] in
lemma card_submodule [Finite W] (S : Submodule (ZMod 3) W) :
    Nat.card S = 3 ^ finrank (ZMod 3) S := by
  classical
  have : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]

open Classical in
omit [FiniteDimensional (ZMod 3) W] in
lemma card_filter_mem (S : Submodule (ZMod 3) W) :
    #(univ.filter fun x => x ∈ S) = Nat.card S := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

open Classical in
/-- **Bias versus totally singular subspaces.** For every subspace `S` there is a totally
singular `U ≤ S` with `|3 · #{x ∈ S | Q x = 0} - |S|| ≤ 18 |U|`. -/
theorem bias_le_card_totallySingular (S : Submodule (ZMod 3) W) :
    ∃ U : Submodule (ZMod 3) W, U ≤ S ∧ TotallySingular Q U ∧
      |3 * (#(univ.filter fun x => x ∈ S ∧ Q x = 0) : ℤ) - #(univ.filter fun x => x ∈ S)| ≤
        18 * Nat.card U := by
  induction hn : finrank (ZMod 3) S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  by_cases hiso : ∃ v ∈ S, v ≠ 0 ∧ Q v = 0
  · obtain ⟨v, hvS, hv0, hQv⟩ := hiso
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 3) {v})
    set S' := (S ⊓ LinearMap.ker (Q.polarBilin v)) ⊓ C with hS'
    have hstep := bias_step Q S hvS hv0 hQv C hC
    have hvC : v ∉ C := by
      intro h
      have : v ∈ Submodule.span (ZMod 3) {v} ⊓ C :=
        Submodule.mem_inf.2 ⟨Submodule.mem_span_singleton_self v, h⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at this
      exact hv0 this
    have hS'S : S' ≤ S := fun x hx => (Submodule.mem_inf.1 (Submodule.mem_inf.1 hx).1).1
    have hvS' : v ∉ S' := fun h => hvC (Submodule.mem_inf.1 h).2
    have hlt : finrank (ZMod 3) S' < n := by
      rw [← hn]
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hS'S (fun h => hvS' (h ▸ hvS)))
    obtain ⟨U', hU'S', hU', hb⟩ := ih _ hlt S' rfl
    have horth : ∀ u ∈ U', QuadraticMap.polar Q u v = 0 := by
      intro u hu
      have h1 := (Submodule.mem_inf.1 (Submodule.mem_inf.1 (hU'S' hu)).1).2
      rw [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply] at h1
      rw [QuadraticMap.polar_comm]; exact h1
    have hvU' : v ∉ U' := fun h => hvS' (hU'S' h)
    refine ⟨U' ⊔ Submodule.span (ZMod 3) {v}, sup_le (hU'S'.trans hS'S)
      ((Submodule.span_singleton_le_iff_mem v S).2 hvS), ?_, ?_⟩
    · intro w hw
      obtain ⟨u, hu, s, hs, rfl⟩ := Submodule.mem_sup.1 hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
      rw [map_add', hU' u hu, QuadraticMap.map_smul, hQv, QuadraticMap.polar_smul_right,
        horth u hu]
      simp
    · have hcard : Nat.card ↥(U' ⊔ Submodule.span (ZMod 3) {v}) = 3 * Nat.card U' := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq U' (Submodule.span (ZMod 3) {v})
        have hbot : U' ⊓ Submodule.span (ZMod 3) {v} = ⊥ := by
          rw [eq_bot_iff]
          intro w hw
          obtain ⟨hwU, hwv⟩ := Submodule.mem_inf.1 hw
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hwv
          rw [Submodule.mem_bot]
          by_contra hc
          have hc0 : c ≠ 0 := by rintro rfl; simp at hc
          apply hvU'
          have := U'.smul_mem c⁻¹ hwU
          rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
        rw [hbot, finrank_bot, finrank_span_singleton hv0] at h
        rw [add_zero] at h
        rw [card_submodule, card_submodule, h, pow_succ, mul_comm]
      rw [hstep, hcard, abs_mul]
      push_cast
      have : |(3 : ℤ)| = 3 := by norm_num
      rw [this]
      linarith
  · push Not at hiso
    have hS2 : finrank (ZMod 3) S ≤ 2 := by
      by_contra h
      push Not at h
      obtain ⟨v, hvS, hv0, hQv⟩ := exists_zero_of_three_le Q S h
      exact hiso v hvS hv0 hQv
    refine ⟨⊥, bot_le, fun u hu => by rw [Submodule.mem_bot] at hu; simp [hu], ?_⟩
    have hcardS := card_filter_mem S
    rw [card_submodule] at hcardS
    have h9 : 3 ^ finrank (ZMod 3) S ≤ 9 :=
      (Nat.pow_le_pow_right (by norm_num) hS2).trans (by norm_num)
    have hsub : #(univ.filter fun x => x ∈ S ∧ Q x = 0) ≤ #(univ.filter fun x => x ∈ S) :=
      card_le_card (fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩)
    have hbot : Nat.card (⊥ : Submodule (ZMod 3) W) = 1 := by simp
    rw [hbot, abs_le]
    constructor <;> push_cast <;> omega

/-- **Rank control from bias** (whole space). A quadratic form whose zero count `z` satisfies
`|3 z - |W|| ≥ ε` vanishes on a subspace `U` with `ε ≤ 18 |U|`. -/
theorem exists_totallySingular_of_bias :
    ∃ U : Submodule (ZMod 3) W, TotallySingular Q U ∧
      |3 * (#(univ.filter fun x => Q x = 0) : ℤ) - Fintype.card W| ≤ 18 * Nat.card U := by
  classical
  obtain ⟨U, -, hU, hb⟩ := bias_le_card_totallySingular Q ⊤
  refine ⟨U, hU, ?_⟩
  simpa [Submodule.mem_top] using hb

end Erdos142Lean.Isotropic
