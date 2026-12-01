/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.BigJumpRelative

/-!
# Round 14: almost-period counting, covering by intersection, theta-measure criterion

See `docs/BIGJUMP_GENERAL.md` §7.

* `card_mul_card_le_card_mul_card_periods` (**Croot–Sisask pigeonhole**): if `X ⊆ Y` and `Y`
  is a union of `V`-cosets, then `|V| · |X| ≤ |Y| · #{t ∈ V | ∃ x ∈ X, x + t ∈ X}`. Applied in
  `G^k` with `V` embedded diagonally and `Y` a product of cosets, a set of good sample tuples of
  relative size `η` has `≥ η |V|` common shifts.
* `local_gain_mono`, `relative_step_of_cover`: local gains at `W_g ≤ V` survive passing to any
  common `V' ≤ W_g`; so the relative step holds at an intersection of the per-coset subgroups.
* `le_conv`, `conv_zero_eq`, `mul_sum_le_sum_conv`, `div_one_add_le` (**theta-Bohr criterion**,
  dual side): for nonnegative `ĝ, ŵ` on a finite group, `(ĝ * ŵ)(ξ) ≥ ŵ(0) ĝ(ξ)`, hence the
  normalised energy drops by at most the factor `1 + D`,
  `D = ∑_{η ≠ 0} ĝ(-η) ŵ(η) / (ŵ(0) ĝ(0))`.
-/

open Finset

namespace Erdos142Lean.CapSet.BigJump

section Pigeonhole

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
variable (V : AddSubgroup H) [DecidablePred (· ∈ V)]

/-- **Croot–Sisask pigeonhole.** If `X ⊆ Y` and `Y + V = Y`, then
`|V| · |X| ≤ |Y| · #{t ∈ V | ∃ x ∈ X, x + t ∈ X}`. -/
theorem card_mul_card_le_card_mul_card_periods (X Y : Finset H) (hXY : X ⊆ Y)
    (hY : ∀ y ∈ Y, ∀ v ∈ V, y + v ∈ Y) :
    (carrierFinset V).card * X.card ≤
      Y.card * ((carrierFinset V).filter (fun t => ∃ x ∈ X, x + t ∈ X)).card := by
  set T := (carrierFinset V).filter (fun t => ∃ x ∈ X, x + t ∈ X)
  set v := (carrierFinset V).card
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  -- support of `c_V` lies in `Y`
  have hsupp : ∀ g, g ∉ Y → cosetCount V X g = 0 := by
    intro g hg
    rw [cosetCount, card_eq_zero, filter_eq_empty_iff]
    intro x hx hxg
    apply hg
    have := hY x (hXY hx) (-(x - g)) (V.neg_mem hxg)
    simpa using this
  have hsum : ∑ g ∈ Y, cosetCount V X g = v * X.card := by
    rw [← sum_cosetCount V X]
    exact sum_subset (subset_univ _) fun g _ hg => hsupp g hg
  have hsq : ∑ g ∈ Y, cosetCount V X g ^ 2 = v * selfOverlap V X := by
    rw [← sum_sq_cosetCount V X]
    exact sum_subset (subset_univ _) fun g _ hg => by rw [hsupp g hg]; simp
  have hcs := sq_sum_le_card_mul_sum_sq (s := Y) (f := fun g => cosetCount V X g)
  rw [hsum, hsq] at hcs
  -- `count ≤ |T| |X|`
  have hcount : selfOverlap V X ≤ T.card * X.card := by
    rw [selfOverlap, ← card_product]
    refine card_le_card_of_injOn (fun p => (p.1 - p.2, p.2)) ?_ ?_
    · intro p hp
      simp only [coe_filter, mem_product] at hp
      simp only [coe_product, Set.mem_prod, mem_coe, T, mem_filter, carrierFinset, mem_univ,
        true_and]
      refine ⟨⟨hp.2, p.2, hp.1.2, by simpa using hp.1.1⟩, hp.1.2⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      ext
      · have := h.1
        rw [h.2] at this
        simpa using this
      · exact h.2
  have hv : 0 < v := carrierFinset_card_pos V
  have hXc : 0 < X.card := hX.card_pos
  have h1 : v * (v * X.card ^ 2) ≤ v * (Y.card * (T.card * X.card)) := by
    calc v * (v * X.card ^ 2) = (v * X.card) ^ 2 := by ring
      _ ≤ Y.card * (v * selfOverlap V X) := hcs
      _ = v * (Y.card * selfOverlap V X) := by ring
      _ ≤ v * (Y.card * (T.card * X.card)) := by gcongr
  have h2 := Nat.le_of_mul_le_mul_left h1 hv
  have h3 : (v * X.card) * X.card ≤ (Y.card * T.card) * X.card := by
    calc (v * X.card) * X.card = v * X.card ^ 2 := by ring
      _ ≤ Y.card * (T.card * X.card) := h2
      _ = (Y.card * T.card) * X.card := by ring
  exact Nat.le_of_mul_le_mul_right h3 hXc

end Pigeonhole

section Cover

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable (V V' W : AddSubgroup G) [DecidablePred (· ∈ V)] [DecidablePred (· ∈ V')]
  [DecidablePred (· ∈ W)] (A : Finset G)

/-- Local gains survive refinement: if `V' ≤ W ≤ V` and the local energy of `A ∩ (g + V)` at
`W` is `≥ 1 + ε`, then so is its local energy at `V'`. -/
theorem local_gain_mono (h1 : V' ≤ W) {ε : ℝ} (g : G)
    (hW : (1 + ε) * ((carrierFinset W).card * cosetCount V A g ^ 2 : ℝ) ≤
      (carrierFinset V).card * selfOverlap W (A.filter (fun a => a - g ∈ V))) :
    (1 + ε) * ((carrierFinset V').card * cosetCount V A g ^ 2 : ℝ) ≤
      (carrierFinset V).card * selfOverlap V' (A.filter (fun a => a - g ∈ V)) := by
  have href : ((carrierFinset V').card : ℝ) * selfOverlap W (A.filter (fun a => a - g ∈ V)) ≤
      (carrierFinset W).card * selfOverlap V' (A.filter (fun a => a - g ∈ V)) := by
    exact_mod_cast card_mul_selfOverlap_le V' W _ h1
  have hw : (0 : ℝ) < (carrierFinset W).card := by exact_mod_cast carrierFinset_card_pos W
  have hv' : (0 : ℝ) ≤ (carrierFinset V').card := by positivity
  have hv : (0 : ℝ) ≤ (carrierFinset V).card := by positivity
  have e1 := mul_le_mul_of_nonneg_left hW hv'
  have e2 := mul_le_mul_of_nonneg_left href hv
  refine le_of_mul_le_mul_left ?_ hw
  nlinarith [e1, e2]

/-- **Relative step by covering.** Suppose each heavy `V`-coset `g` (`≥ θ` points) has its own
`W g ≤ V` with local energy `≥ 1 + ε`, and `V' ≤ V` lies in every `W g` (e.g. their
intersection, of codimension at most the sum). Then `E_{V'} ≥ (1 + ε/2) E_V`. -/
theorem relative_step_of_cover (hV' : V' ≤ V) {ε : ℝ} (hε : 0 ≤ ε) (θ : ℕ)
    (hθ : 2 * θ * Fintype.card G ≤ A.card * (carrierFinset V).card)
    (W : G → AddSubgroup G) [∀ g, DecidablePred (· ∈ W g)]
    (hsub : ∀ g, θ ≤ cosetCount V A g → V' ≤ W g)
    (hloc : ∀ g, θ ≤ cosetCount V A g → (1 + ε) * ((carrierFinset (W g)).card *
      cosetCount V A g ^ 2 : ℝ) ≤ (carrierFinset V).card *
        selfOverlap (W g) (A.filter (fun a => a - g ∈ V))) :
    (1 + ε / 2) * ((carrierFinset V').card * selfOverlap V A : ℝ) ≤
      (carrierFinset V).card * selfOverlap V' A :=
  relative_step_of_local V V' A hV' hε θ hθ fun g hg =>
    local_gain_mono V V' (W g) A (hsub g hg) g (hloc g hg)

end Cover

section Theta

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Convolution on a finite group: `(g ⋆ w)(ξ) = ∑_η g(ξ - η) w(η)`. -/
def conv (g w : Γ → ℝ) (ξ : Γ) : ℝ := ∑ η, g (ξ - η) * w η

/-- **Two-line criterion, line 1.** For nonnegative `g, w`, `w(0) g(ξ) ≤ (g ⋆ w)(ξ)`. -/
theorem le_conv (g w : Γ → ℝ) (hg : ∀ x, 0 ≤ g x) (hw : ∀ x, 0 ≤ w x) (ξ : Γ) :
    w 0 * g ξ ≤ conv g w ξ := by
  have := single_le_sum (f := fun η => g (ξ - η) * w η) (fun η _ => mul_nonneg (hg _) (hw _))
    (mem_univ (0 : Γ))
  simpa [conv, mul_comm] using this

/-- `(g ⋆ w)(0) = w(0) g(0) + ∑_{η ≠ 0} g(-η) w(η)`. -/
theorem conv_zero_eq (g w : Γ → ℝ) [DecidableEq Γ] :
    conv g w 0 = w 0 * g 0 + ∑ η ∈ univ.erase 0, g (-η) * w η := by
  rw [conv, ← add_sum_erase _ _ (mem_univ (0 : Γ))]
  simp [mul_comm]

/-- Energies against `P ≥ 0`: `w(0) ∑ P g ≤ ∑ P (g ⋆ w)`. -/
theorem mul_sum_le_sum_conv (g w P : Γ → ℝ) (hg : ∀ x, 0 ≤ g x) (hw : ∀ x, 0 ≤ w x)
    (hP : ∀ x, 0 ≤ P x) : w 0 * ∑ ξ, P ξ * g ξ ≤ ∑ ξ, P ξ * conv g w ξ := by
  rw [mul_sum]
  refine sum_le_sum fun ξ _ => ?_
  have := le_conv g w hg hw ξ
  nlinarith [hP ξ]

/-- **Two-line criterion, line 2 (normalised).** With `D = ∑_{η ≠ 0} g(-η) w(η) / (w(0) g(0))`,
the normalised energy `∑ P ĝ / ĝ(0)` drops by at most the factor `1 + D` when `ĝ` is replaced
by `ĝ ⋆ ŵ` (i.e. the measure is multiplied by a positive-definite `w`). -/
theorem div_one_add_le [DecidableEq Γ] (g w P : Γ → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hw : ∀ x, 0 ≤ w x) (hP : ∀ x, 0 ≤ P x) (hg0 : 0 < g 0) (hw0 : 0 < w 0) :
    (∑ ξ, P ξ * g ξ / g 0) / (1 + (∑ η ∈ univ.erase 0, g (-η) * w η) / (w 0 * g 0)) ≤
      (∑ ξ, P ξ * conv g w ξ) / conv g w 0 := by
  have hD : 0 ≤ ∑ η ∈ univ.erase 0, g (-η) * w η :=
    sum_nonneg fun η _ => mul_nonneg (hg _) (hw _)
  have hc0 : conv g w 0 = (w 0 * g 0) * (1 + (∑ η ∈ univ.erase 0, g (-η) * w η) /
      (w 0 * g 0)) := by
    rw [conv_zero_eq]
    field_simp
  have hpos : 0 < 1 + (∑ η ∈ univ.erase 0, g (-η) * w η) / (w 0 * g 0) := by
    have : 0 ≤ (∑ η ∈ univ.erase 0, g (-η) * w η) / (w 0 * g 0) := by positivity
    linarith
  have hE := mul_sum_le_sum_conv g w P hg hw hP
  rw [hc0, ← sum_div]
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hS : 0 ≤ ∑ ξ, P ξ * g ξ := sum_nonneg fun ξ _ => mul_nonneg (hP _) (hg _)
  calc (∑ ξ, P ξ * g ξ) * (w 0 * g 0 * (1 + (∑ η ∈ univ.erase 0, g (-η) * w η) /
        (w 0 * g 0)))
      = (w 0 * ∑ ξ, P ξ * g ξ) * (g 0 * (1 + (∑ η ∈ univ.erase 0, g (-η) * w η) /
        (w 0 * g 0))) := by ring
    _ ≤ (∑ ξ, P ξ * conv g w ξ) * (g 0 * (1 + (∑ η ∈ univ.erase 0, g (-η) * w η) /
        (w 0 * g 0))) := mul_le_mul_of_nonneg_right hE (by positivity)

end Theta

end Erdos142Lean.CapSet.BigJump
