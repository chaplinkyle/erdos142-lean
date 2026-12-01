/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Two facts behind the power-increment experiments (round 10, `docs/LOGLOG.md`)

* `threeAPFree_fibred`: in a product group `G × H`, the fibred set
  `{(c, v) | c ∈ S, v ∈ C c}` is 3AP-free whenever `S` and every fibre `C c` are. The fibres may
  be chosen independently (for instance randomly rotated copies of one cap), which hides the
  second level of structure from the global Fourier spectrum. Experiment e14 uses these sets.
* `exists_coset_card_mul_ge`: for a subgroup `V`, some `a ∈ A` has
  `#{(x, y) ∈ A² | x - y ∈ V} ≤ |A| · #{y ∈ A | a - y ∈ V}`. In density terms: the best coset of
  `V` has relative density at least `α · E_{x ∈ V} μ_A∘μ_A(x)` (with `μ_A∘μ_A` normalised to
  mean `1`). So a one-shot gain `G` on `V` is the same as a large average of the self-correlation
  of `A` over `V`, with no square-root loss. Experiment e15 measures this average.
-/

namespace Erdos142Lean.CapSet

open Finset

/-- **Fibred 3AP-free sets.** If `S ⊆ G` and every fibre `C c ⊆ H` are 3AP-free, so is
`{(c, v) | c ∈ S, v ∈ C c}` in `G × H`. -/
theorem threeAPFree_fibred {G H : Type*} [AddCommMonoid G] [IsCancelAdd G] [AddCommMonoid H]
    {S : Set G} {C : G → Set H} (hS : ThreeAPFree S) (hC : ∀ c ∈ S, ThreeAPFree (C c)) :
    ThreeAPFree {p : G × H | p.1 ∈ S ∧ p.2 ∈ C p.1} := by
  rintro ⟨a₁, a₂⟩ ⟨ha₁, ha₂⟩ ⟨b₁, b₂⟩ ⟨hb₁, hb₂⟩ ⟨c₁, c₂⟩ ⟨hc₁, hc₂⟩ h
  change a₁ ∈ S at ha₁; change a₂ ∈ C a₁ at ha₂; change b₁ ∈ S at hb₁
  change b₂ ∈ C b₁ at hb₂; change c₁ ∈ S at hc₁; change c₂ ∈ C c₁ at hc₂
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : a₁ = b₁ := hS ha₁ hb₁ hc₁ h1
  have e2 : c₁ = b₁ := by rw [e1] at h1; exact add_left_cancel h1
  rw [e1] at ha₂
  rw [e2] at hc₂
  exact Prod.ext e1 (hC b₁ hb₁ ha₂ hb₂ hc₂ h2)

/-- **Best coset versus self-correlation.** For a subgroup `V`, some `a ∈ A` satisfies
`#{(x, y) ∈ A × A | x - y ∈ V} ≤ |A| · #{y ∈ A | a - y ∈ V}`. -/
theorem exists_coset_card_mul_ge {G : Type*} [AddGroup G] [DecidableEq G] (V : AddSubgroup G)
    [DecidablePred (· ∈ V)] (A : Finset G) (hA : A.Nonempty) :
    ∃ a ∈ A, ((A ×ˢ A).filter (fun p => p.1 - p.2 ∈ V)).card ≤
      A.card * (A.filter (fun y => a - y ∈ V)).card := by
  obtain ⟨a, ha, hmax⟩ := exists_max_image A (fun x => (A.filter (fun y => x - y ∈ V)).card) hA
  refine ⟨a, ha, ?_⟩
  have e : ((A ×ˢ A).filter (fun p => p.1 - p.2 ∈ V)).card =
      ∑ x ∈ A, (A.filter (fun y => x - y ∈ V)).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [card_filter]
  rw [e]
  calc ∑ x ∈ A, (A.filter (fun y => x - y ∈ V)).card
      ≤ ∑ _x ∈ A, (A.filter (fun y => a - y ∈ V)).card := sum_le_sum fun x hx => hmax x hx
    _ = A.card * (A.filter (fun y => a - y ∈ V)).card := by rw [sum_const, smul_eq_mul]

end Erdos142Lean.CapSet
