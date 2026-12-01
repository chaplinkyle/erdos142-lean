/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# 3APs, Schoen's equation `x + y + z = 3w`, and Behrend sets in `(ZMod p)ⁿ` (round 11)

* `card_threeAP_le_card_schoen`: every 3AP `(x, y, z)` (`x + z = 2y`) gives the solution
  `(x, z, y, y)` of `x + y + z = 3w`, so a set has at least as many solutions of Schoen's equation
  as 3APs. Few solutions of Schoen's equation imply few 3APs; the converse is what a Schoen-type
  big-jump step would need, and experiment e16 shows it fails for threshold sets in `𝔽₅ᵏ`, `𝔽₇ᵏ`.
* `threeAPFree_of_val_lift`: a set in `(ZMod p)ⁿ` whose coordinates have `2·val < p` is 3AP-free
  as soon as its lift to `ℕⁿ` is (no wrap-around).
* `threeAPFree_zmod_sphere`: Behrend's sphere sets transfer to `(ZMod p)ⁿ`, giving explicit
  3AP-free test sets in every `𝔽_pⁿ`.
-/

namespace Erdos142Lean.CapSet

open Finset

/-- **3APs inject into solutions of `x + y + z = 3w`.** -/
theorem card_threeAP_le_card_schoen {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    ((A ×ˢ A ×ˢ A).filter (fun t => t.1 + t.2.2 = t.2.1 + t.2.1)).card ≤
      ((A ×ˢ A ×ˢ A ×ˢ A).filter
        (fun q => q.1 + q.2.1 + q.2.2.1 = 3 • q.2.2.2)).card := by
  refine card_le_card_of_injOn (fun t => (t.1, t.2.2, t.2.1, t.2.1)) ?_ ?_
  · intro t ht
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at ht ⊢
    obtain ⟨⟨h1, h2, h3⟩, h⟩ := ht
    refine ⟨⟨h1, h3, h2, h2⟩, ?_⟩
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul, ← h]
  · intro s _ t _ hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨h1, h2, h3, -⟩ := hst
    exact Prod.ext h1 (Prod.ext h3 h2)

/-- **No wrap-around.** A set in `(ZMod p)ⁿ` with `2 · val < p` in every coordinate is 3AP-free
if its coordinatewise lift to `ℕⁿ` is. -/
theorem threeAPFree_of_val_lift {p n : ℕ} [NeZero p] {S : Set (Fin n → ZMod p)}
    (hsmall : ∀ x ∈ S, ∀ i, 2 * (x i).val < p)
    (hlift : ThreeAPFree ((fun x i => (x i).val) '' S)) : ThreeAPFree S := by
  intro a ha b hb c hc h
  have key : (fun i => (a i).val) + (fun i => (c i).val) =
      (fun i => (b i).val) + (fun i => (b i).val) := by
    funext i
    have hi : a i + c i = b i + b i := by simpa using congrFun h i
    have h1 : (a i + c i).val = (a i).val + (c i).val :=
      ZMod.val_add_of_lt (by have := hsmall a ha i; have := hsmall c hc i; omega)
    have h2 : (b i + b i).val = (b i).val + (b i).val :=
      ZMod.val_add_of_lt (by have := hsmall b hb i; omega)
    simp only [Pi.add_apply]
    rw [← h1, ← h2, hi]
  have := hlift ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ key
  funext i
  exact ZMod.val_injective p (congrFun this i)

/-- **Behrend sets in `(ZMod p)ⁿ`.** Points with `2 · val < p` in every coordinate and
`∑ val² = k` form a 3AP-free set. -/
theorem threeAPFree_zmod_sphere (p n k : ℕ) [NeZero p] :
    ThreeAPFree {x : Fin n → ZMod p | (∀ i, 2 * (x i).val < p) ∧ ∑ i, (x i).val ^ 2 = k} := by
  refine threeAPFree_of_val_lift (fun x hx => hx.1) ?_
  refine (Behrend.threeAPFree_sphere (n := n) (d := p) (k := k)).mono ?_
  rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
  simp only [Behrend.sphere, coe_filter, Behrend.mem_box, Set.mem_ofPred_eq]
  exact ⟨fun i => by have := hx1 i; omega, hx2⟩

end Erdos142Lean.CapSet
