/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Affine images and preimages of 3AP-free sets

## Main results

* `Erdos142Lean.threeAPFree_preimage_affine`, `Erdos142Lean.threeAPFree_image_affine`:
  3AP-freeness of subsets of `ℕ` is preserved by `x ↦ a + q x` (`q ≥ 1`) in both directions.
* `Erdos142Lean.threeAPFree_cast_zmod`: if `A ⊆ {0, …, n-1}` is 3AP-free and `2n ≤ M`, then the
  image of `A` in `ZMod M` is 3AP-free.
* `Erdos142Lean.card_image_cast_zmod`: the cast `ℕ → ZMod M` is injective on `{0, …, M-1}`.
-/

namespace Erdos142Lean

open Finset


/-- Pulling back a 3-AP-free set along `x ↦ a + q x` (`q ≥ 1`) gives a 3-AP-free set. -/
lemma threeAPFree_preimage_affine {A : Set ℕ} (hA : ThreeAPFree A) (a : ℕ) {q : ℕ} (hq : 0 < q) :
    ThreeAPFree {x : ℕ | a + q * x ∈ A} := by
  rw [threeAPFree_iff_eq_right] at hA ⊢
  intro x hx y hy z hz hxyz
  have hq' : q * x + q * z = q * y + q * y := by rw [← mul_add, ← mul_add, hxyz]
  have := hA hx hy hz (by omega)
  have : q * x = q * z := by omega
  exact Nat.eq_of_mul_eq_mul_left hq this

/-- Pushing forward a 3-AP-free set along `x ↦ a + q x` (`q ≥ 1`) gives a 3-AP-free set. -/
lemma threeAPFree_image_affine {S : Set ℕ} (hS : ThreeAPFree S) (a : ℕ) {q : ℕ} (hq : 0 < q) :
    ThreeAPFree ((fun x => a + q * x) '' S) := by
  rw [threeAPFree_iff_eq_right] at hS ⊢
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
  simp only at h ⊢
  have h' : q * (x + z) = q * (y + y) := by rw [mul_add, mul_add]; omega
  have := hS hx hy hz (Nat.eq_of_mul_eq_mul_left hq h')
  rw [this]

/- ### Embedding into `ZMod M` -/

/-- If `A ⊆ {0,…,n-1}` is 3-AP-free and `2n ≤ M`, its image in `ZMod M` is 3-AP-free. -/
theorem threeAPFree_cast_zmod {A : Finset ℕ} {n M : ℕ} (hAn : ∀ a ∈ A, a < n) (hM : 2 * n ≤ M)
    (hA : ThreeAPFree (A : Set ℕ)) :
    ThreeAPFree ((A.image (fun a : ℕ => (a : ZMod M)) : Finset (ZMod M)) : Set (ZMod M)) := by
  rw [threeAPFree_iff_eq_right] at hA
  intro u hu v hv w hw huvw
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv hw
  rcases hu with ⟨x, hx, hxu⟩
  rcases hv with ⟨y, hy, hyv⟩
  rcases hw with ⟨z, hz, hzw⟩
  subst hxu hyv hzw
  have hx' := hAn x hx; have hy' := hAn y hy; have hz' := hAn z hz
  have h1 : ((x + z : ℕ) : ZMod M) = ((y + y : ℕ) : ZMod M) := by push_cast; exact huvw
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h1
  have hxz : x = z := hA hx hy hz h1
  have hxy : x = y := by omega
  rw [hxy]

/-- The cast `ℕ → ZMod M` is injective on `{0, …, M - 1}`, so it preserves cardinalities. -/
lemma card_image_cast_zmod {A : Finset ℕ} {M : ℕ} (hAM : ∀ a ∈ A, a < M) :
    (A.image (fun a : ℕ => (a : ZMod M))).card = A.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  simp only at hxy
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hAM x hx),
    Nat.mod_eq_of_lt (hAM y hy)] at hxy
  exact hxy

end Erdos142Lean
