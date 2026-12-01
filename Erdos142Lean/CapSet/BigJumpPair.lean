/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.BigJumpGeneral

/-!
# Constrained Kelley–Meka for the pair lift (`docs/BIGJUMP_GENERAL.md` §11, round 18)

* `sum_cosetCount_mul`, `crossOverlap_sq_le`: the cross overlap
  `#{(x, y) ∈ X × Y : x - y ∈ V}` is at most the geometric mean of the self-overlaps. In the
  pair lift this says off-diagonal localisations are dominated by diagonal ones.
* `selfOverlap_eq_sum_fibre`: `count(V) = Σ_u #{(x, y) ∈ A² : x - y ∈ V, x + y = u}`.
* `threeAPFree_diffFibre`, `neg_mem_diffFibre`: each fibre `R_u = {x - y : x, y ∈ A, x + y = u}`
  is 3AP-free and symmetric (doubling injective), so the energy function of `A` on `V` is a sum
  of indicators of symmetric 3AP-free sets.
-/

open Finset

namespace Erdos142Lean.CapSet.BigJump

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable (V : AddSubgroup G) [DecidablePred (· ∈ V)]

/-- `#{(x, y) ∈ X × Y | x - y ∈ V}`. -/
def crossOverlap (X Y : Finset G) : ℕ := ((X ×ˢ Y).filter (fun p => p.1 - p.2 ∈ V)).card

/-- **Coset form of the cross overlap.** `Σ_g |X ∩ (g+V)| |Y ∩ (g+V)| = |V| · cross(X, Y)`. -/
theorem sum_cosetCount_mul (X Y : Finset G) :
    ∑ g, cosetCount V X g * cosetCount V Y g = (carrierFinset V).card * crossOverlap V X Y := by
  have h1 : ∀ g, cosetCount V X g * cosetCount V Y g =
      ∑ x ∈ X, ∑ y ∈ Y, if x - g ∈ V ∧ y - g ∈ V then 1 else 0 := by
    intro g
    simp only [cosetCount, card_filter, sum_mul_sum, ite_and]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset G))]
  have h2 : ∀ x y : G, (∑ g, if x - g ∈ V ∧ y - g ∈ V then 1 else 0) =
      if x - y ∈ V then (carrierFinset V).card else 0 := by
    intro x y
    rw [← card_filter_sub_mem_and V x y, card_filter]
  simp_rw [h2]
  rw [crossOverlap, card_filter, sum_product, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

omit [Fintype G] in
/-- **Cross overlaps are dominated by self-overlaps.** `cross(X, Y)² ≤ count_X · count_Y`. -/
theorem crossOverlap_sq_le [Finite G] (X Y : Finset G) :
    crossOverlap V X Y ^ 2 ≤ selfOverlap V X * selfOverlap V Y := by
  have := Fintype.ofFinite G
  have hcs := sum_mul_sq_le_sq_mul_sq univ (cosetCount V X) (cosetCount V Y)
  rw [sum_cosetCount_mul, sum_sq_cosetCount, sum_sq_cosetCount] at hcs
  have hV : 0 < (carrierFinset V).card := carrierFinset_card_pos V
  have : (carrierFinset V).card ^ 2 * crossOverlap V X Y ^ 2 ≤
      (carrierFinset V).card ^ 2 * (selfOverlap V X * selfOverlap V Y) := by
    calc (carrierFinset V).card ^ 2 * crossOverlap V X Y ^ 2
        = ((carrierFinset V).card * crossOverlap V X Y) ^ 2 := by ring
      _ ≤ (carrierFinset V).card * selfOverlap V X *
          ((carrierFinset V).card * selfOverlap V Y) := hcs
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left this (pow_pos hV 2)

/-- Fibre decomposition of the self-overlap along `x + y`. -/
theorem selfOverlap_eq_sum_fibre [DecidableEq G] (A : Finset G) :
    selfOverlap V A =
      ∑ u, ((A ×ˢ A).filter (fun p => p.1 - p.2 ∈ V ∧ p.1 + p.2 = u)).card := by
  rw [selfOverlap, card_eq_sum_card_fiberwise (f := fun p : G × G => p.1 + p.2)
    (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun u _ => ?_
  rw [filter_filter]

omit [Fintype G] in
/-- The difference fibre `R_u = {x - y : x, y ∈ A, x + y = u}` of a 3AP-free set is 3AP-free
(doubling injective). -/
theorem threeAPFree_diffFibre (hdbl : Function.Injective (fun x : G => x + x)) (A : Set G)
    (hA : ThreeAPFree A) (u : G) :
    ThreeAPFree {v | ∃ x ∈ A, ∃ y ∈ A, x + y = u ∧ x - y = v} := by
  rintro _ ⟨x₁, hx₁, y₁, -, hs₁, rfl⟩ _ ⟨x₂, hx₂, y₂, -, hs₂, rfl⟩ _ ⟨x₃, hx₃, y₃, -, hs₃, rfl⟩ h
  have hd : ∀ x y : G, x + y = u → x + x = u + (x - y) := fun x y hs => by rw [← hs]; abel
  have key : (x₁ + x₃) + (x₁ + x₃) = (x₂ + x₂) + (x₂ + x₂) := by
    have e1 := hd x₁ y₁ hs₁
    have e2 := hd x₂ y₂ hs₂
    have e3 := hd x₃ y₃ hs₃
    calc (x₁ + x₃) + (x₁ + x₃) = (x₁ + x₁) + (x₃ + x₃) := by abel
      _ = (u + (x₁ - y₁)) + (u + (x₃ - y₃)) := by rw [e1, e3]
      _ = u + u + ((x₁ - y₁) + (x₃ - y₃)) := by abel
      _ = u + u + ((x₂ - y₂) + (x₂ - y₂)) := by rw [h]
      _ = (u + (x₂ - y₂)) + (u + (x₂ - y₂)) := by abel
      _ = (x₂ + x₂) + (x₂ + x₂) := by rw [e2]
  have h12 : x₁ = x₂ := hA hx₁ hx₂ hx₃ (hdbl key)
  have e1 := hd x₁ y₁ hs₁
  have e2 := hd x₂ y₂ hs₂
  rw [h12] at e1 ⊢
  exact add_left_cancel (e1.symm.trans e2)

omit [Fintype G] in
/-- The difference fibres are symmetric. -/
theorem neg_mem_diffFibre (A : Set G) (u v : G)
    (hv : v ∈ {v | ∃ x ∈ A, ∃ y ∈ A, x + y = u ∧ x - y = v}) :
    -v ∈ {v | ∃ x ∈ A, ∃ y ∈ A, x + y = u ∧ x - y = v} := by
  obtain ⟨x, hx, y, hy, hs, rfl⟩ := hv
  exact ⟨y, hy, x, hx, by rw [add_comm, hs], by abel⟩

end Erdos142Lean.CapSet.BigJump
