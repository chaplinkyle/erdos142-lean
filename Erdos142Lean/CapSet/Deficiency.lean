/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.Meshulam

/-!
# Meshulam's step for sets with few three-term progressions

`Erdos142Lean.Meshulam.exists_increment` handles cap sets. Here the same integer Fourier argument
is run for an arbitrary finite set `A` in a `ZMod 3`-vector space, with the number
`T = #{(x, y, z) ∈ A³ | x + y + z = 0}` of (possibly trivial) progressions as a parameter.

## Main result

* `Erdos142Lean.Meshulam.exists_increment_of_count`: some non-zero functional `f` and level `j`
  satisfy `|A|³ - |V| T ≤ (3 |A ∩ {f = j}| - |A|) (|V| |A| - |A|²)`.

In normalized terms, with `α = |A| / |V|` and the deficiency `𝒟 = 1 - |V| T / |A|³` of the
normalized progression count, the affine hyperplane `{f = j}` has relative density at least
`α (1 + α 𝒟 / (1 - α))`. So a deficient set always has a codimension-one increment of relative
size `α 𝒟 / (1 - α)`. `Erdos142Lean.NormGraph` shows this is sharp up to a constant factor:
there are cap sets with no codimension-one increment of relative size more than `√6 · α`.
-/

namespace Erdos142Lean.Meshulam

open Finset Erdos142Lean

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
variable [DecidableEq V] [Fintype (Module.Dual (ZMod 3) V)]

local notation "D" => (Fintype.card (Module.Dual (ZMod 3) V) : ℤ)

/-- **Meshulam step with a progression count.** For any finite `A`, with
`T = #{(x, y, z) ∈ A³ | x + y + z = 0}`, some non-zero functional `f` and level `j` satisfy
`|A|³ - D T ≤ (3 |A ∩ {f = j}| - |A|) (D |A| - |A|²)`, where `D` is the number of functionals
(`= |V|`). -/
theorem exists_increment_of_count (A : Finset V)
    (hne : ∃ f : Module.Dual (ZMod 3) V, f ≠ 0) :
    ∃ f : Module.Dual (ZMod 3) V, f ≠ 0 ∧ ∃ j : ZMod 3,
      (#A : ℤ) ^ 3 - D * (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, if x + y + z = 0 then (1 : ℤ) else 0) ≤
        (3 * fiberCard f A j - #A) * (D * #A - (#A : ℤ) ^ 2) := by
  classical
  set s : ℤ := (#A : ℤ) with hs_def
  set T : ℤ := ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, if x + y + z = 0 then (1 : ℤ) else 0 with hT
  let P : Module.Dual (ZMod 3) V → ℤ := fun f =>
    (3 * fiberCard f A 0 - s) * (3 * fiberCard f A 1 - s) * (3 * fiberCard f A 2 - s)
  let Q : Module.Dual (ZMod 3) V → ℤ := fun f =>
    (3 * fiberCard f A 0 - s) ^ 2 + (3 * fiberCard f A 1 - s) ^ 2 + (3 * fiberCard f A 2 - s) ^ 2
  have hP : ∑ f, P f = 2 * D * T := by
    have h := sum_dual_triple A
    simp_rw [triple_fiber] at h
    rw [Finset.sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
    simp only [P]
    rw [← hT] at h
    linarith
  have hQ : ∑ f, Q f = 6 * D * s := by
    have h := sum_dual_pair A
    simp_rw [pair_fiber] at h
    have hQf : ∀ f : Module.Dual (ZMod 3) V, Q f =
        3 * (3 * ((fiberCard f A 0 : ℤ) ^ 2 + (fiberCard f A 1 : ℤ) ^ 2 +
          (fiberCard f A 2 : ℤ) ^ 2)) - 3 * s ^ 2 := by
      intro f
      have := sum_fiberCard (⇑f) A
      rw [← hs_def] at this
      simp only [Q]
      linear_combination (-6 * s) * this
    simp_rw [hQf]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h, sum_const, card_univ, nsmul_eq_mul]
    ring
  obtain ⟨f₁, hf₁⟩ := hne
  have hSne : ((univ.filter (fun f : Module.Dual (ZMod 3) V => f ≠ 0)) ×ˢ
      (univ : Finset (ZMod 3))).Nonempty := ⟨(f₁, 0), by simp [hf₁]⟩
  obtain ⟨⟨f₀, j₀⟩, hmem, hmax⟩ := Finset.exists_max_image _
    (fun p : Module.Dual (ZMod 3) V × ZMod 3 => 3 * (fiberCard p.1 A p.2 : ℤ) - s) hSne
  simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hmem
  set M : ℤ := 3 * (fiberCard f₀ A j₀ : ℤ) - s with hM
  have hbound : ∀ f : Module.Dual (ZMod 3) V, f ≠ 0 → ∀ j, 3 * (fiberCard f A j : ℤ) - s ≤ M := by
    intro f hf j
    exact hmax (f, j) (by simp [hf])
  have hnn : ∀ f ∈ (univ : Finset (Module.Dual (ZMod 3) V)).erase 0, 0 ≤ M * Q f + 3 * P f := by
    intro f hf
    have hf0 : f ≠ 0 := (mem_erase.1 hf).1
    have := neg_three_mul_prod_le _ _ _ M (by have := sum_fiberCard (⇑f) A; linarith)
      (hbound f hf0 0) (hbound f hf0 1) (hbound f hf0 2)
    simp only [P, Q]
    linarith
  have hsum := Finset.sum_nonneg hnn
  have c0 : (fiberCard (⇑(0 : Module.Dual (ZMod 3) V)) A 0 : ℤ) = s := by
    simp [fiberCard, hs_def]
  have c1 : (fiberCard (⇑(0 : Module.Dual (ZMod 3) V)) A 1 : ℤ) = 0 := by
    simp [fiberCard]
  have c2 : (fiberCard (⇑(0 : Module.Dual (ZMod 3) V)) A 2 : ℤ) = 0 := by
    simp [fiberCard, zmod_three_facts]
  have hsP := Finset.add_sum_erase (univ : Finset (Module.Dual (ZMod 3) V)) P (mem_univ 0)
  have hsQ := Finset.add_sum_erase (univ : Finset (Module.Dual (ZMod 3) V)) Q (mem_univ 0)
  rw [hP] at hsP
  rw [hQ] at hsQ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hP0 : P 0 = 2 * s ^ 3 := by simp only [P, c0, c1, c2]; ring
  have hQ0 : Q 0 = 6 * s ^ 2 := by simp only [Q, c0, c1, c2]; ring
  rw [hP0] at hsP
  rw [hQ0] at hsQ
  refine ⟨f₀, hmem, j₀, ?_⟩
  rw [← hM]
  have e1 : ∑ f ∈ univ.erase 0, P f = 2 * D * T - 2 * s ^ 3 := by linarith
  have e2 : ∑ f ∈ univ.erase 0, Q f = 6 * D * s - 6 * s ^ 2 := by linarith
  rw [e1, e2] at hsum
  nlinarith [hsum]

end Erdos142Lean.Meshulam
