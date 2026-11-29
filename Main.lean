/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.Meshulam
import Erdos142Lean.Roth.Iter

/-!
# Headline theorems

This file states the two main results of the project using only standard Mathlib notions
(`Finset`, `ZMod`, `Module.finrank`, `ThreeAPFree`, `rothNumberNat`, `Real.log`), so that a reader
can check the statements without reading any project-specific definition.

## Main results

* `Erdos142Lean.meshulam_capset`: **Meshulam's theorem** for `𝔽₃`-vector spaces. A cap set in a
  finite `ZMod 3`-vector space `V` of dimension `d` has at most `3 ^ (d + 1) / (d + 1)` elements.
* `Erdos142Lean.roth_explicit`: **Roth's theorem** with the classical bound,
  `r₃(N) · log log N ≤ 1100 N`, where `r₃ = rothNumberNat`.
* `Erdos142Lean.rothNumberNat_isBigO`: `r₃(N) = O(N / log log N)`.

## References

* K. F. Roth, *On certain sets of integers*, J. London Math. Soc. 28 (1953), 104–109.
* R. Meshulam, *On subsets of finite abelian groups with no 3-term arithmetic progressions*,
  J. Combin. Theory Ser. A 71 (1995), 168–172.
-/

namespace Erdos142Lean

open Module Asymptotics Filter

/-- **Meshulam's theorem.** If `A` is a 3AP-free subset (a cap set) of a finite vector space `V`
over `ZMod 3`, then `|A| · (dim V + 1) ≤ 3 ^ (dim V + 1)`. -/
theorem meshulam_capset (V : Type*) [AddCommGroup V] [Module (ZMod 3) V] [Finite V]
    (A : Finset V) (hA : ThreeAPFree (A : Set V)) :
    A.card * (finrank (ZMod 3) V + 1) ≤ 3 ^ (finrank (ZMod 3) V + 1) :=
  Meshulam.meshulam_finrank _ V rfl A hA

/-- **Meshulam's theorem** for `(ZMod 3)ⁿ`: a cap set has at most `3 · 3ⁿ / (n + 1)` elements. -/
theorem meshulam_capset_pi (n : ℕ) (A : Finset (Fin n → ZMod 3))
    (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    (A.card : ℝ) ≤ 3 * 3 ^ n / (n + 1) := by
  have h : (A.card : ℝ) * (n + 1) ≤ 3 ^ (n + 1) := by exact_mod_cast Meshulam.meshulam n A hA
  rw [le_div_iff₀ (by positivity)]
  linarith [pow_succ (3 : ℝ) n]

/-- **Roth's theorem with the classical bound.** For every `N`,
`rothNumberNat N · log log N ≤ 1100 N`. -/
theorem roth_explicit (N : ℕ) :
    (rothNumberNat N : ℝ) * Real.log (Real.log N) ≤ 1100 * N :=
  Roth.rothNumberNat_mul_log_log_le N

/-- **Roth's theorem, asymptotic form.** `rothNumberNat N = O(N / log log N)`. -/
theorem rothNumberNat_isBigO :
    (fun N ↦ (rothNumberNat N : ℝ)) =O[atTop] fun N : ℕ ↦ (N : ℝ) / Real.log (Real.log N) := by
  refine IsBigO.of_bound 1100 ?_
  filter_upwards [eventually_ge_atTop 16] with N hN
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hll : 0 < Real.log (Real.log N) := Real.log_pos hlog
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_div_assoc',
    le_div_iff₀ hll]
  exact roth_explicit N

/-! ### Sanity checks on the statements -/

/-- `ThreeAPFree` is Mathlib's definition: it unfolds definitionally to the usual condition. -/
example {G : Type*} [AddMonoid G] (s : Set G) :
    ThreeAPFree s ↔ ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ∀ ⦃c⦄, c ∈ s → a + c = b + b → a = b :=
  Iff.rfl

/-- The hypothesis has content: `ZMod 3` itself is not 3AP-free, as `0 + 2 = 1 + 1`. -/
example : ¬ ThreeAPFree (Set.univ : Set (ZMod 3)) := fun h ↦ by
  have := h (Set.mem_univ 0) (Set.mem_univ 1) (Set.mem_univ 2) rfl
  cases this

/-- The hypothesis is satisfiable: `{0, 1} ⊆ ZMod 3` is 3AP-free. -/
example : ThreeAPFree ({0, 1} : Set (ZMod 3)) := by
  rintro a (rfl | rfl) b (rfl | rfl) c (rfl | rfl) h <;> first | rfl | cases h

/-- In dimension 8 the bound `3 ^ 9 / 9 = 2187` beats the trivial bound `3 ^ 8 = 6561`. -/
example (A : Finset (Fin 8 → ZMod 3)) (hA : ThreeAPFree (A : Set (Fin 8 → ZMod 3))) :
    A.card ≤ 2187 := by
  have := meshulam_capset (Fin 8 → ZMod 3) A hA
  simp only [finrank_fin_fun] at this
  omega

end Erdos142Lean
