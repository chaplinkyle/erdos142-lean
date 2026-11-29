/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Meshulam.Basic

/-!
# Plain statement of Meshulam's cap-set bound, plus sanity checks

`ThreeAPFree` below is Mathlib's `_root_.ThreeAPFree`
(`Mathlib/Combinatorics/Additive/AP/Three/Defs.lean`); this project defines no variant of it.
-/

namespace Meshulam.Statement

/-- **Meshulam (1995), `𝔽₃ⁿ` case.** A subset of `(ZMod 3)^n` with no nontrivial three-term
arithmetic progression has at most `3 · 3^n / (n + 1)` elements. -/
theorem cap_set_bound (n : ℕ) (A : Finset (Fin n → ZMod 3))
    (hA : _root_.ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    (A.card : ℝ) ≤ 3 * 3 ^ n / (n + 1) := by
  have h : (A.card : ℝ) * (n + 1) ≤ 3 ^ (n + 1) := by exact_mod_cast Meshulam.meshulam n A hA
  rw [le_div_iff₀ (by positivity)]
  linarith [pow_succ (3 : ℝ) n]

/-! ### `ThreeAPFree` is Mathlib's definition, unfolded definitionally -/

example {G : Type*} [AddMonoid G] (s : Set G) :
    _root_.ThreeAPFree s ↔
      ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ∀ ⦃c⦄, c ∈ s → a + c = b + b → a = b :=
  Iff.rfl

/-! ### Tiny cases -/

/-- `n = 1`: at most `9 / 2`, i.e. at most 4 elements (true maximum: 2). -/
example (A : Finset (Fin 1 → ZMod 3)) (hA : ThreeAPFree (A : Set (Fin 1 → ZMod 3))) :
    A.card ≤ 4 := by
  simpa using Meshulam.meshulam_nat_div 1 A hA

/-- `n = 2`: at most 9 elements (true maximum: 4). -/
example (A : Finset (Fin 2 → ZMod 3)) (hA : ThreeAPFree (A : Set (Fin 2 → ZMod 3))) :
    A.card ≤ 9 := by
  simpa using Meshulam.meshulam_nat_div 2 A hA

/-- `n = 8`: the bound `3^9 / 9 = 2187` is already far below the trivial bound `3^8 = 6561`. -/
example (A : Finset (Fin 8 → ZMod 3)) (hA : ThreeAPFree (A : Set (Fin 8 → ZMod 3))) :
    A.card ≤ 2187 := by
  simpa using Meshulam.meshulam_nat_div 8 A hA

/-- The hypothesis has teeth: the whole of `ZMod 3` (i.e. `n = 1`) is *not* 3AP-free,
since `0 + 2 = 1 + 1` with `0 ≠ 1`. -/
example : ¬ ThreeAPFree (Set.univ : Set (ZMod 3)) := by
  intro h
  have := h (Set.mem_univ 0) (Set.mem_univ 1) (Set.mem_univ 2) rfl
  cases this

/-- The hypothesis is satisfiable: `{0, 1} ⊆ ZMod 3` is 3AP-free. -/
example : ThreeAPFree ({0, 1} : Set (ZMod 3)) := by
  rintro a (rfl | rfl) b (rfl | rfl) c (rfl | rfl) h <;> first | rfl | cases h

end Meshulam.Statement
