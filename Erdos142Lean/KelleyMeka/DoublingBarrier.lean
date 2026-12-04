/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.KernelStep
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# A doubling barrier for box containers, and the annulus dichotomy (`docs/BIGJUMP_GENERAL.md` §72)

Almost-periodicity (Croot–Sisask, Schoen–Sisask Thm 4.9 in Raghavan) and Bogolyubov–Ruzsa
(Sanders) pay for a *set* doubling constant `K = |A + S|/|A|`. In the product (box) model of a
rank-`d` Bohr set this constant is exponential in `d` at constant relative width:

* `piFinset_add_piFinset`: `∏ A_i + ∏ S_i = ∏ (A_i + S_i)` in `ι → ℤ`.
* `card_piFinset_add`: hence `|∏A_i + ∏S_i| = ∏ |A_i + S_i|`.
* `prod_le_card_piFinset_add`: by Cauchy–Davenport in `ℤ`,
  `∏ (|A_i| + |S_i| − 1) ≤ |∏A_i + ∏S_i|`.
* `prod_doubling_le_card_piFinset_add`: in ratio form,
  `∏ (1 + (|S_i| − 1)/|A_i|) · |∏A_i| ≤ |∏A_i + ∏S_i|`.
* `pow_doubling_le_card_piFinset_add`: for sides `n` and `m`,
  `(1 + (m−1)/n)^d · n^d ≤ |∏A_i + ∏S_i|`, so `log K ≥ d log(1 + c)` with `c = (m−1)/n`.

So any step whose cost is a function of `log K` for a box container and a constant-width
shift set pays `≥ d log(1+c)`. The measure-relative steps (Kelley–Meka sifting, Hölder lifting,
spectral positivity) have no such term; see §72.

* `annulus_dichotomy`: an increment of gain `g` on an annulus `B₁ ∖ B₂` with `2|B₂| ≤ |B₁|`
  gives either a gain `g|B₂|/(2|B₁|)` on `B₁` or a density *decrement* `g/2` on `B₂`.
-/

namespace Erdos142Lean.KelleyMeka

open Finset
open scoped Pointwise

section Barrier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sumsets of boxes are boxes: `∏ A_i + ∏ S_i = ∏ (A_i + S_i)`. -/
theorem piFinset_add_piFinset (A S : ι → Finset ℤ) :
    Fintype.piFinset A + Fintype.piFinset S = Fintype.piFinset fun i => A i + S i := by
  ext x
  simp only [mem_add, Fintype.mem_piFinset]
  constructor
  · rintro ⟨a, ha, s, hs, rfl⟩ i
    exact ⟨a i, ha i, s i, hs i, rfl⟩
  · intro h
    choose a ha s hs hx using h
    exact ⟨a, ha, s, hs, funext hx⟩

/-- `|∏ A_i + ∏ S_i| = ∏ |A_i + S_i|`. -/
theorem card_piFinset_add (A S : ι → Finset ℤ) :
    (Fintype.piFinset A + Fintype.piFinset S).card = ∏ i, (A i + S i).card := by
  rw [piFinset_add_piFinset, Fintype.card_piFinset]

/-- **Cauchy–Davenport for boxes.** `∏ (|A_i| + |S_i| − 1) ≤ |∏A_i + ∏S_i|`. -/
theorem prod_le_card_piFinset_add (A S : ι → Finset ℤ) (hA : ∀ i, (A i).Nonempty)
    (hS : ∀ i, (S i).Nonempty) :
    ∏ i, ((A i).card + (S i).card - 1) ≤ (Fintype.piFinset A + Fintype.piFinset S).card := by
  rw [card_piFinset_add]
  exact prod_le_prod' fun i _ => cauchy_davenport_add_of_linearOrder_isCancelAdd (hA i) (hS i)

/-- **Doubling barrier, ratio form.**
`∏ (1 + (|S_i| − 1)/|A_i|) · |∏A_i| ≤ |∏A_i + ∏S_i|`. -/
theorem prod_doubling_le_card_piFinset_add (A S : ι → Finset ℤ) (hA : ∀ i, (A i).Nonempty)
    (hS : ∀ i, (S i).Nonempty) :
    (∏ i, (1 + (((S i).card : ℝ) - 1) / (A i).card)) * (Fintype.piFinset A).card ≤
      (Fintype.piFinset A + Fintype.piFinset S).card := by
  have hcast : ((∏ i, ((A i).card + (S i).card - 1) : ℕ) : ℝ) =
      ∏ i, (((A i).card : ℝ) + (S i).card - 1) := by
    push_cast
    refine prod_congr rfl fun i _ => ?_
    have h1 : 1 ≤ (S i).card := (hS i).card_pos
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have hle : ((∏ i, ((A i).card + (S i).card - 1) : ℕ) : ℝ) ≤
      ((Fintype.piFinset A + Fintype.piFinset S).card : ℝ) := by
    exact_mod_cast prod_le_card_piFinset_add A S hA hS
  rw [hcast] at hle
  refine le_trans (le_of_eq ?_) hle
  rw [Fintype.card_piFinset]
  push_cast
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have ha : (0 : ℝ) < (A i).card := by exact_mod_cast (hA i).card_pos
  field_simp
  ring

/-- **Doubling barrier, uniform sides.** If every `|A_i| = n` and `|S_i| = m`, then
`(1 + (m−1)/n)^{|ι|} · n^{|ι|} ≤ |∏A_i + ∏S_i|`: the doubling constant of a box container
against a shift box of relative width `c = (m−1)/n` is at least `(1+c)^d`. -/
theorem pow_doubling_le_card_piFinset_add (A S : ι → Finset ℤ) (hA : ∀ i, (A i).Nonempty)
    (hS : ∀ i, (S i).Nonempty) {n m : ℕ} (hn : ∀ i, (A i).card = n) (hm : ∀ i, (S i).card = m) :
    (1 + ((m : ℝ) - 1) / n) ^ Fintype.card ι * (n : ℝ) ^ Fintype.card ι ≤
      (Fintype.piFinset A + Fintype.piFinset S).card := by
  have h := prod_doubling_le_card_piFinset_add A S hA hS
  simp only [hn, hm, prod_const, card_univ, Fintype.card_piFinset] at h
  exact_mod_cast h

end Barrier

/-- **Annulus dichotomy.** Let `a₁ = |A ∩ B₁|`, `a₂ = |A ∩ B₂|`, `b₁ = |B₁|`, `b₂ = |B₂|` with
`2b₂ ≤ b₁`. If `A` gains `g` on the annulus, `(1+g)α(b₁ − b₂) ≤ a₁ − a₂`, then either `A` gains
`g b₂/(2b₁)` on `B₁` or `A` has a decrement `g/2` on `B₂`. -/
theorem annulus_dichotomy {α g a₁ a₂ b₁ b₂ : ℝ} (hα : 0 ≤ α) (hg : 0 ≤ g) (hb : 2 * b₂ ≤ b₁)
    (hann : (1 + g) * α * (b₁ - b₂) ≤ a₁ - a₂) :
    α * b₁ + g * α * b₂ / 2 ≤ a₁ ∨ a₂ ≤ α * b₂ - g * α * b₂ / 2 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hgα : 0 ≤ g * α * (b₁ - 2 * b₂) := mul_nonneg (mul_nonneg hg hα) (by linarith)
  nlinarith

end Erdos142Lean.KelleyMeka
