/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Board.Target
import Erdos142Lean.ForMathlib.Combinatorics.ThreeAPFreeAffine

/-!
# Restricting a 3AP-free set to an arithmetic progression (board form)

## Main results

* `Erdos142Board.card_filter_progression_le`: `|A ∩ {a + q x : 1 ≤ x ≤ N'}| ≤ maxCard 3 N'`.
* `Erdos142Board.card_filter_progression_le_r`: the same with the board's `Erdos142.r 3 N'`.
-/

namespace Erdos142Board

open Set Set.IsAPOfLengthFree Erdos142Lean

/-- **Restriction to a progression.** If `A` is 3-AP-free and `P = {a + q x : 1 ≤ x ≤ N'}`
(`q ≥ 1`), then `|A ∩ P| ≤ r 3 N'`. -/
theorem card_filter_progression_le {A : Set ℕ} (hA : ThreeAPFree A) (a : ℕ) {q : ℕ} (hq : 0 < q)
    (N' : ℕ) [DecidablePred (· ∈ A)] :
    ((Finset.Icc 1 N').filter (fun x => a + q * x ∈ A)).card ≤ maxCard 3 N' := by
  apply card_le_maxCard (Finset.filter_subset _ _)
  have h3 : ((3 : ℕ) : ℕ∞) = 3 := rfl
  rw [h3, isAPOfLengthFree_three_iff]
  refine (threeAPFree_preimage_affine hA a hq).mono ?_
  intro x hx
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
  exact hx.2

/-- Board form: `|A ∩ {a + q x : 1 ≤ x ≤ N'}| ≤ Erdos142.r 3 N'` for 3-AP-free `A`. -/
theorem card_filter_progression_le_r {A : Set ℕ} (hA : ThreeAPFree A) (a : ℕ) {q : ℕ}
    (hq : 0 < q) (N' : ℕ) [DecidablePred (· ∈ A)] :
    ((Finset.Icc 1 N').filter (fun x => a + q * x ∈ A)).card ≤ Erdos142.r 3 N' :=
  card_filter_progression_le hA a hq N'


end Erdos142Board
