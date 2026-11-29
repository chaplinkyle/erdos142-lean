/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Board.Target
import Erdos142Lean.Bourgain.Sharp

/-!
# Bourgain-type bounds for the board's `Erdos142.r 3`

Transfers the Mathlib-only bounds of `Erdos142Lean.Bourgain` on `rothNumberNat` to
`Set.IsAPOfLengthFree.maxCard 3` and to the board's `Erdos142.r 3`.

## Main results

* `Erdos142Board.r_three_le_sqrt`, `Erdos142Board.r_three_isBigO_sqrt`:
  `Erdos142.r 3 N = O(N √(log log N / log N))` (Bourgain's bound).
* `Erdos142Board.r_three_le_div_cbrt`, `Erdos142Board.r_three_isBigO_cbrt`:
  `Erdos142.r 3 N = O(N / (log N)^(1/3))`.
* `Erdos142Board.r_three_le_div_rpow`, `Erdos142Board.r_three_isBigO_rpow`:
  `Erdos142.r 3 N = O(N / (log N)^(1/5))`.

## References

* J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9 (1999), no. 5,
  968–984.
-/

namespace Erdos142Board

open Asymptotics Filter Erdos142Lean.Bourgain

/-- `maxCard 3 N ≤ 335 N / (log N)^(1/5)` for `N ≥ 2` (the board's `maxCard`). -/
theorem maxCard_three_le_div (N : ℕ) (hN : 2 ≤ N) :
    (Set.IsAPOfLengthFree.maxCard 3 N : ℝ) ≤ 335 * N / Real.log N ^ (1 / 5 : ℝ) := by
  rw [maxCard_three_eq_rothNumberNat]; exact rothNumberNat_le_div N hN

/-- `Erdos142.r 3 N ≤ 335 N / (log N)^(1/5)` for `N ≥ 2`. -/
theorem r_three_le_div_rpow (N : ℕ) (hN : 2 ≤ N) :
    (Erdos142.r 3 N : ℝ) ≤ 335 * N / Real.log N ^ (1 / 5 : ℝ) := by
  rw [erdos_142_r_three]; exact rothNumberNat_le_div N hN

/-- **Bourgain-type bound, asymptotic form**: `Erdos142.r 3 N = O(N / (log N)^(1/5))`. -/
theorem r_three_isBigO_rpow :
    (fun N => (Erdos142.r 3 N : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / Real.log N ^ (1 / 5 : ℝ)) := by
  refine IsBigO.of_bound 335 ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hℓ : 0 < Real.log N := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_div_assoc']
  exact r_three_le_div_rpow N hN



/-- `maxCard 3 N ≤ 9754 N / (log N)^(1/3)` for `N ≥ 2`. -/
theorem maxCard_three_le_div_cbrt (N : ℕ) (hN : 2 ≤ N) :
    (Set.IsAPOfLengthFree.maxCard 3 N : ℝ) ≤ 9754 * N / Real.log N ^ (1 / 3 : ℝ) := by
  rw [maxCard_three_eq_rothNumberNat]; exact rothNumberNat_le_div_cbrt N hN

/-- `Erdos142.r 3 N ≤ 9754 N / (log N)^(1/3)` for `N ≥ 2`. -/
theorem r_three_le_div_cbrt (N : ℕ) (hN : 2 ≤ N) :
    (Erdos142.r 3 N : ℝ) ≤ 9754 * N / Real.log N ^ (1 / 3 : ℝ) := by
  rw [erdos_142_r_three]; exact rothNumberNat_le_div_cbrt N hN

/-- `Erdos142.r 3 N = O(N / (log N)^(1/3))`. -/
theorem r_three_isBigO_cbrt :
    (fun N => (Erdos142.r 3 N : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / Real.log N ^ (1 / 3 : ℝ)) := by
  refine IsBigO.of_bound 9754 ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hℓ : 0 < Real.log N := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_div_assoc']
  exact r_three_le_div_cbrt N hN

/-- `maxCard 3 N ≤ 556092 N √(log log N / log N)` for `N ≥ 1024`. -/
theorem maxCard_three_le_sqrt (N : ℕ) (hN : 1024 ≤ N) :
    (Set.IsAPOfLengthFree.maxCard 3 N : ℝ) ≤
      556092 * N * Real.sqrt (Real.log (Real.log N) / Real.log N) := by
  rw [maxCard_three_eq_rothNumberNat]; exact rothNumberNat_le_sqrt N hN

/-- `Erdos142.r 3 N ≤ 556092 N √(log log N / log N)` for `N ≥ 1024`. -/
theorem r_three_le_sqrt (N : ℕ) (hN : 1024 ≤ N) :
    (Erdos142.r 3 N : ℝ) ≤ 556092 * N * Real.sqrt (Real.log (Real.log N) / Real.log N) := by
  rw [erdos_142_r_three]; exact rothNumberNat_le_sqrt N hN

/-- **Bourgain's bound, asymptotic form**:
`Erdos142.r 3 N = O(N √(log log N / log N))`. -/
theorem r_three_isBigO_sqrt :
    (fun N => (Erdos142.r 3 N : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) * Real.sqrt (Real.log (Real.log N) / Real.log N)) := by
  refine IsBigO.of_bound 556092 ?_
  filter_upwards [eventually_ge_atTop 1024] with N hN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact r_three_le_sqrt N hN

end Erdos142Board
