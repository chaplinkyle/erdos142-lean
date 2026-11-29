/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Roth.Iter
import Erdos142Board.Target

/-!
# Erdős 142, `k = 3`: the classical Roth bound `r₃(N) ≪ N / log log N` for the board's `r 3`

Proved from scratch (Fourier analysis on `ZMod M`, the density increment on progressions and
its iteration) in `Fourier`, `RothCount`, `RothInt`, `RothIncr`, `RothIter`.
-/

namespace Erdos142Board

open Asymptotics Filter Erdos142Lean.Roth

/-- `r₃(N) · log log N ≤ 1100 N` for the board's `maxCard 3`. -/
theorem maxCard_three_mul_log_log_le (N : ℕ) :
    (Set.IsAPOfLengthFree.maxCard 3 N : ℝ) * Real.log (Real.log N) ≤ 1100 * N := by
  rw [maxCard_three_eq_rothNumberNat]; exact rothNumberNat_mul_log_log_le N

/-- `Erdos142.r 3 N · log log N ≤ 1100 N`. -/
theorem r_three_mul_log_log_le (N : ℕ) :
    (Erdos142.r 3 N : ℝ) * Real.log (Real.log N) ≤ 1100 * N := by
  rw [erdos_142_r_three]; exact rothNumberNat_mul_log_log_le N

/-- `Erdos142.r 3 N ≤ 1100 N / log log N` whenever `log log N > 0`. -/
theorem r_three_le_div (N : ℕ) (hN : 0 < Real.log (Real.log N)) :
    (Erdos142.r 3 N : ℝ) ≤ 1100 * N / Real.log (Real.log N) := by
  rw [le_div_iff₀ hN]; exact r_three_mul_log_log_le N

/-- **Roth's bound, asymptotic form**: `Erdos142.r 3 N = O(N / log log N)`. -/
theorem r_three_isBigO :
    (fun N => (Erdos142.r 3 N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) / Real.log (Real.log N)) := by
  refine IsBigO.of_bound 1100 ?_
  filter_upwards [eventually_ge_atTop 16] with N hN
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hll : 0 < Real.log (Real.log N) := Real.log_pos hlog
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_div_assoc']
  exact r_three_le_div N hll

end Erdos142Board
