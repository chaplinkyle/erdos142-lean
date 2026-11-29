/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Board.Roth
import FormalConjectures.ErdosProblems.«142»

/-!
# Erdős 142 — statements phrased with the board's own `Erdos142.r`

Only the (sorry-free) abbreviation `Erdos142.r := Set.IsAPOfLengthFree.maxCard` is used;
nothing here depends on any upstream `sorry`.
-/

namespace Erdos142Board

open Asymptotics Filter

/-- The `k = 2` case of `Erdos142.erdos_142.variants.lower`, in the exact board form. -/
theorem erdos_142_lower_two :
    (fun N => (Erdos142.r 2 N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) :=
  maxCard_two_isLittleO

/-- Roth's theorem for the board's `r 3`. -/
theorem erdos_142_roth :
    (fun N => (Erdos142.r 3 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) :=
  maxCard_three_isLittleO

/-- `Erdos142.r 3 = rothNumberNat`. -/
theorem erdos_142_r_three (N : ℕ) : Erdos142.r 3 N = rothNumberNat N :=
  maxCard_three_eq_rothNumberNat N

/-- **Reduction via monotonicity in `k`.** The `variants.lower` statement follows as soon as it
holds for arbitrarily large `k`: since `r k ≤ r k'` for `2 ≤ k ≤ k'`, larger `k` is the hard
direction, so the full target is equivalent to its restriction to any cofinal set of `k`. -/
theorem lower_of_frequently
    (h : ∀ K : ℕ, ∃ k ≥ K,
      (fun N => (Erdos142.r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log))
    (k : ℕ) (hk : 1 < k) :
    (fun N => (Erdos142.r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  obtain ⟨k', hk', hlo⟩ := h k
  refine IsBigO.trans_isLittleO ?_ hlo
  refine IsBigO.of_bound 1 (Eventually.of_forall fun N => ?_)
  simp only [Real.norm_natCast, one_mul]
  exact_mod_cast maxCard_mono_k hk hk' N

end Erdos142Board
