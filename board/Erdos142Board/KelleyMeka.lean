/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Board.Target
import Erdos142Lean.KelleyMeka.Holder

/-!
# Erdős 142 — Kelley–Meka milestones stated for the board's `Erdos142.r 3`

The Kelley–Meka route to `Erdos142.r 3 N = o(N / log N)` (via a bound
`N exp(-c (log N)^(1/12))`, see `Erdos142Board.isLittleO_div_log_of_isBigO_rpow`) starts from
the fact that a dense 3-AP-free set has a large balanced autocorrelation moment. This file
records that first step for an extremal set of size `Erdos142.r 3 N`.
-/

namespace Erdos142Board

open Erdos142Lean.Fourier Erdos142Lean.KelleyMeka

/-- **Kelley–Meka, step 1, for `Erdos142.r 3`.** Let `r = Erdos142.r 3 N` and `M = 2N + 1`.
If `2M ≤ r²`, there is a 3-AP-free `A ⊆ ZMod M` with `|A| = r` (an extremal set embedded in
`ZMod M`) whose normalised balanced autocorrelation has a large moment:
`∑_x |(M/r²)(1_A ∘ 1_A)(x) - 1|^(2m+2) ≥ r / 4^(m+1)` for every `m`. -/
theorem r_three_balancedAutocorr (N m : ℕ)
    (hdense : 2 * ((2 * N + 1 : ℕ) : ℝ) ≤ (Erdos142.r 3 N : ℝ) ^ 2) :
    ∃ A : Finset (ZMod (2 * N + 1)), A.card = Erdos142.r 3 N ∧
      ThreeAPFree (A : Set (ZMod (2 * N + 1))) ∧
      (Erdos142.r 3 N : ℝ) / 4 ^ (m + 1) ≤
        ∑ x, |((2 * N + 1 : ℕ) : ℝ) / (Erdos142.r 3 N : ℝ) ^ 2 * autocorrR (indR A) x - 1| ^
          (2 * (m + 1)) := by
  rw [erdos_142_r_three] at hdense ⊢
  exact rothNumberNat_balancedAutocorr N m hdense

end Erdos142Board
