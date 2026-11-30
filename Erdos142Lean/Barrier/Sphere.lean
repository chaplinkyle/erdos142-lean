/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Integer spheres contain no nontrivial three-term progressions

`{x : Fin d → ℤ | ∑ i, x i ^ 2 = r}` has no 3AP `x, y, z` with `x + z = 2y` and `x ≠ z`
(Behrend's strict-convexity observation). These "sphere states" inside a box are the examples
behind the local-step barrier in `docs/ROUTE_TO_1_5.md`.
-/

namespace Erdos142Lean.Barrier

theorem int_sphere_threeAP {d : ℕ} {r : ℤ} {x y z : Fin d → ℤ}
    (hx : ∑ i, x i ^ 2 = r) (hy : ∑ i, y i ^ 2 = r) (hz : ∑ i, z i ^ 2 = r)
    (h : ∀ i, x i + z i = 2 * y i) : x = z := by
  have hpt : ∀ i, (x i - z i) ^ 2 = 2 * x i ^ 2 + 2 * z i ^ 2 - 4 * y i ^ 2 := by
    intro i
    have := h i
    have : (x i - z i) ^ 2 = 2 * x i ^ 2 + 2 * z i ^ 2 - (x i + z i) ^ 2 := by ring
    rw [this, h i]; ring
  have hsum : ∑ i, (x i - z i) ^ 2 = 0 := by
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy, hz]
    ring
  funext i
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j - z j))).mp hsum i
    (Finset.mem_univ i)
  have : x i - z i = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
  linarith

end Erdos142Lean.Barrier
