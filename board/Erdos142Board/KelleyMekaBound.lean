/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Roth
import Erdos142Lean.KelleyMeka.Roth7
import Erdos142Lean.KelleyMeka.Roth6
import Erdos142Board.Target

/-!
# Erdős 142, `k = 3`: the Kelley–Meka bound for the board's `r 3`

From `Erdos142Lean.KelleyMeka.rothNumberNat_le_km_12` (the Kelley–Meka bound with their
exponent, `r₃(N) ≤ 12 N exp(-(log N)^(1/12)/6000)`, proved from scratch with Bohr sets).
-/

namespace Erdos142Board

open Asymptotics Filter

/-- `Erdos142.r 3 N ≤ 12 N exp(-(log N / log log N)^(1/6)/24000)` for `N ≥ 16`
(iterated sifting and radius control). -/
theorem r_three_le_km_6 (N : ℕ) (hN : 16 ≤ N) :
    (Erdos142.r 3 N : ℝ) ≤
      12 * N * Real.exp (-((Real.log N / Real.log (Real.log N)) ^ (1 / 6 : ℝ) / 24000)) := by
  rw [erdos_142_r_three]; exact Erdos142Lean.KelleyMeka.rothNumberNat_le_km_6 N hN

/-- `Erdos142.r 3 N ≤ 12 N exp(-(log N)^(1/7)/12000)` for every `N` (iterated sifting). -/
theorem r_three_le_km_7 (N : ℕ) :
    (Erdos142.r 3 N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 7 : ℝ) / 12000)) := by
  rw [erdos_142_r_three]; exact Erdos142Lean.KelleyMeka.rothNumberNat_le_km_7 N

/-- `Erdos142.r 3 N ≤ 12 N exp(-(log N)^(1/9)/6000)` for every `N`. -/
theorem r_three_le_km_9 (N : ℕ) :
    (Erdos142.r 3 N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 9 : ℝ) / 6000)) := by
  rw [erdos_142_r_three]; exact Erdos142Lean.KelleyMeka.rothNumberNat_le_km_9 N

/-- The earlier exponent `1/10`: `Erdos142.r 3 N ≤ 12 N exp(-(log N)^(1/10)/6000)`. -/
theorem r_three_le_km_10 (N : ℕ) :
    (Erdos142.r 3 N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 10 : ℝ) / 6000)) := by
  rw [erdos_142_r_three]; exact Erdos142Lean.KelleyMeka.rothNumberNat_le_km_10 N

/-- The earlier exponent `1/12`: `Erdos142.r 3 N ≤ 12 N exp(-(log N)^(1/12)/6000)`. -/
theorem r_three_le_km_12 (N : ℕ) :
    (Erdos142.r 3 N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 12 : ℝ) / 6000)) := by
  rw [erdos_142_r_three]; exact Erdos142Lean.KelleyMeka.rothNumberNat_le_km_12 N

/-- The earlier exponent `1/13`: `Erdos142.r 3 N ≤ 12 N exp(-(log N)^(1/13)/6000)`. -/
theorem r_three_le_km_13 (N : ℕ) :
    (Erdos142.r 3 N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 13 : ℝ) / 6000)) := by
  rw [erdos_142_r_three]; exact Erdos142Lean.KelleyMeka.rothNumberNat_le_km_13 N

/-- `Erdos142.r 3 N ≤ 12 N exp(-(log N)^(1/19)/6000)` for every `N`. -/
theorem r_three_le_km_19 (N : ℕ) :
    (Erdos142.r 3 N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 19 : ℝ) / 6000)) := by
  rw [erdos_142_r_three]; exact Erdos142Lean.KelleyMeka.rothNumberNat_le_km_19 N

/-- The earlier exponent `1/22`: `Erdos142.r 3 N ≤ 12 N exp(-(log N)^(1/22)/6000)`. -/
theorem r_three_le_km_22 (N : ℕ) :
    (Erdos142.r 3 N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 22 : ℝ) / 6000)) := by
  rw [erdos_142_r_three]; exact Erdos142Lean.KelleyMeka.rothNumberNat_le_km_22 N

/-- The earlier exponent `1/32`: `Erdos142.r 3 N ≤ 12 N exp(-(log N)^(1/32)/6000)`. -/
theorem r_three_le_km_32 (N : ℕ) :
    (Erdos142.r 3 N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 32 : ℝ) / 6000)) := by
  rw [erdos_142_r_three]; exact Erdos142Lean.KelleyMeka.rothNumberNat_le_km_32 N

/-- The earlier exponent: `Erdos142.r 3 N ≤ 12 N exp(-(log N)^(1/48)/6000)`. -/
theorem r_three_le_km (N : ℕ) :
    (Erdos142.r 3 N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 48 : ℝ) / 6000)) := by
  rw [erdos_142_r_three]; exact Erdos142Lean.KelleyMeka.rothNumberNat_le_km N

/-- `Erdos142.r 3 N = O(N / (log N)²)`. -/
theorem r_three_isBigO_div_log_sq :
    (fun N => (Erdos142.r 3 N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) / Real.log N ^ 2) := by
  simp only [erdos_142_r_three]
  exact Erdos142Lean.KelleyMeka.rothNumberNat_isBigO_div_log_sq

/-- **The `k = 3` case of `Erdos142.erdos_142.variants.lower`**, in the exact board form:
`Erdos142.r 3 N = o(N / log N)`. -/
theorem erdos_142_lower_three :
    (fun N => (Erdos142.r 3 N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  simp only [erdos_142_r_three]
  exact Erdos142Lean.KelleyMeka.rothNumberNat_isLittleO_div_log

end Erdos142Board
