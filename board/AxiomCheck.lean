/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Board

/-!
# Axiom audit for the board part

Run with `lake env lean AxiomCheck.lean` from `board/`. Checks that every declaration defined in
an `Erdos142Board.*` module depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut bad : Array (Name × List Name) := #[]
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some m := env.header.moduleNames[idx.toNat]? | continue
    if !(`Erdos142Board).isPrefixOf m || n.isInternal then continue
    let axs ← liftCoreM <| collectAxioms n
    checked := checked + 1
    let extra := axs.toList.filter (!allowed.contains ·)
    if !extra.isEmpty then bad := bad.push (n, extra)
  logInfo m!"checked {checked} declarations"
  if !bad.isEmpty then
    throwError m!"declarations using disallowed axioms: {bad.toList}"

#print axioms Erdos142Board.r_three_isBigO
#print axioms Erdos142Board.r_three_mul_log_log_le
#print axioms Erdos142Board.erdos_142_roth
#print axioms Erdos142Board.card_filter_progression_le_r
#print axioms Erdos142Board.r_three_isBigO_sqrt
#print axioms Erdos142Board.lower_of_le
#print axioms Erdos142Board.isLittleO_div_log_of_isBigO_rpow
#print axioms Erdos142Board.r_three_balancedAutocorr
#print axioms Erdos142Board.r_three_normAutocorr
#print axioms Erdos142Board.r_three_sifted
#print axioms Erdos142Board.r_three_increment
#print axioms Erdos142Board.r_three_le_km_12
#print axioms Erdos142Board.r_three_le_km_10
#print axioms Erdos142Board.r_three_le_km_9
#print axioms Erdos142Board.r_three_le_km_7
#print axioms Erdos142Board.r_three_le_km_6
#print axioms Erdos142Board.r_three_le_km_13
#print axioms Erdos142Board.r_three_le_km_19
#print axioms Erdos142Board.r_three_le_km_22
#print axioms Erdos142Board.r_three_le_km_32
#print axioms Erdos142Board.r_three_le_km
#print axioms Erdos142Board.erdos_142_lower_three
