/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Board.Basic
import Erdos142Board.Roth
import Erdos142Board.Target
import Erdos142Board.More
import Erdos142Board.Window
import Erdos142Board.Progression
import Erdos142Board.RothBound
import Erdos142Board.Bourgain
import Erdos142Board.Reductions
import Erdos142Board.KelleyMeka
import Erdos142Board.KelleyMekaBound

/-!
# Erdős problem 142: results stated with the formal-conjectures board's `Erdos142.r`

Bridges the Mathlib-only results of `Erdos142Lean` to the statement of Erdős problem 142 in
`google-deepmind/formal-conjectures`. The headline result is
`Erdos142Board.r_three_isBigO_sqrt : Erdos142.r 3 N = O(N √(log log N / log N))` (Bourgain).
-/
