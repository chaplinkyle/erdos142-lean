/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Board.Target
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Erdős 142 — transferring Mathlib's Roth/Behrend results to the board's `r`, and exact values

Everything goes through `maxCard_three_eq_rothNumberNat` (`r 3 = rothNumberNat`) and the
monotonicity `r k ≤ r k'` for `2 ≤ k ≤ k'`. No `sorry`.
-/

namespace Erdos142Board

open Set Set.IsAPOfLengthFree Asymptotics Filter Real

/- ### Behrend lower bounds -/

/-- **Behrend's lower bound for `r 3`** (transfer of `Behrend.roth_lower_bound`). -/
theorem behrend_maxCard_three (N : ℕ) :
    (N : ℝ) * exp (-4 * √(log N)) ≤ maxCard 3 N := by
  rw [maxCard_three_eq_rothNumberNat]; exact Behrend.roth_lower_bound

/-- Strict, explicit form for `N ≥ 4096` (transfer of `Behrend.roth_lower_bound_explicit`). -/
theorem behrend_maxCard_three_explicit {N : ℕ} (hN : 4096 ≤ N) :
    (N : ℝ) * exp (-4 * √(log N)) < maxCard 3 N := by
  rw [maxCard_three_eq_rothNumberNat]; exact Behrend.roth_lower_bound_explicit hN

/-- **Behrend's lower bound for every `k ≥ 3`**, via monotonicity in `k`. -/
theorem behrend_maxCard {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    (N : ℝ) * exp (-4 * √(log N)) ≤ maxCard k N :=
  (behrend_maxCard_three N).trans (by exact_mod_cast maxCard_mono_k (by norm_num) hk N)

/-- Board form: `N·exp(-4√(log N)) ≤ Erdos142.r k N` for all `k ≥ 3`. -/
theorem erdos_142_behrend {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    (N : ℝ) * exp (-4 * √(log N)) ≤ Erdos142.r k N :=
  behrend_maxCard hk N

/- ### Explicit (non-asymptotic) Roth upper bound -/

/-- **Explicit Roth for `r 3`** (transfer of `roth_3ap_theorem_nat`): for every `ε > 0`,
once `N ≥ cornersTheoremBound (ε / 3)`, we have `r 3 N < ε N`. -/
theorem roth_maxCard_three_explicit {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (hN : cornersTheoremBound (ε / 3) ≤ N) : (maxCard 3 N : ℝ) < ε * N := by
  rw [maxCard_three_eq_rothNumberNat]
  obtain ⟨A, hA, hcard, hfree⟩ := rothNumberNat_spec N
  rw [← hcard, ← not_le]
  exact fun h => roth_3ap_theorem_nat ε hε hN A hA h hfree

/- ### Other free transfers -/

theorem maxCard_three_add_le (M N : ℕ) : maxCard 3 (M + N) ≤ maxCard 3 M + maxCard 3 N := by
  simpa only [maxCard_three_eq_rothNumberNat] using rothNumberNat_add_le M N

/-- `r 3` on any window `[a, b)` of naturals equals `r 3 (b - a)`. -/
theorem addRothNumber_Ico_eq_maxCard_three (a b : ℕ) :
    addRothNumber (Finset.Ico a b) = maxCard 3 (b - a) := by
  rw [maxCard_three_eq_rothNumberNat, addRothNumber_Ico]

/- ### Exact small values -/

theorem maxCard_zero_right (k : ℕ) : maxCard k 0 = 0 :=
  Nat.le_zero.mp (maxCard_le k 0)

theorem maxCard_one_right (k : ℕ) : maxCard k 1 = 1 := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · exact Set.IsAPOfLengthFree.maxCard_zero 1
    · exact Set.IsAPOfLengthFree.maxCard_one 1
  · exact maxCard_of_lt (by omega)

/-- `Icc 1 k` is itself a `k`-term AP. -/
lemma Icc_isAPOfLength (k : ℕ) :
    ((Finset.Icc 1 k : Finset ℕ) : Set ℕ).IsAPOfLength k := by
  have h := isAPOfLength_of_ne_zero 1 1 k one_ne_zero
  have hset : ({x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < k), 1 + n • 1 = x} : Set ℕ)
      = ((Finset.Icc 1 k : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc, smul_eq_mul, mul_one,
      Nat.cast_lt, exists_prop]
    constructor
    · rintro ⟨n, hn, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
  rwa [hset] at h

/-- **Diagonal value:** for `k ≥ 2`, `r k k = k - 1` (the whole interval is a `k`-AP,
but any `k - 1` of its points are too few). -/
theorem maxCard_self {k : ℕ} (hk : 2 ≤ k) : maxCard k k = k - 1 := by
  apply le_antisymm
  · obtain ⟨S, hS, hf, h⟩ := exists_maxCard k k
    rw [← h]
    have hle : S.card ≤ k := by simpa using Finset.card_le_card hS
    by_contra hc
    have hck : S.card = k := by omega
    have hSeq : S = Finset.Icc 1 k :=
      Finset.eq_of_subset_of_card_le hS (by simp [hck])
    subst hSeq
    exact (Icc_isAPOfLength k).not_isAPOfLengthFree (by exact_mod_cast hk) hf
  · calc k - 1 = maxCard k (k - 1) := (maxCard_of_lt (by omega)).symm
      _ ≤ maxCard k k := maxCard_mono k (by omega)

/-- **Unit increments:** `r k (N + 1) ≤ r k N + 1`. -/
theorem maxCard_succ_le (k N : ℕ) : maxCard k (N + 1) ≤ maxCard k N + 1 :=
  (maxCard_add_le k N 1).trans (by rw [maxCard_one_right])

/-- `r k` is 1-Lipschitz: `r k M ≤ r k N + (M - N)`. -/
theorem maxCard_le_add_sub (k N M : ℕ) : maxCard k M ≤ maxCard k N + (M - N) := by
  rcases le_total M N with h | h
  · exact (maxCard_mono k h).trans (Nat.le_add_right _ _)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    refine (maxCard_add_le k N d).trans ?_
    simpa using maxCard_le k d

/-- `r 3 3 = 2`, `r 3 2 = 2`; and for `k ≥ 3`, `r k 2 = 2`. -/
theorem maxCard_three_three : maxCard 3 3 = 2 := maxCard_self (by norm_num)

theorem maxCard_two_right {k : ℕ} (hk : 3 ≤ k) : maxCard k 2 = 2 := maxCard_of_lt (by omega)

end Erdos142Board
