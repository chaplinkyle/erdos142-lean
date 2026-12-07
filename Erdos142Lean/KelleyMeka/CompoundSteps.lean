/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.BandEnergy

/-!
# Spread deficits as compounding shallow steps, and a bounded selection potential

Round 46 (BJ §106). Elementary pieces:

* `energy_ratio_ge`: a band deficit `H` with `B ≥ H²/(9E')` and `B ≤ E' - E` forces the
  one-octave energy ratio `E'/E ≥ 1 + H²/(9E'E)` (the gain is quadratic in `H`);
* `one_add_sum_le_prod`: `1 + Σ aⱼ ≤ Π (1 + aⱼ)` for `aⱼ ≥ 0` (compounding);
* `sq_sum_le_card_mul'`: `(Σ Hⱼ)² ≤ J · Σ Hⱼ²` (quadratic gains of a spread deficit lose `J`);
* `log_one_add_ge_half`: `x/2 ≤ log (1 + x)` for `0 ≤ x ≤ 1`;
* `paid_block`: `k log 2 + log (1/λ) ≤ C G` gives `2^k / λ ≤ exp (C G)` (a block of `k` octaves
  with log-gain `G` is paid at exponent `C`);
* `unpaid_block_depth`: if no block is paid, the depth exceeds `(H/a - l)/L`;
* `potential_rounds`: a potential starting at `≥ 0`, bounded by `B`, rising by `≥ c > 0` per round
  allows at most `B/c` rounds.
-/

open Finset

namespace Erdos142Lean.KelleyMeka.CompoundSteps

theorem energy_ratio_ge {H B E E' : ℝ} (hE : 0 < E) (hE' : 0 < E')
    (hB : H ^ 2 / (9 * E') ≤ B) (hBE : B ≤ E' - E) : 1 + H ^ 2 / (9 * E' * E) ≤ E' / E := by
  rw [le_div_iff₀ hE]
  have : H ^ 2 / (9 * E' * E) * E = H ^ 2 / (9 * E') := by field_simp
  nlinarith

theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hs : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have h1 := ih hs
    have haj : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
    have hsum : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs
    nlinarith

theorem sq_sum_le_card_mul' (H : ℕ → ℝ) (J : ℕ) :
    (∑ j ∈ range J, H j) ^ 2 ≤ J * ∑ j ∈ range J, H j ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := range J) (f := H)
  simpa using this

theorem log_one_add_ge_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring]
    rw [div_le_div_iff₀ (by norm_num) hpos]
    nlinarith
  linarith

theorem paid_block {k C G lam : ℝ} (hlam : 0 < lam)
    (h : k * Real.log 2 + Real.log (1 / lam) ≤ C * G) :
    Real.exp (k * Real.log 2) / lam ≤ Real.exp (C * G) := by
  rw [div_le_iff₀ hlam]
  have h2 : Real.exp (k * Real.log 2 + Real.log (1 / lam)) ≤ Real.exp (C * G) :=
    Real.exp_le_exp.mpr h
  rw [Real.exp_add, Real.exp_log (by positivity)] at h2
  have : Real.exp (k * Real.log 2) * (1 / lam) * lam = Real.exp (k * Real.log 2) := by
    field_simp
  calc Real.exp (k * Real.log 2) = Real.exp (k * Real.log 2) * (1 / lam) * lam := this.symm
    _ ≤ Real.exp (C * G) * lam := mul_le_mul_of_nonneg_right h2 hlam.le

theorem unpaid_block_depth {H a J L l : ℝ} (ha : 0 < a) (hL : 0 < L) (h : H < a * (J * L + l)) :
    (H / a - l) / L < J := by
  rw [div_lt_iff₀ hL, sub_lt_iff_lt_add, div_lt_iff₀ ha]
  linarith

theorem potential_rounds (V : ℕ → ℝ) {c B : ℝ} (hc : 0 < c) (h0 : 0 ≤ V 0) (K : ℕ)
    (hstep : ∀ k < K, V k + c ≤ V (k + 1)) (hB : V K ≤ B) : (K : ℝ) ≤ B / c := by
  have hlin : ∀ n ≤ K, V 0 + n * c ≤ V n := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      have := hstep m (by omega)
      have := ih (by omega)
      push_cast
      linarith
  have := hlin K le_rfl
  rw [le_div_iff₀ hc]
  linarith

end Erdos142Lean.KelleyMeka.CompoundSteps
