/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.AnnulusCost

/-!
# Amortising the diffuse annulus case (O1′) (`docs/BIGJUMP_GENERAL.md` §27)

A diffuse annulus event costs an extra log-volume `≈ (d/2) log(k/ε)`. It is affordable if such
events happen `O(u/log L)` times. These lemmas are the bookkeeping for potential arguments, and
the two inequalities that show why the natural potentials give too weak a count.

* `card_mul_le_of_potential`: **potential drop.** A potential `Φ` that never increases, starts
  `≤ B`, ends `≥ 0` and drops by `δ` at each event: `#events · δ ≤ B`.
* `card_mul_log_le_of_growth`: **multiplicative potential.** A quantity `e ≥ 1` that never
  decreases, is `≤ K` at the end and grows by `(1 + γ)` at each event:
  `#events · log(1 + γ) ≤ log K`. With the `L²` energy (`K = 1/α`, `γ = ε/k`) this gives only
  `#events ≲ kL/ε`.
* `sum_kl_le_chi_sq`: **KL is at most `χ²`.** For `∑ p = ∑ q`, `q > 0`, `p ≥ 0`:
  `∑ p log(p/q) ≤ ∑ (p − q)²/q`. So an entropy potential drops per event by no more than the
  `L²` energy gain, and the entropy count is no better than the energy count.
* `log_div_le_of_clear`: **persistence.** Mass at level `t` of `1 − b` needs `m` constant shrinks
  `c` to fall below `τ` only if `log(t/τ) ≤ 2m log(1/c)`: annulus mass not captured at once stays
  in the annulus for `≈ log(k/ε)/(2 log(1/c))` steps.
* `card_le_of_cost`: **cost count.** Events of cost `≥ κ` inside a budget `B`: `#events ≤ B/κ`.
-/

open Finset Real

namespace Erdos142Lean.CapSet.BigJump

/-- **Potential drop.** -/
theorem card_mul_le_of_potential {n : ℕ} (Φ : ℕ → ℝ) (E : Finset ℕ) {δ B : ℝ}
    (hE : E ⊆ range n) (hmono : ∀ i < n, Φ (i + 1) ≤ Φ i)
    (hdrop : ∀ i ∈ E, Φ (i + 1) ≤ Φ i - δ) (h0 : Φ 0 ≤ B) (hn : 0 ≤ Φ n) :
    (E.card : ℝ) * δ ≤ B := by
  have htel : ∑ i ∈ range n, (Φ i - Φ (i + 1)) = Φ 0 - Φ n := Finset.sum_range_sub' Φ n
  have h1 : ∑ _i ∈ E, δ ≤ ∑ i ∈ E, (Φ i - Φ (i + 1)) :=
    Finset.sum_le_sum fun i hi => by linarith [hdrop i hi]
  have h2 : ∑ i ∈ E, (Φ i - Φ (i + 1)) ≤ ∑ i ∈ range n, (Φ i - Φ (i + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hE fun i hi _ => by
      have := hmono i (Finset.mem_range.1 hi); linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

/-- **Multiplicative potential.** -/
theorem card_mul_log_le_of_growth {n : ℕ} (e : ℕ → ℝ) (E : Finset ℕ) {γ K : ℝ}
    (hγ : 0 ≤ γ) (hE : E ⊆ range n) (hpos : ∀ i, 0 < e i)
    (hmono : ∀ i < n, e i ≤ e (i + 1)) (hgrow : ∀ i ∈ E, (1 + γ) * e i ≤ e (i + 1))
    (h0 : 1 ≤ e 0) (hn : e n ≤ K) :
    (E.card : ℝ) * log (1 + γ) ≤ log K := by
  refine card_mul_le_of_potential (fun i => log K - log (e i)) E hE ?_ ?_ ?_ ?_
  · intro i hi
    have := Real.log_le_log (hpos i) (hmono i hi)
    linarith
  · intro i hi
    have h := Real.log_le_log (mul_pos (by linarith) (hpos i)) (hgrow i hi)
    rw [Real.log_mul (by linarith) (hpos i).ne'] at h
    linarith
  · have := Real.log_nonneg h0
    linarith
  · have := Real.log_le_log (hpos n) hn
    linarith

/-- **KL is at most `χ²`.** -/
theorem sum_kl_le_chi_sq {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 < q i) (hsum : ∑ i ∈ s, p i = ∑ i ∈ s, q i) :
    ∑ i ∈ s, p i * log (p i / q i) ≤ ∑ i ∈ s, (p i - q i) ^ 2 / q i := by
  have hpt : ∀ i ∈ s, p i * log (p i / q i) ≤ (p i - q i) ^ 2 / q i + (p i - q i) := by
    intro i hi
    have hqi := hq i hi
    rcases (hp i hi).eq_or_lt with h | h
    · rw [← h]
      field_simp
      ring_nf
      exact le_refl _
    · have hl := Real.log_le_sub_one_of_pos (div_pos h hqi)
      calc p i * log (p i / q i) ≤ p i * (p i / q i - 1) :=
            mul_le_mul_of_nonneg_left hl h.le
        _ = (p i - q i) ^ 2 / q i + (p i - q i) := by
            field_simp
            ring
  calc ∑ i ∈ s, p i * log (p i / q i)
      ≤ ∑ i ∈ s, ((p i - q i) ^ 2 / q i + (p i - q i)) := Finset.sum_le_sum hpt
    _ = ∑ i ∈ s, (p i - q i) ^ 2 / q i := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, sub_self, add_zero]

/-- **Persistence of annulus mass under constant shrinks.** -/
theorem log_div_le_of_clear {c t τ : ℝ} {m : ℕ} (hc0 : 0 < c) (ht : 0 < t) (hτ : 0 < τ)
    (h : c ^ (2 * m) * t ≤ τ) : log (t / τ) ≤ 2 * m * log (1 / c) := by
  have hl := Real.log_le_log (mul_pos (pow_pos hc0 _) ht) h
  rw [Real.log_mul (pow_pos hc0 _).ne' ht.ne', Real.log_pow] at hl
  rw [Real.log_div ht.ne' hτ.ne', one_div, Real.log_inv]
  push_cast at hl ⊢
  linarith

/-- **Cost count.** -/
theorem card_le_of_cost {ι : Type*} (E : Finset ι) (cost : ι → ℝ) {κ B : ℝ} (hκ : 0 < κ)
    (hcost : ∀ i ∈ E, κ ≤ cost i) (hsum : ∑ i ∈ E, cost i ≤ B) :
    (E.card : ℝ) ≤ B / κ := by
  rw [le_div_iff₀ hκ]
  have h1 : ∑ _i ∈ E, κ ≤ ∑ i ∈ E, cost i := Finset.sum_le_sum hcost
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

end Erdos142Lean.CapSet.BigJump
