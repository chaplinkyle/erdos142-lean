/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bohr.Basic

/-!
# The Kelley–Meka iteration skeleton

An abstract multiplicative density-increment iteration. A state carries a density `≤ 1`; while
a state is *good* (the increment step applies) it can be replaced by a state of density at
least `(1 + c)` times larger. Started at density `≥ α`, some reachable state after `k` steps is
not good, and `(1 + c)^k α ≤ 1`, i.e. `k ≤ log (1/α) / log (1 + c)`
(`density_iteration`, `steps_le_of_pow_mul_le_one`). For the Kelley–Meka factor
`(17/16)(1 - δ) ≥ 1 + 1/40` this is `k ≤ 41 log (1/α)`.

The invariant `Inv k x` is arbitrary; for the Bohr-set iteration it records that `x` lives on a
Bohr set of rank `≤ d₀ + k R` and radius `≥ ρ₀ λ^k`, whose size is then bounded below by
`card_bohr_ge_of_budget`.

## Main results

* `Erdos142Lean.KelleyMeka.density_iteration`
* `Erdos142Lean.KelleyMeka.steps_le_of_pow_mul_le_one`, `Erdos142Lean.KelleyMeka.steps_le_41_log`
* `Erdos142Lean.KelleyMeka.card_bohr_ge_of_budget`
-/

namespace Erdos142Lean.KelleyMeka

open Real Erdos142Lean.Bohr

/-- **Multiplicative density iteration.** Let `dens x ≤ 1` for every state with `Inv k x`, and
let every good state `x` with `Inv k x` have a successor `y` with `Inv (k + 1) y` and
`(1 + c) dens x ≤ dens y` (`c > 0`). If `Inv 0 x₀` and `dens x₀ ≥ α > 0`, then some state `x`
with `Inv k x` is not good, and `(1 + c)^k α ≤ dens x ≤ 1`. -/
theorem density_iteration {σ : Type*} (Inv : ℕ → σ → Prop) (dens : σ → ℝ) (Good : σ → Prop)
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (hle : ∀ k x, Inv k x → dens x ≤ 1) (x₀ : σ)
    (h0 : Inv 0 x₀) (hd0 : α ≤ dens x₀)
    (hstep : ∀ k x, Inv k x → Good x → ∃ y, Inv (k + 1) y ∧ (1 + c) * dens x ≤ dens y) :
    ∃ k x, Inv k x ∧ ¬ Good x ∧ (1 + c) ^ k * α ≤ dens x := by
  by_contra H
  push Not at H
  have hc1 : (0 : ℝ) ≤ 1 + c := by linarith
  have key : ∀ k, ∃ x, Inv k x ∧ (1 + c) ^ k * α ≤ dens x := by
    intro k
    induction k with
    | zero => exact ⟨x₀, h0, by simpa using hd0⟩
    | succ k ih =>
      obtain ⟨x, hx, hdx⟩ := ih
      have hg : Good x := by
        by_contra hg
        exact absurd hdx (not_le.2 (H k x hx hg))
      obtain ⟨y, hy, hdy⟩ := hstep k x hx hg
      refine ⟨y, hy, ?_⟩
      calc (1 + c) ^ (k + 1) * α = (1 + c) * ((1 + c) ^ k * α) := by ring
        _ ≤ (1 + c) * dens x := mul_le_mul_of_nonneg_left hdx hc1
        _ ≤ dens y := hdy
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / α) (by linarith : (1 : ℝ) < 1 + c)
  obtain ⟨x, hx, hdx⟩ := key n
  have h1 := hdx.trans (hle n x hx)
  rw [div_lt_iff₀ hα] at hn
  linarith

/-- **Step count.** If `(1 + c)^k α ≤ 1` with `c, α > 0`, then
`k ≤ log (1/α) / log (1 + c)`. -/
theorem steps_le_of_pow_mul_le_one {c α : ℝ} (hc : 0 < c) (hα : 0 < α) {k : ℕ}
    (h : (1 + c) ^ k * α ≤ 1) : (k : ℝ) ≤ log (1 / α) / log (1 + c) := by
  have hl : 0 < log (1 + c) := log_pos (by linarith)
  rw [le_div_iff₀ hl]
  have h1 : (1 + c) ^ k ≤ 1 / α := by rw [le_div_iff₀ hα]; exact h
  have h2 := log_le_log (by positivity) h1
  rwa [log_pow] at h2

/-- **Kelley–Meka step count.** With increment factor `1 + 1/40` (e.g. `(17/16)(1 - δ)` for
`δ ≤ 1/34`), `(1 + 1/40)^k α ≤ 1` forces `k ≤ 41 log (1/α)`. -/
theorem steps_le_41_log {α : ℝ} (hα : 0 < α) {k : ℕ} (h : (1 + 1 / 40 : ℝ) ^ k * α ≤ 1) :
    (k : ℝ) ≤ 41 * log (1 / α) := by
  have hk := steps_le_of_pow_mul_le_one (by norm_num) hα h
  have hl : (1 : ℝ) / 41 ≤ log (1 + 1 / 40) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 40 / 41 by norm_num)
    have h2 : log ((40 : ℝ) / 41) = -log (1 + 1 / 40) := by
      rw [← Real.log_inv]; norm_num
    rw [h2] at h1
    linarith
  have hL : 0 ≤ log (1 / α) := by
    have h3 : (1 : ℝ) ≤ (1 + 1 / 40) ^ k := one_le_pow₀ (by norm_num)
    have h4 : α ≤ 1 := by nlinarith
    exact log_nonneg (by rw [le_div_iff₀ hα]; linarith)
  have hl0 : 0 < log (1 + 1 / 40 : ℝ) := by linarith
  calc (k : ℝ) ≤ log (1 / α) / log (1 + 1 / 40) := hk
    _ ≤ log (1 / α) / (1 / 41) := div_le_div_of_nonneg_left hL (by norm_num) hl
    _ = 41 * log (1 / α) := by ring

/-- **Size of the Bohr set after `k` steps.** If `|Γ| ≤ d₀ + k R` and
`0 < ρ₀ λ^k ≤ ρ ≤ 1`, then `(ρ₀ λ^k / 11)^(2 (d₀ + k R)) |G| ≤ |B(Γ, ρ)|`. -/
theorem card_bohr_ge_of_budget {G : Type*} [AddCommGroup G] [Fintype G]
    (Γ : Finset (AddChar G ℂ)) {ρ₀ lam ρ : ℝ} {d₀ R k : ℕ} (hΓ : Γ.card ≤ d₀ + k * R)
    (hpos : 0 < ρ₀ * lam ^ k) (hρ : ρ₀ * lam ^ k ≤ ρ) (hρ1 : ρ ≤ 1) :
    (ρ₀ * lam ^ k / 11) ^ (2 * (d₀ + k * R)) * Fintype.card G ≤ (bohr Γ ρ).card := by
  have hρ0 : 0 < ρ := hpos.trans_le hρ
  refine le_trans ?_ (card_bohr_ge Γ hρ0 hρ1)
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hb0 : 0 ≤ ρ₀ * lam ^ k / 11 := by positivity
  have hb1 : ρ₀ * lam ^ k / 11 ≤ 1 := by
    rw [div_le_one (by norm_num)]; linarith
  calc (ρ₀ * lam ^ k / 11) ^ (2 * (d₀ + k * R)) ≤ (ρ₀ * lam ^ k / 11) ^ (2 * Γ.card) :=
        pow_le_pow_of_le_one hb0 hb1 (by omega)
    _ ≤ (ρ / 11) ^ (2 * Γ.card) := pow_le_pow_left₀ hb0 (by linarith) _

end Erdos142Lean.KelleyMeka
