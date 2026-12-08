/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.BoxSlabLedger

/-!
# The radius ledger of an increment iteration (`docs/BIGJUMP_GENERAL.md` §127)

This file abstracts the radius bookkeeping of Raghavan's Proposition 4.2 and the proof of
Theorem 1.4 (arXiv:2603.27045).
- Call `j` gains `σ_j`, so its log-gain is `g_j = log σ_j`, with `g_j ≥ g₀ > 0` and `∑ g_j ≤ U`
  (density at most 1).
- Call `j` costs `c_j = log(ρ_{j-1}/ρ_j)` in log-radius.

The sub-steps of a call split that cost into a part proportional to the gain, `a · g_j` (the
iterated sifting of Lemma 4.5, `(c/2d)^{O(log σ)}`), and a per-call part `b` (the `⊆_{c/d}` nestings
and the Chang-for-Bohr-sets radius `ν/(d² ℒ(ξ))` of Lemma 4.10).

* `radius_budget`: `c_j ≤ a g_j + b` for every call gives `∑ c_j ≤ (a + b/g₀) · U`.
* `card_calls_le`: the number of calls is at most `U/g₀`.
* `log_volume_le`: if every frame has rank `≤ D`, the log-volume loss `D · ∑ c_j` is at most
  `D (a + b/g₀) U`. With `a, b ≍ log(dℒ)` this is the `ℒ · log ℒ` of Raghavan's Theorem 1.4. With
  `a = O(1)` and `b = O(g₀)`, the log log factor is absent: the reduction "if every sub-step
  costs `O(1)` in radius per unit of log-gain, then the log log vanishes".
* `card_lt_of_unit_cost` (via `card_lt_of_box_slab`): if every slab step of gain `≥ 1 + κmin`
  loses a volume factor `≤ exp(κmin K / 2)`, i.e. `O(K)` log-volume per unit of log-gain, the
  same-rank term of the exponent is `K · log(1/α)`, with no `log(1/κmin)` factor.

No improvement is claimed; the theorems are bookkeeping.
-/

namespace Erdos142Lean.KelleyMeka.RadiusLedger

open Finset

variable {ι : Type*}

/-- **Number of calls.** -/
theorem card_calls_le (s : Finset ι) (g : ι → ℝ) {g₀ U : ℝ} (hg₀ : 0 < g₀)
    (hg : ∀ j ∈ s, g₀ ≤ g j) (hU : ∑ j ∈ s, g j ≤ U) : (s.card : ℝ) ≤ U / g₀ := by
  rw [le_div_iff₀ hg₀]
  calc (s.card : ℝ) * g₀ = ∑ _j ∈ s, g₀ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ s, g j := sum_le_sum hg
    _ ≤ U := hU

/-- **Radius budget.** -/
theorem radius_budget (s : Finset ι) (g c : ι → ℝ) {g₀ U a b : ℝ} (hg₀ : 0 < g₀)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : ∀ j ∈ s, g₀ ≤ g j) (hU : ∑ j ∈ s, g j ≤ U)
    (hc : ∀ j ∈ s, c j ≤ a * g j + b) :
    ∑ j ∈ s, c j ≤ (a + b / g₀) * U := by
  have h1 : ∑ j ∈ s, c j ≤ a * ∑ j ∈ s, g j + s.card * b := by
    calc ∑ j ∈ s, c j ≤ ∑ j ∈ s, (a * g j + b) := sum_le_sum hc
      _ = a * ∑ j ∈ s, g j + s.card * b := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have h2 := card_calls_le s g hg₀ hg hU
  have h3 : a * ∑ j ∈ s, g j ≤ a * U := mul_le_mul_of_nonneg_left hU ha
  have h4 : (s.card : ℝ) * b ≤ U / g₀ * b := mul_le_mul_of_nonneg_right h2 hb
  have h5 : U / g₀ * b = b / g₀ * U := by ring
  nlinarith

/-- **Log-volume loss.** -/
theorem log_volume_le (s : Finset ι) (g c : ι → ℝ) {g₀ U a b D : ℝ} (hg₀ : 0 < g₀)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D) (hg : ∀ j ∈ s, g₀ ≤ g j)
    (hU : ∑ j ∈ s, g j ≤ U) (hc : ∀ j ∈ s, c j ≤ a * g j + b) :
    D * ∑ j ∈ s, c j ≤ D * ((a + b / g₀) * U) :=
  mul_le_mul_of_nonneg_left (radius_budget s g c hg₀ ha hb hg hU hc) hD

open Real Erdos142Lean.Bohr in
open Classical in
/-- **Unit cost per log-gain in the mixed ledger.** -/
theorem card_lt_of_unit_cost {G : Type*} [AddCommGroup G] [Fintype G]
    (Reach : MixedState G → Prop) (s₀ : MixedState G)
    {α g κmin K θKM δmin M D T : ℝ} {R k : ℕ} (hα : 0 < α) (hg : 0 < g) (hgκ : g ≤ κmin)
    (hκ1 : κmin ≤ 1) (hK : 0 ≤ K)
    (hδmin : 0 < δmin) (hδ1 : δmin ≤ 1) (hM : 0 ≤ M) (hD : 0 ≤ D) (hk : (1 / 2 : ℝ) ^ k ≤ θKM / 2)
    (h0 : Reach s₀) (hn0 : s₀.n = 0) (hv0 : s₀.vol = Fintype.card G) (hd0 : α ≤ s₀.dens)
    (hR : ∀ s, Reach s → s.n ≤ R) (hle : ∀ s, Reach s → s.dens ≤ 1)
    (hvpos : ∀ s, Reach s → 0 < s.vol) (hdpos : ∀ s, Reach s → 0 < s.dens)
    (hstep : ∀ s, Reach s → T ≤ s.vol → ∃ s', Reach s' ∧ (1 + g) * s.dens ≤ s'.dens ∧
      ((s'.n = s.n ∧ (1 + κmin) * s.dens ≤ s'.dens ∧
          s.vol ≤ exp (κmin * K / 2) * s'.vol) ∨
       (s'.n = s.n + 1 ∧ ∃ (δ : AddChar G ℂ → ℝ) (θ : ℝ), s'.Γ = s.Γ ∧
          s'.ρ = widthsW s.Γ s.ρ δ θ ∧ θKM ≤ θ ∧ (s.Γ.card : ℝ) ≤ D ∧ ∀ γ ∈ s.Γ, 0 < s.ρ γ) ∨
       (s'.n = s.n + 1 ∧ ∃ (Λ : Finset (AddChar G ℂ)) (δ : AddChar G ℂ → ℝ) (θ : ℝ),
          s'.Γ = s.Γ ∪ Λ ∧ s'.ρ = widthsW s.Γ s.ρ δ θ ∧ (Λ.card : ℝ) ≤ M ∧
          (∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) ∧ θKM ≤ θ ∧ (s.Γ.card : ℝ) ≤ D ∧
          ∀ γ ∈ s.Γ, 0 < s.ρ γ))) :
    (Fintype.card G : ℝ) <
      T * exp (K * log (1 / α) + (D * k * log 81 + 2 * M * log (11 / δmin)) * R) := by
  have hκ0 : 0 < κmin := lt_of_lt_of_le hg hgκ
  have hC : 1 ≤ exp (κmin * K / 2) := one_le_exp (by positivity)
  have h := card_lt_of_box_slab Reach s₀ hα hg hgκ hκ1 hC hδmin hδ1 hM hD hk h0 hn0 hv0 hd0 hR
    hle hvpos hdpos hstep
  have e : 2 * log (exp (κmin * K / 2)) / κmin = K := by
    rw [log_exp]; field_simp
  rwa [e] at h

end Erdos142Lean.KelleyMeka.RadiusLedger
