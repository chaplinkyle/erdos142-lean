/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.ShrinkDissect

/-!
# The mixed ledger on width-vector frames (`docs/BIGJUMP_GENERAL.md` §121)

A concrete instance of `ledger_potential_iteration`. States are width-vector frames
`B_Γ(ρ)` carrying a set `A` and a counter `n` of costly Kelley–Meka steps. Each step either

* is **charged by its actual mass** (slabs, paid KM steps): `|B| ≤ exp(C_s log(α′/α)) |B′|`, with
  the counter unchanged; or
* is a **costly KM step** on width vectors (new frequencies `Λ`, `|Λ| ≤ M`, widths `≥ δ_min`, old
  widths shrunk by `θ ≥ θ_KM`), which increments the counter.

* `costly_vol_le`: a costly step costs volume `exp(|Γ| k log 81 + 2|Λ| log(11/δ_min))` when
  `2^{-k} ≤ θ_KM/2` (from `card_le_of_widthStep`).
* `card_lt_of_mixed`: if every reachable frame of size `≥ T` has such a step, and reachable
  counters stay `≤ R`, then `|G| < T exp(C_s log(1/α) + R (D k log 81 + 2M log(11/δ_min)))`.
  With `R = O(K / log u)`, `D ≍ u⁵`, `k ≍ log u`, the costly term is `O(u⁶)`: no `log log`.

The hypothesis "reachable counters stay `≤ R`" is exactly the slab-supply count; it is not proved.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr

section Mixed

universe v

variable {G : Type v} [AddCommGroup G] [Fintype G]

open Classical in
/-- **Volume cost of a costly width-vector step.** -/
theorem costly_vol_le (Γ Λ : Finset (AddChar G ℂ)) (ρ δ : AddChar G ℂ → ℝ) {θ θKM δmin : ℝ}
    {k : ℕ} (hρ : ∀ γ ∈ Γ, 0 < ρ γ) (hδmin : 0 < δmin)
    (hδ : ∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) (hk : (1 / 2 : ℝ) ^ k ≤ θKM / 2) (hθ : θKM ≤ θ) :
    ((bohrW Γ ρ).card : ℝ) ≤
      exp (Γ.card * k * log 81 + 2 * Λ.card * log (11 / δmin)) *
        (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card := by
  have hk' : (1 / 2 : ℝ) ^ k ≤ θ / 2 := hk.trans (by linarith)
  have h := card_le_of_widthStep Γ Λ ρ δ hρ (fun χ hχ => hδmin.trans_le (hδ χ hχ).1)
    (fun χ hχ => (hδ χ hχ).2) hk'
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have h81 : (81 : ℝ) ^ (Γ.card * k) = exp (Γ.card * k * log 81) := by
    rw [← rpow_natCast, rpow_def_of_pos (by norm_num)]; push_cast; ring_nf
  have hprod : ∏ χ ∈ Λ, (11 / δ χ) ^ 2 ≤ ∏ _χ ∈ Λ, (11 / δmin) ^ 2 :=
    prod_le_prod (fun χ hχ => by have := (hδ χ hχ).1; positivity) fun χ hχ => by
      have h1 := (hδ χ hχ).1
      have h0 : 0 < δ χ := hδmin.trans_le h1
      gcongr
  have hpow : ∏ _χ ∈ Λ, (11 / δmin) ^ 2 = exp (2 * Λ.card * log (11 / δmin)) := by
    rw [prod_const, ← pow_mul, ← rpow_natCast, rpow_def_of_pos (by positivity)]
    push_cast; ring_nf
  rw [h81, exp_add]
  exact mul_le_mul_of_nonneg_left (hprod.trans_eq hpow) (exp_pos _).le

/-- A frame state of the mixed ledger: frequencies, widths, the set, and a costly-step counter. -/
structure MixedState (G : Type v) [AddCommGroup G] [Fintype G] where
  Γ : Finset (AddChar G ℂ)
  ρ : AddChar G ℂ → ℝ
  A : Finset G
  n : ℕ

namespace MixedState

/-- Volume of the frame. -/
noncomputable def vol (s : MixedState G) : ℝ := ((bohrW s.Γ s.ρ).card : ℝ)

/-- Relative density of the set on the frame. -/
noncomputable def dens (s : MixedState G) : ℝ := (s.A.card : ℝ) / (bohrW s.Γ s.ρ).card

end MixedState

open Classical in
/-- **The mixed ledger.** Steps charged by actual mass keep the counter; costly width-vector
KM steps increment it. If reachable counters stay `≤ R`, then
`|G| < T exp(C_s log(1/α) + R (D k log 81 + 2M log(11/δ_min)))`. -/
theorem card_lt_of_mixed (Reach : MixedState G → Prop) (s₀ : MixedState G)
    {α g Cs θKM δmin M D T : ℝ} {R k : ℕ} (hα : 0 < α) (hg : 0 < g) (hCs : 0 ≤ Cs)
    (hδmin : 0 < δmin) (hδ1 : δmin ≤ 1) (hM : 0 ≤ M) (hD : 0 ≤ D) (hk : (1 / 2 : ℝ) ^ k ≤ θKM / 2)
    (h0 : Reach s₀) (hn0 : s₀.n = 0) (hv0 : s₀.vol = Fintype.card G) (hd0 : α ≤ s₀.dens)
    (hR : ∀ s, Reach s → s.n ≤ R) (hle : ∀ s, Reach s → s.dens ≤ 1)
    (hvpos : ∀ s, Reach s → 0 < s.vol)
    (hstep : ∀ s, Reach s → T ≤ s.vol → ∃ s', Reach s' ∧ (1 + g) * s.dens ≤ s'.dens ∧
      ((s'.n = s.n ∧ s.vol ≤ exp (Cs * log (s'.dens / s.dens)) * s'.vol) ∨
       (s'.n = s.n + 1 ∧ ∃ (Λ : Finset (AddChar G ℂ)) (δ : AddChar G ℂ → ℝ) (θ : ℝ),
          s'.Γ = s.Γ ∪ Λ ∧ s'.ρ = widthsW s.Γ s.ρ δ θ ∧ (Λ.card : ℝ) ≤ M ∧
          (∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) ∧ θKM ≤ θ ∧ (s.Γ.card : ℝ) ≤ D ∧
          ∀ γ ∈ s.Γ, 0 < s.ρ γ))) :
    (Fintype.card G : ℝ) <
      T * exp (Cs * log (1 / α) + (D * k * log 81 + 2 * M * log (11 / δmin)) * R) := by
  set B : ℝ := D * k * log 81 + 2 * M * log (11 / δmin) with hB
  have hl81 : 0 ≤ log (81 : ℝ) := log_nonneg (by norm_num)
  have hl11 : 0 ≤ log (11 / δmin) := log_nonneg (by rw [le_div_iff₀ hδmin]; linarith)
  refine ledger_potential_iteration (σ := MixedState G) (B := B) (Φ₀ := (R : ℝ))
    MixedState.dens MixedState.vol
    (fun s => (R : ℝ) - s.n) (fun s => T ≤ s.vol) Reach hg hCs (by positivity) hα s₀ h0 hv0 hd0
    (by simp [hn0])
    (fun s hs => by have := hR s hs; simp only [sub_nonneg]; exact_mod_cast this)
    hle hvpos (fun s hs hT => not_le.1 hT) ?_
  · intro s hs hT
    obtain ⟨s', hs', hgain, hcase⟩ := hstep s hs hT
    refine ⟨s', hs', hgain, ?_⟩
    have hdens0 : 0 ≤ s.dens := by unfold MixedState.dens; positivity
    have hlog : 0 ≤ log (s'.dens / s.dens) := by
      rcases hdens0.lt_or_eq with hp | hz
      · apply log_nonneg; rw [le_div_iff₀ hp]; nlinarith
      · rw [← hz, div_zero, log_zero]
    rcases hcase with ⟨hn, hv⟩ | ⟨hn, Λ, δ, θ, hΓ, hρ', hΛ, hδ, hθ, hΓD, hρ⟩
    · rw [hn, sub_self, mul_zero, add_zero]; exact hv
    · have hcost := costly_vol_le s.Γ Λ s.ρ δ hρ hδmin hδ hk hθ
      have e : s'.vol = ((bohrW (s.Γ ∪ Λ) (widthsW s.Γ s.ρ δ θ)).card : ℝ) := by
        unfold MixedState.vol; rw [hΓ, hρ']
      rw [e]
      refine hcost.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (Nat.cast_nonneg _))
      rw [hn]; push_cast
      have h1 : (s.Γ.card : ℝ) * k * log 81 ≤ D * k * log 81 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΓD (Nat.cast_nonneg _)) hl81
      have h2 : 2 * (Λ.card : ℝ) * log (11 / δmin) ≤ 2 * M * log (11 / δmin) :=
        mul_le_mul_of_nonneg_right (by linarith) hl11
      have h3 : 0 ≤ Cs * log (s'.dens / s.dens) := mul_nonneg hCs hlog
      nlinarith

end Mixed

end Erdos142Lean.KelleyMeka
