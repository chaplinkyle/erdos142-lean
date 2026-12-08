/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.MixedLedger
import Erdos142Lean.KelleyMeka.LevelLedger
import Erdos142Lean.KelleyMeka.FloorSupply

/-!
# Box and slab steps in one mixed ledger (`docs/BIGJUMP_GENERAL.md` §126)

* `card_lt_of_box_slab`: one instance of `card_lt_of_mixed` whose step hypothesis allows three
  kinds of step:
  - a **slab step**, which keeps the counter, gains `≥ 1 + κmin`, and loses a volume factor `≤ C`;
  - a **box step**, which raises the counter, adds no new frequencies (`Λ = ∅`), and narrows
    every old width by `θ ≥ θKM`;
  - a **KM step**, the original costly clause.

  The same-rank constant is `Cs = 2 log C / κmin` (`LevelLedger.exp_log_le_of_gain`). For
  `κmin ≍ Δ/d` the volume bound has the factor `exp((2 log C / κmin) log(1/α))`.
* `dry_gap_lt` (the floor, read contrapositively): if every coefficient difference is `< κ₀`,
  the cubic gap is `< κ₀ · (3/2)(∑‖a‖² + ∑‖b‖²)`. This restates `FloorSupply.floor_supply`; it
  is recorded because §126(b) uses it as the structural statement about dry steps.

No improvement is claimed.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr

universe w

variable {G : Type w} [AddCommGroup G] [Fintype G]

open Classical in
/-- **Box and slab steps wired into `card_lt_of_mixed`.** -/
theorem card_lt_of_box_slab (Reach : MixedState G → Prop) (s₀ : MixedState G)
    {α g κmin C θKM δmin M D T : ℝ} {R k : ℕ} (hα : 0 < α) (hg : 0 < g) (hgκ : g ≤ κmin)
    (hκ1 : κmin ≤ 1) (hC : 1 ≤ C)
    (hδmin : 0 < δmin) (hδ1 : δmin ≤ 1) (hM : 0 ≤ M) (hD : 0 ≤ D) (hk : (1 / 2 : ℝ) ^ k ≤ θKM / 2)
    (h0 : Reach s₀) (hn0 : s₀.n = 0) (hv0 : s₀.vol = Fintype.card G) (hd0 : α ≤ s₀.dens)
    (hR : ∀ s, Reach s → s.n ≤ R) (hle : ∀ s, Reach s → s.dens ≤ 1)
    (hvpos : ∀ s, Reach s → 0 < s.vol) (hdpos : ∀ s, Reach s → 0 < s.dens)
    (hstep : ∀ s, Reach s → T ≤ s.vol → ∃ s', Reach s' ∧ (1 + g) * s.dens ≤ s'.dens ∧
      (-- slab step
       (s'.n = s.n ∧ (1 + κmin) * s.dens ≤ s'.dens ∧ s.vol ≤ C * s'.vol) ∨
       -- box step: no new frequencies, every old width narrowed by θ
       (s'.n = s.n + 1 ∧ ∃ (δ : AddChar G ℂ → ℝ) (θ : ℝ), s'.Γ = s.Γ ∧
          s'.ρ = widthsW s.Γ s.ρ δ θ ∧ θKM ≤ θ ∧ (s.Γ.card : ℝ) ≤ D ∧ ∀ γ ∈ s.Γ, 0 < s.ρ γ) ∨
       -- KM step
       (s'.n = s.n + 1 ∧ ∃ (Λ : Finset (AddChar G ℂ)) (δ : AddChar G ℂ → ℝ) (θ : ℝ),
          s'.Γ = s.Γ ∪ Λ ∧ s'.ρ = widthsW s.Γ s.ρ δ θ ∧ (Λ.card : ℝ) ≤ M ∧
          (∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) ∧ θKM ≤ θ ∧ (s.Γ.card : ℝ) ≤ D ∧
          ∀ γ ∈ s.Γ, 0 < s.ρ γ))) :
    (Fintype.card G : ℝ) <
      T * exp (2 * log C / κmin * log (1 / α) +
        (D * k * log 81 + 2 * M * log (11 / δmin)) * R) := by
  have hκ0 : 0 < κmin := lt_of_lt_of_le hg hgκ
  have hCs : 0 ≤ 2 * log C / κmin := div_nonneg (by have := log_nonneg hC; linarith) hκ0.le
  refine card_lt_of_mixed Reach s₀ hα hg hCs hδmin hδ1 hM hD hk h0 hn0 hv0 hd0 hR hle hvpos ?_
  intro s hs hT
  obtain ⟨s', hs', hgain, hcase⟩ := hstep s hs hT
  refine ⟨s', hs', hgain, ?_⟩
  rcases hcase with ⟨hn, hgk, hvol⟩ | ⟨hn, δ, θ, hΓ, hρ, hθ, hDc, hpos⟩ | hkm
  · left
    refine ⟨hn, hvol.trans ?_⟩
    have := LevelLedger.exp_log_le_of_gain hκ0 hκ1 hC (hdpos s hs) hgk
    exact mul_le_mul_of_nonneg_right this (hvpos s' hs').le
  · right
    refine ⟨hn, ∅, δ, θ, by rw [union_empty]; exact hΓ, hρ, by simpa using hM,
      fun χ hχ => absurd hχ (notMem_empty χ), hθ, hDc, hpos⟩
  · right; exact hkm

/-- **Dry frames have a small cubic gap** (`floor_supply`, contrapositive). -/
theorem dry_gap_lt {ι : Type*} (s : Finset ι) (a b : ι → ℂ) (σ : ι → ι)
    (hσ : ∀ ξ ∈ s, σ ξ ∈ s) (hinj : Set.InjOn σ s) {κ₀ : ℝ}
    (hpos : 0 < ‖∑ ξ ∈ s, (a ξ ^ 2 * a (σ ξ) - b ξ ^ 2 * b (σ ξ))‖)
    (hdry : ∀ ξ ∈ s, ‖a ξ - b ξ‖ < κ₀) :
    ‖∑ ξ ∈ s, (a ξ ^ 2 * a (σ ξ) - b ξ ^ 2 * b (σ ξ))‖ <
      κ₀ * (3 / 2 * (∑ ξ ∈ s, ‖a ξ‖ ^ 2 + ∑ ξ ∈ s, ‖b ξ‖ ^ 2)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ξ, hξ, hge⟩ := FloorSupply.floor_supply s a b σ hσ hinj hpos hcon
  exact absurd hge (not_le.2 (hdry ξ hξ))

end Erdos142Lean.KelleyMeka
