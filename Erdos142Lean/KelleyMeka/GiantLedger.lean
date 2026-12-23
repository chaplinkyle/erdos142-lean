/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.BoxSlabLedger
import Erdos142Lean.KelleyMeka.GiantCotlar

/-!
# Coupled giant-step ledger, rank-0 pricing, and `L²` bounded-height cap (`docs/BIGJUMP_GENERAL.md`)

1. **Coupled rank-and-radius giant-step bounds** (`coupled_giant_log_volume_le`,
   `card_lt_of_coupled_giant`):
   couples the final rank `D = D_cheap + costly.card * M` to the costly-step count
   `costly.card ≤ U / g_big` inside `RadiusLedger.log_volume_le` and `card_lt_of_box_slab`:
   - `coupled_giant_log_volume_le`:
     `(D_cheap + costly.card * M) * ∑ c_j ≤ (D_cheap + (U / g_big) * M) * ((a + b / g_big) * U)`.
     At `g_big ≍ log ℒ`, `M ≍ ℒ⁴`, `U = ℒ`, `a, b ≍ log ℒ`, and `D_cheap ≤ O(ℒ⁵ / log ℒ)`,
     the `log ℒ` from F3 (`a ≍ log ℒ`) cancels against `1 / g_big` in `D_costly = O(ℒ⁵ / log ℒ)`,
     yielding `O(ℒ⁶)` total log-volume with F3 untouched.
   - `card_lt_of_coupled_giant`: wires `D = D_cheap + R * M` and `R ≤ log(1/α) / g_big` directly
     into `card_lt_of_box_slab` / `card_lt_of_unit_cost`.

2. **Rank-0 old-direction slab pricing** (`rank0_slab_pricing`, `wing_slab_gain`):
   a rank-0 single-coordinate halving costs `log 2` volume (not `d log 2`), so in
   `card_lt_of_box_slab` its same-rank constant is `2 log 2 / κ`, giving `O(d)` log-volume per
   unit log-gain as soon as
   `κ ≥ Ω(1/d)` (rather than `u⁻⁴`).

3. **`L²` bounded-height obstruction** (`l2_increment_le_of_bounded_height`):
   under `(BH)` (`f y ≤ H` for `y ≠ y₀`), any window average `∑ w y f y` is at most
   `H + w y₀ * f y₀`, capping `μ(B) · ⟨μ_A ∘ μ_A, μ_{B'} ∘ μ_{B'}⟩ ≤ H + 1/(α |B'|)`.

No improvement is claimed.
-/

namespace Erdos142Lean.KelleyMeka.GiantLedger

open Finset Real Erdos142Lean.Bohr

/-- **Coupled rank-and-radius giant-step log-volume bound.** With `D = D_cheap + costly.card * M`
and `costly.card ≤ U / g_big`, the `a ≍ log ℒ` factor from F3 cancels against `1 / g_big` in
`D_costly = (U / g_big) * M`. -/
theorem coupled_giant_log_volume_le {ι : Type*} [DecidableEq ι] (cheap costly : Finset ι)
    (hdisj : Disjoint cheap costly) (g c : ι → ℝ) {g_big U a b D_cheap M : ℝ}
    (hgbig : 0 < g_big) (ha : 0 ≤ a) (hb : 0 ≤ b) (hDc : 0 ≤ D_cheap) (hM : 0 ≤ M)
    (hgnonneg : ∀ j ∈ cheap, 0 ≤ g j) (hgcost : ∀ j ∈ costly, g_big ≤ g j)
    (hU : ∑ j ∈ cheap ∪ costly, g j ≤ U)
    (hcheap : ∀ j ∈ cheap, c j ≤ a * g j)
    (hcost : ∀ j ∈ costly, c j ≤ a * g j + b)
    (hc0 : 0 ≤ ∑ j ∈ cheap ∪ costly, c j) :
    (D_cheap + (costly.card : ℝ) * M) * ∑ j ∈ cheap ∪ costly, c j ≤
      (D_cheap + U / g_big * M) * ((a + b / g_big) * U) := by
  have hsum_g : ∑ j ∈ cheap ∪ costly, g j = ∑ j ∈ cheap, g j + ∑ j ∈ costly, g j :=
    sum_union hdisj
  have hcost_sum : ∑ j ∈ costly, g j ≤ U := by
    have hch0 : 0 ≤ ∑ j ∈ cheap, g j := sum_nonneg hgnonneg
    linarith
  have hcard : (costly.card : ℝ) ≤ U / g_big :=
    RadiusLedger.card_calls_le costly g hgbig hgcost hcost_sum
  have hD : D_cheap + (costly.card : ℝ) * M ≤ D_cheap + U / g_big * M := by
    linarith [mul_le_mul_of_nonneg_right hcard hM]
  have hC : ∑ j ∈ cheap ∪ costly, c j ≤ (a + b / g_big) * U :=
    GiantCotlar.two_tier_radius_budget cheap costly hdisj g c hgbig ha hb hgnonneg hgcost hU
      hcheap hcost
  have hD0 : 0 ≤ D_cheap + (costly.card : ℝ) * M := by positivity
  exact mul_le_mul hD hC hc0 (hD0.trans hD)

open Classical in
/-- **Coupled giant-step cardinality bound wired into `card_lt_of_box_slab`.**
Sets `D = D_cheap + R * M` and bounds the costly-step exponent by `B_cost * log(1/α)`. -/
theorem card_lt_of_coupled_giant {G : Type*} [AddCommGroup G] [Fintype G]
    (Reach : MixedState G → Prop) (s₀ : MixedState G)
    {α g κmin K B_cost θKM δmin M D_cheap T : ℝ} {R k : ℕ}
    (hα : 0 < α) (hg : 0 < g) (hgκ : g ≤ κmin) (hκ1 : κmin ≤ 1) (hK : 0 ≤ K)
    (hδmin : 0 < δmin) (hδ1 : δmin ≤ 1) (hM : 0 ≤ M) (hDc : 0 ≤ D_cheap)
    (hk : (1 / 2 : ℝ) ^ k ≤ θKM / 2) (hT : 0 ≤ T)
    (hbudget : ((D_cheap + (R : ℝ) * M) * k * log 81 + 2 * M * log (11 / δmin)) * R ≤
      B_cost * log (1 / α))
    (h0 : Reach s₀) (hn0 : s₀.n = 0) (hv0 : s₀.vol = Fintype.card G) (hd0 : α ≤ s₀.dens)
    (hR : ∀ s, Reach s → s.n ≤ R) (hle : ∀ s, Reach s → s.dens ≤ 1)
    (hvpos : ∀ s, Reach s → 0 < s.vol) (hdpos : ∀ s, Reach s → 0 < s.dens)
    (hstep : ∀ s, Reach s → T ≤ s.vol → ∃ s', Reach s' ∧ (1 + g) * s.dens ≤ s'.dens ∧
      ((s'.n = s.n ∧ (1 + κmin) * s.dens ≤ s'.dens ∧
          s.vol ≤ exp (κmin * K / 2) * s'.vol) ∨
       (s'.n = s.n + 1 ∧ ∃ (δ : AddChar G ℂ → ℝ) (θ : ℝ), s'.Γ = s.Γ ∧
          s'.ρ = widthsW s.Γ s.ρ δ θ ∧ θKM ≤ θ ∧
          (s.Γ.card : ℝ) ≤ D_cheap + (R : ℝ) * M ∧ ∀ γ ∈ s.Γ, 0 < s.ρ γ) ∨
       (s'.n = s.n + 1 ∧ ∃ (Λ : Finset (AddChar G ℂ)) (δ : AddChar G ℂ → ℝ) (θ : ℝ),
          s'.Γ = s.Γ ∪ Λ ∧ s'.ρ = widthsW s.Γ s.ρ δ θ ∧ (Λ.card : ℝ) ≤ M ∧
          (∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) ∧ θKM ≤ θ ∧
          (s.Γ.card : ℝ) ≤ D_cheap + (R : ℝ) * M ∧ ∀ γ ∈ s.Γ, 0 < s.ρ γ))) :
    (Fintype.card G : ℝ) < T * exp ((K + B_cost) * log (1 / α)) := by
  have hD0 : 0 ≤ D_cheap + (R : ℝ) * M := by positivity
  have h := RadiusLedger.card_lt_of_unit_cost Reach s₀ hα hg hgκ hκ1 hK hδmin hδ1 hM hD0 hk
    h0 hn0 hv0 hd0 hR hle hvpos hdpos hstep
  have hexp : exp (K * log (1 / α) +
      ((D_cheap + (R : ℝ) * M) * k * log 81 + 2 * M * log (11 / δmin)) * R) ≤
      exp ((K + B_cost) * log (1 / α)) := by
    apply exp_le_exp.2
    linarith
  exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_left hexp hT)

/-- **Giant-step counter bound.** If `α * exp(g_big * n) ≤ dens ≤ 1`, then
`n ≤ log(1/α) / g_big`. -/
theorem giant_step_count_le {α g_big dens : ℝ} {n : ℕ} (hα : 0 < α) (hg : 0 < g_big)
    (hd1 : dens ≤ 1) (hgrow : α * exp (g_big * n) ≤ dens) :
    (n : ℝ) ≤ log (1 / α) / g_big := by
  have hexp : exp (g_big * n) ≤ 1 / α := by rw [le_div_iff₀ hα]; linarith
  have hlog : g_big * n ≤ log (1 / α) := by
    have := log_le_log (exp_pos (g_big * n)) hexp
    rwa [log_exp] at this
  rw [le_div_iff₀ hg]; linarith

/-- **Rank-0 old-direction slab pricing.** A rank-0 halving (volume factor `C ≥ 1`, e.g. `C = 2`)
with gain `κ ≥ c / d` has same-rank ledger constant `2 log C / κ ≤ (2 log C / c) * d`,
i.e. `O(d)` log-volume per unit log-gain (no `u⁻⁴` threshold needed). -/
theorem rank0_slab_pricing {C κ c d : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hd : 0 < d)
    (hκ : c / d ≤ κ) :
    2 * log C / κ ≤ (2 * log C / c) * d := by
  have hκ0 : 0 < κ := lt_of_lt_of_le (div_pos hc hd) hκ
  have hlogC : 0 ≤ log C := log_nonneg hC
  rw [div_le_iff₀ hκ0]
  have h1 : (2 * log C / c) * d * (c / d) = 2 * log C := by field_simp
  calc 2 * log C = (2 * log C / c) * d * (c / d) := h1.symm
    _ ≤ (2 * log C / c) * d * κ := mul_le_mul_of_nonneg_left hκ (by positivity)

/-- **Wing-slab gain identity.** Deficit `δ` on middle `M` yields gain `≥ 1 + δ |M| / |W|`
on wings `W`. -/
theorem wing_slab_gain {aM aW m w α δ : ℝ} (hw : 0 < w) (hsum : aM + aW = α * (m + w))
    (hdef : aM ≤ (1 - δ) * α * m) :
    (1 + δ * m / w) * α * w ≤ aW := by
  have h1 : (1 + δ * m / w) * α * w = α * w + δ * α * m := by field_simp
  linarith

/-- **`L²` bounded-height cap on any window.** If `f y ≤ H` for all `y ≠ y₀` in `s`, `w ≥ 0` on
`s` with `∑ w = 1`, then `∑ y ∈ s, w y * f y ≤ H + w y₀ * f y₀`. -/
theorem l2_increment_le_of_bounded_height {ι : Type*} (s : Finset ι) {y₀ : ι}
    (hy₀ : y₀ ∈ s) (w f : ι → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hw0 : ∀ y ∈ s, 0 ≤ w y) (hw1 : ∑ y ∈ s, w y = 1)
    (hf : ∀ y ∈ s, y ≠ y₀ → f y ≤ H) :
    ∑ y ∈ s, w y * f y ≤ H + w y₀ * f y₀ := by
  classical
  rw [← add_sum_erase s _ hy₀]
  have herase : ∑ y ∈ s.erase y₀, w y ≤ 1 := by
    have h1 := add_sum_erase s w hy₀
    have h0 := hw0 y₀ hy₀
    linarith
  have hoff : ∑ y ∈ s.erase y₀, w y * f y ≤ H := by
    calc ∑ y ∈ s.erase y₀, w y * f y
        ≤ ∑ y ∈ s.erase y₀, w y * H := by
          refine sum_le_sum fun y hy => ?_
          obtain ⟨hne, hys⟩ := mem_erase.1 hy
          exact mul_le_mul_of_nonneg_left (hf y hys hne) (hw0 y hys)
      _ = (∑ y ∈ s.erase y₀, w y) * H := by rw [← sum_mul]
      _ ≤ 1 * H := mul_le_mul_of_nonneg_right herase hH
      _ = H := one_mul H
  linarith

end Erdos142Lean.KelleyMeka.GiantLedger
