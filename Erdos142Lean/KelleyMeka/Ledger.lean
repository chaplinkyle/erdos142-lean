/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LogLogPaid

/-!
# Volume-ledger iteration (`docs/BIGJUMP_GENERAL.md` §64, item F3)

The paid-step iteration (`LogLogPaid`, `LogLogPaidGain`) tracks a single Bohr radius. Steps
whose new frequencies sit at their own (small) widths are paid in **log-volume** instead
(§58 mixed births, §60 partial saving). This file iterates that bookkeeping abstractly.

* `ledger_iteration`: a state machine whose good states step to either a *small* step (density
  `× (1+g)`, volume `÷ ≤ e^{c_s}`) or a *big* step (density `× B`, volume `÷ ≤ e^{c_b}`)
  terminates in a bad state, and if `c_s ≤ c log(1+g)` and `c_b ≤ c log B` then
  `|G| = vol x₀ < T · exp(c log (1/α))`. Big jumps and small steps mix freely: the potential
  `log vol − c log dens` never increases.
* `ledger_rate`: `c = max(c_s/log(1+g), c_b/log B)` pays both kinds of step.
* `window_cost_le`: a long window (`X ≤ K₃u⁴`) costs `O(u⁵)` log-volume when only its own
  `M` new frequencies sit at width `1/(16X)`.
* `LedgerSupply K`: for every odd cyclic group `ℤ/(2N+1)` and every `3`-AP-free `A` of density
  `≥ 2^{-ℓ}`, such a state machine exists with `T ≤ e^{4u}` and `c ≤ K u⁵`, `u = ℓ + 1`.
* `rothNumberNat_le_of_card_bound`: the generic `|G| < exp(B u⁶)` ⟹ `r₃` wrapper.
* `rothNumberNat_le_of_ledgerSupply`: `LedgerSupply K` ⟹
  `r₃(N) ≤ 12 N exp(-log 2 · (log N / (K + 4))^(1/6))`, with no `log log`.

The ledger is abstract: instantiating `LedgerSupply` with anisotropic Bohr sets
(long-window steps, short-window steps, big jumps) is the remaining F2/F3 work, and its
mathematical input is (BH‴) excluded, plus F5 and F6.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real

/-- **Ledger iteration.** Mixed small/big steps, each paying its volume loss out of its density
gain at the common exchange rate `c`. -/
theorem ledger_iteration {σ : Type*} (dens vol : σ → ℝ) (Good Inv : σ → Prop)
    {g Bg cs cb c α T Ncard : ℝ} (hg : 0 < g) (hB : 1 < Bg) (hc : 0 ≤ c)
    (hcs : cs ≤ c * log (1 + g)) (hcb : cb ≤ c * log Bg) (hα : 0 < α)
    (x₀ : σ) (h0 : Inv x₀) (hvol0 : vol x₀ = Ncard) (hd0 : α ≤ dens x₀)
    (hle : ∀ x, Inv x → dens x ≤ 1) (hvpos : ∀ x, Inv x → 0 < vol x)
    (hbad : ∀ x, Inv x → ¬ Good x → vol x < T)
    (hstep : ∀ x, Inv x → Good x → ∃ y, Inv y ∧
      (((1 + g) * dens x ≤ dens y ∧ vol x ≤ exp cs * vol y) ∨
        (Bg * dens x ≤ dens y ∧ vol x ≤ exp cb * vol y))) :
    Ncard < T * exp (c * log (1 / α)) := by
  set d₀ := dens x₀ with hd₀
  have hd00 : 0 < d₀ := hα.trans_le hd0
  set g' := min g (Bg - 1) with hg'
  have hg'0 : 0 < g' := lt_min hg (by linarith)
  let Inv' : ℕ → σ → Prop := fun _ x =>
    Inv x ∧ d₀ ≤ dens x ∧ vol x₀ ≤ exp (c * log (dens x / d₀)) * vol x
  have h0' : Inv' 0 x₀ := ⟨h0, le_rfl, by rw [div_self hd00.ne', log_one, mul_zero, exp_zero,
    one_mul]⟩
  -- one step keeps the ledger
  have keep : ∀ (x y : σ) (G cst : ℝ), 1 < G → cst ≤ c * log G → d₀ ≤ dens x →
      vol x₀ ≤ exp (c * log (dens x / d₀)) * vol x → G * dens x ≤ dens y →
      vol x ≤ exp cst * vol y → 0 ≤ vol y →
      d₀ ≤ dens y ∧ vol x₀ ≤ exp (c * log (dens y / d₀)) * vol y := by
    intro x y G cst hG hcst hdx hvx hdy hvy hvy0
    have hdx0 : 0 < dens x := hd00.trans_le hdx
    have hle1 : dens x ≤ G * dens x := le_mul_of_one_le_left hdx0.le hG.le
    have hdy0 : 0 < dens y := lt_of_lt_of_le hdx0 (hle1.trans hdy)
    refine ⟨hdx.trans (hle1.trans hdy), ?_⟩
    have hlog : log (dens x / d₀) + log G ≤ log (dens y / d₀) := by
      rw [← log_mul (by positivity) (by linarith)]
      apply log_le_log (by positivity)
      rw [div_mul_eq_mul_div, mul_comm]
      exact div_le_div_of_nonneg_right hdy hd00.le
    calc vol x₀ ≤ exp (c * log (dens x / d₀)) * vol x := hvx
      _ ≤ exp (c * log (dens x / d₀)) * (exp cst * vol y) :=
          mul_le_mul_of_nonneg_left hvy (exp_pos _).le
      _ = exp (c * log (dens x / d₀) + cst) * vol y := by rw [exp_add]; ring
      _ ≤ exp (c * log (dens y / d₀)) * vol y := by
          refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hvy0
          nlinarith [mul_le_mul_of_nonneg_left hlog hc]
  have hstep' : ∀ k x, Inv' k x → Good x → ∃ y, Inv' (k + 1) y ∧ (1 + g') * dens x ≤ dens y := by
    rintro k x ⟨hx, hdx, hvx⟩ hgx
    have hdx0 : 0 < dens x := hd00.trans_le hdx
    obtain ⟨y, hy, hcase⟩ := hstep x hx hgx
    rcases hcase with ⟨hdy, hvy⟩ | ⟨hdy, hvy⟩
    · obtain ⟨a1, a2⟩ := keep x y (1 + g) cs (by linarith) hcs hdx hvx hdy hvy (hvpos y hy).le
      refine ⟨y, ⟨hy, a1, a2⟩, le_trans ?_ hdy⟩
      exact mul_le_mul_of_nonneg_right (by linarith [min_le_left g (Bg - 1)]) hdx0.le
    · obtain ⟨a1, a2⟩ := keep x y Bg cb hB hcb hdx hvx hdy hvy (hvpos y hy).le
      refine ⟨y, ⟨hy, a1, a2⟩, le_trans ?_ hdy⟩
      exact mul_le_mul_of_nonneg_right (by linarith [min_le_right g (Bg - 1)]) hdx0.le
  obtain ⟨k, x, ⟨hx, hdx, hvx⟩, hgx, -⟩ := density_iteration Inv' dens Good hg'0 hα
    (fun _ x h => hle x h.1) x₀ h0' hd0 hstep'
  have hT := hbad x hx hgx
  have hdx0 : 0 < dens x := hd00.trans_le hdx
  have hratio : dens x / d₀ ≤ 1 / α := by
    rw [div_le_div_iff₀ hd00 hα]; nlinarith [hle x hx]
  have hE : exp (c * log (dens x / d₀)) ≤ exp (c * log (1 / α)) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hratio) hc)
  rw [← hvol0]
  calc vol x₀ ≤ exp (c * log (dens x / d₀)) * vol x := hvx
    _ ≤ exp (c * log (1 / α)) * vol x := mul_le_mul_of_nonneg_right hE (hvpos x hx).le
    _ < exp (c * log (1 / α)) * T := mul_lt_mul_of_pos_left hT (exp_pos _)
    _ = T * exp (c * log (1 / α)) := by ring

/-- **The exchange rate.** `c = max(c_s / log(1+g), c_b / log B)` pays both kinds of step. -/
theorem ledger_rate {g Bg cs cb : ℝ} (hg : 0 < g) (hB : 1 < Bg) :
    cs ≤ max (cs / log (1 + g)) (cb / log Bg) * log (1 + g) ∧
      cb ≤ max (cs / log (1 + g)) (cb / log Bg) * log Bg := by
  have h1 : 0 < log (1 + g) := log_pos (by linarith)
  have h2 : 0 < log Bg := log_pos hB
  constructor
  · calc cs = cs / log (1 + g) * log (1 + g) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) h1.le
  · calc cb = cb / log Bg * log Bg := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h2.le

/-- **Cost of a long window in the ledger.** A step that shrinks `D ≤ K₁u⁵` old widths at cost
`s` each and adds `M ≤ K₂u⁴` new frequencies at width `1/(16X)`, `X ≤ K₃u⁴`, costs
`≤ (K₁ s + K₂ (log(16K₃) + 4)) u⁵` in log-volume. The window length enters only through
`M log(16X)`, not through the old widths. -/
theorem window_cost_le {D M X s K₁ K₂ K₃ u : ℝ} (hu : 1 ≤ u) (hM0 : 0 ≤ M)
    (hs : 0 ≤ s) (hD : D ≤ K₁ * u ^ 5) (hM : M ≤ K₂ * u ^ 4) (hX : 1 ≤ X)
    (hX' : X ≤ K₃ * u ^ 4) (hK₃ : 1 ≤ 16 * K₃) :
    D * s + M * log (16 * X) ≤ (K₁ * s + K₂ * (log (16 * K₃) + 4)) * u ^ 5 := by
  have hu0 : 0 < u := by linarith
  have hK₃0 : 0 < K₃ := by linarith
  have hlogu : log u ≤ u := (log_le_sub_one_of_pos hu0).trans (by linarith)
  have hl16 : 0 ≤ log (16 * K₃) := log_nonneg hK₃
  have hlogX : log (16 * X) ≤ log (16 * K₃) + 4 * u := by
    calc log (16 * X) ≤ log (16 * K₃ * u ^ 4) :=
          log_le_log (by linarith) (by nlinarith)
      _ = log (16 * K₃) + 4 * log u := by
          rw [log_mul (by positivity) (by positivity), log_pow]; push_cast; ring
      _ ≤ _ := by linarith
  have hlogX0 : 0 ≤ log (16 * X) := log_nonneg (by linarith)
  have hK₂0 : 0 ≤ K₂ := by
    by_contra h; push Not at h
    have : K₂ * u ^ 4 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have h1 : D * s ≤ K₁ * u ^ 5 * s := mul_le_mul_of_nonneg_right hD hs
  have h2 : M * log (16 * X) ≤ K₂ * u ^ 4 * (log (16 * K₃) + 4 * u) :=
    mul_le_mul hM hlogX hlogX0 (by positivity)
  have h3 : K₂ * u ^ 4 * (log (16 * K₃) + 4 * u) ≤ K₂ * (log (16 * K₃) + 4) * u ^ 5 := by
    have hu4 : u ^ 4 ≤ u ^ 5 := pow_le_pow_right₀ hu (by norm_num)
    have e : K₂ * u ^ 4 * (log (16 * K₃) + 4 * u) =
        K₂ * log (16 * K₃) * u ^ 4 + 4 * K₂ * u ^ 5 := by ring
    rw [e]
    have : K₂ * log (16 * K₃) * u ^ 4 ≤ K₂ * log (16 * K₃) * u ^ 5 :=
      mul_le_mul_of_nonneg_left hu4 (mul_nonneg hK₂0 hl16)
    nlinarith
  nlinarith

/-- **Generic wrapper.** If every `3`-AP-free `A ⊆ ℤ/(2N+1)` of density `≥ 2^{-ℓ}` forces
`2N + 1 < exp(B (ℓ+1)⁶)` (`B > 0`), then `r₃(N) ≤ 12 N exp(-log 2 · (log N / B)^(1/6))`. -/
theorem rothNumberNat_le_of_card_bound {B : ℝ} (hB0 : 0 < B)
    (hcard : ∀ (N ℓ : ℕ) (A : Finset (ZMod (2 * N + 1))),
      ThreeAPFree (A : Set (ZMod (2 * N + 1))) →
      (1 / 2 : ℝ) ^ ℓ * Fintype.card (ZMod (2 * N + 1)) ≤ A.card →
      (2 * N + 1 : ℝ) < exp (B * ((ℓ : ℝ) + 1) ^ 6))
    (N : ℕ) (hN : 1 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log 2 * (log N / B) ^ (1 / 6 : ℝ))) := by
  rcases Nat.eq_zero_or_pos (rothNumberNat N) with h0 | hpos
  · rw [h0]; push_cast; positivity
  obtain ⟨A, hfree, hdens, -⟩ := Erdos142Lean.Bourgain.exists_zmod_data N
  have hM : (0 : ℝ) < 2 * N + 1 := by positivity
  have hNle : (rothNumberNat N : ℝ) ≤ N := by exact_mod_cast rothNumberNat_le N
  have hpR : (0 : ℝ) < rothNumberNat N := by exact_mod_cast hpos
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = rothNumberNat N / (2 * N + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  rw [← hδ] at hdens
  have hex : ∃ ℓ : ℕ, (1 / 2 : ℝ) ^ ℓ ≤ δ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ0 (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, hn.le⟩
  classical
  set ℓ := Nat.find hex with hℓdef
  have hℓ : (1 / 2 : ℝ) ^ ℓ ≤ δ := Nat.find_spec hex
  have hmin : δ < 2 * (1 / 2 : ℝ) ^ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | h0
    · rw [h0]
      have hδ1 : δ < 1 := by rw [hδ, div_lt_one hM]; linarith
      linarith
    · have := Nat.find_min hex (show ℓ - 1 < ℓ by omega)
      push Not at this
      have e : (1 / 2 : ℝ) ^ (ℓ - 1) = 2 * (1 / 2 : ℝ) ^ ℓ := by
        conv_rhs => rw [show ℓ = ℓ - 1 + 1 by omega, pow_succ]
        ring
      linarith
  have hd' : (1 / 2 : ℝ) ^ ℓ * Fintype.card (ZMod (2 * N + 1)) ≤ A.card :=
    le_trans (mul_le_mul_of_nonneg_right hℓ (Nat.cast_nonneg _)) hdens
  have key := hcard N ℓ A hfree hd'
  set u : ℝ := (ℓ : ℝ) + 1 with hu
  have hu1 : (1 : ℝ) ≤ u := one_le_u ℓ
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : log N < B * u ^ 6 := by
    have h1 : log (2 * N + 1) < B * u ^ 6 := by
      rw [← exp_lt_exp, exp_log hM]; exact key
    exact lt_of_le_of_lt (log_le_log (by linarith) (by linarith)) h1
  have hx0 : 0 ≤ log N / B := div_nonneg (log_nonneg hNr) hB0.le
  have hxu : log N / B < u ^ 6 := by
    rw [div_lt_iff₀ hB0]; linarith
  have hroot : (log N / B) ^ (1 / 6 : ℝ) < u := by
    have h := rpow_lt_rpow hx0 hxu (by norm_num : (0 : ℝ) < 1 / 6)
    have e : (u ^ 6) ^ (1 / 6 : ℝ) = u := by
      rw [one_div]
      exact pow_rpow_inv_natCast (by linarith) (by norm_num)
    rwa [e] at h
  have hexp : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ exp (-(log 2 * (log N / B) ^ (1 / 6 : ℝ))) := by
    rw [show (1 / 2 : ℝ) ^ (ℓ + 1) = exp (-(log 2 * (ℓ + 1))) by
      rw [one_div, inv_pow, ← exp_log (by positivity : (0 : ℝ) < 2 ^ (ℓ + 1)), ← exp_neg,
        log_pow]; push_cast; ring_nf]
    refine exp_le_exp.2 (neg_le_neg ?_)
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    exact mul_le_mul_of_nonneg_left hroot.le hl2.le
  have hr : (rothNumberNat N : ℝ) = δ * (2 * N + 1) := by rw [hδ]; field_simp
  rw [hr]
  calc δ * (2 * N + 1) ≤ 2 * (1 / 2 : ℝ) ^ ℓ * (2 * N + 1) := by
        exact mul_le_mul_of_nonneg_right hmin.le hM.le
    _ = 4 * (2 * N + 1) * (1 / 2 : ℝ) ^ (ℓ + 1) := by rw [pow_succ]; ring
    _ ≤ 12 * N * exp (-(log 2 * (log N / B) ^ (1 / 6 : ℝ))) :=
        mul_le_mul (by linarith) hexp (by positivity) (by positivity)

/-- **Ledger supply.** For every odd cyclic group and every `3`-AP-free set of density
`≥ 2^{-ℓ}`, a mixed small-step / big-jump ledger (as in `ledger_iteration`) exists whose
exchange rate is `c ≤ K u⁵` and whose terminal volume threshold is `T ≤ e^{4u}`, `u = ℓ + 1`. -/
def LedgerSupply (K : ℝ) : Prop :=
  ∀ (N ℓ : ℕ) (A : Finset (ZMod (2 * N + 1))), ThreeAPFree (A : Set (ZMod (2 * N + 1))) →
    (1 / 2 : ℝ) ^ ℓ * Fintype.card (ZMod (2 * N + 1)) ≤ A.card →
    ∃ (σ : Type) (dens vol : σ → ℝ) (Good Inv : σ → Prop) (x₀ : σ) (g Bg cs cb c T : ℝ),
      0 < g ∧ 1 < Bg ∧ 0 ≤ c ∧ c ≤ K * ((ℓ : ℝ) + 1) ^ 5 ∧ cs ≤ c * log (1 + g) ∧
      cb ≤ c * log Bg ∧ T ≤ exp (4 * ((ℓ : ℝ) + 1)) ∧ Inv x₀ ∧
      vol x₀ = Fintype.card (ZMod (2 * N + 1)) ∧ (1 / 2 : ℝ) ^ ℓ ≤ dens x₀ ∧
      (∀ x, Inv x → dens x ≤ 1) ∧ (∀ x, Inv x → 0 < vol x) ∧
      (∀ x, Inv x → ¬ Good x → vol x < T) ∧
      (∀ x, Inv x → Good x → ∃ y, Inv y ∧
        (((1 + g) * dens x ≤ dens y ∧ vol x ≤ exp cs * vol y) ∨
          (Bg * dens x ≤ dens y ∧ vol x ≤ exp cb * vol y)))

/-- A ledger with rate `c ≤ K u⁵` and threshold `T ≤ e^{4u}` gives `|G| < exp((K+4) u⁶)`. -/
theorem card_lt_of_ledgerSupply {K : ℝ} (hK : LedgerSupply K) (N ℓ : ℕ)
    (A : Finset (ZMod (2 * N + 1))) (hA : ThreeAPFree (A : Set (ZMod (2 * N + 1))))
    (hd : (1 / 2 : ℝ) ^ ℓ * Fintype.card (ZMod (2 * N + 1)) ≤ A.card) :
    (2 * N + 1 : ℝ) < exp ((K + 4) * ((ℓ : ℝ) + 1) ^ 6) := by
  obtain ⟨σ, dens, vol, Good, Inv, x₀, g, Bg, cs, cb, c, T, hg, hB, hc, hcK, hcs, hcb, hT, h0,
    hv0, hd0, hle, hvpos, hbad, hstep⟩ := hK N ℓ A hA hd
  have hα : (0 : ℝ) < (1 / 2) ^ ℓ := by positivity
  have hmain := ledger_iteration dens vol Good Inv hg hB hc hcs hcb hα x₀ h0 hv0 hd0 hle hvpos
    hbad hstep
  rw [ZMod.card] at hmain
  push_cast at hmain
  set u : ℝ := (ℓ : ℝ) + 1 with hu
  have hu1 : (1 : ℝ) ≤ u := one_le_u ℓ
  have hlogα : log (1 / (1 / 2 : ℝ) ^ ℓ) ≤ u := by
    rw [one_div_pow, one_div_one_div, log_pow]
    have := log_two_lt_d9
    have hl0 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
    nlinarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  have hlogα0 : 0 ≤ log (1 / (1 / 2 : ℝ) ^ ℓ) := by
    rw [one_div_pow, one_div_one_div, log_pow]
    exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  have hu5 : 0 ≤ u ^ 5 := by positivity
  have hK0 : 0 ≤ K := by
    by_contra h; push Not at h
    have : K * u ^ 5 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have hcl : c * log (1 / (1 / 2 : ℝ) ^ ℓ) ≤ K * u ^ 6 := by
    calc c * log (1 / (1 / 2 : ℝ) ^ ℓ) ≤ (K * u ^ 5) * u :=
          mul_le_mul hcK hlogα hlogα0 (by positivity)
      _ = K * u ^ 6 := by ring
  have hu6 : u ≤ u ^ 6 := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  calc (2 * N + 1 : ℝ) < T * exp (c * log (1 / (1 / 2 : ℝ) ^ ℓ)) := hmain
    _ ≤ exp (4 * u) * exp (K * u ^ 6) :=
        mul_le_mul hT (exp_le_exp.2 hcl) (exp_pos _).le (exp_pos _).le
    _ = exp (4 * u + K * u ^ 6) := (exp_add _ _).symm
    _ ≤ exp ((K + 4) * u ^ 6) := exp_le_exp.2 (by nlinarith)

/-- **Conditional `r₃` bound with no `log log`, from a volume ledger (F3).**
`LedgerSupply K` with `K ≥ 0` gives `r₃(N) ≤ 12 N exp(-log 2 · (log N / (K + 4))^(1/6))`. -/
theorem rothNumberNat_le_of_ledgerSupply {K : ℝ} (hK0 : 0 ≤ K) (hK : LedgerSupply K)
    (N : ℕ) (hN : 1 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log 2 * (log N / (K + 4)) ^ (1 / 6 : ℝ))) :=
  rothNumberNat_le_of_card_bound (by linarith) (card_lt_of_ledgerSupply hK) N hN

end Erdos142Lean.KelleyMeka
