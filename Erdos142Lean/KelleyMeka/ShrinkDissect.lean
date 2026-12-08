/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Polylog6
import Erdos142Lean.KelleyMeka.WidthSplit

/-!
# Where one Kelley–Meka step shrinks the old widths (`docs/BIGJUMP_GENERAL.md` §120)

The radius ratio of one `FullStep7` step is `λ = kmLamW7 r ℓ J J₀ = r/(65536 J⁴ · 12 · J₀)`.

* `kmLamW7_eq_factors`, `log_inv_kmLamW7`: `log (1/λ) = log (1/r) + 4 log J + log J₀ + log 786432`
  (the per-factor ledger).
* `kmLam6_factor_le`: at the `1/6` parameters, `1/r ≤ 1600·10¹⁶ u⁴`, `J ≤ c_J u⁵`,
  `J₀ ≤ c₀ u¹⁴`: the `u`-exponents are `4 + 4·5 + 14 = 38` (the `44` of `kmLam6_ge` absorbs
  the constants).
* `kmLam6_noChang_ge`, `kmLam6_noChang_le`: with the Chang radius moved off the old widths
  (`r = 1`), the old-width ratio still satisfies `(16384 u)^{-40} ≤ λ ≤ u^{-6}`: the regularity
  narrowings alone cost `≥ 6 log u` per step, and the Chang radius is not the `log log`.
* `card_mul_le_sum_of_ge`, `card_le_of_sum_le`: with `b_j ≥ β` on KM steps, `Σ b_j ≤ B` forces
  `#KM ≤ B/β`; so `Σ b_j = O(K)` with `β ≍ log u` is the count `#KM = O(K/log u)`.
* `ledger_potential_iteration`: the rate ledger with an extra bounded potential paying for
  costly steps: `vol₀ < T exp(c log(1/α) + B Φ₀)`.
* `LocalChangSplitAt`, `localChangSplitAt_poly`, `LocalChangSplitAt.toLocalChangAt`: Sanders'
  local Chang lemma with the radius `r` on the new frequencies only and slack `s` on the old
  ones (the F5 artifact `min s r` removed at the level of the lemma).
* `widthStepAt_mono`, `widthStepAt_of_unit_shrink`: a step that never shrinks old widths
  (`θ = 1`, the slab step type) is a `WidthStepAt` at every `C₀ ≥ 0`, `λ₀ ≤ 1`.

All results are conditional or diagnostic; none improves the unconditional exponent.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr

/-- The radius ratio of one step as a product of its four factors (`kk₇ = 12`). -/
theorem kmLamW7_eq_factors (r : ℝ) (ℓ J J₀ : ℕ) :
    kmLamW7 r ℓ J J₀ = r * (1 / (J : ℝ) ^ 4) * (1 / (J₀ : ℝ)) * (1 / 786432) := by
  unfold kmLamW7
  rw [show (kmKK7 ℓ : ℝ) = 12 by unfold kmKK7; norm_num]
  rcases eq_or_ne (J : ℝ) 0 with h | h
  · simp [h]
  rcases eq_or_ne (J₀ : ℝ) 0 with h0 | h0
  · simp [h0]
  field_simp
  ring

/-- **The per-factor shrink ledger.** `log (1/λ) = log (1/r) + 4 log J + log J₀ + log 786432`. -/
theorem log_inv_kmLamW7 {r : ℝ} (hr : 0 < r) (ℓ : ℕ) {J J₀ : ℕ} (hJ : 0 < J) (hJ₀ : 0 < J₀) :
    log (1 / kmLamW7 r ℓ J J₀) =
      log (1 / r) + 4 * log (J : ℝ) + log (J₀ : ℝ) + log 786432 := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJ0r : (0 : ℝ) < J₀ := by exact_mod_cast hJ₀
  have e : 1 / kmLamW7 r ℓ J J₀ = (1 / r) * (J : ℝ) ^ 4 * J₀ * 786432 := by
    rw [kmLamW7_eq_factors]; field_simp
  rw [e, log_mul (by positivity) (by norm_num), log_mul (by positivity) hJ0r.ne',
    log_mul (by positivity) (by positivity), log_pow]
  push_cast; ring

/-- **The `u`-exponents of the three factors** at the `1/6` parameters: `1/r ≍ u⁴`,
`J ≍ u⁵`, `J₀ ≍ u¹⁴`. -/
theorem kmLam6_factor_le (ℓ : ℕ) :
    1 / kmR6 ℓ ≤ 1600 * 10 ^ 16 * ((ℓ : ℝ) + 1) ^ 4 ∧
    (kmJ6 ℓ : ℝ) ≤ 72002 * (2001 * 10 ^ 16) * ((ℓ : ℝ) + 1) ^ 5 ∧
    (kmJ0P6 ℓ : ℝ) ≤ 4 * 37 * 57601 * (2001 * 10 ^ 16) ^ 2 * 10 ^ 16 * ((ℓ : ℝ) + 1) ^ 14 := by
  have hM := kmM7_le_u4 ℓ
  have hD := kmD7_le_u5 ℓ
  have hM0 : (0 : ℝ) ≤ kmM7 ℓ := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ kmD7 ℓ := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · unfold kmR6; rw [one_div_one_div]; nlinarith
  · calc (kmJ6 ℓ : ℝ) ≤ 72002 * kmD7 ℓ := kmJ6_le ℓ
      _ ≤ 72002 * (2001 * 10 ^ 16 * ((ℓ : ℝ) + 1) ^ 5) := by gcongr
      _ = _ := by ring
  · calc (kmJ0P6 ℓ : ℝ) ≤ 4 * 37 * 57601 * (kmD7 ℓ : ℝ) ^ 2 * kmM7 ℓ := kmJ0P6_le ℓ
      _ ≤ 4 * 37 * 57601 * (2001 * 10 ^ 16 * ((ℓ : ℝ) + 1) ^ 5) ^ 2 *
          (10 ^ 16 * ((ℓ : ℝ) + 1) ^ 4) := by gcongr
      _ = _ := by ring

/-- **Without the Chang radius, the old widths still shrink polynomially:** `λ(r = 1) ≤ u⁻⁶`.
The regularity factors `J⁴ J₀` alone cost `≥ 6 log u` per step. -/
theorem kmLam6_noChang_le (ℓ : ℕ) :
    kmLamW7 1 ℓ (kmJ6 ℓ) (kmJ0P6 ℓ) ≤ 1 / ((ℓ : ℝ) + 1) ^ 6 := by
  have hu := one_le_u ℓ
  set u : ℝ := (ℓ : ℝ) + 1 with hudef
  have hMp := kmM7_pos ℓ
  have hJn : ℓ + 1 ≤ kmJ6 ℓ := by unfold kmJ6 kmJh6 kmD7 kmIt; nlinarith
  have h17 : ℓ + 1 ≤ kmJ17 ℓ := by unfold kmJ17 kmD7 kmIt; nlinarith
  have h26 : ℓ + 1 ≤ kmJ26 ℓ := by unfold kmJ26 kmD7 kmIt; nlinarith
  have hJ : u ≤ kmJ6 ℓ := by rw [hudef]; exact_mod_cast hJn
  have hJ17 : u ≤ kmJ17 ℓ := by rw [hudef]; exact_mod_cast h17
  have hJ26 : u ≤ kmJ26 ℓ := by rw [hudef]; exact_mod_cast h26
  have hM : (1 : ℝ) ≤ kmM7 ℓ := by exact_mod_cast kmM7_pos ℓ
  have hJ0 : u ^ 2 ≤ kmJ0P6 ℓ := by
    unfold kmJ0P6; push_cast
    have h1 : u * u ≤ (kmJ17 ℓ : ℝ) * kmJ26 ℓ := mul_le_mul hJ17 hJ26 (by linarith) (by linarith)
    nlinarith
  rw [kmLamW7_eq_factors]
  have hu0 : 0 < u := by linarith
  have h4 : u ^ 4 ≤ (kmJ6 ℓ : ℝ) ^ 4 := pow_le_pow_left₀ hu0.le hJ 4
  have hden : u ^ 6 ≤ (kmJ6 ℓ : ℝ) ^ 4 * kmJ0P6 ℓ := by
    rw [show u ^ 6 = u ^ 4 * u ^ 2 by ring]
    exact mul_le_mul h4 hJ0 (by positivity) (by positivity)
  have hpos : 0 < (kmJ6 ℓ : ℝ) ^ 4 * kmJ0P6 ℓ := lt_of_lt_of_le (by positivity) hden
  have e1 : 1 * (1 / (kmJ6 ℓ : ℝ) ^ 4) * (1 / (kmJ0P6 ℓ : ℝ)) * (1 / 786432) =
      1 / ((kmJ6 ℓ : ℝ) ^ 4 * kmJ0P6 ℓ * 786432) := by field_simp
  rw [e1]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- **The regularity part of the ratio, in the absorbed form:** `λ(r = 1) ≥ (16384 u)^{-40}`
(true `u`-exponent `34 = 4·5 + 14`). -/
theorem kmLam6_noChang_ge (ℓ : ℕ) :
    (1 / (16384 * ((ℓ : ℝ) + 1))) ^ 40 ≤ kmLamW7 1 ℓ (kmJ6 ℓ) (kmJ0P6 ℓ) := by
  have hu := one_le_u ℓ
  set u : ℝ := (ℓ : ℝ) + 1 with hudef
  obtain ⟨-, hJ, hJ0⟩ := kmLam6_factor_le ℓ
  have hJp : (0 : ℝ) < kmJ6 ℓ := by exact_mod_cast kmJ6_pos ℓ
  have hJ0p : (0 : ℝ) < kmJ0P6 ℓ := by exact_mod_cast kmJ0P6_pos ℓ
  rw [kmLamW7_eq_factors]
  set X : ℝ := 72002 * (2001 * 10 ^ 16) * u ^ 5
  set Y : ℝ := 4 * 37 * 57601 * (2001 * 10 ^ 16) ^ 2 * 10 ^ 16 * u ^ 14
  have hden : (kmJ6 ℓ : ℝ) ^ 4 * kmJ0P6 ℓ * 786432 ≤ X ^ 4 * Y * 786432 := by gcongr
  have hpoly : X ^ 4 * Y * 786432 ≤ (16384 * u) ^ 40 := by
    have e : X ^ 4 * Y * 786432 =
        ((72002 * (2001 * 10 ^ 16)) ^ 4 * (4 * 37 * 57601 * (2001 * 10 ^ 16) ^ 2 * 10 ^ 16) *
          786432) * u ^ 34 := by ring
    rw [e, show (16384 * u) ^ 40 = 16384 ^ 40 * u ^ 40 by ring]
    have hc : ((72002 * (2001 * 10 ^ 16)) ^ 4 * (4 * 37 * 57601 * (2001 * 10 ^ 16) ^ 2 * 10 ^ 16) *
        786432 : ℝ) ≤ 16384 ^ 40 := by norm_num
    have hu34 : u ^ 34 ≤ u ^ 40 := pow_le_pow_right₀ hu (by norm_num)
    calc _ ≤ (16384 : ℝ) ^ 40 * u ^ 34 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hu34 (by positivity)
  have e1 : 1 * (1 / (kmJ6 ℓ : ℝ) ^ 4) * (1 / (kmJ0P6 ℓ : ℝ)) * (1 / 786432) =
      1 / ((kmJ6 ℓ : ℝ) ^ 4 * kmJ0P6 ℓ * 786432) := by field_simp
  rw [e1, div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) (hden.trans hpoly)

/-- With `b_j ≥ β` on the KM steps, `#KM · β ≤ Σ_{KM} b_j`. -/
theorem card_mul_le_sum_of_ge {ι : Type*} (S : Finset ι) (b : ι → ℝ) {β : ℝ}
    (hb : ∀ j ∈ S, β ≤ b j) : (S.card : ℝ) * β ≤ ∑ j ∈ S, b j := by
  have := Finset.card_nsmul_le_sum S b β hb
  rwa [nsmul_eq_mul] at this

/-- **`Σ b_j = O(K)` is a count of KM steps.** If every KM step has `b_j ≥ β > 0` and
`Σ_{KM} b_j ≤ B`, then `#KM ≤ B/β`. -/
theorem card_le_of_sum_le {ι : Type*} (S : Finset ι) (b : ι → ℝ) {β B : ℝ} (hβ : 0 < β)
    (hb : ∀ j ∈ S, β ≤ b j) (hB : ∑ j ∈ S, b j ≤ B) : (S.card : ℝ) ≤ B / β := by
  rw [le_div_iff₀ hβ]; exact (card_mul_le_sum_of_ge S b hb).trans hB

/-- **Rate ledger with a potential.** As `ledger_rate_iteration`, but a step may also pay
volume `exp(B (Φ x − Φ y))` from a potential `0 ≤ Φ ≤ Φ₀` (e.g. a budget of costly KM steps). -/
theorem ledger_potential_iteration {σ : Type*} (dens vol Φ : σ → ℝ) (Good Inv : σ → Prop)
    {g c B Φ₀ α T Ncard : ℝ} (hg : 0 < g) (hc : 0 ≤ c) (hB : 0 ≤ B) (hα : 0 < α)
    (x₀ : σ) (h0 : Inv x₀) (hvol0 : vol x₀ = Ncard) (hd0 : α ≤ dens x₀) (hΦ0 : Φ x₀ ≤ Φ₀)
    (hΦ : ∀ x, Inv x → 0 ≤ Φ x)
    (hle : ∀ x, Inv x → dens x ≤ 1) (hvpos : ∀ x, Inv x → 0 < vol x)
    (hbad : ∀ x, Inv x → ¬ Good x → vol x < T)
    (hstep : ∀ x, Inv x → Good x → ∃ y, Inv y ∧ (1 + g) * dens x ≤ dens y ∧
      vol x ≤ exp (c * log (dens y / dens x) + B * (Φ x - Φ y)) * vol y) :
    Ncard < T * exp (c * log (1 / α) + B * Φ₀) := by
  set d₀ := dens x₀ with hd₀
  have hd00 : 0 < d₀ := hα.trans_le hd0
  let Inv' : ℕ → σ → Prop := fun _ x =>
    Inv x ∧ d₀ ≤ dens x ∧ vol x₀ ≤ exp (c * log (dens x / d₀) + B * (Φ x₀ - Φ x)) * vol x
  have h0' : Inv' 0 x₀ := ⟨h0, le_rfl, by
    rw [div_self hd00.ne', log_one, mul_zero, sub_self, mul_zero, add_zero, exp_zero, one_mul]⟩
  have hstep' : ∀ k x, Inv' k x → Good x → ∃ y, Inv' (k + 1) y ∧ (1 + g) * dens x ≤ dens y := by
    rintro k x ⟨hx, hdx, hvx⟩ hgx
    have hdx0 : 0 < dens x := hd00.trans_le hdx
    obtain ⟨y, hy, hdy, hvy⟩ := hstep x hx hgx
    have hle1 : dens x ≤ (1 + g) * dens x := le_mul_of_one_le_left hdx0.le (by linarith)
    have hdy0 : 0 < dens y := hdx0.trans_le (hle1.trans hdy)
    refine ⟨y, ⟨hy, hdx.trans (hle1.trans hdy), ?_⟩, hdy⟩
    have hlog : log (dens x / d₀) + log (dens y / dens x) = log (dens y / d₀) := by
      rw [← log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    calc vol x₀ ≤ exp (c * log (dens x / d₀) + B * (Φ x₀ - Φ x)) * vol x := hvx
      _ ≤ exp (c * log (dens x / d₀) + B * (Φ x₀ - Φ x)) *
          (exp (c * log (dens y / dens x) + B * (Φ x - Φ y)) * vol y) :=
          mul_le_mul_of_nonneg_left hvy (exp_pos _).le
      _ = exp (c * (log (dens x / d₀) + log (dens y / dens x)) + B * (Φ x₀ - Φ y)) * vol y := by
          rw [← mul_assoc, ← exp_add]; congr 2; ring
      _ = exp (c * log (dens y / d₀) + B * (Φ x₀ - Φ y)) * vol y := by rw [hlog]
  obtain ⟨k, x, ⟨hx, hdx, hvx⟩, hgx, -⟩ := density_iteration Inv' dens Good hg hα
    (fun _ x h => hle x h.1) x₀ h0' hd0 hstep'
  have hT := hbad x hx hgx
  have hdx0 : 0 < dens x := hd00.trans_le hdx
  have hratio : dens x / d₀ ≤ 1 / α := by
    rw [div_le_div_iff₀ hd00 hα]; nlinarith [hle x hx]
  have hE : exp (c * log (dens x / d₀) + B * (Φ x₀ - Φ x)) ≤ exp (c * log (1 / α) + B * Φ₀) := by
    apply exp_le_exp.2
    have h1 : c * log (dens x / d₀) ≤ c * log (1 / α) :=
      mul_le_mul_of_nonneg_left (log_le_log (by positivity) hratio) hc
    have h2 : B * (Φ x₀ - Φ x) ≤ B * Φ₀ := mul_le_mul_of_nonneg_left (by linarith [hΦ x hx]) hB
    linarith
  rw [← hvol0]
  calc vol x₀ ≤ exp (c * log (dens x / d₀) + B * (Φ x₀ - Φ x)) * vol x := hvx
    _ ≤ exp (c * log (1 / α) + B * Φ₀) * vol x := mul_le_mul_of_nonneg_right hE (hvpos x hx).le
    _ < exp (c * log (1 / α) + B * Φ₀) * T := mul_lt_mul_of_pos_left hT (exp_pos _)
    _ = T * exp (c * log (1 / α) + B * Φ₀) := by ring

section Slab

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The paid constraint is monotone: for `0 ≤ a ≤ a'`, `0 ≤ λ₀' ≤ λ₀`, `0 ≤ C₀ ≤ C₀'`,
`λ₀' (a/a')^{C₀'} ≤ λ₀ (a/a')^{C₀}`. -/
theorem paid_mono {a a' lam₀ lam₀' C₀ C₀' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a')
    (hl : 0 ≤ lam₀') (hlam : lam₀' ≤ lam₀) (hC0 : 0 ≤ C₀) (hC : C₀ ≤ C₀') :
    lam₀' * (a / a') ^ C₀' ≤ lam₀ * (a / a') ^ C₀ := by
  have ha' : 0 ≤ a' := ha.trans haa
  have hq0 : 0 ≤ a / a' := div_nonneg ha ha'
  have hq1 : a / a' ≤ 1 := div_le_one_of_le₀ haa ha'
  have hp : (a / a') ^ C₀' ≤ (a / a') ^ C₀ := rpow_le_rpow_of_exponent_ge' hq0 hq1 hC0 hC
  have hq : 0 ≤ (a / a') ^ C₀ := rpow_nonneg hq0 _
  calc lam₀' * (a / a') ^ C₀' ≤ lam₀' * (a / a') ^ C₀ := mul_le_mul_of_nonneg_left hp hl
    _ ≤ lam₀ * (a / a') ^ C₀ := mul_le_mul_of_nonneg_right hlam hq

/-- `WidthStepAt` is monotone: smaller gain, more new frequencies, smaller minimal width,
smaller `λ₀`, larger `C₀` are all weaker. -/
theorem widthStepAt_mono {α g g' C₀ C₀' lam₀ lam₀' M M' δmin δmin' D T : ℝ}
    (H : WidthStepAt G α g C₀ lam₀ M δmin D T) (hg : g' ≤ g) (hM : M ≤ M')
    (hδ : δmin' ≤ δmin) (hl : 0 ≤ lam₀') (hlam : lam₀' ≤ lam₀) (hC0 : 0 ≤ C₀) (hC : C₀ ≤ C₀')
    (hg0 : 0 ≤ g') :
    WidthStepAt G α g' C₀' lam₀' M' δmin' D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨Λ, δ, θ, A', y, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H Γ ρ A x hρ hA hfree hd hΓ hT
  have ha : 0 ≤ (A.card : ℝ) / (bohrW Γ ρ).card := by positivity
  refine ⟨Λ, δ, θ, A', y, h1, h2.trans hM, fun χ hχ => ⟨hδ.trans (h3 χ hχ).1, (h3 χ hχ).2⟩,
    h4, h5, h6, h7, (mul_le_mul_of_nonneg_right (by linarith) ha).trans h8, ?_⟩
  have haa := (le_mul_of_one_le_left ha (by linarith)).trans h8
  exact (paid_mono ha haa hl hlam hC0 hC).trans h9

/-- **The slab step type.** A step that never shrinks the old widths (`θ_KM = 1`, so `θ = 1`)
is a `WidthStepAt` at every `C₀ ≥ 0` and `0 ≤ λ₀ ≤ 1`: its shrink is always paid. -/
theorem widthStepAt_of_unit_shrink {α g C₀ lam₀ M δmin D T : ℝ}
    (H : KMStepPolyAt G α g 1 M δmin D T) (hg : 0 ≤ g) (hC0 : 0 ≤ C₀) (hl : 0 ≤ lam₀)
    (hl1 : lam₀ ≤ 1) : WidthStepAt G α g C₀ lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨Λ, δ, θ, A', y, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H Γ ρ A x hρ hA hfree hd hΓ hT
  have ha : 0 ≤ (A.card : ℝ) / (bohrW Γ ρ).card := by positivity
  refine ⟨Λ, δ, θ, A', y, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  have haa := (le_mul_of_one_le_left ha (by linarith)).trans h8
  have hθ : θ = 1 := le_antisymm h5 h9
  have := paid_mono ha haa hl hl1 hC0 le_rfl
  have h0 : 1 * (((A.card : ℝ) / (bohrW Γ ρ).card) /
      ((A'.card : ℝ) / (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card)) ^ C₀ ≤ 1 := by
    rw [one_mul]
    exact rpow_le_one (div_nonneg ha (ha.trans haa)) (div_le_one_of_le₀ haa (ha.trans haa)) hC0
  exact (this.trans h0).trans hθ.ge

end Slab

section ChangSplit

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **The local Chang property with split widths:** old frequencies `Γ₀` at width `s`, new
frequencies `Λ` at width `r` (instead of `min s r` on both, `LocalInvariance:53`). -/
def LocalChangSplitAt (Γ₀ : Finset (AddChar G ℂ)) (ρ s r ε w : ℝ) (M : ℕ) : Prop :=
  ∀ X : Finset G, X.Nonempty → X ⊆ bohr Γ₀ ρ →
    2 * log (2 * (bohr Γ₀ ρ).card / X.card) < ε ^ 2 * M →
    ∀ Γ : Finset (AddChar G ℂ), (∀ γ ∈ Γ, ε * X.card ≤ ‖∑ x ∈ X, γ x‖) →
      ∃ Λ ⊆ Γ, Λ.card < M ∧ ∀ y ∈ bohr Γ₀ s, y ∈ bohr Λ r → y ∈ bohr Γ (w + Λ.card * r)

/-- The split form implies the `min s r` form. -/
theorem LocalChangSplitAt.toLocalChangAt [DecidableEq (AddChar G ℂ)]
    {Γ₀ : Finset (AddChar G ℂ)} {ρ s r ε w : ℝ} {M : ℕ}
    (h : LocalChangSplitAt Γ₀ ρ s r ε w M) : LocalChangAt Γ₀ ρ s r ε w M := by
  intro X hX hXS hM Γ hΓ
  obtain ⟨Λ, hΛ, hc, hsub⟩ := h X hX hXS hM Γ hΓ
  refine ⟨Λ, hΛ, hc, fun y hy => ?_⟩
  have hy' := mem_bohr.1 hy
  exact hsub y (mem_bohr.2 fun χ hχ => (hy' χ (mem_union_left _ hχ)).trans (min_le_left _ _))
    (mem_bohr.2 fun χ hχ => (hy' χ (mem_union_right _ hχ)).trans (min_le_right _ _))

/-- **Sanders' local Chang lemma with split widths** (width `4κ`): the old widths need only the
regularity slack `s`, and the Chang radius `r` sits on the new frequencies alone. -/
theorem localChangSplitAt_poly (Γ₀ : Finset (AddChar G ℂ))
    {ρ ρ₂ s κ ε η r : ℝ} (hρ₂ : 0 ≤ ρ₂) (hs : 0 ≤ s) (hr : 0 ≤ r) (L : ℕ)
    (hreg₁ : ((bohr Γ₀ (ρ + L * ρ₂)).card : ℝ) ≤ 5 / 4 * (bohr Γ₀ ρ).card)
    (hreg₂ : ((bohr Γ₀ (ρ₂ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ₂).card)
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hL : (1 / 2 : ℝ) ^ L ≤ η) (M : ℕ)
    (hηM : η * exp (ε * M) ≤ 1) :
    LocalChangSplitAt Γ₀ ρ s r ε (4 * κ) M := by
  intro X hX hXS hM Γ hΓ
  obtain ⟨Λ, hΛΓ, hΛM, h⟩ := local_chang_bohr_poly X Γ₀ hρ₂ hs hr hX hXS L hreg₁ hreg₂ hε hη0
    hη1 hL M hM hηM Γ hΓ
  exact ⟨Λ, hΛΓ, hΛM, fun y hy hy2 => mem_bohr.2 fun γ hγ => h y hy hy2 γ hγ⟩

end ChangSplit

end Erdos142Lean.KelleyMeka
