/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Ledger
import Erdos142Lean.Bohr.WidthVector

/-!
# Width-vector ledger (`docs/BIGJUMP_GENERAL.md` §65)

The ledger of `Ledger.lean`, now with a cost proportional to the *actual* log-gain, and an
instantiation on width-vector Bohr sets.

* `ledger_rate_iteration`: steps with gain `≥ 1 + g` and volume loss `≤ (gain)^c` end with
  `vol₀ < T · exp(c log(1/α))`.
* `LedgerRateSupply K` and `rothNumberNat_le_of_ledgerRateSupply` (no `log log`);
  `ledgerRateSupply_of_ledgerSupply`: the two-type ledger of `Ledger.lean` is a special case.
* `card_le_of_widthStep`: the volume cost of passing from `B_Γ(ρ)` to
  `B_{Γ ∪ Λ}(θρ ∧ δ)` is `≤ 81^{|Γ| k} ∏_{Λ}(11/δ)²` when `2^{-k} ≤ θ/2`.
* `WidthStepAt` (**the one named hypothesis**): a Kelley–Meka-type step on width-vector Bohr
  sets with a *paid* shrink `θ ≥ λ₀ (α/α′)^{C₀}`, at most `M` new frequencies of width `≥ δ_min`,
  and gain `≥ 1 + g`, whenever the Bohr set has size `≥ T`.
* `card_lt_of_widthStepAt`: `WidthStepAt ⟹ |G| < T exp(c log(1/α))` with an explicit `c`.
* `WidthKMStep`, `ledgerRateSupply_of_widthKMStep`, `rothNumberNat_le_of_widthKMStep`:
  `WidthKMStep ⟹ LedgerRateSupply K ⟹ r₃(N) ≤ 12N exp(-log 2 (log N/(K+4))^{1/6})`.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr

/-- **Rate ledger.** Each good state steps with gain `≥ 1 + g` and volume loss at most
`(dens′/dens)^c`. -/
theorem ledger_rate_iteration {σ : Type*} (dens vol : σ → ℝ) (Good Inv : σ → Prop)
    {g c α T Ncard : ℝ} (hg : 0 < g) (hc : 0 ≤ c) (hα : 0 < α)
    (x₀ : σ) (h0 : Inv x₀) (hvol0 : vol x₀ = Ncard) (hd0 : α ≤ dens x₀)
    (hle : ∀ x, Inv x → dens x ≤ 1) (hvpos : ∀ x, Inv x → 0 < vol x)
    (hbad : ∀ x, Inv x → ¬ Good x → vol x < T)
    (hstep : ∀ x, Inv x → Good x → ∃ y, Inv y ∧ (1 + g) * dens x ≤ dens y ∧
      vol x ≤ exp (c * log (dens y / dens x)) * vol y) :
    Ncard < T * exp (c * log (1 / α)) := by
  set d₀ := dens x₀ with hd₀
  have hd00 : 0 < d₀ := hα.trans_le hd0
  let Inv' : ℕ → σ → Prop := fun _ x =>
    Inv x ∧ d₀ ≤ dens x ∧ vol x₀ ≤ exp (c * log (dens x / d₀)) * vol x
  have h0' : Inv' 0 x₀ := ⟨h0, le_rfl, by rw [div_self hd00.ne', log_one, mul_zero, exp_zero,
    one_mul]⟩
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
    calc vol x₀ ≤ exp (c * log (dens x / d₀)) * vol x := hvx
      _ ≤ exp (c * log (dens x / d₀)) * (exp (c * log (dens y / dens x)) * vol y) :=
          mul_le_mul_of_nonneg_left hvy (exp_pos _).le
      _ = exp (c * (log (dens x / d₀) + log (dens y / dens x))) * vol y := by
          rw [mul_add, exp_add]; ring
      _ = exp (c * log (dens y / d₀)) * vol y := by rw [hlog]
  obtain ⟨k, x, ⟨hx, hdx, hvx⟩, hgx, -⟩ := density_iteration Inv' dens Good hg hα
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

/-- **Rate-ledger supply.** As `LedgerSupply`, but each step may have any gain `≥ 1 + g` and
pays volume `(gain)^c`, `c ≤ K u⁵`. -/
def LedgerRateSupply (K : ℝ) : Prop :=
  ∀ (N ℓ : ℕ) (A : Finset (ZMod (2 * N + 1))), ThreeAPFree (A : Set (ZMod (2 * N + 1))) →
    (1 / 2 : ℝ) ^ ℓ * Fintype.card (ZMod (2 * N + 1)) ≤ A.card →
    ∃ (σ : Type) (dens vol : σ → ℝ) (Good Inv : σ → Prop) (x₀ : σ) (g c T : ℝ),
      0 < g ∧ 0 ≤ c ∧ c ≤ K * ((ℓ : ℝ) + 1) ^ 5 ∧ T ≤ exp (4 * ((ℓ : ℝ) + 1)) ∧ Inv x₀ ∧
      vol x₀ = Fintype.card (ZMod (2 * N + 1)) ∧ (1 / 2 : ℝ) ^ ℓ ≤ dens x₀ ∧
      (∀ x, Inv x → dens x ≤ 1) ∧ (∀ x, Inv x → 0 < vol x) ∧
      (∀ x, Inv x → ¬ Good x → vol x < T) ∧
      (∀ x, Inv x → Good x → ∃ y, Inv y ∧ (1 + g) * dens x ≤ dens y ∧
        vol x ≤ exp (c * log (dens y / dens x)) * vol y)

/-- Final arithmetic shared by the ledgers: `T ≤ e^{4u}`, `c ≤ K u⁵`, `α = 2^{-ℓ}`. -/
theorem exp_bound_of_rate {K c T : ℝ} (ℓ : ℕ) (hc : 0 ≤ c)
    (hcK : c ≤ K * ((ℓ : ℝ) + 1) ^ 5) (hT : T ≤ exp (4 * ((ℓ : ℝ) + 1))) :
    T * exp (c * log (1 / (1 / 2 : ℝ) ^ ℓ)) ≤ exp ((K + 4) * ((ℓ : ℝ) + 1) ^ 6) := by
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
  calc T * exp (c * log (1 / (1 / 2 : ℝ) ^ ℓ)) ≤ exp (4 * u) * exp (K * u ^ 6) :=
        mul_le_mul hT (exp_le_exp.2 hcl) (exp_pos _).le (exp_pos _).le
    _ = exp (4 * u + K * u ^ 6) := (exp_add _ _).symm
    _ ≤ exp ((K + 4) * u ^ 6) := exp_le_exp.2 (by nlinarith)

theorem card_lt_of_ledgerRateSupply {K : ℝ} (hK : LedgerRateSupply K) (N ℓ : ℕ)
    (A : Finset (ZMod (2 * N + 1))) (hA : ThreeAPFree (A : Set (ZMod (2 * N + 1))))
    (hd : (1 / 2 : ℝ) ^ ℓ * Fintype.card (ZMod (2 * N + 1)) ≤ A.card) :
    (2 * N + 1 : ℝ) < exp ((K + 4) * ((ℓ : ℝ) + 1) ^ 6) := by
  obtain ⟨σ, dens, vol, Good, Inv, x₀, g, c, T, hg, hc, hcK, hT, h0, hv0, hd0, hle, hvpos, hbad,
    hstep⟩ := hK N ℓ A hA hd
  have hmain := ledger_rate_iteration dens vol Good Inv hg hc (by positivity) x₀ h0 hv0 hd0 hle
    hvpos hbad hstep
  rw [ZMod.card] at hmain
  push_cast at hmain
  exact hmain.trans_le (exp_bound_of_rate ℓ hc hcK hT)

/-- **Conditional `r₃` bound with no `log log`, from a rate ledger.** -/
theorem rothNumberNat_le_of_ledgerRateSupply {K : ℝ} (hK0 : 0 ≤ K) (hK : LedgerRateSupply K)
    (N : ℕ) (hN : 1 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 12 * N * exp (-(log 2 * (log N / (K + 4)) ^ (1 / 6 : ℝ))) :=
  rothNumberNat_le_of_card_bound (by linarith) (card_lt_of_ledgerRateSupply hK) N hN

/-- The two-type ledger of `Ledger.lean` is a rate ledger. -/
theorem ledgerRateSupply_of_ledgerSupply {K : ℝ} (hK : LedgerSupply K) : LedgerRateSupply K := by
  intro N ℓ A hA hd
  obtain ⟨σ, dens, vol, Good, Inv, x₀, g, Bg, cs, cb, c, T, hg, hB, hc, hcK, hcs, hcb, hT, h0,
    hv0, hd0, hle, hvpos, hbad, hstep⟩ := hK N ℓ A hA hd
  -- a step of either type has gain `≥ 1 + g'`, `g' = min g (Bg - 1)`; keep only states with
  -- positive density
  refine ⟨σ, dens, vol, Good, fun x => Inv x ∧ 0 < dens x, x₀, min g (Bg - 1), c, T,
    lt_min hg (by linarith), hc, hcK, hT,
    ⟨h0, (by positivity : (0 : ℝ) < (1 / 2) ^ ℓ).trans_le hd0⟩,
    hv0, hd0, fun x h => hle x h.1, fun x h => hvpos x h.1, fun x h => hbad x h.1, ?_⟩
  rintro x ⟨hx, hdx⟩ hgx
  obtain ⟨y, hy, hcase⟩ := hstep x hx hgx
  have key : ∀ (G cst : ℝ), 1 < G → 1 + min g (Bg - 1) ≤ G → cst ≤ c * log G →
      G * dens x ≤ dens y →
      vol x ≤ exp cst * vol y →
      (Inv y ∧ 0 < dens y) ∧ (1 + min g (Bg - 1)) * dens x ≤ dens y ∧
        vol x ≤ exp (c * log (dens y / dens x)) * vol y := by
    intro G cst hG hmin hcst hdy hvy
    have hle1 : dens x ≤ G * dens x := le_mul_of_one_le_left hdx.le hG.le
    have hdy0 : 0 < dens y := hdx.trans_le (hle1.trans hdy)
    have hGle : G ≤ dens y / dens x := by rw [le_div_iff₀ hdx]; linarith
    refine ⟨⟨hy, hdy0⟩, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hmin hdx.le).trans hdy
    · refine hvy.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (hvpos y hy).le)
      exact hcst.trans (mul_le_mul_of_nonneg_left (log_le_log (by linarith) hGle) hc)
  rcases hcase with ⟨hdy, hvy⟩ | ⟨hdy, hvy⟩
  · obtain ⟨a, b, d⟩ :=
      key (1 + g) cs (by linarith) (by linarith [min_le_left g (Bg - 1)]) hcs hdy hvy
    exact ⟨y, a, b, d⟩
  · obtain ⟨a, b, d⟩ := key Bg cb hB (by linarith [min_le_right g (Bg - 1)]) hcb hdy hvy
    exact ⟨y, a, b, d⟩

section Width

universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]

open Classical in
/-- New widths: old frequencies shrunk by `θ`, new frequencies at `δ`. -/
noncomputable def widthsW (Γ : Finset (AddChar G ℂ)) (ρ δ : AddChar G ℂ → ℝ) (θ : ℝ) :
    AddChar G ℂ → ℝ :=
  fun γ => if γ ∈ Γ then θ * ρ γ else δ γ

open Classical in
/-- **Volume cost of one width-vector step.** If `2^{-k} ≤ θ/2`, then
`|B_Γ(ρ)| ≤ 81^{|Γ| k} ∏_{χ ∈ Λ} (11/δ χ)² · |B_{Γ∪Λ}(θρ ∧ δ)|`. -/
theorem card_le_of_widthStep (Γ Λ : Finset (AddChar G ℂ)) (ρ δ : AddChar G ℂ → ℝ) {θ : ℝ}
    {k : ℕ} (hρ : ∀ γ ∈ Γ, 0 < ρ γ) (hδ : ∀ χ ∈ Λ, 0 < δ χ) (hδ1 : ∀ χ ∈ Λ, δ χ ≤ 1)
    (hk : (1 / 2 : ℝ) ^ k ≤ θ / 2) :
    ((bohrW Γ ρ).card : ℝ) ≤
      (81 : ℝ) ^ (Γ.card * k) * (∏ χ ∈ Λ, (11 / δ χ) ^ 2) *
        (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card := by
  have h1 : ((bohrW Γ ρ).card : ℝ) ≤
      (81 : ℝ) ^ (Γ.card * k) * (bohrW Γ (fun γ => θ / 2 * ρ γ)).card := by
    exact_mod_cast card_bohrW_le_of_shrink Γ hρ hk
  have h2 := card_bohrW_inter_ge Γ Λ (ρ := fun γ => θ * ρ γ) hδ hδ1
  have e : (fun γ => θ * ρ γ / 2) = fun γ => θ / 2 * ρ γ := by funext γ; ring
  rw [e] at h2
  have hsub : bohrW Γ (fun γ => θ * ρ γ) ∩ bohrW Λ δ ⊆ bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ) := by
    intro z hz
    rw [Finset.mem_inter, mem_bohrW, mem_bohrW] at hz
    rw [mem_bohrW]
    intro γ hγ
    unfold widthsW
    by_cases hγΓ : γ ∈ Γ
    · rw [if_pos hγΓ]; exact hz.1 γ hγΓ
    · rw [if_neg hγΓ]
      exact hz.2 γ ((Finset.mem_union.mp hγ).resolve_left hγΓ)
  have h3 : ((bohrW Γ (fun γ => θ * ρ γ) ∩ bohrW Λ δ).card : ℝ) ≤
      (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card := by exact_mod_cast Finset.card_le_card hsub
  have hP : (∏ χ ∈ Λ, (11 / δ χ) ^ 2) * (∏ χ ∈ Λ, (δ χ / 11) ^ 2) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun χ hχ => ?_
    have := (hδ χ hχ).ne'
    rw [← mul_pow, show 11 / δ χ * (δ χ / 11) = 1 by field_simp, one_pow]
  have hP0 : 0 ≤ ∏ χ ∈ Λ, (11 / δ χ) ^ 2 := Finset.prod_nonneg fun χ _ => by positivity
  have h4 : ((bohrW Γ (fun γ => θ / 2 * ρ γ)).card : ℝ) ≤
      (∏ χ ∈ Λ, (11 / δ χ) ^ 2) * (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card := by
    calc ((bohrW Γ (fun γ => θ / 2 * ρ γ)).card : ℝ)
        = (∏ χ ∈ Λ, (11 / δ χ) ^ 2) * ((∏ χ ∈ Λ, (δ χ / 11) ^ 2) *
            (bohrW Γ (fun γ => θ / 2 * ρ γ)).card) := by rw [← mul_assoc, hP, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h3) hP0
  calc ((bohrW Γ ρ).card : ℝ) ≤ (81 : ℝ) ^ (Γ.card * k) * (bohrW Γ (fun γ => θ / 2 * ρ γ)).card :=
        h1
    _ ≤ (81 : ℝ) ^ (Γ.card * k) * ((∏ χ ∈ Λ, (11 / δ χ) ^ 2) *
          (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

open Classical in
/-- **The named hypothesis: a Kelley–Meka step with paid shrink on width-vector Bohr sets.**
For every `3`-AP-free `A` in a translate of `B = B_Γ(ρ)` (widths in `(0,1]`) of relative density
`≥ α`, with `|Γ| ≤ D` and `|B| ≥ T`, there are `≤ M` new frequencies `Λ` (disjoint from `Γ`) of
widths in `[δ_min, 1]`, a shrink `θ ∈ (0,1]`, and a `3`-AP-free `A′` in a translate of
`B′ = B_{Γ∪Λ}(θρ ∧ δ)` with density `α′ ≥ (1+g) α` and **paid shrink** `θ ≥ λ₀ (α/α′)^{C₀}`.
This bundles the KM step itself, the (BH‴) exclusion and F5/F6 (`docs/BIGJUMP_GENERAL.md` §65).
-/
def WidthStepAt (G : Type*) [AddCommGroup G] [Fintype G] (α g C₀ lam₀ M δmin D T : ℝ) :
    Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : AddChar G ℂ → ℝ) (A : Finset G) (x : G),
    (∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 1) → A ⊆ (bohrW Γ ρ).image (x + ·) →
    ThreeAPFree (A : Set G) → α * (bohrW Γ ρ).card ≤ A.card → (Γ.card : ℝ) ≤ D →
    T ≤ (bohrW Γ ρ).card →
    ∃ (Λ : Finset (AddChar G ℂ)) (δ : AddChar G ℂ → ℝ) (θ : ℝ) (A' : Finset G) (y : G),
      Disjoint Γ Λ ∧ (Λ.card : ℝ) ≤ M ∧ (∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) ∧ 0 < θ ∧ θ ≤ 1 ∧
      A' ⊆ (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).image (y + ·) ∧ ThreeAPFree (A' : Set G) ∧
      (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) ≤
        (A'.card : ℝ) / (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card ∧
      lam₀ * (((A.card : ℝ) / (bohrW Γ ρ).card) /
        ((A'.card : ℝ) / (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card)) ^ C₀ ≤ θ

/-- The exchange rate of the width-vector ledger. -/
noncomputable def widthRate (D M g C₀ lam₀ δmin : ℝ) : ℝ :=
  (D * log 81 * (2 + log (1 / lam₀) / log 2) + 2 * M * log (11 / δmin)) / log (1 + g) +
    D * log 81 * C₀ / log 2

/-- The arithmetic of one step: the volume exponent is at most `widthRate · log(α′/α)`. -/
theorem width_cost_le {nΓ nΛ k D M g C₀ lam₀ δmin θ E : ℝ} (hΓ : 0 ≤ nΓ) (hΓD : nΓ ≤ D)
    (hΛ0 : 0 ≤ nΛ) (hΛ : nΛ ≤ M) (hk : k ≤ log (2 / θ) / log 2 + 1)
    (hθ : log (2 / θ) ≤ log 2 + log (1 / lam₀) + C₀ * E) (hE : log (1 + g) ≤ E) (hg : 0 < g)
    (hlam : 0 < lam₀) (hlam1 : lam₀ ≤ 1) (hC₀ : 0 ≤ C₀) (hδ : 0 < δmin) (hδ1 : δmin ≤ 1) :
    nΓ * k * log 81 + 2 * nΛ * log (11 / δmin) ≤ widthRate D M g C₀ lam₀ δmin * E := by
  have l2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have l81 : 0 < log (81 : ℝ) := log_pos (by norm_num)
  have hL : 0 < log (1 + g) := log_pos (by linarith)
  have ha : 0 ≤ log (1 / lam₀) := log_nonneg (by rw [le_div_iff₀ hlam]; linarith)
  have hb : 0 ≤ log (11 / δmin) := log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hE0 : 0 < E := hL.trans_le hE
  set a := log (1 / lam₀)
  set b := log (11 / δmin)
  set L := log (1 + g)
  have hk' : k ≤ 2 + a / log 2 + C₀ * E / log 2 := by
    have : log (2 / θ) / log 2 ≤ (log 2 + a + C₀ * E) / log 2 :=
      div_le_div_of_nonneg_right hθ l2.le
    have e : (log 2 + a + C₀ * E) / log 2 = 1 + a / log 2 + C₀ * E / log 2 := by
      field_simp
    linarith
  have hpos : 0 ≤ 2 + a / log 2 + C₀ * E / log 2 := by positivity
  have h1 : nΓ * k * log 81 ≤ D * log 81 * (2 + a / log 2) + D * log 81 * C₀ / log 2 * E := by
    calc nΓ * k * log 81 = nΓ * log 81 * k := by ring
      _ ≤ nΓ * log 81 * (2 + a / log 2 + C₀ * E / log 2) :=
          mul_le_mul_of_nonneg_left hk' (by positivity)
      _ ≤ D * log 81 * (2 + a / log 2 + C₀ * E / log 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΓD l81.le) hpos
      _ = _ := by ring
  have h2 : 2 * nΛ * b ≤ 2 * M * b := by nlinarith
  set Q := D * log 81 * (2 + a / log 2) + 2 * M * b with hQ
  have hQ0 : 0 ≤ Q := by
    have hD0 : 0 ≤ D := hΓ.trans hΓD
    have hM0 : 0 ≤ M := hΛ0.trans hΛ
    positivity
  have hQE : Q ≤ Q / L * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    exact mul_le_mul_of_nonneg_left hE hQ0
  have e : widthRate D M g C₀ lam₀ δmin * E = Q / L * E + D * log 81 * C₀ / log 2 * E := by
    unfold widthRate; ring
  rw [e]
  linarith

/-- `(81 : ℝ)^n = exp(n log 81)`. -/
lemma pow81_eq (n : ℕ) : (81 : ℝ) ^ n = exp (n * log 81) := by
  rw [← log_pow, exp_log (by positivity)]

open Classical in
/-- **`WidthStepAt ⟹` a rate ledger.** States are `(Γ, ρ, A, x)` with `A ⊆ x + B_Γ(ρ)`; the
ledger starts at `B_∅ = G`, and its rate is `c = widthRate D M g C₀ λ₀ δ_min`. -/
theorem exists_widthLedger {α g C₀ lam₀ M δmin D T : ℝ}
    (H : WidthStepAt G α g C₀ lam₀ M δmin D T) (hα : 0 < α) (hg : 0 < g) (hlam : 0 < lam₀)
    (hlam1 : lam₀ ≤ 1) (hC₀ : 0 ≤ C₀) (hδ : 0 < δmin) (hδ1 : δmin ≤ 1) (hM : 0 ≤ M)
    (hD : M * (1 + log (1 / α) / log (1 + g)) ≤ D)
    (A₀ : Finset G) (hA₀ : ThreeAPFree (A₀ : Set G)) (hd : α * Fintype.card G ≤ A₀.card) :
    0 ≤ widthRate D M g C₀ lam₀ δmin ∧
    ∃ (σ : Type u) (dens vol : σ → ℝ) (Good Inv : σ → Prop) (x₀ : σ),
      Inv x₀ ∧ vol x₀ = Fintype.card G ∧ α ≤ dens x₀ ∧
      (∀ x, Inv x → dens x ≤ 1) ∧ (∀ x, Inv x → 0 < vol x) ∧
      (∀ x, Inv x → ¬ Good x → vol x < T) ∧
      (∀ x, Inv x → Good x → ∃ y, Inv y ∧ (1 + g) * dens x ≤ dens y ∧
        vol x ≤ exp (widthRate D M g C₀ lam₀ δmin * log (dens y / dens x)) * vol y) := by
  have hL : 0 < log (1 + g) := log_pos (by linarith)
  set c := widthRate D M g C₀ lam₀ δmin with hcdef
  let σ := Finset (AddChar G ℂ) × (AddChar G ℂ → ℝ) × Finset G × G
  let vol : σ → ℝ := fun s => ((bohrW s.1 s.2.1).card : ℝ)
  let dens : σ → ℝ := fun s => (s.2.2.1.card : ℝ) / vol s
  let Inv : σ → Prop := fun s =>
    (∀ γ ∈ s.1, 0 < s.2.1 γ ∧ s.2.1 γ ≤ 1) ∧ s.2.2.1 ⊆ (bohrW s.1 s.2.1).image (s.2.2.2 + ·) ∧
      ThreeAPFree (s.2.2.1 : Set G) ∧ α ≤ dens s ∧
      (s.1.card : ℝ) ≤ M * (1 + log (dens s / α) / log (1 + g))
  let Good : σ → Prop := fun s => T ≤ vol s
  have hvpos : ∀ s, Inv s → 0 < vol s := by
    intro s hs
    change (0 : ℝ) < ((bohrW s.1 s.2.1).card : ℝ)
    exact_mod_cast (bohrW_nonempty fun γ hγ => (hs.1 γ hγ).1.le).card_pos
  have hle : ∀ s, Inv s → dens s ≤ 1 := by
    intro s hs
    change (s.2.2.1.card : ℝ) / ((bohrW s.1 s.2.1).card : ℝ) ≤ 1
    rw [div_le_one (hvpos s hs)]
    change ((s.2.2.1.card : ℝ)) ≤ ((bohrW s.1 s.2.1).card : ℝ)
    exact_mod_cast (Finset.card_le_card hs.2.1).trans Finset.card_image_le
  -- the initial state
  set x₀ : σ := (∅, fun _ => 1, A₀, 0) with hx₀
  have hB0 : bohrW (∅ : Finset (AddChar G ℂ)) (fun _ => (1 : ℝ)) = univ := by
    ext z; simp [mem_bohrW]
  have hG0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hvol0 : vol x₀ = Fintype.card G := by
    change ((bohrW (∅ : Finset (AddChar G ℂ)) (fun _ => (1 : ℝ))).card : ℝ) = _
    rw [hB0, Finset.card_univ]
  have hd0 : α ≤ dens x₀ := by
    change α ≤ (A₀.card : ℝ) / vol x₀
    rw [hvol0, le_div_iff₀ hG0]; exact hd
  have h0 : Inv x₀ := by
    refine ⟨fun γ hγ => absurd hγ (by simp [hx₀]), ?_, hA₀, hd0, ?_⟩
    · change A₀ ⊆ (bohrW (∅ : Finset (AddChar G ℂ)) (fun _ => (1 : ℝ))).image ((0 : G) + ·)
      rw [hB0]; intro z _; simp
    · change ((∅ : Finset (AddChar G ℂ)).card : ℝ) ≤ _
      have : 0 ≤ log (dens x₀ / α) := log_nonneg (by rw [le_div_iff₀ hα]; linarith)
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hα1 : α ≤ 1 := by
    have hAG : (A₀.card : ℝ) ≤ Fintype.card G := by exact_mod_cast Finset.card_le_univ A₀
    nlinarith
  have hc0 : 0 ≤ c := by
    have hlα : 0 ≤ log (1 / α) := log_nonneg (by rw [le_div_iff₀ hα]; linarith)
    have hD0 : 0 ≤ D := le_trans (mul_nonneg hM (by positivity)) hD
    have l2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have l81 : 0 < log (81 : ℝ) := log_pos (by norm_num)
    have ha : 0 ≤ log (1 / lam₀) := log_nonneg (by rw [le_div_iff₀ hlam]; linarith)
    have hb : 0 ≤ log (11 / δmin) := log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    rw [hcdef]; unfold widthRate
    have h1 : 0 ≤ D * log 81 * (2 + log (1 / lam₀) / log 2) + 2 * M * log (11 / δmin) :=
      add_nonneg (mul_nonneg (mul_nonneg hD0 l81.le) (by positivity))
        (mul_nonneg (mul_nonneg (by norm_num) hM) hb)
    exact add_nonneg (div_nonneg h1 hL.le)
      (div_nonneg (mul_nonneg (mul_nonneg hD0 l81.le) hC₀) l2.le)
  refine ⟨hc0, σ, dens, vol, Good, Inv, x₀, h0, hvol0, hd0, hle, hvpos,
    fun s _ hs => not_le.mp hs, ?_⟩
  rintro ⟨Γ, ρ, A, x⟩ ⟨hρ, hAsub, hAfree, hαd, hrank⟩ hgood
  have hvp := hvpos _ ⟨hρ, hAsub, hAfree, hαd, hrank⟩
  have hd1 := hle _ ⟨hρ, hAsub, hAfree, hαd, hrank⟩
  simp only [vol, dens] at hvp hd1 hαd hrank hgood
  set d := (A.card : ℝ) / (bohrW Γ ρ).card with hd_def
  have hd0' : 0 < d := hα.trans_le hαd
  have hrankD : (Γ.card : ℝ) ≤ D := by
    refine hrank.trans (le_trans ?_ hD)
    refine mul_le_mul_of_nonneg_left ?_ hM
    have : log (d / α) ≤ log (1 / α) :=
      log_le_log (by positivity) (div_le_div_of_nonneg_right hd1 hα.le)
    have := div_le_div_of_nonneg_right this hL.le
    linarith
  have hαB : α * (bohrW Γ ρ).card ≤ A.card := by
    rw [hd_def, le_div_iff₀ hvp] at hαd; exact hαd
  obtain ⟨Λ, δ, θ, A', y, hdisj, hΛ, hδΛ, hθ0, hθ1, hA'sub, hA'free, hgain, hpaid⟩ :=
    H Γ ρ A x hρ hAsub hAfree hαB hrankD hgood
  set B' := bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ) with hB'
  set d' := (A'.card : ℝ) / B'.card with hd'_def
  have hdd' : (1 + g) * d ≤ d' := hgain
  have hd'0 : 0 < d' := by nlinarith
  have hρ' : ∀ γ ∈ Γ ∪ Λ, 0 < widthsW Γ ρ δ θ γ ∧ widthsW Γ ρ δ θ γ ≤ 1 := by
    intro γ hγ
    unfold widthsW
    by_cases hγΓ : γ ∈ Γ
    · rw [if_pos hγΓ]
      obtain ⟨h1, h2⟩ := hρ γ hγΓ
      exact ⟨mul_pos hθ0 h1, by nlinarith⟩
    · rw [if_neg hγΓ]
      have hγΛ := (Finset.mem_union.mp hγ).resolve_left hγΓ
      exact ⟨hδ.trans_le (hδΛ γ hγΛ).1, (hδΛ γ hγΛ).2⟩
  refine ⟨(Γ ∪ Λ, widthsW Γ ρ δ θ, A', y), ⟨hρ', hA'sub, hA'free, ?_, ?_⟩, ?_, ?_⟩
  · change α ≤ d'
    nlinarith
  · change ((Γ ∪ Λ).card : ℝ) ≤ M * (1 + log (d' / α) / log (1 + g))
    have hcard : ((Γ ∪ Λ).card : ℝ) ≤ Γ.card + Λ.card := by
      exact_mod_cast Finset.card_union_le Γ Λ
    have hlog : log (1 + g) + log (d / α) ≤ log (d' / α) := by
      rw [← log_mul (by linarith) (by positivity)]
      exact log_le_log (by positivity) (by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hdd' hα.le)
    have : 1 + log (d / α) / log (1 + g) + 1 ≤ 1 + log (d' / α) / log (1 + g) := by
      have := div_le_div_of_nonneg_right hlog hL.le
      rw [add_div, div_self hL.ne'] at this
      linarith
    calc ((Γ ∪ Λ).card : ℝ) ≤ Γ.card + Λ.card := hcard
      _ ≤ M * (1 + log (d / α) / log (1 + g)) + M := add_le_add hrank hΛ
      _ = M * (1 + log (d / α) / log (1 + g) + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hM
  · change (1 + g) * d ≤ d'
    exact hdd'
  · change ((bohrW Γ ρ).card : ℝ) ≤ exp (c * log (d' / d)) * B'.card
    -- choose the least `k` with `2^{-k} ≤ θ/2`
    have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ k ≤ θ / 2 := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < θ / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨n, hn.le⟩
    set k := Nat.find hex with hkdef
    have hk : (1 / 2 : ℝ) ^ k ≤ θ / 2 := Nat.find_spec hex
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk; norm_num at hk; linarith
      · exact h
    have hkmin : θ / 2 < (1 / 2 : ℝ) ^ (k - 1) := by
      have := Nat.find_min hex (show k - 1 < k by omega)
      push Not at this; exact this
    have hkle : (k : ℝ) ≤ log (2 / θ) / log 2 + 1 := by
      have l2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
      have h2 : (2 : ℝ) ^ (k - 1) < 2 / θ := by
        rw [one_div_pow] at hkmin
        rw [lt_div_iff₀ hθ0]
        have hp : (0 : ℝ) < 2 ^ (k - 1) := by positivity
        rw [lt_div_iff₀ hp] at hkmin
        linarith
      have h3 := log_lt_log (by positivity) h2
      rw [log_pow] at h3
      have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hk1] at h3
      have : ((k : ℝ) - 1) ≤ log (2 / θ) / log 2 := by
        rw [le_div_iff₀ l2]; linarith
      linarith
    have hpaid' : log (2 / θ) ≤ log 2 + log (1 / lam₀) + C₀ * log (d' / d) := by
      have hr : 0 < d / d' := div_pos hd0' hd'0
      have hrp : 0 < (d / d') ^ C₀ := Real.rpow_pos_of_pos hr _
      have h1 := log_le_log (mul_pos hlam hrp) hpaid
      rw [log_mul hlam.ne' hrp.ne', log_rpow hr] at h1
      have e1 : log (d / d') = -log (d' / d) := by
        rw [← log_inv, inv_div]
      have e2 : log (2 / θ) = log 2 - log θ := log_div (by norm_num) hθ0.ne'
      have e3 : log (1 / lam₀) = -log lam₀ := by rw [one_div, log_inv]
      rw [e2, e3]; rw [e1] at h1; linarith
    have hE : log (1 + g) ≤ log (d' / d) := by
      refine log_le_log (by linarith) ?_
      rw [le_div_iff₀ hd0']; exact hdd'
    have hcost := width_cost_le (nΓ := Γ.card) (nΛ := Λ.card) (k := k) (θ := θ)
      (E := log (d' / d)) (D := D) (M := M) (Nat.cast_nonneg _) hrankD (Nat.cast_nonneg _) hΛ
      hkle hpaid' hE hg hlam hlam1 hC₀ hδ hδ1
    have hvol := card_le_of_widthStep Γ Λ ρ δ (fun γ hγ => (hρ γ hγ).1)
      (fun χ hχ => hδ.trans_le (hδΛ χ hχ).1) (fun χ hχ => (hδΛ χ hχ).2) hk
    have hprod : (∏ χ ∈ Λ, (11 / δ χ) ^ 2) ≤ exp (2 * Λ.card * log (11 / δmin)) := by
      calc (∏ χ ∈ Λ, (11 / δ χ) ^ 2) ≤ ∏ _χ ∈ Λ, (11 / δmin) ^ 2 :=
            Finset.prod_le_prod (fun χ _ => sq_nonneg _) (fun χ hχ => by
              have h1 := hδΛ χ hχ
              have : 11 / δ χ ≤ 11 / δmin := div_le_div_of_nonneg_left (by norm_num) hδ h1.1
              exact pow_le_pow_left₀ (div_pos (by norm_num) (hδ.trans_le h1.1)).le this 2)
        _ = ((11 / δmin) ^ 2) ^ Λ.card := Finset.prod_const _
        _ = exp (2 * Λ.card * log (11 / δmin)) := by
            have hpos : (0 : ℝ) < 11 / δmin := div_pos (by norm_num) hδ
            rw [← pow_mul, ← exp_log (pow_pos hpos _), log_pow]
            push_cast; ring_nf
    have hB'0 : (0 : ℝ) ≤ B'.card := Nat.cast_nonneg _
    calc ((bohrW Γ ρ).card : ℝ)
        ≤ (81 : ℝ) ^ (Γ.card * k) * (∏ χ ∈ Λ, (11 / δ χ) ^ 2) * B'.card := hvol
      _ ≤ exp ((Γ.card * k : ℕ) * log 81) * exp (2 * Λ.card * log (11 / δmin)) * B'.card := by
          rw [pow81_eq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod (exp_pos _).le) hB'0
      _ = exp (Γ.card * k * log 81 + 2 * Λ.card * log (11 / δmin)) * B'.card := by
          rw [← exp_add]; push_cast; ring_nf
      _ ≤ exp (c * log (d' / d)) * B'.card :=
          mul_le_mul_of_nonneg_right (exp_le_exp.2 hcost) hB'0

open Classical in
/-- **`WidthStepAt ⟹` group bound.** `|G| < T · exp(c log(1/α))`. -/
theorem card_lt_of_widthStepAt {α g C₀ lam₀ M δmin D T : ℝ}
    (H : WidthStepAt G α g C₀ lam₀ M δmin D T) (hα : 0 < α) (hg : 0 < g) (hlam : 0 < lam₀)
    (hlam1 : lam₀ ≤ 1) (hC₀ : 0 ≤ C₀) (hδ : 0 < δmin) (hδ1 : δmin ≤ 1) (hM : 0 ≤ M)
    (hD : M * (1 + log (1 / α) / log (1 + g)) ≤ D)
    (A₀ : Finset G) (hA₀ : ThreeAPFree (A₀ : Set G)) (hd : α * Fintype.card G ≤ A₀.card) :
    (Fintype.card G : ℝ) < T * exp (widthRate D M g C₀ lam₀ δmin * log (1 / α)) := by
  obtain ⟨hc0, σ, dens, vol, Good, Inv, x₀, h0, hv0, hd0, hle, hvpos, hbad, hstep⟩ :=
    exists_widthLedger H hα hg hlam hlam1 hC₀ hδ hδ1 hM hD A₀ hA₀ hd
  exact ledger_rate_iteration dens vol Good Inv hg hc0 hα x₀ h0 hv0 hd0 hle hvpos hbad hstep

end Width

/-- **The named hypothesis, globally.** `WidthStepAt` in every `ℤ/(2N+1)` at density
`α = 2^{-ℓ}`, with `u = ℓ + 1`: threshold `T = e^{4u}`, at most `M₀u⁴` new frequencies per step,
new widths `≥ 1/(X₀u⁴)`, rank budget `M₀u⁴(1 + u/log(1+g))`, gain `1 + g`, paid shrink
`λ₀ (α/α′)^{C₀}`. -/
def WidthKMStep (g C₀ lam₀ M₀ X₀ : ℝ) : Prop :=
  ∀ N ℓ : ℕ, WidthStepAt (ZMod (2 * N + 1)) ((1 / 2 : ℝ) ^ ℓ) g C₀ lam₀
    (M₀ * ((ℓ : ℝ) + 1) ^ 4) (1 / (X₀ * ((ℓ : ℝ) + 1) ^ 4))
    (M₀ * ((ℓ : ℝ) + 1) ^ 4 * (1 + ((ℓ : ℝ) + 1) / log (1 + g))) (exp (4 * ((ℓ : ℝ) + 1)))

/-- The constant of the width-vector ledger. -/
noncomputable def widthK (g C₀ lam₀ M₀ X₀ : ℝ) : ℝ :=
  M₀ * (1 + 1 / log (1 + g)) *
      (log 81 * (2 + log (1 / lam₀) / log 2) / log (1 + g) + log 81 * C₀ / log 2) +
    2 * M₀ * (log (11 * X₀) + 4) / log (1 + g)

/-- `widthRate ≤ widthK · u⁵` for the parameters of `WidthKMStep`. -/
theorem widthRate_le {g C₀ lam₀ M₀ X₀ : ℝ} (ℓ : ℕ) (hg : 0 < g) (hlam : 0 < lam₀)
    (hlam1 : lam₀ ≤ 1) (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hX₀ : 1 ≤ X₀) :
    widthRate (M₀ * ((ℓ : ℝ) + 1) ^ 4 * (1 + ((ℓ : ℝ) + 1) / log (1 + g))) (M₀ * ((ℓ : ℝ) + 1) ^ 4)
      g C₀ lam₀ (1 / (X₀ * ((ℓ : ℝ) + 1) ^ 4)) ≤
      widthK g C₀ lam₀ M₀ X₀ * ((ℓ : ℝ) + 1) ^ 5 := by
  set u : ℝ := (ℓ : ℝ) + 1 with hu
  have hu1 : (1 : ℝ) ≤ u := one_le_u ℓ
  have hu0 : 0 < u := by linarith
  have hL : 0 < log (1 + g) := log_pos (by linarith)
  have l2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have l81 : 0 < log (81 : ℝ) := log_pos (by norm_num)
  have ha : 0 ≤ log (1 / lam₀) := log_nonneg (by rw [le_div_iff₀ hlam]; linarith)
  set L := log (1 + g)
  set P := log 81 * (2 + log (1 / lam₀) / log 2) / L + log 81 * C₀ / log 2 with hP
  have hP0 : 0 ≤ P := by positivity
  have hb : log (11 / (1 / (X₀ * u ^ 4))) ≤ log (11 * X₀) + 4 * u := by
    rw [div_div_eq_mul_div, div_one, show 11 * (X₀ * u ^ 4) = 11 * X₀ * u ^ 4 by ring,
      log_mul (by positivity) (by positivity), log_pow]
    have := (log_le_sub_one_of_pos hu0)
    push_cast; linarith
  have hb0 : 0 ≤ log (11 * X₀) := log_nonneg (by linarith)
  have e : widthRate (M₀ * u ^ 4 * (1 + u / L)) (M₀ * u ^ 4) g C₀ lam₀ (1 / (X₀ * u ^ 4)) =
      (M₀ * u ^ 4 * (1 + u / L)) * P +
        2 * (M₀ * u ^ 4) * log (11 / (1 / (X₀ * u ^ 4))) / L := by
    unfold widthRate; rw [hP]; ring
  rw [e]
  have hu45 : u ^ 4 ≤ u ^ 5 := pow_le_pow_right₀ hu1 (by norm_num)
  have hD : M₀ * u ^ 4 * (1 + u / L) ≤ M₀ * (1 + 1 / L) * u ^ 5 := by
    have e2 : M₀ * u ^ 4 * (1 + u / L) = M₀ * u ^ 4 + M₀ * u ^ 5 / L := by
      ring
    have e3 : M₀ * (1 + 1 / L) * u ^ 5 = M₀ * u ^ 5 + M₀ * u ^ 5 / L := by
      ring
    rw [e2, e3]
    nlinarith [mul_le_mul_of_nonneg_left hu45 hM₀]
  have h1 : (M₀ * u ^ 4 * (1 + u / L)) * P ≤ M₀ * (1 + 1 / L) * u ^ 5 * P :=
    mul_le_mul_of_nonneg_right hD hP0
  have h2 : 2 * (M₀ * u ^ 4) * log (11 / (1 / (X₀ * u ^ 4))) / L ≤
      2 * M₀ * (log (11 * X₀) + 4) / L * u ^ 5 := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hL.le
    have h3 : 2 * (M₀ * u ^ 4) * log (11 / (1 / (X₀ * u ^ 4))) ≤
        2 * (M₀ * u ^ 4) * (log (11 * X₀) + 4 * u) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have h4 : 2 * (M₀ * u ^ 4) * (log (11 * X₀) + 4 * u) ≤
        2 * M₀ * (log (11 * X₀) + 4) * u ^ 5 := by
      have e4 : 2 * (M₀ * u ^ 4) * (log (11 * X₀) + 4 * u) =
          2 * M₀ * log (11 * X₀) * u ^ 4 + 8 * M₀ * u ^ 5 := by ring
      rw [e4]
      have : 2 * M₀ * log (11 * X₀) * u ^ 4 ≤ 2 * M₀ * log (11 * X₀) * u ^ 5 :=
        mul_le_mul_of_nonneg_left hu45 (by positivity)
      nlinarith
    linarith
  have eK : widthK g C₀ lam₀ M₀ X₀ * u ^ 5 =
      M₀ * (1 + 1 / L) * u ^ 5 * P + 2 * M₀ * (log (11 * X₀) + 4) / L * u ^ 5 := by
    unfold widthK; rw [hP]; ring
  rw [eK]; linarith

/-- **`WidthKMStep ⟹ LedgerRateSupply`.** -/
theorem ledgerRateSupply_of_widthKMStep {g C₀ lam₀ M₀ X₀ : ℝ} (hg : 0 < g) (hlam : 0 < lam₀)
    (hlam1 : lam₀ ≤ 1) (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hX₀ : 1 ≤ X₀)
    (H : WidthKMStep g C₀ lam₀ M₀ X₀) : LedgerRateSupply (widthK g C₀ lam₀ M₀ X₀) := by
  intro N ℓ A hA hd
  set u : ℝ := (ℓ : ℝ) + 1 with hu
  have hu1 : (1 : ℝ) ≤ u := one_le_u ℓ
  have hL : 0 < log (1 + g) := log_pos (by linarith)
  have hα : (0 : ℝ) < (1 / 2) ^ ℓ := by positivity
  have hδ : 0 < 1 / (X₀ * u ^ 4) := by have : 0 < X₀ := by linarith
                                       positivity
  have hδ1 : 1 / (X₀ * u ^ 4) ≤ 1 := by
    rw [div_le_one (by have : 0 < X₀ := by linarith
                       positivity)]
    have : 1 ≤ u ^ 4 := one_le_pow₀ hu1
    nlinarith
  have hD : M₀ * u ^ 4 * (1 + log (1 / (1 / 2 : ℝ) ^ ℓ) / log (1 + g)) ≤
      M₀ * u ^ 4 * (1 + u / log (1 + g)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hlogα : log (1 / (1 / 2 : ℝ) ^ ℓ) ≤ u := by
      rw [one_div_pow, one_div_one_div, log_pow]
      have := log_two_lt_d9
      have hl0 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
      nlinarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
    have := div_le_div_of_nonneg_right hlogα hL.le
    linarith
  obtain ⟨hc0, σ, dens, vol, Good, Inv, x₀, h0, hv0, hd0, hle, hvpos, hbad, hstep⟩ :=
    exists_widthLedger (H N ℓ) hα hg hlam hlam1 hC₀ hδ hδ1 (by positivity) hD A hA hd
  exact ⟨σ, dens, vol, Good, Inv, x₀, g, _, _, hg, hc0, widthRate_le ℓ hg hlam hlam1 hC₀ hM₀ hX₀,
    le_rfl, h0, hv0, hd0, hle, hvpos, hbad, hstep⟩

/-- **Conditional `r₃` bound with no `log log`, from the width-vector KM step.**
`WidthKMStep g C₀ λ₀ M₀ X₀ ⟹ LedgerRateSupply K ⟹`
`r₃(N) ≤ 12N exp(-log 2 · (log N/(K+4))^{1/6})`, `K = widthK g C₀ λ₀ M₀ X₀`. -/
theorem rothNumberNat_le_of_widthKMStep {g C₀ lam₀ M₀ X₀ : ℝ} (hg : 0 < g) (hlam : 0 < lam₀)
    (hlam1 : lam₀ ≤ 1) (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hX₀ : 1 ≤ X₀)
    (H : WidthKMStep g C₀ lam₀ M₀ X₀) (N : ℕ) (hN : 1 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 12 * N *
      exp (-(log 2 * (log N / (widthK g C₀ lam₀ M₀ X₀ + 4)) ^ (1 / 6 : ℝ))) := by
  have hL : 0 < log (1 + g) := log_pos (by linarith)
  have hK0 : 0 ≤ widthK g C₀ lam₀ M₀ X₀ := by
    have l2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have ha : 0 ≤ log (1 / lam₀) := log_nonneg (by rw [le_div_iff₀ hlam]; linarith)
    have hb : 0 ≤ log (11 * X₀) := log_nonneg (by linarith)
    unfold widthK; positivity
  exact rothNumberNat_le_of_ledgerRateSupply hK0
    (ledgerRateSupply_of_widthKMStep hg hlam hlam1 hC₀ hM₀ hX₀ H) N hN

end Erdos142Lean.KelleyMeka
