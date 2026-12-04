/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.WidthSplit
import Erdos142Lean.Bohr.Threshold

/-!
# Threshold-set steps feed the width ledger (`docs/BIGJUMP_GENERAL.md` §67)

A threshold-set step (density gain of `A` on a niveau set `E`) is turned into a paid
width-vector Bohr step by the double-counting transfer `exists_translate_ge_of_pairs`.
No containment `E + P ⊆ E′` is required: it is enough that the pairs `(a, p) ∈ A × P`
with `a + p ∈ E` number at least `(1+g) α_B |E| |P|` (an L²-type almost-period condition).

* `neg_mem_bohrW`: width-vector Bohr sets are symmetric.
* `ThresholdPairsAt` (named hypothesis): for every state there are `≤ M` new frequencies, widths
  `≥ δ_min`, a **constant** shrink `θ ≥ λ₀`, and a set `E` (in applications a threshold set)
  with `#{(a,p) ∈ A × P : a + p ∈ E} ≥ (1+g) α_B |E| |P|`, where `P = B_{Γ∪Λ}(θρ ∧ δ)`.
* `widthStepAt_of_thresholdPairsAt`: `ThresholdPairsAt ⟹ WidthStepAt` (paid, any `C₀ ≥ 0`).
* `paidUpgradeAt_of_thresholdPairsAt`: in particular it meets `PaidUpgradeAt`.
* `ThresholdPairs`, `widthKMStep_of_thresholdPairs`, `rothNumberNat_le_of_thresholdPairs`:
  global form, giving the log-log-free `1/6` bound.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr

/-- Width-vector Bohr sets are symmetric. -/
theorem neg_mem_bohrW {G : Type*} [AddCommGroup G] [Fintype G] {Γ : Finset (AddChar G ℂ)}
    {ρ : AddChar G ℂ → ℝ} {x : G} (hx : x ∈ bohrW Γ ρ) : -x ∈ bohrW Γ ρ := by
  rw [mem_bohrW] at hx ⊢
  intro γ hγ
  rw [AddChar.map_neg_eq_conj, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
  exact hx γ hγ

section Thr

universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]

open Classical in
/-- **Named hypothesis: a threshold-set step with an L²-type pair count.** -/
def ThresholdPairsAt (G : Type*) [AddCommGroup G] [Fintype G] (α g lam₀ M δmin D T : ℝ) :
    Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : AddChar G ℂ → ℝ) (A : Finset G) (x : G),
    (∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 1) → A ⊆ (bohrW Γ ρ).image (x + ·) →
    ThreeAPFree (A : Set G) → α * (bohrW Γ ρ).card ≤ A.card → (Γ.card : ℝ) ≤ D →
    T ≤ (bohrW Γ ρ).card →
    ∃ (Λ : Finset (AddChar G ℂ)) (δ : AddChar G ℂ → ℝ) (θ : ℝ) (E : Finset G),
      Disjoint Γ Λ ∧ (Λ.card : ℝ) ≤ M ∧ (∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) ∧ lam₀ ≤ θ ∧
      0 < θ ∧ θ ≤ 1 ∧ E.Nonempty ∧
      (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) * E.card *
          (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card ≤
        (((A ×ˢ bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).filter fun q => q.1 + q.2 ∈ E).card : ℝ)

open Classical in
/-- **`ThresholdPairsAt ⟹ WidthStepAt`**: the threshold step, transferred to a translate of the
Bohr set `P` by double counting, is a paid width-vector step. -/
theorem widthStepAt_of_thresholdPairsAt {α g C₀ lam₀ M δmin D T : ℝ} (hg : 0 ≤ g)
    (hC₀ : 0 ≤ C₀) (hδ : 0 ≤ δmin) (H : ThresholdPairsAt G α g lam₀ M δmin D T) :
    WidthStepAt G α g C₀ lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨Λ, δ, θ, E, h1, h2, h3, hlam, hθ0, hθ1, hE, hpairs⟩ :=
    H Γ ρ A x hρ hA hfree hd hΓ hT
  set P := bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ) with hP
  have hPpos : (0 : ℝ) < P.card := by
    have : (0 : G) ∈ P := by
      refine zero_mem_bohrW fun γ hγ => ?_
      unfold widthsW
      split_ifs with h
      · exact mul_nonneg hθ0.le (hρ γ h).1.le
      · rcases mem_union.mp hγ with h' | h'
        · exact absurd h' h
        · exact hδ.trans (h3 γ h').1
    exact_mod_cast card_pos.mpr ⟨0, this⟩
  obtain ⟨y, -, hy⟩ := exists_translate_ge_of_pairs A P E hE hpairs
  set A' := A.filter fun a => y - a ∈ P with hA'
  have hEpos : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have hαB : 0 ≤ (A.card : ℝ) / (bohrW Γ ρ).card := by positivity
  have hgain : (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) ≤ (A'.card : ℝ) / P.card := by
    rw [le_div_iff₀ hPpos]
    have : E.card * ((1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) * P.card) ≤
        E.card * (A'.card : ℝ) := by nlinarith
    exact le_of_mul_le_mul_left this hEpos
  refine ⟨Λ, δ, θ, A', y, h1, h2, h3, hθ0, hθ1, ?_, ?_, hgain, ?_⟩
  · intro a ha
    have ha' := (mem_filter.mp ha).2
    refine mem_image.mpr ⟨-(y - a), neg_mem_bohrW ha', ?_⟩
    abel
  · exact hfree.mono (by intro a ha; exact (mem_filter.mp (mem_coe.mp ha)).1)
  · have hle : ((A.card : ℝ) / (bohrW Γ ρ).card) / ((A'.card : ℝ) / P.card) ≤ 1 := by
      rcases eq_or_lt_of_le (div_nonneg (Nat.cast_nonneg A'.card) hPpos.le :
          (0 : ℝ) ≤ (A'.card : ℝ) / P.card) with h0 | h0
      · rw [← h0, div_zero]; norm_num
      · rw [div_le_one h0]; nlinarith
    have hnn : 0 ≤ ((A.card : ℝ) / (bohrW Γ ρ).card) / ((A'.card : ℝ) / P.card) := by
      positivity
    have hpow := Real.rpow_le_one hnn hle hC₀
    rcases le_or_gt lam₀ 0 with hl | hl
    · nlinarith [Real.rpow_nonneg hnn C₀]
    · nlinarith

/-- In particular a threshold step meets the paid upgrade (b) of `WidthSplit.lean`. -/
theorem paidUpgradeAt_of_thresholdPairsAt {α g C₀ lam₀ θKM M δmin D T : ℝ} (hg : 0 ≤ g)
    (hC₀ : 0 ≤ C₀) (hδ : 0 ≤ δmin) (H : ThresholdPairsAt G α g lam₀ M δmin D T) :
    PaidUpgradeAt G α g C₀ lam₀ θKM M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact widthStepAt_of_thresholdPairsAt hg hC₀ hδ H Γ ρ A x hρ hA hfree hd hΓ hT

end Thr

/-- **Global threshold-pair hypothesis**, with the parameters of `WidthKMStep`. -/
def ThresholdPairs (g lam₀ M₀ X₀ : ℝ) : Prop :=
  ∀ N ℓ : ℕ, ThresholdPairsAt (ZMod (2 * N + 1)) ((1 / 2 : ℝ) ^ ℓ) g lam₀
    (M₀ * ((ℓ : ℝ) + 1) ^ 4) (1 / (X₀ * ((ℓ : ℝ) + 1) ^ 4))
    (M₀ * ((ℓ : ℝ) + 1) ^ 4 * (1 + ((ℓ : ℝ) + 1) / log (1 + g))) (exp (4 * ((ℓ : ℝ) + 1)))

/-- `ThresholdPairs ⟹ WidthKMStep`. -/
theorem widthKMStep_of_thresholdPairs {g C₀ lam₀ M₀ X₀ : ℝ} (hg : 0 ≤ g) (hC₀ : 0 ≤ C₀)
    (hX₀ : 0 ≤ X₀) (H : ThresholdPairs g lam₀ M₀ X₀) : WidthKMStep g C₀ lam₀ M₀ X₀ :=
  fun N ℓ => widthStepAt_of_thresholdPairsAt hg hC₀ (by positivity) (H N ℓ)

/-- **`ThresholdPairs ⟹ r₃(N) ≤ 12N exp(-log 2 (log N/(K+4))^{1/6})`**, no `log log`. -/
theorem rothNumberNat_le_of_thresholdPairs {g C₀ lam₀ M₀ X₀ : ℝ} (hg : 0 < g)
    (hlam : 0 < lam₀) (hlam1 : lam₀ ≤ 1) (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hX₀ : 1 ≤ X₀)
    (H : ThresholdPairs g lam₀ M₀ X₀) (N : ℕ) (hN : 1 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 12 * N *
      exp (-(log 2 * (log N / (widthK g C₀ lam₀ M₀ X₀ + 4)) ^ (1 / 6 : ℝ))) :=
  rothNumberNat_le_of_widthKMStep hg hlam hlam1 hC₀ hM₀ hX₀
    (widthKMStep_of_thresholdPairs hg.le hC₀ (by linarith) H) N hN

end Erdos142Lean.KelleyMeka
