/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LocalizedPeriods
import Erdos142Lean.KelleyMeka.RelativeIncrement

/-!
# The localised Kelley–Meka step

The relative step `Erdos142Lean.KelleyMeka.relative_increment_step` pays for local Bohr
invariance with `|Tᶜ ∩ W|`, where `W ⊇ A₁ - A₁` has the doubled radius `2ρ'`; compared with
`|A₁|` this costs a factor up to `81^rank`. Using the localised almost periods
(`local_bohr_almostPeriods_Lp_loc`) the cost is `|Y|` instead, where `Y` is the region of the
smoothing, a Bohr set of radius only slightly larger than that of `A₁`'s ambient set `D`.
With regularity `|Y| ≤ 2|D|` the error no longer depends on the rank.

## Main results

* `Erdos142Lean.KelleyMeka.local_dense_translate_of_correlation_loc`
* `Erdos142Lean.KelleyMeka.relative_dense_translate_of_sift_loc`
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Fourier Erdos142Lean.Bohr Real
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Localised dense translate from correlation.** As
`local_dense_translate_of_correlation`, with `|S|` replaced by `|Y|` in the error:
`E = 4kε(3|Y|)^(1/q) + (((2κ/η + |Λ|r)² + 4ε'^(2k)) |Y|)^(1/q)`. -/
theorem local_dense_translate_of_correlation_loc [DecidableEq (AddChar G ℂ)]
    (A₁ A₂ S Z Y : Finset G) (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hA₂Z : A₂ ⊆ Z)
    (hY : Y.Nonempty) (Γ₀ : Finset (AddChar G ℂ)) {ρ s κ ε q ε' η r δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hreg : ((bohr Γ₀ (ρ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ).card) (n : ℕ) (hε : 0 < ε)
    (hq : 2 ≤ q) (hsmall : 4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ (2 * ε) ^ q)
    (hε' : 0 < ε') (hη0 : 0 < η) (hη1 : η < 1) (M : ℕ)
    (hM : 2 * log (4 * (((A₁ + bohr Γ₀ ρ).card : ℝ) / A₁.card) ^ (n + 1)) < ε' ^ 2 * M)
    (hηM : η * exp (ε' * M) ≤ 1) (k : ℕ)
    (hZ : ∀ z ∈ Z, ∀ y ∈ bohr Γ₀ s, ∀ j ≤ k, ∀ v ∈ j • (bohr Γ₀ ρ - bohr Γ₀ ρ),
      z - v ∈ Y ∧ z - y - v ∈ Y)
    (hcorr : (1 - δ) * A₂.card ≤ ∑ x ∈ A₂, avgConv A₁ (indR S) x) :
    ∃ Λ : Finset (AddChar G ℂ), Λ.card < M ∧ ∀ B ⊆ bohr (Γ₀ ∪ Λ) (min s r), B.Nonempty →
      ∃ w : G, (1 - δ - (2 * (k * ((3 * Y.card) ^ (1 / q) * (2 * ε))) +
          (((2 * κ / η + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * k)) * Y.card) ^ (1 / q)) *
          (A₂.card : ℝ) ^ (-(1 / q))) * B.card ≤ (B.filter fun b => w - b ∈ S).card := by
  have hq1 : (1 : ℝ) < q := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hf : ∀ y, 0 ≤ indR S y ∧ indR S y ≤ 1 := fun y => by
    by_cases hy : y ∈ S <;> simp [indR, hy]
  obtain ⟨Λ, hΛM, hper⟩ := local_bohr_almostPeriods_Lp_loc A₁ hA₁ (indR S) hf Γ₀ hρ hs hr hreg
    Y hY n hε hq hsmall hε' hη0 hη1 M hM hηM k
  refine ⟨Λ, hΛM, fun B hBsub hBne => ?_⟩
  have hB0 : (0 : ℝ) < B.card := Nat.cast_pos.2 hBne.card_pos
  have hA₂0 : (0 : ℝ) < A₂.card := Nat.cast_pos.2 hA₂.card_pos
  set E := 2 * (k * ((3 * Y.card) ^ (1 / q) * (2 * ε))) +
    (((2 * κ / η + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * k)) * Y.card) ^ (1 / q) with hE
  have hE0 : 0 ≤ E := by positivity
  have hper' : ∀ y ∈ B, ∑ z ∈ Z,
      |avgConv A₁ (indR S) z - avgConv A₁ (indR S) (z - y)| ^ q ≤ E ^ q := by
    intro y hy
    have hy0 : y ∈ bohr Γ₀ s :=
      bohr_mono (min_le_left s r) (bohr_anti Finset.subset_union_left (hBsub hy))
    have h := hper y (hBsub hy) Z fun z hz j hj v hv => hZ z hz y hy0 j hj v hv
    set U := ∑ z ∈ Z, |avgConv A₁ (indR S) z - avgConv A₁ (indR S) (z - y)| ^ q
    have hU0 : 0 ≤ U := Finset.sum_nonneg fun _ _ => by positivity
    have hUeq : U = (U ^ (1 / q)) ^ q := by
      rw [← rpow_mul hU0, one_div_mul_cancel hq0.ne', rpow_one]
    rw [hUeq]
    exact rpow_le_rpow (rpow_nonneg hU0 _) h hq0.le
  obtain ⟨w, hw⟩ := exists_levelSet_dense_translate_local A₁ A₂ S B Z hA₁ hBne hq1 hE0 hA₂Z
    hper'
  refine ⟨w, ?_⟩
  have h1 : (A₂.card : ℝ) ^ (1 - 1 / q) = A₂.card * (A₂.card : ℝ) ^ (-(1 / q)) := by
    rw [sub_eq_add_neg, rpow_add hA₂0, rpow_one]
  rw [h1] at hw
  have h2 : (1 - δ - E * (A₂.card : ℝ) ^ (-(1 / q))) * A₂.card ≤
      ∑ x ∈ A₂, avgConv A₁ (indR S) x - E * (A₂.card * (A₂.card : ℝ) ^ (-(1 / q))) := by
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 hB0.le
  have h4 : (1 - δ - E * (A₂.card : ℝ) ^ (-(1 / q))) * B.card * A₂.card ≤
      ((B.filter fun b => w - b ∈ S).card : ℝ) * A₂.card := by
    nlinarith
  exact le_of_mul_le_mul_right h4 hA₂0

/-- **Localised relative step 4.** As `relative_dense_translate_of_sift`, with the error term
measured against `|Y|` (the smoothing region) instead of `|Tᶜ ∩ W|`. -/
theorem relative_dense_translate_of_sift_loc [DecidableEq (AddChar G ℂ)]
    (A A₁ Z Y : Finset G) (hA : A.Nonempty) (hA₁ : A₁.Nonempty) (hA₁Z : A₁ ⊆ Z)
    (hY : Y.Nonempty) {θ D₀ ηs : ℝ} (hθ : 0 ≤ θ) (hD₀ : 0 < D₀)
    (hpairs : ∑ a ∈ A₁, ∑ b ∈ A₁, (if b - a ∈ univ.filter (fun x =>
      D₀ / (A.card : ℝ) ^ 2 * autocorrR (indR A) x ≤ θ) then (1 : ℝ) else 0) <
        4 * ηs * (A₁.card : ℝ) ^ 2)
    (Γ₀ : Finset (AddChar G ℂ)) {ρ s κ ε q ε' η r : ℝ} (hρ : 0 ≤ ρ)
    (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hreg : ((bohr Γ₀ (ρ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ).card) (n : ℕ) (hε : 0 < ε)
    (hq : 2 ≤ q) (hsmall : 4 * Real.exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ (2 * ε) ^ q)
    (hε' : 0 < ε') (hη0 : 0 < η) (hη1 : η < 1) (M : ℕ)
    (hM : 2 * Real.log (4 * (((A₁ + bohr Γ₀ ρ).card : ℝ) / A₁.card) ^ (n + 1)) < ε' ^ 2 * M)
    (hηM : η * Real.exp (ε' * M) ≤ 1) (k : ℕ)
    (hZ : ∀ z ∈ Z, ∀ y ∈ bohr Γ₀ s, ∀ j ≤ k, ∀ v ∈ j • (bohr Γ₀ ρ - bohr Γ₀ ρ),
      z - v ∈ Y ∧ z - y - v ∈ Y) :
    ∃ Λ : Finset (AddChar G ℂ), Λ.card < M ∧ ∀ B ⊆ bohr (Γ₀ ∪ Λ) (min s r), B.Nonempty →
      ∃ w : G, ∃ y ∈ A,
      θ * (1 - 4 * ηs - (2 * (k * ((3 * Y.card) ^ (1 / q) * (2 * ε))) +
          (((2 * κ / η + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * k)) * Y.card) ^ (1 / q)) *
            (A₁.card : ℝ) ^ (-(1 / q))) * ((A.card : ℝ) / D₀) * B.card ≤
      ((B.image fun b => w - b).filter fun z => y + z ∈ A).card := by
  set T := univ.filter (fun x => D₀ / (A.card : ℝ) ^ 2 * autocorrR (indR A) x ≤ θ) with hT
  have hcorr := sum_avgConv_compl_ge A₁ T hA₁ hpairs
  obtain ⟨Λ, hΛ, hB⟩ := local_dense_translate_of_correlation_loc A₁ A₁ Tᶜ Z Y hA₁ hA₁ hA₁Z
    hY Γ₀ hρ hs hr hreg n hε hq hsmall hε' hη0 hη1 M hM hηM k hZ hcorr
  refine ⟨Λ, hΛ, fun B hBsub hBne => ?_⟩
  obtain ⟨w, hw⟩ := hB B hBsub hBne
  refine ⟨w, ?_⟩
  set E' := (2 * (k * ((3 * Y.card) ^ (1 / q) * (2 * ε))) +
    (((2 * κ / η + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * k)) * (Y.card : ℝ)) ^ (1 / q)) *
      (A₁.card : ℝ) ^ (-(1 / q)) with hE'
  have hTc : Tᶜ ⊆ univ.filter (fun z => θ < D₀ / (A.card : ℝ) ^ 2 * autocorrR (indR A) z) := by
    intro z hz; simpa [hT] using hz
  have hw2 : (1 - (4 * ηs + E')) * B.card ≤
      ((B.filter fun b => w - b ∈
        univ.filter (fun z => θ < D₀ / (A.card : ℝ) ^ 2 * autocorrR (indR A) z)).card : ℝ) := by
    refine le_trans (by linarith) (Nat.cast_le.2 (Finset.card_le_card fun b hb => ?_))
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    exact Finset.mem_filter.2 ⟨hb1, hTc hb2⟩
  obtain ⟨y, hy, h⟩ := exists_translate_of_levelSet_sub A _ hA hθ hD₀ w hw2
  refine ⟨y, hy, ?_⟩
  rw [show 1 - 4 * ηs - E' = 1 - (4 * ηs + E') by ring]
  exact h


/-- `x^a y^(-a) ≤ c^a` whenever `x/y ≤ c`, `x ≥ 0`, `y, a > 0`. -/
lemma rpow_mul_rpow_neg_le {x y c a : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (ha : 0 < a)
    (h : x / y ≤ c) : x ^ a * y ^ (-a) ≤ c ^ a := by
  rw [rpow_neg hy.le, ← div_eq_mul_inv, ← div_rpow hx hy.le]
  exact rpow_le_rpow (div_nonneg hx hy.le) h ha.le

omit [Fintype G] in
/-- Reflecting and translating a 3-AP-free set: `{b ∈ E | c - b ∈ A}` is 3-AP-free. -/
lemma threeAPFree_filter_sub {A : Finset G} (hA : ThreeAPFree (A : Set G)) (E : Finset G)
    (c : G) : ThreeAPFree ((E.filter fun b => c - b ∈ A : Finset G) : Set G) := by
  intro x hx y hy z hz hxyz
  have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
  have hz' := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  have h : c - x + (c - z) = c - y + (c - y) := by
    calc c - x + (c - z) = (c + c) - (x + z) := by abel
      _ = (c + c) - (y + y) := by rw [hxyz]
      _ = c - y + (c - y) := by abel
  have := hA hx' hy' hz' h
  simpa using this

/-- `(a + l r)² + c ≤ (a + M r)² + c` for `l < M`, `a, r ≥ 0`. -/
lemma sq_add_mul_le {l M : ℕ} (hl : l < M) {a r c : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    (a + l * r) ^ 2 + c ≤ (a + M * r) ^ 2 + c := by
  have h1 : (l : ℝ) * r ≤ M * r := mul_le_mul_of_nonneg_right (by exact_mod_cast hl.le) hr
  have h2 : 0 ≤ a + l * r := by positivity
  nlinarith

/-- Numerical comparison of the error terms in `localized_increment_step`. -/
lemma error_compare {kk ε₁ q Y D A₁ L X X' : ℝ} (hkk : 0 ≤ kk) (hε₁ : 0 < ε₁) (hq : 2 ≤ q)
    (hY : 0 ≤ Y) (hYD : Y ≤ 2 * D) (hA₁ : D * L / 4 < A₁) (hL : 0 < L) (hX : 0 ≤ X)
    (hXX : X ≤ X') :
    (2 * (kk * ((3 * Y) ^ (1 / q) * (2 * ε₁))) + (X * Y) ^ (1 / q)) * A₁ ^ (-(1 / q)) ≤
      4 * kk * ε₁ * (24 / L) ^ (1 / q) + (X' * (8 / L)) ^ (1 / q) := by
  have hq0 : 0 < 1 / q := one_div_pos.2 (by linarith)
  have hD : 0 ≤ D := by linarith
  have hA0 : 0 < A₁ := lt_of_le_of_lt (by positivity) hA₁
  have hE1 : (3 * Y) ^ (1 / q) * A₁ ^ (-(1 / q)) ≤ (24 / L) ^ (1 / q) := by
    refine rpow_mul_rpow_neg_le (by positivity) hA0 hq0 ?_
    rw [div_le_div_iff₀ hA0 hL]
    have : Y * L ≤ 2 * D * L := mul_le_mul_of_nonneg_right hYD hL.le
    linarith
  have hE2 : (X * Y) ^ (1 / q) * A₁ ^ (-(1 / q)) ≤ (X' * (8 / L)) ^ (1 / q) := by
    refine rpow_mul_rpow_neg_le (by positivity) hA0 hq0 ?_
    rw [div_le_iff₀ hA0]
    have h8 : Y ≤ 8 / L * A₁ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL]
      have : Y * L ≤ 2 * D * L := mul_le_mul_of_nonneg_right hYD hL.le
      linarith
    calc X * Y ≤ X' * (8 / L * A₁) := mul_le_mul hXX h8 hY (hX.trans hXX)
      _ = _ := by ring
  have e : (2 * (kk * ((3 * Y) ^ (1 / q) * (2 * ε₁))) + (X * Y) ^ (1 / q)) * A₁ ^ (-(1 / q)) =
      4 * kk * ε₁ * ((3 * Y) ^ (1 / q) * A₁ ^ (-(1 / q))) +
        (X * Y) ^ (1 / q) * A₁ ^ (-(1 / q)) := by ring
  rw [e]
  have : 0 ≤ 4 * kk * ε₁ := by positivity
  have := mul_le_mul_of_nonneg_left hE1 this
  linarith

set_option maxHeartbeats 1000000 in
-- The statement carries many parameters; elaboration exceeds the default budget.
omit [DecidableEq G] in
/-- **One localised Kelley–Meka step, in iteration form.** Let `A ⊆ B(Γ, ρ)` be 3-AP-free with
density `α`, and let the hypotheses of `relative_sift_step` hold. Let `B(Γ, ρ₀)` be regular
to slack `t` (constant `κ₀ ≥ 0`), and for both candidate radii `ρ' ∈ {σ', σ' + σ}` let
`|B(Γ, ρ' + t + 2kρ₀)| ≤ 2|B(Γ, ρ')|` (`k ≥ 1`). Put `L = α^p((1 + ε/4)^p - (1 + ε/8)^p)`. If
`2 log (4 (8/L)^(n+1)) < ε'² M` and `η exp (ε' M) ≤ 1` (with the Croot–Sisask condition
`hsmall`), then there are frequencies `Γ'` with `|Γ'| ≤ |Γ| + M` such that every nonempty
`B ⊆ B(Γ', min t r)` (e.g. a regular Bohr set of smaller radius) contains a 3-AP-free `A₂`
of density at least `(1 + ε/8)(1 - 4ηₛ - E) α`, where
`E = 4kε₁(24/L)^(1/q) + (((2κ₀/η + M r)² + 4ε'^(2k)) 8/L)^(1/q)` does not depend on `|Γ|`. -/
theorem localized_increment_step
    (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ σ' κ ε : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (hε : 0 < ε) (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ)
    (hA'A : A' ⊆ A) (hA'σ : A' ⊆ bohr Γ σ) (hA' : A'.Nonempty)
    (hreg : ((bohr Γ (ρ + 4 * (σ' + σ))).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card)
    (hκ : κ ≤ (A.card : ℝ) / (bohr Γ ρ).card / 8)
    (hdense : 4 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card)
    (hη : 2 * κ * (bohr Γ ρ).card / A.card ≤ ε / 8) (m : ℕ)
    (hεK : ε ^ (2 * m + 2) ≤ (A'.card : ℝ) / (bohr Γ (σ' + σ)).card / 2 ^ (2 * m + 2))
    {k p : ℕ} (hKk : 2 * m + 2 ≤ k) (hk : Odd k) (hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4)
    (hkp : 2 * k ≤ p) (hp : 64 * ((1 + ε / 4) ^ (2 * k) + 1) * (1 + ε / 4) ^ p ≤
      (ε / 2) ^ (2 * k) * (1 + 3 * ε / 8) ^ p)
    {ηs : ℝ} (hηs : 0 < ηs) (hpar : (1 + ε / 8) ^ p ≤ ηs * ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p))
    {ρ₀ t κ₀ ε₁ q ε' η r : ℝ} (hρ₀ : 0 ≤ ρ₀) (ht : 0 ≤ t) (hr : 0 ≤ r) (hκ₀ : 0 ≤ κ₀)
    (hreg₀ : ((bohr Γ (ρ₀ + t)).card : ℝ) ≤ (1 + κ₀) * (bohr Γ ρ₀).card)
    (kk : ℕ) (hkk : 1 ≤ kk)
    (hregD : ∀ ρ', (ρ' = σ' ∨ ρ' = σ' + σ) →
      ((bohr Γ (ρ' + t + kk * (ρ₀ + ρ₀))).card : ℝ) ≤ 2 * (bohr Γ ρ').card)
    (n : ℕ) (hε₁ : 0 < ε₁) (hq : 2 ≤ q)
    (hsmall : 4 * exp (-((n + 1 : ℕ) * ε₁ ^ 2 / 2)) ≤ (2 * ε₁) ^ q)
    (hε' : 0 < ε') (hη0 : 0 < η) (hη1 : η < 1) (M : ℕ)
    (hM : 2 * log (4 * (8 / (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
      ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p))) ^ (n + 1)) < ε' ^ 2 * M)
    (hηM : η * exp (ε' * M) ≤ 1) :
    ∃ Γ' : Finset (AddChar G ℂ), Γ'.card ≤ Γ.card + M ∧
      ∀ B ⊆ bohr Γ' (min t r), B.Nonempty → ∃ A₂ ⊆ B, ThreeAPFree (A₂ : Set G) ∧
        (1 + ε / 8) * (1 - 4 * ηs -
          (4 * kk * ε₁ * (24 / (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
              ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p))) ^ (1 / q) +
            (((2 * κ₀ / η + M * r) ^ 2 + 4 * ε' ^ (2 * kk)) *
              (8 / (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
                ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)))) ^ (1 / q))) *
          ((A.card : ℝ) / (bohr Γ ρ).card) * B.card ≤ A₂.card := by
  classical
  set Γh := halveChars hinj Γ with hΓh
  set α : ℝ := (A.card : ℝ) / (bohr Γ ρ).card with hα
  set Rp : ℝ := (1 + ε / 4) ^ p - (1 + ε / 8) ^ p with hRp
  have hcard : ∀ x, ((bohr Γh x).card : ℝ) = (bohr Γ x).card := fun x => by
    rw [hΓh, card_bohr_halve]
  obtain ⟨ρ', hρ', s, hs1, hs2⟩ := relative_sift_step hinj Γ hρ hσ hσ' hε A A' hA hAB hA'A hA'σ
    hA' hreg hκ hdense hη m hεK hKk hk hk4 hkp hp hηs hpar
  have hρ'0 : 0 ≤ ρ' := by rcases hρ' with rfl | rfl <;> linarith
  set D := bohr Γh ρ' with hD
  set A₁ := relSift A D s with hA₁
  have hA₁D : A₁ ⊆ D := relSift_subset A D s
  have hAne : A.Nonempty := hA'.mono hA'A
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hAne.card_pos
  have hB0 : (0 : ℝ) < (bohr Γ ρ).card := by
    obtain ⟨a, ha⟩ := hAne; exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, hAB ha⟩)
  have hα0 : 0 < α := div_pos hA0 hB0
  have hθp : 0 < (1 + ε / 8) ^ p := by positivity
  have hR : 0 < Rp := by
    by_contra h; push Not at h; nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hηs.le, h⟩)]
  set L := α ^ p * Rp with hL
  have hL0 : 0 < L := by positivity
  have hD0 : (0 : ℝ) < D.card := Nat.cast_pos.2 (bohr_nonempty _ hρ'0).card_pos
  have hA₁L : (D.card : ℝ) * L / 4 < A₁.card := hs1
  have hA₁ne : A₁.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast (by positivity : (0 : ℝ) < D.card * L / 4).trans hA₁L
  have hA₁0 : (0 : ℝ) < A₁.card := Nat.cast_pos.2 hA₁ne.card_pos
  set Y := bohr Γh (ρ' + t + kk * (ρ₀ + ρ₀)) with hY
  have hYD : (Y.card : ℝ) ≤ 2 * D.card := by
    rw [hY, hD, hcard, hcard]; exact hregD ρ' hρ'
  have hYne : Y.Nonempty := bohr_nonempty _ (by positivity)
  set S₀ := bohr Γh ρ₀
  have hkkR : (1 : ℝ) ≤ kk := by exact_mod_cast hkk
  have hsum : A₁ + S₀ ⊆ Y := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hx
    refine bohr_mono ?_ (add_mem_bohr (hA₁D ha) hb)
    have : ρ₀ ≤ (kk : ℝ) * (ρ₀ + ρ₀) := by
      have := mul_le_mul_of_nonneg_right hkkR (by linarith : (0 : ℝ) ≤ ρ₀ + ρ₀)
      linarith
    linarith
  have hM' : 2 * log (4 * (((A₁ + S₀).card : ℝ) / A₁.card) ^ (n + 1)) < ε' ^ 2 * M := by
    refine lt_of_le_of_lt ?_ hM
    have hpos : (0 : ℝ) < ((A₁ + S₀).card : ℝ) / A₁.card := by
      have : (A₁ + S₀).Nonempty := hA₁ne.add (bohr_nonempty _ hρ₀)
      exact div_pos (Nat.cast_pos.2 this.card_pos) hA₁0
    have hle : ((A₁ + S₀).card : ℝ) / A₁.card ≤ 8 / L := by
      rw [div_le_div_iff₀ hA₁0 hL0]
      have h1 : ((A₁ + S₀).card : ℝ) ≤ Y.card := by exact_mod_cast card_le_card hsum
      have h2 : ((A₁ + S₀).card : ℝ) * L ≤ 2 * D.card * L :=
        mul_le_mul_of_nonneg_right (h1.trans hYD) hL0.le
      have h3 : (D.card : ℝ) * L < 4 * A₁.card := by linarith
      linarith
    have := log_le_log (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hpos.le hle (n + 1)) (by norm_num : (0 : ℝ) ≤ 4))
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have hZ : ∀ z ∈ D, ∀ y ∈ bohr Γh t, ∀ j ≤ kk, ∀ v ∈ j • (S₀ - S₀),
      z - v ∈ Y ∧ z - y - v ∈ Y := by
    intro z hz y hy j hj v hv
    have hv' : v ∈ bohr Γh (kk * (ρ₀ + ρ₀)) :=
      bohr_mono (by gcongr) (nsmul_sub_bohr_subset Γh ρ₀ j hv)
    exact ⟨bohr_mono (by linarith) (sub_mem_bohr hz hv'),
      sub_mem_bohr (sub_mem_bohr hz hy) hv'⟩
  have hreg₀' : ((bohr Γh (ρ₀ + t)).card : ℝ) ≤ (1 + κ₀) * (bohr Γh ρ₀).card := by
    rw [hcard, hcard]; exact hreg₀
  obtain ⟨Λ, hΛ, hBall⟩ := relative_dense_translate_of_sift_loc A A₁ D Y hAne hA₁ne hA₁D
    hYne (θ := 1 + ε / 8) (D₀ := (bohr Γ ρ).card) (by positivity) hB0 hs2
    Γh hρ₀ ht hr hreg₀' n hε₁ hq hsmall hε' hη0 hη1 M hM' hηM kk hZ
  refine ⟨Γh ∪ Λ, ?_, fun Bs hBsub hBne => ?_⟩
  · calc (Γh ∪ Λ).card ≤ Γh.card + Λ.card := card_union_le _ _
      _ ≤ Γ.card + M := by
        have : Γh.card ≤ Γ.card := card_halveChars_le hinj Γ
        omega
  obtain ⟨w, y, hy, h⟩ := hBall Bs hBsub hBne
  refine ⟨Bs.filter fun b => y + w - b ∈ A, Finset.filter_subset _ _,
    threeAPFree_filter_sub hA Bs (y + w), ?_⟩
  -- the count
  have hcnt : ((Bs.image fun b => w - b).filter fun z => y + z ∈ A).card =
      (Bs.filter fun b => y + w - b ∈ A).card := by
    rw [Finset.filter_image, card_image_of_injective _ sub_right_injective]
    congr 1; ext b; simp [add_sub_assoc]
  have hcntR : (((Bs.image fun b => w - b).filter fun z => y + z ∈ A).card : ℝ) =
      ((Bs.filter fun b => y + w - b ∈ A).card : ℝ) := congrArg _ hcnt
  refine le_trans ?_ (h.trans_eq hcntR)
  -- compare the error terms
  have hXle := sq_add_mul_le hΛ (c := 4 * ε' ^ (2 * kk)) (by positivity : 0 ≤ 2 * κ₀ / η) hr
  have hEle := error_compare (kk := (kk : ℝ)) (Nat.cast_nonneg _) hε₁ hq (Nat.cast_nonneg Y.card)
    hYD hA₁L hL0 (by positivity) hXle
  have hpos : 0 ≤ (1 + ε / 8) * α * (Bs.card : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left (sub_le_sub_left hEle (1 - 4 * ηs)) hpos
  calc _ = (1 + ε / 8) * α * (Bs.card : ℝ) * (1 - 4 * ηs - (4 * kk * ε₁ * (24 / L) ^ (1 / q) +
        (((2 * κ₀ / η + M * r) ^ 2 + 4 * ε' ^ (2 * kk)) * (8 / L)) ^ (1 / q))) := by ring
    _ ≤ _ := this
    _ = _ := by ring

end Erdos142Lean.KelleyMeka
