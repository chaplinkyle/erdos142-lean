/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LocalBohrAlmostPeriods
import Erdos142Lean.KelleyMeka.OneStep

/-!
# Kelley–Meka: the local (region-relative) increment pieces

The global step `Erdos142Lean.KelleyMeka.km_increment_step` uses unnormalised `ℓ^q(G)` almost
periods. Relative to a Bohr set only `ℓ^q(Z)` almost periods on a region `Z` are available
(`local_bohr_almostPeriods_Lp`). This file redoes the Hölder and level-set steps on regions,
and replaces the global normaliser `N = |G|` of the autocorrelation by an arbitrary `D > 0`
(for `A` inside a Bohr set `B` the natural choice is `D = |B|`).

## Main results

* `Erdos142Lean.KelleyMeka.sum_sub_avgTR_le_holder_local`: Hölder on `C ⊆ Z`.
* `Erdos142Lean.KelleyMeka.exists_levelSet_dense_translate_local`: a dense translate from
  local almost periods.
* `Erdos142Lean.KelleyMeka.exists_dense_translate_of_levelSet_rel`: the density increment
  from a dense level set of `D/|A|² · (1_A ∘ 1_A)`.
* `Erdos142Lean.KelleyMeka.local_dense_translate_of_correlation`: correlation of sifted sets
  inside a Bohr set gives a dense translate of a Bohr set of rank `|Γ₀| + O(ε'⁻² n log K)`.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr Erdos142Lean.Fourier
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
/-- **Local Hölder step.** If every `y ∈ B` has `∑_{z ∈ Z} |g z - g (z - y)|^q ≤ η^q`
(`q > 1`, `η ≥ 0`) and `C ⊆ Z`, then `∑_{x ∈ C} (g x - (μ_B ∗ g)(x)) ≤ η |C|^(1 - 1/q)`. -/
theorem sum_sub_avgTR_le_holder_local [Finite G] (B C Z : Finset G) (hB : B.Nonempty) (g : G → ℝ)
    {q η : ℝ} (hq : 1 < q) (hη : 0 ≤ η) (hCZ : C ⊆ Z)
    (hper : ∀ y ∈ B, ∑ z ∈ Z, |g z - g (z - y)| ^ q ≤ η ^ q) :
    ∑ x ∈ C, (g x - avgTR B g x) ≤ η * (C.card : ℝ) ^ (1 - 1 / q) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hq0 : 0 < q := by linarith
  have hclose : ∑ z ∈ Z, |g z - avgTR B g z| ^ q ≤ η ^ q := by
    have h := sum_region_sub_iterate_le B hB g hq.le 1 Z fun τ hτ =>
      hper τ (by rwa [one_nsmul] at hτ)
    simpa using h
  have hhol := Real.inner_le_Lp_mul_Lq C (fun x => g x - avgTR B g x) (fun _ => (1 : ℝ))
    (Real.HolderConjugate.conjExponent hq)
  simp only [mul_one, abs_one, one_rpow, Finset.sum_const, nsmul_eq_mul] at hhol
  have hc : 1 / Real.conjExponent q = 1 - 1 / q := by
    unfold Real.conjExponent; field_simp
  rw [hc] at hhol
  have hLq : (∑ x ∈ C, |g x - avgTR B g x| ^ q) ^ (1 / q) ≤ η := by
    calc (∑ x ∈ C, |g x - avgTR B g x| ^ q) ^ (1 / q) ≤ (η ^ q) ^ (1 / q) :=
          rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity)
            ((Finset.sum_le_sum_of_subset_of_nonneg hCZ
              fun _ _ _ => by positivity).trans hclose) (by positivity)
      _ = η := by rw [← rpow_mul hη, mul_one_div_cancel hq0.ne', rpow_one]
  exact hhol.trans (mul_le_mul_of_nonneg_right hLq (by positivity))

omit [Fintype G] in
/-- **Dense translate from local almost periods.** Let `g = μ_{A₁} ∗ 1_S`, `A₂ ⊆ Z`, and let
every `y ∈ B` have `∑_{z ∈ Z} |g z - g (z - y)|^q ≤ η^q` (`q > 1`, `η ≥ 0`). Then there is `z`
with `(∑_{x ∈ A₂} g x - η |A₂|^(1 - 1/q)) |B| ≤ |A₂| · |{b ∈ B : z - b ∈ S}|`. -/
theorem exists_levelSet_dense_translate_local [Finite G] (A₁ A₂ S B Z : Finset G)
    (hA₁ : A₁.Nonempty)
    (hB : B.Nonempty) {q η : ℝ} (hq : 1 < q) (hη : 0 ≤ η) (hA₂Z : A₂ ⊆ Z)
    (hper : ∀ y ∈ B,
      ∑ z ∈ Z, |avgConv A₁ (indR S) z - avgConv A₁ (indR S) (z - y)| ^ q ≤ η ^ q) :
    ∃ z : G, (∑ x ∈ A₂, avgConv A₁ (indR S) x - η * (A₂.card : ℝ) ^ (1 - 1 / q)) * B.card ≤
      A₂.card * ((B.filter fun b => z - b ∈ S).card : ℝ) := by
  have : Fintype G := Fintype.ofFinite G
  set g := avgConv A₁ (indR S) with hg
  have hhol := sum_sub_avgTR_le_holder_local B A₂ Z hB g hq hη hA₂Z hper
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image univ
    (fun z => ((B.filter fun b => z - b ∈ S).card : ℝ)) Finset.univ_nonempty
  refine ⟨z, ?_⟩
  have hB0 : (0 : ℝ) < B.card := Nat.cast_pos.2 hB.card_pos
  have hA0 : (0 : ℝ) < A₁.card := Nat.cast_pos.2 hA₁.card_pos
  have hpt : ∀ x, avgTR B g x * B.card ≤ (B.filter fun b => z - b ∈ S).card := by
    intro x
    have h1 : avgTR B g x * B.card = (∑ a ∈ A₁, ∑ b ∈ B, indR S (x - a - b)) / A₁.card := by
      rw [avgTR, div_mul_cancel₀ _ hB0.ne']
      simp only [hg, avgConv]
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [sub_right_comm]
    rw [h1, div_le_iff₀ hA0]
    calc ∑ a ∈ A₁, ∑ b ∈ B, indR S (x - a - b)
        = ∑ a ∈ A₁, ((B.filter fun b => x - a - b ∈ S).card : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [indR]; rw [Finset.sum_boole]
      _ ≤ ∑ _a ∈ A₁, ((B.filter fun b => z - b ∈ S).card : ℝ) :=
          Finset.sum_le_sum fun a _ => hz (x - a) (Finset.mem_univ _)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum : (∑ x ∈ A₂, avgTR B g x) * B.card ≤
      A₂.card * ((B.filter fun b => z - b ∈ S).card : ℝ) := by
    rw [Finset.sum_mul]
    calc ∑ x ∈ A₂, avgTR B g x * B.card ≤
          ∑ _x ∈ A₂, ((B.filter fun b => z - b ∈ S).card : ℝ) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have : ∑ x ∈ A₂, g x - η * (A₂.card : ℝ) ^ (1 - 1 / q) ≤ ∑ x ∈ A₂, avgTR B g x := by
    have := Finset.sum_sub_distrib (s := A₂) (f := g) (g := avgTR B g)
    linarith
  calc (∑ x ∈ A₂, g x - η * (A₂.card : ℝ) ^ (1 - 1 / q)) * B.card
      ≤ (∑ x ∈ A₂, avgTR B g x) * B.card := mul_le_mul_of_nonneg_right this hB0.le
    _ ≤ _ := hsum

/-- **Relative increment from a dense level set.** For any normaliser `D > 0` (for `A` inside a
Bohr set `B₀`, `D = |B₀|`): if a `(1 - δ)` fraction of `B` lies in
`{z : c ≤ D/|A|² · (1_A ∘ 1_A)(z)}` (`c ≥ 0`), then some `y ∈ A` has
`|A ∩ (y + B)| ≥ c (1 - δ) (|A|/D) |B|`. -/
theorem exists_dense_translate_of_levelSet_rel (A B : Finset G) (hA : A.Nonempty) {c δ D : ℝ}
    (hc : 0 ≤ c) (hD : 0 < D)
    (hS : (1 - δ) * B.card ≤ ((B.filter fun z =>
      c ≤ D / (A.card : ℝ) ^ 2 * autocorrR (indR A) z).card : ℝ)) :
    ∃ y ∈ A, c * (1 - δ) * ((A.card : ℝ) / D) * B.card ≤
      (B.filter fun z => y + z ∈ A).card := by
  by_contra hcon
  push Not at hcon
  have ha0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hnn : ∀ z, 0 ≤ D / (A.card : ℝ) ^ 2 * autocorrR (indR A) z :=
    fun z => mul_nonneg (by positivity) (autocorrR_indR_mem A z).1
  have h : c * (1 - δ) * B.card ≤ ∑ z ∈ B, D / (A.card : ℝ) ^ 2 * autocorrR (indR A) z := by
    calc c * (1 - δ) * B.card = c * ((1 - δ) * B.card) := by ring
      _ ≤ c * ((B.filter fun z =>
            c ≤ D / (A.card : ℝ) ^ 2 * autocorrR (indR A) z).card : ℝ) :=
          mul_le_mul_of_nonneg_left hS hc
      _ = ∑ _z ∈ B.filter (fun z =>
            c ≤ D / (A.card : ℝ) ^ 2 * autocorrR (indR A) z), c := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ B.filter (fun z => c ≤ D / (A.card : ℝ) ^ 2 * autocorrR (indR A) z),
            D / (A.card : ℝ) ^ 2 * autocorrR (indR A) z :=
          Finset.sum_le_sum fun z hz => (Finset.mem_filter.1 hz).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun z _ _ => hnn z
  rw [← Finset.mul_sum, sum_autocorrR_eq] at h
  have hlt := Finset.sum_lt_sum_of_nonempty hA hcon
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  set S := ∑ y ∈ A, ((B.filter fun z => y + z ∈ A).card : ℝ)
  have h2 : c * (1 - δ) * B.card * (A.card : ℝ) ^ 2 ≤ D * S := by
    have := mul_le_mul_of_nonneg_right h (sq_nonneg (A.card : ℝ))
    have e : D / (A.card : ℝ) ^ 2 * S * (A.card : ℝ) ^ 2 = D * S := by field_simp
    linarith
  have h3 : (A.card : ℝ) * (c * (1 - δ) * ((A.card : ℝ) / D) * B.card) * D =
      c * (1 - δ) * B.card * (A.card : ℝ) ^ 2 := by
    field_simp
  nlinarith [mul_lt_mul_of_pos_right hlt hD]

/-- **Local dense translate from correlation** (almost periodicity and local Chang inside a
Bohr set). Let `S₀ = B(Γ₀, ρ)` with `|B(Γ₀, ρ + s)| ≤ (1 + κ)|S₀|`, let `A₂ ⊆ Z`, and let the
regions satisfy `Z - y - j•(S₀ - S₀), Z - j•(S₀ - S₀) ⊆ Y` for `y ∈ B(Γ₀, s)`, `j ≤ k`. If
`∑_{x ∈ A₂} (μ_{A₁} ∗ 1_S)(x) ≥ (1 - δ)|A₂|` and the parameters satisfy the hypotheses of
`local_bohr_almostPeriods_Lp` (with `K = |A₁ + S₀|/|A₁|`), then there are `Λ`, `|Λ| < M`,
and `w` such that `B* = B(Γ₀ ∪ Λ, min s r)` has
`|{b ∈ B* : w - b ∈ S}| ≥ (1 - δ - E |A₂|^(-1/q)) |B*|`, where
`E = 4kε(3|Y|)^(1/q) + (((2κ/η + |Λ|r)² + 4ε'^(2k)) |S|)^(1/q)`. -/
theorem local_dense_translate_of_correlation [DecidableEq (AddChar G ℂ)]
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
    ∃ Λ : Finset (AddChar G ℂ), Λ.card < M ∧ ∃ w : G,
      (1 - δ - (2 * (k * ((3 * Y.card) ^ (1 / q) * (2 * ε))) +
          (((2 * κ / η + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * k)) * S.card) ^ (1 / q)) *
          (A₂.card : ℝ) ^ (-(1 / q))) * (bohr (Γ₀ ∪ Λ) (min s r)).card ≤
        ((bohr (Γ₀ ∪ Λ) (min s r)).filter fun b => w - b ∈ S).card := by
  have hq1 : (1 : ℝ) < q := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hf : ∀ y, 0 ≤ indR S y ∧ indR S y ≤ 1 := fun y => by
    by_cases hy : y ∈ S <;> simp [indR, hy]
  obtain ⟨Λ, hΛM, hper⟩ := local_bohr_almostPeriods_Lp A₁ hA₁ (indR S) hf Γ₀ hρ hs hr hreg
    Y hY n hε hq hsmall hε' hη0 hη1 M hM hηM k
  refine ⟨Λ, hΛM, ?_⟩
  set B := bohr (Γ₀ ∪ Λ) (min s r) with hB
  have hBne : B.Nonempty := ⟨0, zero_mem_bohr _ (le_min hs hr)⟩
  have hB0 : (0 : ℝ) < B.card := Nat.cast_pos.2 hBne.card_pos
  have hA₂0 : (0 : ℝ) < A₂.card := Nat.cast_pos.2 hA₂.card_pos
  set E := 2 * (k * ((3 * Y.card) ^ (1 / q) * (2 * ε))) +
    (((2 * κ / η + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * k)) * S.card) ^ (1 / q) with hE
  have hE0 : 0 ≤ E := by positivity
  have hper' : ∀ y ∈ B, ∑ z ∈ Z,
      |avgConv A₁ (indR S) z - avgConv A₁ (indR S) (z - y)| ^ q ≤ E ^ q := by
    intro y hy
    have hy0 : y ∈ bohr Γ₀ s :=
      bohr_mono (min_le_left s r) (bohr_anti Finset.subset_union_left hy)
    have h := hper y hy Z fun z hz j hj v hv => hZ z hz y hy0 j hj v hv
    rw [sum_indR] at h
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

end Erdos142Lean.KelleyMeka
