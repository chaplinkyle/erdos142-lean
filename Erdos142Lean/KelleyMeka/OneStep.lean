/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.BohrIncrement
import Erdos142Lean.KelleyMeka.Increment
import Erdos142Lean.KelleyMeka.Sifting

/-!
# Kelley–Meka: one density-increment step

From correlation to a dense level set on a Bohr translate, by Hölder with a large exponent.

Let `g = μ_{A₁} ∗ 1_S` and let every `y ∈ B` be an `L^q` almost period of `g` with error `η`
(unnormalised `ℓ^q(G)`). Then `⟨g, μ_{A₂}⟩` changes by at most `η |A₂|^(-1/q)` when `g` is
replaced by `μ_B ∗ g` (Hölder), and `μ_B ∗ g` is an average of the densities of `S` on
translates `z - B`. So some translate `z - B` meets `S` in at least
`(⟨g, μ_{A₂}⟩ - η |A₂|^(-1/q)) |B|` points (`exists_levelSet_dense_translate`). The loss
`|A₂|^(-1/q)` is harmless once `q ≥ log (N/|A₂|)`: this is how Kelley–Meka absorb the small
density of the sifted sets, and it makes a weighted (`L^q(μ_{A₂})`) Croot–Sisask unnecessary.

## Main results

* `Erdos142Lean.KelleyMeka.sum_sub_avgTR_le_holder`
* `Erdos142Lean.KelleyMeka.exists_levelSet_dense_translate`
* `Erdos142Lean.KelleyMeka.sum_avgConv_ge_of_pairs`: sifting gives the correlation.
* `Erdos142Lean.KelleyMeka.km_increment_step`: one Kelley–Meka density-increment step for a
  3-AP-free set, onto a translate of a Bohr set of logarithmic rank.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr Erdos142Lean.Fourier
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- Hölder step: if every `y ∈ B` has `∑ₓ |g x - g (x - y)|^q ≤ η^q` (`q > 1`, `η ≥ 0`), then
`∑_{x ∈ C} (g x - (μ_B ∗ g)(x)) ≤ η |C|^(1 - 1/q)`. -/
theorem sum_sub_avgTR_le_holder (B C : Finset G) (hB : B.Nonempty) (g : G → ℝ) {q η : ℝ}
    (hq : 1 < q) (hη : 0 ≤ η) (hper : ∀ y ∈ B, ∑ x, |g x - g (x - y)| ^ q ≤ η ^ q) :
    ∑ x ∈ C, (g x - avgTR B g x) ≤ η * (C.card : ℝ) ^ (1 - 1 / q) := by
  have hq0 : 0 < q := by linarith
  have hclose : ∑ x, |g x - avgTR B g x| ^ q ≤ η ^ q := sum_sub_avgTR_le B hB g hq.le hper
  have hhol := Real.inner_le_Lp_mul_Lq C (fun x => g x - avgTR B g x) (fun _ => (1 : ℝ))
    (Real.HolderConjugate.conjExponent hq)
  simp only [mul_one, abs_one, one_rpow, Finset.sum_const, nsmul_eq_mul] at hhol
  have hc : 1 / Real.conjExponent q = 1 - 1 / q := by
    unfold Real.conjExponent; field_simp
  rw [hc] at hhol
  have hLq : (∑ x ∈ C, |g x - avgTR B g x| ^ q) ^ (1 / q) ≤ η := by
    calc (∑ x ∈ C, |g x - avgTR B g x| ^ q) ^ (1 / q) ≤ (η ^ q) ^ (1 / q) :=
          rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity)
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
              fun _ _ _ => by positivity).trans hclose) (by positivity)
      _ = η := by rw [← rpow_mul hη, mul_one_div_cancel hq0.ne', rpow_one]
  exact hhol.trans (mul_le_mul_of_nonneg_right hLq (by positivity))

/-- **Dense level set on a Bohr translate.** Let `g = μ_{A₁} ∗ 1_S`, and let every `y ∈ B` have
`∑ₓ |g x - g (x - y)|^q ≤ η^q` (`q > 1`, `η ≥ 0`). Then there is `z` with
`(∑_{x ∈ A₂} g x - η |A₂|^(1 - 1/q)) |B| ≤ |A₂| · |{b ∈ B : z - b ∈ S}|`. -/
theorem exists_levelSet_dense_translate (A₁ A₂ S B : Finset G) (hA₁ : A₁.Nonempty)
    (hB : B.Nonempty) {q η : ℝ} (hq : 1 < q) (hη : 0 ≤ η)
    (hper : ∀ y ∈ B, ∑ x, |avgConv A₁ (indR S) x - avgConv A₁ (indR S) (x - y)| ^ q ≤ η ^ q) :
    ∃ z : G, (∑ x ∈ A₂, avgConv A₁ (indR S) x - η * (A₂.card : ℝ) ^ (1 - 1 / q)) * B.card ≤
      A₂.card * ((B.filter fun b => z - b ∈ S).card : ℝ) := by
  set g := avgConv A₁ (indR S) with hg
  have hhol := sum_sub_avgTR_le_holder B A₂ hB g hq hη hper
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image univ
    (fun z => ((B.filter fun b => z - b ∈ S).card : ℝ)) Finset.univ_nonempty
  refine ⟨z, ?_⟩
  have hB0 : (0 : ℝ) < B.card := Nat.cast_pos.2 hB.card_pos
  have hA0 : (0 : ℝ) < A₁.card := Nat.cast_pos.2 hA₁.card_pos
  -- `μ_B ∗ g ≤ max density / |B|` pointwise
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
    calc ∑ x ∈ A₂, avgTR B g x * B.card ≤ ∑ _x ∈ A₂, ((B.filter fun b => z - b ∈ S).card : ℝ) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have : ∑ x ∈ A₂, g x - η * (A₂.card : ℝ) ^ (1 - 1 / q) ≤ ∑ x ∈ A₂, avgTR B g x := by
    have := Finset.sum_sub_distrib (s := A₂) (f := g) (g := avgTR B g)
    linarith
  calc (∑ x ∈ A₂, g x - η * (A₂.card : ℝ) ^ (1 - 1 / q)) * B.card
      ≤ (∑ x ∈ A₂, avgTR B g x) * B.card := mul_le_mul_of_nonneg_right this hB0.le
    _ ≤ _ := hsum

/-- **Correlation from sifting.** If at most `δ |C|²` pairs `(a, b) ∈ C²` have `b - a ∈ L`,
then with `S` the complement of `L`, `∑_{x ∈ C} (μ_C ∗ 1_S)(x) ≥ (1 - δ) |C|`. -/
lemma sum_avgConv_ge_of_pairs (C L : Finset G) (hC : C.Nonempty) {δ : ℝ}
    (h : ∑ a ∈ C, ∑ b ∈ C, (if b - a ∈ L then (1 : ℝ) else 0) ≤ δ * (C.card : ℝ) ^ 2) :
    (1 - δ) * C.card ≤ ∑ x ∈ C, avgConv C (indR (univ.filter (· ∉ L))) x := by
  have hC0 : (0 : ℝ) < C.card := Nat.cast_pos.2 hC.card_pos
  have hind : ∀ y, indR (univ.filter (· ∉ L)) y = 1 - (if y ∈ L then (1 : ℝ) else 0) := by
    intro y; by_cases hy : y ∈ L <;> simp [indR, hy]
  have hsum : ∑ x ∈ C, avgConv C (indR (univ.filter (· ∉ L))) x =
      ((C.card : ℝ) ^ 2 - ∑ a ∈ C, ∑ b ∈ C, (if b - a ∈ L then (1 : ℝ) else 0)) / C.card := by
    simp only [avgConv, hind, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_comm (s := C) (t := C)]
    ring
  rw [hsum, le_div_iff₀ hC0]
  nlinarith

set_option maxHeartbeats 400000 in
-- The proof assembles sifting, almost periodicity, Chang and the increment in one place.
/-- **One Kelley–Meka density-increment step.** Let `G` have `x ↦ 2x` injective, and let
`A ⊆ G` be 3-AP-free with `α = |A|/N`, satisfying the hypotheses of
`exists_sifted_of_threeAPFree` (`m`, `p`). Let `n, ε, q, ε', ρ, k` satisfy the hypotheses of
`bohr_almostPeriods_Lp`. Then there is a set `Λ` of characters with
`ε'² |Λ| ≤ 2 (log 2 + (n+1) log (4 (8/(9α))^p))` and a translate `w - B` of
`B = B(Λ, ρ/(|Λ|+1))` with
`|A ∩ (w - B)| ≥ (17/16) (1 - 4 (17/18)^p - Err) α |B|`, where
`Err = (4kε 3^(1/q) + (ρ² + 4ε'^(2k))^(1/q)) (4 (8/(9α))^p)^(1/q)`. -/
theorem km_increment_step (hinj : Function.Injective fun x : G => x + x) (A : Finset G)
    (hA : ThreeAPFree (A : Set G)) (hdense : 2 * (Fintype.card G : ℝ) ≤ (A.card : ℝ) ^ 2)
    {m p : ℕ} (hm : 1 ≤ m) (hα : (Fintype.card G : ℝ) ≤ A.card * 4 ^ (m + 1))
    (hp : 4 * ((Fintype.card G : ℝ) / A.card) ^ (2 * m + 3) * (9 / 8) ^ p ≤
      (1 / 4) ^ (2 * m + 3) * (19 / 16) ^ p)
    (n : ℕ) {ε q : ℝ} (hε : 0 < ε) (hq : 2 ≤ q)
    (hsmall : 4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ (2 * ε) ^ q)
    {ε' ρ : ℝ} (hε' : 0 < ε') (hρ : 0 ≤ ρ) (k : ℕ) :
    ∃ Λ : Finset (AddChar G ℂ),
      ε' ^ 2 * Λ.card ≤ 2 * (log 2 + (n + 1) *
        log (4 * (8 * Fintype.card G / (9 * A.card)) ^ p)) ∧
      ∃ w : G, 17 / 16 * (1 - 4 * (17 / 18) ^ p -
          (4 * k * ε * 3 ^ (1 / q) + (ρ ^ 2 + 4 * ε' ^ (2 * k)) ^ (1 / q)) *
            (4 * (8 * Fintype.card G / (9 * A.card)) ^ p) ^ (1 / q)) *
          ((A.card : ℝ) / Fintype.card G) * (bohr Λ (ρ / (Λ.card + 1))).card ≤
        ((bohr Λ (ρ / (Λ.card + 1))).filter fun b => w - b ∈ A).card := by
  classical
  set N : ℝ := (Fintype.card G : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hq1 : (1 : ℝ) < q := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  -- sifting
  obtain ⟨s, hsize, hpairs⟩ := exists_sifted_of_threeAPFree hinj A hA hdense hm hα hp
  set As := siftSet A s with hAs
  set L := univ.filter (fun x => N / (A.card : ℝ) ^ 2 * autocorrR (indR A) x ≤ 17 / 16) with hL
  set S := univ.filter (· ∉ L) with hS
  have hA0 : (0 : ℝ) < A.card := by
    have : (0 : ℝ) < (A.card : ℝ) ^ 2 := by nlinarith
    rcases (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card).lt_or_eq with h | h
    · exact h
    · rw [← h] at this; simp at this
  have hAne : A.Nonempty := Finset.card_pos.1 (by exact_mod_cast hA0)
  have hpos : 0 < N * (9 / 8 * (A.card / N)) ^ p / 4 := by positivity
  have hAs0 : (0 : ℝ) < As.card := hpos.trans hsize
  have hAsne : As.Nonempty := Finset.card_pos.1 (by exact_mod_cast hAs0)
  have hcorr := sum_avgConv_ge_of_pairs As L hAsne hpairs.le
  rw [← hS] at hcorr
  -- almost periods
  have hf : ∀ y, 0 ≤ indR S y ∧ indR S y ≤ 1 := fun y => by
    by_cases hy : y ∈ S <;> simp [indR, hy]
  obtain ⟨T, hT1, Λ, hcard, hper⟩ :=
    bohr_almostPeriods_Lp As hAsne (indR S) hf n hε hq hsmall hε' hρ k
  set B := bohr Λ (ρ / (Λ.card + 1)) with hB
  have hBne : B.Nonempty := ⟨0, zero_mem_bohr Λ (by positivity)⟩
  have hB0 : (0 : ℝ) < B.card := Nat.cast_pos.2 hBne.card_pos
  set c0 := 4 * k * ε * 3 ^ (1 / q) + (ρ ^ 2 + 4 * ε' ^ (2 * k)) ^ (1 / q) with hc0
  have hc00 : 0 ≤ c0 := by positivity
  set E := 2 * (k * ((3 * N) ^ (1 / q) * (2 * ε))) +
    ((ρ ^ 2 + 4 * ε' ^ (2 * k)) * N) ^ (1 / q) with hE
  have hEc : E = c0 * N ^ (1 / q) := by
    rw [hE, hc0, mul_rpow (by norm_num) hN0.le, mul_rpow (by positivity) hN0.le]; ring
  have hE0 : 0 ≤ E := by rw [hEc]; positivity
  have hper' : ∀ y ∈ B, ∑ x, |avgConv As (indR S) x - avgConv As (indR S) (x - y)| ^ q ≤
      E ^ q := by
    intro y hy
    have h := hper y hy
    set U := ∑ x, |avgConv As (indR S) x - avgConv As (indR S) (x - y)| ^ q
    have hU0 : 0 ≤ U := Finset.sum_nonneg fun _ _ => by positivity
    have hUeq : U = (U ^ (1 / q)) ^ q := by
      rw [← rpow_mul hU0, one_div_mul_cancel hq0.ne', rpow_one]
    rw [hUeq]
    exact rpow_le_rpow (rpow_nonneg hU0 _) h hq0.le
  -- dense level set on a translate
  obtain ⟨z, hz⟩ := exists_levelSet_dense_translate As As S B hAsne hBne hq1 hE0 hper'
  -- the error term
  set R := 4 * (8 * N / (9 * A.card)) ^ p with hR
  have hNAs : N / As.card ≤ R := by
    rw [div_le_iff₀ hAs0, hR]
    have h1 : N * (9 / 8 * (A.card / N)) ^ p / 4 < As.card := hsize
    have key : (8 * N / (9 * A.card)) ^ p * (9 / 8 * (A.card / N)) ^ p = 1 := by
      rw [← mul_pow, show (8 * N / (9 * A.card)) * (9 / 8 * (A.card / N)) = 1 by field_simp,
        one_pow]
    have h2 : 4 * (8 * N / (9 * A.card)) ^ p * (N * (9 / 8 * (A.card / N)) ^ p / 4) = N := by
      calc 4 * (8 * N / (9 * A.card)) ^ p * (N * (9 / 8 * (A.card / N)) ^ p / 4)
          = N * ((8 * N / (9 * A.card)) ^ p * (9 / 8 * (A.card / N)) ^ p) := by ring
        _ = N := by rw [key, mul_one]
    have hR0 : 0 ≤ 4 * (8 * N / (9 * A.card)) ^ p := by positivity
    nlinarith
  have herr : E * (As.card : ℝ) ^ (1 - 1 / q) ≤ c0 * R ^ (1 / q) * As.card := by
    have h1 : (As.card : ℝ) ^ (1 - 1 / q) = As.card * (As.card : ℝ) ^ (-(1 / q)) := by
      rw [sub_eq_add_neg, rpow_add hAs0, rpow_one]
    have h2 : N ^ (1 / q) * (As.card : ℝ) ^ (-(1 / q)) = (N / As.card) ^ (1 / q) := by
      rw [div_rpow hN0.le hAs0.le, rpow_neg hAs0.le, ← div_eq_mul_inv]
    have h3 : (N / As.card) ^ (1 / q) ≤ R ^ (1 / q) :=
      rpow_le_rpow (by positivity) hNAs (by positivity)
    rw [hEc, h1]
    calc c0 * N ^ (1 / q) * (As.card * (As.card : ℝ) ^ (-(1 / q)))
        = c0 * (N ^ (1 / q) * (As.card : ℝ) ^ (-(1 / q))) * As.card := by ring
      _ = c0 * (N / As.card) ^ (1 / q) * As.card := by rw [h2]
      _ ≤ c0 * R ^ (1 / q) * As.card := by gcongr
  -- level-set fraction on `z - B`
  set δ' := 4 * (17 / 18) ^ p + c0 * R ^ (1 / q) with hδ'
  have hfrac : (1 - δ') * B.card ≤ ((B.filter fun b => z - b ∈ S).card : ℝ) := by
    have hexp : (1 - δ') * As.card =
        (1 - 4 * (17 / 18) ^ p) * As.card - c0 * R ^ (1 / q) * As.card := by rw [hδ']; ring
    have h1 : (1 - δ') * As.card ≤ ∑ x ∈ As, avgConv As (indR S) x - E *
        (As.card : ℝ) ^ (1 - 1 / q) := by rw [hexp]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hB0.le
    have h3 : (1 - δ') * B.card * As.card ≤ ((B.filter fun b => z - b ∈ S).card : ℝ) *
        As.card := by
      calc (1 - δ') * B.card * As.card = (1 - δ') * As.card * B.card := by ring
        _ ≤ _ := h2
        _ ≤ _ := hz
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 hAs0
  -- transport to `B' = z - B`
  set B' := B.image (fun b => z - b) with hB'
  have hinjz : Function.Injective (fun b : G => z - b) := fun a b h => by simpa using h
  have hB'card : B'.card = B.card := Finset.card_image_of_injective _ hinjz
  have hlev : (1 - δ') * B'.card ≤ ((B'.filter fun w =>
      17 / 16 ≤ N / (A.card : ℝ) ^ 2 * autocorrR (indR A) w).card : ℝ) := by
    rw [hB'card]
    refine hfrac.trans ?_
    have hsub : (B.filter fun b => z - b ∈ S).image (fun b => z - b) ⊆ B'.filter fun w =>
        17 / 16 ≤ N / (A.card : ℝ) ^ 2 * autocorrR (indR A) w := by
      intro w hw
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨hbB, hbS⟩ := Finset.mem_filter.1 hb
      refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hbB, ?_⟩
      rw [hS, hL] at hbS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hbS
      exact hbS.le
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinjz] at this
    exact_mod_cast this
  obtain ⟨y, -, hy⟩ := exists_dense_translate_of_levelSet A B' hAne (by norm_num) hlev
  refine ⟨Λ, ?_, y + z, ?_⟩
  · -- rank bound
    have hT0 : (0 : ℝ) < T.card := by
      have : (0 : ℝ) < (As.card : ℝ) ^ (n + 1) := pow_pos hAs0 _
      by_contra h0
      push Not at h0
      have : (T.card : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
      rw [this, mul_zero] at hT1; linarith
    have hdiff : ((As - As).card : ℝ) ≤ N := by
      rw [hN]; exact_mod_cast Finset.card_le_univ _
    have hTlow : (As.card : ℝ) ^ (n + 1) ≤ 2 * N ^ n * T.card :=
      hT1.trans (by gcongr)
    have hlogT : log (N / T.card) ≤ log 2 + (n + 1) * log R := by
      have h1 : N / T.card ≤ 2 * R ^ (n + 1) := by
        rw [div_le_iff₀ hT0]
        have h2 : N ^ (n + 1) ≤ R ^ (n + 1) * (As.card : ℝ) ^ (n + 1) := by
          rw [← mul_pow]; gcongr; rwa [div_le_iff₀ hAs0] at hNAs
        have h3 : N * (As.card : ℝ) ^ (n + 1) ≤ N * (2 * N ^ n * T.card) :=
          mul_le_mul_of_nonneg_left hTlow hN0.le
        have h4 : N * (2 * N ^ n * T.card) = 2 * N ^ (n + 1) * T.card := by ring
        have h5 : 0 < (As.card : ℝ) ^ (n + 1) := pow_pos hAs0 _
        have h6 : N * (As.card : ℝ) ^ (n + 1) ≤
            (2 * R ^ (n + 1) * T.card) * (As.card : ℝ) ^ (n + 1) := by
          calc N * (As.card : ℝ) ^ (n + 1) ≤ 2 * N ^ (n + 1) * T.card := h4 ▸ h3
            _ ≤ 2 * (R ^ (n + 1) * (As.card : ℝ) ^ (n + 1)) * T.card := by gcongr
            _ = _ := by ring
        exact le_of_mul_le_mul_right h6 h5
      have hR0 : 0 < R := by rw [hR]; positivity
      calc log (N / T.card) ≤ log (2 * R ^ (n + 1)) :=
            log_le_log (by positivity) h1
        _ = log 2 + (n + 1) * log R := by
            rw [log_mul (by norm_num) (by positivity), log_pow]; push_cast; ring
    linarith
  · -- the increment
    have hcount : (B'.filter fun w => y + w ∈ A).card =
        (B.filter fun b => y + z - b ∈ A).card := by
      rw [hB', Finset.filter_image, Finset.card_image_of_injective _ hinjz]
      congr 1
      ext b; simp [add_sub_assoc]
    rw [hB'card, hcount] at hy
    calc 17 / 16 * (1 - 4 * (17 / 18) ^ p - c0 * R ^ (1 / q)) * ((A.card : ℝ) / N) * B.card
        = 17 / 16 * (1 - δ') * ((A.card : ℝ) / N) * B.card := by rw [hδ']; ring
      _ ≤ _ := hy

end Erdos142Lean.KelleyMeka
