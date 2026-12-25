/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Cantor-product density-increment barrier

Formalizes Barrier #3 (`M = O(1)` density increment per outer step for counting-robust
`Λ₃ ≤ 1/2` propositions), complementing Round 77 (`shao_lp_barrier_at_sublinear_p`) and
Round 78 (`hkl_twofold_ap_codim_barrier`).

## Construction
Let `cantor27 = {0, 1, 3, 4, 9, 10, 12, 13} ⊆ ZMod 27` (the base-3 digits `{0, 1}` set
`{0, 1} + 3{0, 1} + 9{0, 1}`).
1. `|cantor27| = 8` and every 3AP `a + c = 2b` in `cantor27` is trivial (`a = b = c`),
   so `cantor27` has exactly `8` three-term progressions and
   `Λ₃(cantor27) = (8 / 27²) / (8 / 27)³ = 27 / 64 < 1 / 2`.
2. For every `x : ZMod 27`, `|{a ∈ cantor27 : a + x ∈ cantor27}| ≤ 8`, so the normalized
   self-convolution satisfies `(μ_H ∘ μ_H)(x) ≤ 27 / 8 < 4`.
3. Lifting to `H_M = cantor27 ×ˢ univ ⊆ ZMod 27 × ZMod M` for any `M ≥ 1` (`[NeZero M]`)
   preserves density `8 / 27`, exact 3AP count `8 M²`, `Λ₃(H_M) = 27 / 64 < 1 / 2`,
   pointwise self-convolution `(μ_{H_M} ∘ μ_{H_M})(x) ≤ 27 / 8 < 4`, and `Lᵖ` norm
   `‖μ_{H_M} ∘ μ_{H_M}‖_p ≤ 27 / 8 < 4` for every `p ≥ 1`.
-/

noncomputable section

namespace Erdos142Lean.KelleyMeka.CantorBarrier

open Finset

/-! ### 1. General definitions on finite additive abelian groups -/

/-- Set of 3-term arithmetic progression triples `(a, b, c) ∈ H³` with `a + c = 2b`. -/
def threeAPTriples {G : Type*} [AddCommGroup G] [DecidableEq G] (H : Finset G) :
    Finset (G × G × G) :=
  (H ×ˢ H ×ˢ H).filter fun t => t.1 + t.2.2 = 2 • t.2.1

/-- Number of 3-term arithmetic progressions `(a, b, c) ∈ H³` with `a + c = 2b`
    (including trivial progressions `a = b = c`). -/
def threeAPCount {G : Type*} [AddCommGroup G] [DecidableEq G] (H : Finset G) : ℕ :=
  (threeAPTriples H).card

/-- Density `|H| / |G|` of a finite subset `H ⊆ G`. -/
def density {G : Type*} [Fintype G] (H : Finset G) : ℝ :=
  (H.card : ℝ) / (Fintype.card G : ℝ)

/-- Normalized 3AP ratio `Λ₃(H) = (threeAPCount H / |G|²) / (|H| / |G|)³`. -/
def lambda3 {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] (H : Finset G) : ℝ :=
  ((threeAPCount H : ℝ) / (Fintype.card G : ℝ) ^ 2) / (density H) ^ 3

/-- Self-convolution count `|{a ∈ H : a + x ∈ H}|`. -/
def convCount {G : Type*} [AddCommGroup G] [DecidableEq G] (H : Finset G) (x : G) : ℕ :=
  (H.filter fun a => a + x ∈ H).card

/-- Normalized self-convolution `(μ_H ∘ μ_H)(x) = |G| · |{a ∈ H : a + x ∈ H}| / |H|²`. -/
def normConv {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (H : Finset G) (x : G) : ℝ :=
  (Fintype.card G : ℝ) * (convCount H x : ℝ) / (H.card : ℝ) ^ 2

/-- Normalized `Lᵖ` norm `(𝔼_{x ∈ G} |f(x)|ᵖ)^(1/p)` on a finite type `G`. -/
def lpNorm {G : Type*} [Fintype G] (f : G → ℝ) (p : ℝ) : ℝ :=
  ((∑ x : G, |f x| ^ p) / (Fintype.card G : ℝ)) ^ (1 / p)

/-- Pointwise upper bound `0 ≤ f(x) ≤ B` implies `‖f‖_p ≤ B` for all `p ≥ 1`. -/
theorem lpNorm_le_of_bound {G : Type*} [Fintype G] [Nonempty G]
    {f : G → ℝ} {B p : ℝ} (hp : 1 ≤ p) (hB : 0 ≤ B)
    (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) :
    lpNorm f p ≤ B := by
  have hp0 : 0 < p := by linarith
  have hpne : p ≠ 0 := ne_of_gt hp0
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := G)
  have hsum : ∑ x : G, |f x| ^ p ≤ (Fintype.card G : ℝ) * B ^ p := by
    calc ∑ x : G, |f x| ^ p
        ≤ ∑ _x : G, B ^ p := by
          refine sum_le_sum fun x _ => ?_
          rw [abs_of_nonneg (hf0 x)]
          exact Real.rpow_le_rpow (hf0 x) (hfB x) (le_of_lt hp0)
      _ = (Fintype.card G : ℝ) * B ^ p := by simp
  have havg : (∑ x : G, |f x| ^ p) / (Fintype.card G : ℝ) ≤ B ^ p := by
    rw [div_le_iff₀ hcard_pos]
    linarith
  have havg_nonneg : 0 ≤ (∑ x : G, |f x| ^ p) / (Fintype.card G : ℝ) := by
    refine div_nonneg (sum_nonneg fun x _ => ?_) (le_of_lt hcard_pos)
    exact Real.rpow_nonneg (abs_nonneg _) p
  unfold lpNorm
  calc ((∑ x : G, |f x| ^ p) / (Fintype.card G : ℝ)) ^ (1 / p)
      ≤ (B ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow havg_nonneg havg (by positivity)
    _ = B ^ (p * (1 / p)) := (Real.rpow_mul hB p (1 / p)).symm
    _ = B := by rw [mul_one_div_cancel hpne, Real.rpow_one]

/-! ### 2. Base Cantor set in `ZMod 27` -/

/-- The base-3 Cantor set `{0, 1} + 3{0, 1} + 9{0, 1} ⊆ ZMod 27`. -/
def cantor27 : Finset (ZMod 27) := {0, 1, 3, 4, 9, 10, 12, 13}

theorem cantor27_card : cantor27.card = 8 := by
  decide

theorem cantor27_density : density cantor27 = 8 / 27 := by
  unfold density
  rw [cantor27_card, ZMod.card]
  norm_num

/-- Every 3-term arithmetic progression in `cantor27` is trivial. -/
theorem cantor27_only_trivial_3ap :
    ∀ a ∈ cantor27, ∀ b ∈ cantor27, ∀ c ∈ cantor27,
      a + c = 2 * b → a = b ∧ b = c := by
  decide

/-- The exact number of 3-term arithmetic progressions in `cantor27` is `8`. -/
theorem cantor27_threeAP_count : threeAPCount cantor27 = 8 := by
  unfold threeAPCount threeAPTriples
  have hbij : ((cantor27 ×ˢ cantor27 ×ˢ cantor27).filter fun t => t.1 + t.2.2 = 2 • t.2.1).card =
      cantor27.card := by
    symm
    refine Finset.card_bij (fun a _ => (a, a, a)) ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, mem_product]
      exact ⟨⟨ha, ha, ha⟩, (two_nsmul a).symm⟩
    · intro a₁ _ a₂ _ h
      exact congrArg Prod.fst h
    · intro t ht
      simp only [mem_filter, mem_product] at ht
      rcases ht with ⟨⟨ha, hb, hc⟩, heq⟩
      have heq' : t.1 + t.2.2 = 2 * t.2.1 := by simpa [two_nsmul, two_mul] using heq
      have htriv := cantor27_only_trivial_3ap t.1 ha t.2.1 hb t.2.2 hc heq'
      refine ⟨t.1, ha, ?_⟩
      rcases t with ⟨a, b, c⟩
      simp only at htriv ⊢
      exact Prod.ext rfl (Prod.ext htriv.1 (htriv.1.trans htriv.2))
  rw [hbij, cantor27_card]

/-- Normalized 3AP ratio of `cantor27` is `27 / 64`. -/
theorem cantor27_lambda3_eq : lambda3 cantor27 = 27 / 64 := by
  unfold lambda3
  rw [cantor27_threeAP_count, cantor27_density, ZMod.card]
  norm_num

/-- `Λ₃(cantor27) < 1 / 2`. -/
theorem cantor27_lambda3_lt_half : lambda3 cantor27 < 1 / 2 := by
  rw [cantor27_lambda3_eq]
  norm_num

/-- Pointwise self-convolution count bound in `cantor27`: at most `8`. -/
theorem cantor27_convCount_le (x : ZMod 27) : convCount cantor27 x ≤ 8 := by
  unfold convCount
  calc (cantor27.filter fun a => a + x ∈ cantor27).card
      ≤ cantor27.card := card_filter_le _ _
    _ = 8 := cantor27_card

/-- Normalized self-convolution of `cantor27` is bounded by `27 / 8`. -/
theorem cantor27_normConv_le (x : ZMod 27) : normConv cantor27 x ≤ 27 / 8 := by
  unfold normConv
  rw [cantor27_card, ZMod.card]
  have hle : (convCount cantor27 x : ℝ) ≤ 8 := by
    exact_mod_cast cantor27_convCount_le x
  norm_num
  linarith

/-- Normalized self-convolution of `cantor27` is strictly less than `4`. -/
theorem cantor27_normConv_lt_four (x : ZMod 27) : normConv cantor27 x < 4 := by
  linarith [cantor27_normConv_le x]

/-! ### 3. Product lift to `ZMod 27 × ZMod M` for arbitrary `M ≥ 1` -/

/-- Product lift `H_M = cantor27 ×ˢ univ ⊆ ZMod 27 × ZMod M`. -/
def cantorProd (M : ℕ) [NeZero M] : Finset (ZMod 27 × ZMod M) :=
  cantor27 ×ˢ (Finset.univ : Finset (ZMod M))

theorem cantorProd_card (M : ℕ) [NeZero M] : (cantorProd M).card = 8 * M := by
  unfold cantorProd
  rw [card_product, cantor27_card, card_univ, ZMod.card]

theorem cantorProd_density (M : ℕ) [NeZero M] : density (cantorProd M) = 8 / 27 := by
  unfold density
  rw [cantorProd_card, Fintype.card_prod, ZMod.card, ZMod.card]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  push_cast
  field_simp

/-- Exact 3AP count in `H_M = cantor27 ×ˢ ZMod M` is `8 * M²` for every `M ≥ 1`
    (including even `M`, since `c₂ = 2 b₂ - a₂` is uniquely determined). -/
theorem cantorProd_threeAP_count (M : ℕ) [NeZero M] :
    threeAPCount (cantorProd M) = 8 * M ^ 2 := by
  unfold threeAPCount threeAPTriples
  let dom : Finset (ZMod 27 × ZMod M × ZMod M) :=
    cantor27 ×ˢ (Finset.univ : Finset (ZMod M)) ×ˢ (Finset.univ : Finset (ZMod M))
  have hbij :
      ((cantorProd M ×ˢ cantorProd M ×ˢ cantorProd M).filter fun t =>
          t.1 + t.2.2 = 2 • t.2.1).card = dom.card := by
    symm
    refine Finset.card_bij
      (fun u _ => ((u.1, u.2.1), (u.1, u.2.2), (u.1, 2 * u.2.2 - u.2.1))) ?_ ?_ ?_
    · intro u hu
      simp only [dom, mem_product, mem_univ, and_true] at hu
      simp only [cantorProd, mem_filter, mem_product, mem_univ, and_true]
      refine ⟨⟨hu, hu, hu⟩, ?_⟩
      ext
      · change u.1 + u.1 = (2 • (u.1, u.2.2)).1
        simp [two_mul]
      · change u.2.1 + (2 * u.2.2 - u.2.1) = (2 • (u.1, u.2.2)).2
        simp [add_sub_cancel]
    · intro u₁ _ u₂ _ h
      have h1 : u₁.1 = u₂.1 := congrArg (fun t => t.1.1) h
      have h2 : u₁.2.1 = u₂.2.1 := congrArg (fun t => t.1.2) h
      have h3 : u₁.2.2 = u₂.2.2 := congrArg (fun t => t.2.1.2) h
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro t ht
      simp only [cantorProd, mem_filter, mem_product, mem_univ, and_true] at ht
      rcases t with ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩
      rcases ht with ⟨⟨ha₁, hb₁, hc₁⟩, heq⟩
      have heq1 : a₁ + c₁ = 2 * b₁ := by
        have := congrArg Prod.fst heq
        simpa [two_nsmul, two_mul] using this
      have heq2 : a₂ + c₂ = 2 * b₂ := by
        have := congrArg Prod.snd heq
        simpa [two_nsmul, two_mul] using this
      have htriv := cantor27_only_trivial_3ap a₁ ha₁ b₁ hb₁ c₁ hc₁ heq1
      have hc2 : c₂ = 2 * b₂ - a₂ := eq_sub_of_add_eq' heq2
      refine ⟨(a₁, a₂, b₂), ?_, ?_⟩
      · simp only [dom, mem_product, mem_univ, and_true]
        exact ha₁
      · refine Prod.ext rfl (Prod.ext ?_ ?_)
        · exact Prod.ext htriv.1 rfl
        · exact Prod.ext (htriv.1.trans htriv.2) hc2.symm
  rw [hbij]
  simp only [dom, card_product, cantor27_card, card_univ, ZMod.card]
  ring

/-- Normalized 3AP ratio of `H_M` is `27 / 64` for every `M ≥ 1`. -/
theorem cantorProd_lambda3_eq (M : ℕ) [NeZero M] :
    lambda3 (cantorProd M) = 27 / 64 := by
  unfold lambda3
  rw [cantorProd_threeAP_count, cantorProd_density, Fintype.card_prod, ZMod.card, ZMod.card]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  push_cast
  field_simp
  ring

/-- `Λ₃(H_M) < 1 / 2` for every `M ≥ 1`. -/
theorem cantorProd_lambda3_lt_half (M : ℕ) [NeZero M] :
    lambda3 (cantorProd M) < 1 / 2 := by
  rw [cantorProd_lambda3_eq]
  norm_num

/-- Self-convolution count in `H_M` factors as `convCount cantor27 x.1 * M`. -/
theorem cantorProd_convCount_eq (M : ℕ) [NeZero M] (x : ZMod 27 × ZMod M) :
    convCount (cantorProd M) x = convCount cantor27 x.1 * M := by
  unfold convCount cantorProd
  have hset :
      ((cantor27 ×ˢ (Finset.univ : Finset (ZMod M))).filter fun a =>
          a + x ∈ cantor27 ×ˢ (Finset.univ : Finset (ZMod M))) =
      (cantor27.filter fun a₁ => a₁ + x.1 ∈ cantor27) ×ˢ (Finset.univ : Finset (ZMod M)) := by
    ext ⟨a₁, a₂⟩
    simp [Prod.fst_add]
  rw [hset, card_product, card_univ, ZMod.card]

/-- Pointwise self-convolution count bound in `H_M`: at most `8 * M`. -/
theorem cantorProd_convCount_le (M : ℕ) [NeZero M] (x : ZMod 27 × ZMod M) :
    convCount (cantorProd M) x ≤ 8 * M := by
  rw [cantorProd_convCount_eq]
  exact Nat.mul_le_mul_right M (cantor27_convCount_le x.1)

/-- Normalized self-convolution of `H_M` equals that of `cantor27` at `x.1`. -/
theorem cantorProd_normConv_eq (M : ℕ) [NeZero M] (x : ZMod 27 × ZMod M) :
    normConv (cantorProd M) x = normConv cantor27 x.1 := by
  unfold normConv
  rw [cantorProd_convCount_eq, cantorProd_card, cantor27_card,
      Fintype.card_prod, ZMod.card, ZMod.card]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  push_cast
  field_simp

/-- Normalized self-convolution of `H_M` is nonneg everywhere. -/
theorem cantorProd_normConv_nonneg (M : ℕ) [NeZero M] (x : ZMod 27 × ZMod M) :
    0 ≤ normConv (cantorProd M) x := by
  unfold normConv
  positivity

/-- Normalized self-convolution of `H_M` is at most `27 / 8` everywhere. -/
theorem cantorProd_normConv_le (M : ℕ) [NeZero M] (x : ZMod 27 × ZMod M) :
    normConv (cantorProd M) x ≤ 27 / 8 := by
  rw [cantorProd_normConv_eq]
  exact cantor27_normConv_le x.1

/-- Normalized self-convolution of `H_M` is strictly less than `4` everywhere. -/
theorem cantorProd_normConv_lt_four (M : ℕ) [NeZero M] (x : ZMod 27 × ZMod M) :
    normConv (cantorProd M) x < 4 := by
  linarith [cantorProd_normConv_le M x]

/-- `Lᵖ` norm of the normalized self-convolution of `H_M` is at most `27 / 8` for all `p ≥ 1`. -/
theorem cantorProd_normConv_lpNorm_le (M : ℕ) [NeZero M] {p : ℝ} (hp : 1 ≤ p) :
    lpNorm (normConv (cantorProd M)) p ≤ 27 / 8 :=
  lpNorm_le_of_bound hp (by norm_num)
    (cantorProd_normConv_nonneg M) (cantorProd_normConv_le M)

/-- `Lᵖ` norm of the normalized self-convolution of `H_M` is strictly less than `4`
    for all `p ≥ 1`. -/
theorem cantorProd_normConv_lpNorm_lt_four (M : ℕ) [NeZero M] {p : ℝ} (hp : 1 ≤ p) :
    lpNorm (normConv (cantorProd M)) p < 4 := by
  linarith [cantorProd_normConv_lpNorm_le M hp]

/-! ### 4. Packaged main barrier theorem -/

/-- **Cantor-product density-increment barrier (Barrier #3).**
    For every `M ≥ 1` (`[NeZero M]`), there exists a set `H ⊆ ZMod 27 × ZMod M` of density
    `8 / 27` with `Λ₃(H) = 27 / 64 < 1 / 2` whose normalized self-convolution satisfies
    `(μ_H ∘ μ_H)(x) ≤ 27 / 8 < 4` everywhere and `‖μ_H ∘ μ_H‖_p ≤ 27 / 8 < 4` for all `p ≥ 1`. -/
theorem cantor_density_increment_barrier (M : ℕ) [NeZero M] :
    ∃ H : Finset (ZMod 27 × ZMod M),
      density H = 8 / 27 ∧
      lambda3 H = 27 / 64 ∧
      lambda3 H < 1 / 2 ∧
      (∀ x, normConv H x ≤ 27 / 8) ∧
      (∀ x, normConv H x < 4) ∧
      (∀ p : ℝ, 1 ≤ p →
        lpNorm (normConv H) p ≤ 27 / 8 ∧ lpNorm (normConv H) p < 4) :=
  ⟨cantorProd M,
    cantorProd_density M,
    cantorProd_lambda3_eq M,
    cantorProd_lambda3_lt_half M,
    cantorProd_normConv_le M,
    cantorProd_normConv_lt_four M,
    fun _ hp => ⟨cantorProd_normConv_lpNorm_le M hp, cantorProd_normConv_lpNorm_lt_four M hp⟩⟩

end Erdos142Lean.KelleyMeka.CantorBarrier
