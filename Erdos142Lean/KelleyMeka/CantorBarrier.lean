/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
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


/-! ### 5. Generalized `k`-dimensional Stanley cube in `Fin k → ZMod 3` -/

/-- The `k`-dimensional Stanley cube `{0, 1}^k ⊆ (Fin k → ZMod 3)`. -/
def stanleyCube (k : ℕ) : Finset (Fin k → ZMod 3) :=
  Fintype.piFinset fun _ : Fin k => ({0, 1} : Finset (ZMod 3))

theorem stanleyCube_card (k : ℕ) : (stanleyCube k).card = 2 ^ k := by
  unfold stanleyCube
  rw [Fintype.card_piFinset]
  have h01 : ({0, 1} : Finset (ZMod 3)).card = 2 := by decide
  simp [h01]

theorem stanleyCube_density (k : ℕ) : density (stanleyCube k) = (2 / 3 : ℝ) ^ k := by
  unfold density
  rw [stanleyCube_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ZMod.card]
  push_cast
  rw [div_pow]

/-- In `ZMod 3`, every 3-term arithmetic progression in `{0, 1}` is trivial. -/
theorem zmod3_bit_3ap {a b c : ZMod 3}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (h : a + c = 2 * b) : a = b ∧ b = c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    revert h <;> decide

/-- Every 3AP `(a, b, c)` in `stanleyCube k` is trivial (`a = b = c`). -/
theorem stanleyCube_only_trivial_3ap (k : ℕ)
    (a : Fin k → ZMod 3) (ha : a ∈ stanleyCube k)
    (b : Fin k → ZMod 3) (hb : b ∈ stanleyCube k)
    (c : Fin k → ZMod 3) (hc : c ∈ stanleyCube k)
    (h : a + c = 2 * b) : a = b ∧ b = c := by
  simp only [stanleyCube, Fintype.mem_piFinset, mem_insert, mem_singleton] at ha hb hc
  constructor <;> funext i
  · have hi : a i + c i = 2 * b i := by
      have := congrFun h i
      simpa [Pi.add_apply, Pi.mul_apply] using this
    exact (zmod3_bit_3ap (ha i) (hb i) (hc i) hi).1
  · have hi : a i + c i = 2 * b i := by
      have := congrFun h i
      simpa [Pi.add_apply, Pi.mul_apply] using this
    exact (zmod3_bit_3ap (ha i) (hb i) (hc i) hi).2

/-- Exact 3AP count in `stanleyCube k` is `2^k` (only trivial progressions `(a, a, a)`). -/
theorem stanleyCube_threeAP_count (k : ℕ) : threeAPCount (stanleyCube k) = 2 ^ k := by
  unfold threeAPCount threeAPTriples
  have hbij :
      ((stanleyCube k ×ˢ stanleyCube k ×ˢ stanleyCube k).filter fun t =>
          t.1 + t.2.2 = 2 • t.2.1).card = (stanleyCube k).card := by
    symm
    refine Finset.card_bij (fun a _ => (a, a, a)) ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, mem_product]
      exact ⟨⟨ha, ha, ha⟩, by simp [two_mul]⟩
    · intro a₁ _ a₂ _ h
      exact congrArg Prod.fst h
    · intro t ht
      simp only [mem_filter, mem_product] at ht
      rcases t with ⟨a, b, c⟩
      rcases ht with ⟨⟨ha, hb, hc⟩, heq⟩
      have heq' : a + c = 2 * b := by simpa [two_nsmul, two_mul] using heq
      have htriv := stanleyCube_only_trivial_3ap k a ha b hb c hc heq'
      refine ⟨a, ha, ?_⟩
      exact Prod.ext rfl (Prod.ext htriv.1 (htriv.1.trans htriv.2))
  rw [hbij, stanleyCube_card]

/-- Normalized 3AP ratio of `stanleyCube k` is `(3 / 4)^k`. -/
theorem stanleyCube_lambda3_eq (k : ℕ) : lambda3 (stanleyCube k) = (3 / 4 : ℝ) ^ k := by
  unfold lambda3
  rw [stanleyCube_threeAP_count, stanleyCube_density, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ZMod.card]
  push_cast
  have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  rw [div_pow, div_pow, div_pow, h4]
  field_simp

/-- Pointwise self-convolution count in `stanleyCube k` is at most `2^k`. -/
theorem stanleyCube_convCount_le (k : ℕ) (x : Fin k → ZMod 3) :
    convCount (stanleyCube k) x ≤ 2 ^ k := by
  unfold convCount
  calc
    ((stanleyCube k).filter fun a => a + x ∈ stanleyCube k).card
      ≤ (stanleyCube k).card := card_filter_le _ _
    _ = 2 ^ k := stanleyCube_card k

/-- Normalized self-convolution of `stanleyCube k` is at most `(3 / 2)^k` everywhere. -/
theorem stanleyCube_normConv_le (k : ℕ) (x : Fin k → ZMod 3) :
    normConv (stanleyCube k) x ≤ (3 / 2 : ℝ) ^ k := by
  unfold normConv
  rw [stanleyCube_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ZMod.card]
  have hle : (convCount (stanleyCube k) x : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast stanleyCube_convCount_le k x
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ k := by positivity
  have h2sq : (0 : ℝ) < ((2 : ℝ) ^ k) ^ 2 := by positivity
  push_cast
  rw [div_pow]
  calc
    (3 : ℝ) ^ k * (convCount (stanleyCube k) x : ℝ) / ((2 : ℝ) ^ k) ^ 2
      ≤ (3 : ℝ) ^ k * (2 : ℝ) ^ k / ((2 : ℝ) ^ k) ^ 2 := by
        gcongr
    _ = (3 : ℝ) ^ k / (2 : ℝ) ^ k := by
        have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp

/-! ### 6. Product lift `stanleyProd k M = stanleyCube k ×ˢ univ ⊆ (Fin k → ZMod 3) × ZMod M` -/

/-- Product lift `S_{k, M} = stanleyCube k ×ˢ ZMod M ⊆ (Fin k → ZMod 3) × ZMod M`. -/
def stanleyProd (k M : ℕ) [NeZero M] : Finset ((Fin k → ZMod 3) × ZMod M) :=
  stanleyCube k ×ˢ (Finset.univ : Finset (ZMod M))

theorem stanleyProd_card (k M : ℕ) [NeZero M] : (stanleyProd k M).card = 2 ^ k * M := by
  unfold stanleyProd
  rw [card_product, stanleyCube_card, card_univ, ZMod.card]

theorem stanleyProd_density (k M : ℕ) [NeZero M] :
    density (stanleyProd k M) = (2 / 3 : ℝ) ^ k := by
  unfold density
  rw [stanleyProd_card, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card, ZMod.card]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
  push_cast
  rw [div_pow]
  field_simp

/-- Exact 3AP count in `S_{k, M}` is `2^k * M²` for every `k : ℕ` and `M ≥ 1`. -/
theorem stanleyProd_threeAP_count (k M : ℕ) [NeZero M] :
    threeAPCount (stanleyProd k M) = 2 ^ k * M ^ 2 := by
  unfold threeAPCount threeAPTriples
  let dom : Finset ((Fin k → ZMod 3) × ZMod M × ZMod M) :=
    stanleyCube k ×ˢ (Finset.univ : Finset (ZMod M)) ×ˢ (Finset.univ : Finset (ZMod M))
  have hbij :
      ((stanleyProd k M ×ˢ stanleyProd k M ×ˢ stanleyProd k M).filter fun t =>
          t.1 + t.2.2 = 2 • t.2.1).card = dom.card := by
    symm
    refine Finset.card_bij
      (fun u _ => ((u.1, u.2.1), (u.1, u.2.2), (u.1, 2 * u.2.2 - u.2.1))) ?_ ?_ ?_
    · intro u hu
      simp only [dom, mem_product, mem_univ, and_true] at hu
      simp only [stanleyProd, mem_filter, mem_product, mem_univ, and_true]
      refine ⟨⟨hu, hu, hu⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · change u.1 + u.1 = (2 • (u.1, u.2.2)).1
        simp [two_mul]
      · change u.2.1 + (2 * u.2.2 - u.2.1) = (2 • (u.1, u.2.2)).2
        simp [two_mul, add_sub_cancel]
    · intro u₁ _ u₂ _ h
      have h1 : u₁.1 = u₂.1 := congrArg (fun t => t.1.1) h
      have h2 : u₁.2.1 = u₂.2.1 := congrArg (fun t => t.1.2) h
      have h3 : u₁.2.2 = u₂.2.2 := congrArg (fun t => t.2.1.2) h
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro t ht
      simp only [stanleyProd, mem_filter, mem_product, mem_univ, and_true] at ht
      rcases t with ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩
      rcases ht with ⟨⟨ha₁, hb₁, hc₁⟩, heq⟩
      have heq1 : a₁ + c₁ = 2 * b₁ := by
        have := congrArg Prod.fst heq
        simpa [two_nsmul, two_mul] using this
      have heq2 : a₂ + c₂ = 2 * b₂ := by
        have := congrArg Prod.snd heq
        simpa [two_nsmul, two_mul] using this
      have htriv := stanleyCube_only_trivial_3ap k a₁ ha₁ b₁ hb₁ c₁ hc₁ heq1
      have hc2 : c₂ = 2 * b₂ - a₂ := eq_sub_of_add_eq' heq2
      refine ⟨(a₁, a₂, b₂), ?_, ?_⟩
      · simp only [dom, mem_product, mem_univ, and_true]
        exact ha₁
      · refine Prod.ext rfl (Prod.ext ?_ ?_)
        · exact Prod.ext htriv.1 rfl
        · exact Prod.ext (htriv.1.trans htriv.2) hc2.symm
  rw [hbij]
  simp only [dom, card_product, stanleyCube_card, card_univ, ZMod.card]
  ring

/-- Normalized 3AP ratio of `S_{k, M}` is `(3 / 4)^k` for every `k : ℕ` and `M ≥ 1`. -/
theorem stanleyProd_lambda3_eq (k M : ℕ) [NeZero M] :
    lambda3 (stanleyProd k M) = (3 / 4 : ℝ) ^ k := by
  unfold lambda3
  rw [stanleyProd_threeAP_count, stanleyProd_density, Fintype.card_prod, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card, ZMod.card]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  push_cast
  rw [div_pow, div_pow, div_pow, h4]
  field_simp

/-- Self-convolution count in `S_{k, M}` factors as `convCount (stanleyCube k) x.1 * M`. -/
theorem stanleyProd_convCount_eq (k M : ℕ) [NeZero M] (x : (Fin k → ZMod 3) × ZMod M) :
    convCount (stanleyProd k M) x = convCount (stanleyCube k) x.1 * M := by
  unfold convCount stanleyProd
  have hset :
      ((stanleyCube k ×ˢ (Finset.univ : Finset (ZMod M))).filter fun a =>
          a + x ∈ stanleyCube k ×ˢ (Finset.univ : Finset (ZMod M))) =
      ((stanleyCube k).filter fun a₁ => a₁ + x.1 ∈ stanleyCube k) ×ˢ
        (Finset.univ : Finset (ZMod M)) := by
    ext ⟨a₁, a₂⟩
    simp [Prod.fst_add]
  rw [hset, card_product, card_univ, ZMod.card]

/-- Pointwise self-convolution count bound in `S_{k, M}`: at most `2^k * M`. -/
theorem stanleyProd_convCount_le (k M : ℕ) [NeZero M] (x : (Fin k → ZMod 3) × ZMod M) :
    convCount (stanleyProd k M) x ≤ 2 ^ k * M := by
  rw [stanleyProd_convCount_eq]
  exact Nat.mul_le_mul_right M (stanleyCube_convCount_le k x.1)

/-- Normalized self-convolution of `S_{k, M}` equals that of `stanleyCube k` at `x.1`. -/
theorem stanleyProd_normConv_eq (k M : ℕ) [NeZero M] (x : (Fin k → ZMod 3) × ZMod M) :
    normConv (stanleyProd k M) x = normConv (stanleyCube k) x.1 := by
  unfold normConv
  rw [stanleyProd_convCount_eq, stanleyProd_card, stanleyCube_card, Fintype.card_prod, ZMod.card]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  push_cast
  field_simp

/-- Normalized self-convolution of `S_{k, M}` is nonneg everywhere. -/
theorem stanleyProd_normConv_nonneg (k M : ℕ) [NeZero M] (x : (Fin k → ZMod 3) × ZMod M) :
    0 ≤ normConv (stanleyProd k M) x := by
  unfold normConv
  positivity

/-- Normalized self-convolution of `S_{k, M}` is at most `(3 / 2)^k` everywhere. -/
theorem stanleyProd_normConv_le (k M : ℕ) [NeZero M] (x : (Fin k → ZMod 3) × ZMod M) :
    normConv (stanleyProd k M) x ≤ (3 / 2 : ℝ) ^ k := by
  rw [stanleyProd_normConv_eq]
  exact stanleyCube_normConv_le k x.1

/-- `Lᵖ` norm of the normalized self-convolution of `S_{k, M}` is at most `(3 / 2)^k`
    for every `p ≥ 1`. -/
theorem stanleyProd_normConv_lpNorm_le (k M : ℕ) [NeZero M] {p : ℝ} (hp : 1 ≤ p) :
    lpNorm (normConv (stanleyProd k M)) p ≤ (3 / 2 : ℝ) ^ k :=
  lpNorm_le_of_bound hp (by positivity)
    (stanleyProd_normConv_nonneg k M) (stanleyProd_normConv_le k M)

/-! ### 7. Asymptotic packaging: `Λ₃ → 0` super-increment barrier -/

/-- Explicit slow-growing dimension schedule `k(u) = ⌈√(log u)⌉`. -/
def stanleyDim (u : ℝ) : ℕ :=
  Nat.ceil (Real.sqrt (Real.log u))

/-- Along `k(u) = ⌈√(log u)⌉`, the 3AP ratio `(3 / 4)^k(u)` drops below any `ε > 0`
    for sufficiently large `u`. -/
theorem stanleyDim_lambda3_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → (3 / 4 : ℝ) ^ stanleyDim u < ε := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 / 4 : ℝ) < 1)
  refine ⟨max 2 (Real.exp ((K : ℝ) ^ 2)), le_max_left _ _, fun u hu => ?_⟩
  have hu_exp : Real.exp ((K : ℝ) ^ 2) ≤ u := le_trans (le_max_right _ _) hu
  have hlog : (K : ℝ) ^ 2 ≤ Real.log u := by
    rw [← Real.log_exp ((K : ℝ) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hu_exp
  have hsqrt : (K : ℝ) ≤ Real.sqrt (Real.log u) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg K)]
    exact Real.sqrt_le_sqrt hlog
  have hK_le : K ≤ stanleyDim u := by
    exact_mod_cast le_trans hsqrt (Nat.le_ceil (Real.sqrt (Real.log u)))
  calc
    (3 / 4 : ℝ) ^ stanleyDim u ≤ (3 / 4 : ℝ) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hK_le
    _ < ε := hK

/-- Along `k(u) = ⌈√(log u)⌉`, `Λ₃(S_{k(u), M}) = (3 / 4)^k(u) → 0` as `u → ∞`. -/
theorem stanleyDim_lambda3_tendsto_zero :
    Filter.Tendsto (fun u : ℝ => (3 / 4 : ℝ) ^ stanleyDim u) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u₀, _, hu₀⟩ := stanleyDim_lambda3_lt hε
  refine ⟨u₀, fun u hu => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hu₀ u hu

/-- Along `k(u) = ⌈√(log u)⌉`, the convolution upper bound `(3 / 2)^k(u)` is strictly less
    than `u^δ` for every `δ > 0` and all sufficiently large `u`. -/
theorem stanleyDim_normConv_bound_lt_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → (3 / 2 : ℝ) ^ stanleyDim u < u ^ δ := by
  let u₀ : ℝ := max (max 2 (Real.exp 1)) (Real.exp ((1 / δ) ^ 2))
  refine ⟨u₀, le_trans (le_max_left _ _) (le_max_left _ _), fun u hu => ?_⟩
  have hu2 : (2 : ℝ) ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu_pos : (0 : ℝ) < u := by linarith
  have hu_e1 : Real.exp 1 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu_ed : Real.exp ((1 / δ) ^ 2) ≤ u := le_trans (le_max_right _ _) hu
  have hlog1 : (1 : ℝ) ≤ Real.log u := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hu_e1
  have hlogd : (1 / δ) ^ 2 ≤ Real.log u := by
    rw [← Real.log_exp ((1 / δ) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hu_ed
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Real.log u) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hlog1
  have hsqrtd : 1 / δ ≤ Real.sqrt (Real.log u) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / δ)]
    exact Real.sqrt_le_sqrt hlogd
  have hceil_lt : (stanleyDim u : ℝ) < 2 * Real.sqrt (Real.log u) := by
    have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg (Real.log u))
    dsimp [stanleyDim]
    linarith
  have hlog32_le : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    linarith
  have hlog32_pos : (0 : ℝ) < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hsq : Real.sqrt (Real.log u) * Real.sqrt (Real.log u) = Real.log u :=
    Real.mul_self_sqrt (by linarith)
  have hsqrt_le : Real.sqrt (Real.log u) ≤ δ * Real.log u := by
    have h1 : (1 : ℝ) ≤ δ * Real.sqrt (Real.log u) := by
      have := mul_le_mul_of_nonneg_left hsqrtd (le_of_lt hδ)
      rwa [mul_one_div_cancel (ne_of_gt hδ)] at this
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log u))
    nlinarith [hsq]
  have hmul_lt : (stanleyDim u : ℝ) * Real.log (3 / 2 : ℝ) < δ * Real.log u := by
    have h1 : (stanleyDim u : ℝ) * Real.log (3 / 2 : ℝ) <
        (2 * Real.sqrt (Real.log u)) * Real.log (3 / 2 : ℝ) :=
      mul_lt_mul_of_pos_right hceil_lt hlog32_pos
    have h2 : (2 * Real.sqrt (Real.log u)) * Real.log (3 / 2 : ℝ) ≤
        (2 * Real.sqrt (Real.log u)) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hlog32_le (by positivity)
    linarith
  have h32_pos : (0 : ℝ) < 3 / 2 := by norm_num
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos h32_pos, Real.rpow_def_of_pos hu_pos]
  apply Real.exp_lt_exp.mpr
  linarith

/-- **Generalized `k`-dimensional Stanley/Cantor `Λ₃ → 0` super-increment barrier.**
    For every `δ > 0` and `ε > 0`, there exists `u₀ ≥ 2` such that for every `u ≥ u₀`,
    setting `k = stanleyDim u = ⌈√(log u)⌉` gives, for EVERY `M ≥ 1` (`[NeZero M]`),
    the product set `S_{k, M} ⊆ (Fin k → ZMod 3) × ZMod M` with:
    1. `density S_{k, M} = (2 / 3)^k`,
    2. `Λ₃(S_{k, M}) = (3 / 4)^k < ε` (with `(3 / 4)^k(u) → 0` as `u → ∞`),
    3. pointwise normalized self-convolution `(μ ∘ μ)(x) ≤ (3 / 2)^k < u^δ` everywhere, and
    4. `Lᵖ` norm `‖μ ∘ μ‖_p ≤ (3 / 2)^k < u^δ` for ALL `p ≥ 1`.

    This permanently seals both super-increment (`M = u^δ`) and `O(1)`-round global
    extraction for ALL counting-robust hypotheses (even `Λ₃ → 0`). -/
theorem generalized_cantor_super_increment_barrier {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
      ∀ (M : ℕ) [NeZero M],
        density (stanleyProd (stanleyDim u) M) = (2 / 3 : ℝ) ^ stanleyDim u ∧
        lambda3 (stanleyProd (stanleyDim u) M) = (3 / 4 : ℝ) ^ stanleyDim u ∧
        lambda3 (stanleyProd (stanleyDim u) M) < ε ∧
        (∀ x, normConv (stanleyProd (stanleyDim u) M) x ≤ (3 / 2 : ℝ) ^ stanleyDim u ∧
              normConv (stanleyProd (stanleyDim u) M) x < u ^ δ) ∧
        (∀ p : ℝ, 1 ≤ p →
          lpNorm (normConv (stanleyProd (stanleyDim u) M)) p ≤ (3 / 2 : ℝ) ^ stanleyDim u ∧
          lpNorm (normConv (stanleyProd (stanleyDim u) M)) p < u ^ δ) := by
  obtain ⟨u₁, hu₁2, hu₁⟩ := stanleyDim_lambda3_lt hε
  obtain ⟨u₂, _, hu₂⟩ := stanleyDim_normConv_bound_lt_rpow hδ
  refine ⟨max u₁ u₂, le_trans hu₁2 (le_max_left _ _), fun u hu M _ => ?_⟩
  have hlam : (3 / 4 : ℝ) ^ stanleyDim u < ε := hu₁ u (le_trans (le_max_left _ _) hu)
  have hconv : (3 / 2 : ℝ) ^ stanleyDim u < u ^ δ := hu₂ u (le_trans (le_max_right _ _) hu)
  refine ⟨stanleyProd_density (stanleyDim u) M,
    stanleyProd_lambda3_eq (stanleyDim u) M, ?_, ?_, ?_⟩
  · rw [stanleyProd_lambda3_eq]
    exact hlam
  · intro x
    have hle := stanleyProd_normConv_le (stanleyDim u) M x
    exact ⟨hle, lt_of_le_of_lt hle hconv⟩
  · intro p hp
    have hle := stanleyProd_normConv_lpNorm_le (stanleyDim u) M hp
    exact ⟨hle, lt_of_le_of_lt hle hconv⟩

end Erdos142Lean.KelleyMeka.CantorBarrier
