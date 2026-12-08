/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.OffsetSlab

/-!
# Offset frames for the Kelley–Meka chain, and the coefficient-to-paid-slab dichotomy

Round 58 (BJ §118).

*Offset frames (start of the refactor).* The Kelley–Meka chain uses, of its frame, closure under
small shifts, differences, doubling/halving, regularity and a volume lower bound (§117). For the
phase-offset box `offBox Γ c w`:
* `offBox_double`: `x ∈ K(c, w)` gives `2x ∈ K(c², 2w)` when `‖c‖ ≤ 1`;
* `midpoint_mem` (halving): if `σ γ` is a character with `σ γ (z + z) = γ z` (a "half" of `γ`,
  which exists in groups of odd order) and `x, y` lie in the offset box of the halves, then a
  midpoint `m` (`m + m = x + y`) has `‖γ m - c²‖ ≤ 2w`;
* `offBox_card_two_mul_le` (doubling): a half-core point `x⋆ ∈ K(c, w/2)` gives
  `|K(c, 2w)| ≤ 81^{3|Γ|} |K(c, w)|`;
* `offBox_shift_overlap`: the offset form of `RelativeStep2.sum_indR_mul_indR_add_ge`.

*The dichotomy.* A band coefficient of size `κ` of the relative phase law gives a paid slab at
exponent `C₀ ≥ 2/κ`:
* `pow_le_of_bernoulli`: `(1 - t)^{C-1} ≤ (1 - (1 - 1/C) t)^C` (so `q* ≥ 1 - 1/C`);
* `paid_of_depth`: a slab holding `s ≤ (1 - 1/C) t` of a share `t < 1` is paid;
* `paid_of_coeff`: `D = {f < m}` is paid at every `C ≥ 2/κ`;
* `paid_of_box_increment`: a relative increment `ε` against a soft box of Wiener norm `≤ W` gives
  a coefficient `≥ ε / W`, hence a paid slab at `C ≥ 2W/ε`;
* `coeff_or_wiener_large`: either some coefficient is `≥ κ`, or `ε ≤ κ ·` (the box's Wiener
  norm) (the rank branch).
-/

namespace Erdos142Lean.KelleyMeka.OffsetFrame

open Finset Erdos142Lean.Bohr Erdos142Lean.KelleyMeka.OffsetSlab

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem offBox_double {Γ : Finset (AddChar G ℂ)} {c : AddChar G ℂ → ℂ} {w : AddChar G ℂ → ℝ}
    (hc : ∀ γ ∈ Γ, ‖c γ‖ ≤ 1) {x : G} (hx : x ∈ offBox Γ c w) :
    x + x ∈ offBox Γ (fun γ => c γ ^ 2) (2 • w) := by
  rw [mem_offBox] at hx ⊢
  intro γ hγ
  rw [AddChar.map_add_eq_mul]
  have e : γ x * γ x - c γ ^ 2 = (γ x - c γ) * (γ x + c γ) := by ring
  have h2 : ‖γ x + c γ‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_char]; linarith [hc γ hγ])
  rw [e, norm_mul]
  calc ‖γ x - c γ‖ * ‖γ x + c γ‖ ≤ w γ * 2 :=
        mul_le_mul (hx γ hγ) h2 (norm_nonneg _) ((norm_nonneg _).trans (hx γ hγ))
    _ = (2 • w) γ := by simp [nsmul_eq_mul]; ring

omit [Fintype G] in
theorem midpoint_mem [Finite G] {Γ : Finset (AddChar G ℂ)} (σ : AddChar G ℂ → AddChar G ℂ)
    (hσ : ∀ γ ∈ Γ, ∀ z, σ γ (z + z) = γ z) {c : AddChar G ℂ → ℂ} {w : AddChar G ℂ → ℝ}
    (hc : ∀ γ ∈ Γ, ‖c γ‖ ≤ 1) {x y m : G}
    (hx : ∀ γ ∈ Γ, ‖σ γ x - c γ‖ ≤ w γ) (hy : ∀ γ ∈ Γ, ‖σ γ y - c γ‖ ≤ w γ)
    (hm : m + m = x + y) : ∀ γ ∈ Γ, ‖γ m - c γ ^ 2‖ ≤ 2 * w γ := by
  intro γ hγ
  have e1 : γ m = σ γ x * σ γ y := by
    rw [← hσ γ hγ m, hm, AddChar.map_add_eq_mul]
  rw [e1]
  have e2 : σ γ x * σ γ y - c γ ^ 2 = σ γ x * (σ γ y - c γ) + c γ * (σ γ x - c γ) := by ring
  rw [e2]
  calc ‖σ γ x * (σ γ y - c γ) + c γ * (σ γ x - c γ)‖
      ≤ ‖σ γ x * (σ γ y - c γ)‖ + ‖c γ * (σ γ x - c γ)‖ := norm_add_le _ _
    _ ≤ w γ + w γ := by
        rw [norm_mul, norm_mul, norm_char, one_mul]
        refine add_le_add (hy γ hγ) ?_
        calc ‖c γ‖ * ‖σ γ x - c γ‖ ≤ 1 * ‖σ γ x - c γ‖ :=
              mul_le_mul_of_nonneg_right (hc γ hγ) (norm_nonneg _)
          _ ≤ w γ := by rw [one_mul]; exact hx γ hγ
    _ = 2 * w γ := by ring

theorem offBox_card_two_mul_le {Γ : Finset (AddChar G ℂ)}
    {c : AddChar G ℂ → ℂ} {w : AddChar G ℂ → ℝ} (hw : ∀ γ ∈ Γ, 0 < w γ) {y : G}
    (hy : y ∈ offBox Γ c (fun γ => w γ / 2)) :
    (offBox Γ c (fun γ => 2 * w γ)).card ≤ 81 ^ (3 * Γ.card) * (offBox Γ c w).card := by
  classical
  have hout := offBox_sandwich_outer (w := fun γ => 2 * w γ) hy
  have hin := offBox_sandwich_inner (w := w) hy
  have inj : Function.Injective (y + · : G → G) := add_right_injective y
  have h1 : (offBox Γ c (fun γ => 2 * w γ)).card ≤
      (bohrW Γ (fun γ => 2 * (2 * (2 * (w γ / 2))))).card := by
    refine (card_le_card hout).trans ?_
    rw [card_image_of_injective _ inj]
    refine card_le_card (Erdos142Lean.Bohr.bohrW_mono fun γ hγ => ?_)
    have := hw γ hγ; simp only [Pi.add_apply]; linarith
  have h2 : (bohrW Γ (fun γ => w γ / 2)).card ≤ (offBox Γ c w).card := by
    refine le_trans ?_ (card_le_card hin)
    rw [card_image_of_injective _ inj]
    refine card_le_card (Erdos142Lean.Bohr.bohrW_mono fun γ _ => ?_)
    simp only [Pi.sub_apply]; linarith
  have hp : ∀ γ ∈ Γ, 0 < w γ / 2 := fun γ hγ => by have := hw γ hγ; positivity
  have d1 := Erdos142Lean.Bohr.card_bohrW_two_mul_le Γ hp
  have d2 := Erdos142Lean.Bohr.card_bohrW_two_mul_le Γ (ρ := fun γ => 2 * (w γ / 2))
    (fun γ hγ => by have := hp γ hγ; positivity)
  have d3 := Erdos142Lean.Bohr.card_bohrW_two_mul_le Γ (ρ := fun γ => 2 * (2 * (w γ / 2)))
    (fun γ hγ => by have := hp γ hγ; positivity)
  calc (offBox Γ c (fun γ => 2 * w γ)).card
      ≤ 81 ^ Γ.card * (81 ^ Γ.card * (81 ^ Γ.card * (bohrW Γ (fun γ => w γ / 2)).card)) :=
        h1.trans (d3.trans (Nat.mul_le_mul_left _ (d2.trans (Nat.mul_le_mul_left _ d1))))
    _ = 81 ^ (3 * Γ.card) * (bohrW Γ (fun γ => w γ / 2)).card := by ring
    _ ≤ 81 ^ (3 * Γ.card) * (offBox Γ c w).card := Nat.mul_le_mul_left _ h2

theorem offBox_shift_overlap [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {c : AddChar G ℂ → ℂ}
    {w τ : AddChar G ℂ → ℝ} (hτ : ∀ γ ∈ Γ, 0 ≤ τ γ) (S : Finset G)
    (hS : S ⊆ offBox Γ c w) {x : G} (hx : x ∈ bohrW Γ τ) {κ : ℝ}
    (hreg : ((offBox Γ c (w + τ)).card : ℝ) ≤ (1 + κ) * (offBox Γ c w).card) :
    (S.card : ℝ) - κ * (offBox Γ c w).card ≤
      ((S.filter fun y => y + x ∈ offBox Γ c w).card : ℝ) := by
  refine shift_overlap_ge S (offBox Γ c w) (offBox Γ c (w + τ)) x hS ?_
    (fun y hy => offBox_add_mem hy hx) hreg
  intro z hz
  rw [mem_offBox] at hz ⊢
  intro γ hγ; have := hz γ hγ; have := hτ γ hγ; simp only [Pi.add_apply]; linarith

theorem pow_le_of_bernoulli {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (C : ℕ) (hC : 1 ≤ C) :
    (1 - t) ^ (C - 1) ≤ (1 - (1 - 1 / (C : ℝ)) * t) ^ C := by
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  set x : ℝ := 1 - t with hx
  set y : ℝ := 1 - (1 - 1 / (C : ℝ)) * t with hy
  clear_value x y
  have hx0 : 0 < x := by rw [hx]; linarith
  have hyx : y = x * (1 + t / (C * x)) := by
    have e : x * (1 + t / (C * x)) = x + t / C := by field_simp
    rw [e, hy, hx]; ring
  have hu : 0 ≤ t / (C * x) := by positivity
  have hb : (1 : ℝ) + C * (t / (C * x)) ≤ (1 + t / (C * x)) ^ C :=
    one_add_mul_le_pow (by linarith) C
  have hct : (C : ℝ) * (t / (C * x)) = t / x := by field_simp
  rw [hct] at hb
  have hxC : x ^ C = x ^ (C - 1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel hC]
  have key : x ^ (C - 1) ≤ x ^ C * (1 + t / x) := by
    rw [hxC, mul_assoc, show x * (1 + t / x) = x + t by field_simp]
    have : x + t = 1 := by rw [hx]; ring
    rw [this, mul_one]
  calc x ^ (C - 1) ≤ x ^ C * (1 + t / x) := key
    _ ≤ x ^ C * (1 + t / (C * x)) ^ C :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg hx0.le _)
    _ = y ^ C := by rw [hyx, mul_pow]

theorem paid_of_depth {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (C : ℕ) (hC : 1 ≤ C)
    (hs : s ≤ (1 - 1 / (C : ℝ)) * t) : (1 - t) ^ (C - 1) ≤ (1 - s) ^ C := by
  have hCpos : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hC0 : 0 ≤ 1 / (C : ℝ) := by positivity
  have h01 : 0 ≤ 1 - 1 / (C : ℝ) := by
    have : 1 / (C : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hCpos
    linarith
  have hy0 : 0 ≤ 1 - (1 - 1 / (C : ℝ)) * t := by
    have : (1 - 1 / (C : ℝ)) * t ≤ 1 * 1 := mul_le_mul (by linarith) ht1.le ht0 zero_le_one
    linarith
  exact (pow_le_of_bernoulli ht0 ht1 C hC).trans (pow_le_pow_left₀ hy0 (by linarith) C)

variable {ι : Type*}

theorem paid_of_coeff (s : Finset ι) (m f : ι → ℝ) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hbal : ∑ i ∈ s, m i = ∑ i ∈ s, f i)
    (hf : ∀ i ∈ s, 0 ≤ f i) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : κ ≤ ‖∑ i ∈ s, ((f i - m i : ℝ) : ℂ) * z i‖) (C : ℕ) (hC1 : 1 ≤ C)
    (hC : 2 / κ ≤ C) (ht : ∑ i ∈ s.filter (fun i => f i < m i), m i < 1) :
    (1 - ∑ i ∈ s.filter (fun i => f i < m i), m i) ^ (C - 1) ≤
      (1 - ∑ i ∈ s.filter (fun i => f i < m i), f i) ^ C := by
  obtain ⟨h1, h2⟩ := AlignTail.deficit_region_of_coeff s m f z hz hbal hf hκ
  set t := ∑ i ∈ s.filter (fun i => f i < m i), m i
  have ht0 : 0 ≤ t := by linarith
  refine paid_of_depth ht0 ht C hC1 ?_
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC1
  have : t / C ≤ κ / 2 := by
    rw [div_le_iff₀ hCpos]
    have := (div_le_iff₀ hκ0).1 hC
    nlinarith
  have e : (1 - 1 / (C : ℝ)) * t = t - t / C := by ring
  rw [e]; linarith

theorem paid_of_box_increment {κ' : Type*} (J : Finset κ') (c a : κ' → ℂ) {W ε : ℝ}
    (hJ : J.Nonempty) (hW : 0 < W) (hε : 0 < ε) (hc : ∑ j ∈ J, ‖c j‖ ≤ W)
    (h : ε ≤ ‖∑ j ∈ J, c j * a j‖) : ∃ j ∈ J, ε / W ≤ ‖a j‖ ∧ 2 / ‖a j‖ ≤ 2 * W / ε := by
  obtain ⟨j, hj, hle⟩ := LowerTail.exists_large_of_wiener J c a hJ hc h
  have hεW : ε / W ≤ ‖a j‖ := by rw [div_le_iff₀ hW]; linarith [mul_comm W ‖a j‖]
  have ha : 0 < ‖a j‖ := lt_of_lt_of_le (by positivity) hεW
  refine ⟨j, hj, hεW, ?_⟩
  rw [div_le_div_iff₀ ha hε]; nlinarith

/-- The rank dichotomy behind §118: a relative increment `ε` against a soft box with coefficients
`c` (Wiener norm `Σ‖c j‖`) either exhibits a coefficient `≥ κ` (hence a paid slab at
`C ≥ 2/κ`, `paid_of_coeff`), or forces `ε ≤ κ · (Wiener norm)`. For a product of `r` soft
arcs the norm is at most `2.41^r`, so the second branch forces rank `r ≥ log(ε/κ) / log 2.41`. -/
theorem coeff_or_wiener_large {κ' : Type*} (J : Finset κ') (c a : κ' → ℂ) {ε κ : ℝ}
    (h : ε ≤ ‖∑ j ∈ J, c j * a j‖) :
    (∃ j ∈ J, κ ≤ ‖a j‖) ∨ ε ≤ κ * ∑ j ∈ J, ‖c j‖ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hsmall, hW⟩ := hcon
  have : ‖∑ j ∈ J, c j * a j‖ ≤ κ * ∑ j ∈ J, ‖c j‖ := by
    calc ‖∑ j ∈ J, c j * a j‖ ≤ ∑ j ∈ J, ‖c j‖ * ‖a j‖ :=
          (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => norm_mul _ _))
      _ ≤ ∑ j ∈ J, ‖c j‖ * κ :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hsmall j hj).le (norm_nonneg _)
      _ = κ * ∑ j ∈ J, ‖c j‖ := by rw [← sum_mul, mul_comm]
  linarith

end Erdos142Lean.KelleyMeka.OffsetFrame
