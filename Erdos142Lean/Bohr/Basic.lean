/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Fourier.ThreeAP
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bohr sets in a finite abelian group

`bohr Γ ρ = {x | ∀ γ ∈ Γ, ‖γ x - 1‖ ≤ ρ}` for a finite set `Γ` of characters `G → ℂ`.

## Main results

* basic structure: `0 ∈ B`, `-B = B`, `B(ρ) + B(ρ') ⊆ B(ρ + ρ')`, monotonicity;
* `card_bohr_le_mul` (covering): `|B(Γ,R)| ≤ (2⌈R/s⌉+1)^(2|Γ|) · |B(Γ,2s)|`;
* `card_univ_le_bohr` (size lower bound): `|G| ≤ (2⌈2/s⌉+1)^(2|Γ|) · |B(Γ,2s)|`;
* `card_bohr_two_mul_le` (doubling): `|B(Γ,2ρ)| ≤ 81^|Γ| · |B(Γ,ρ)|`.

## References

* J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9 (1999), no. 5,
  968–984.
-/

namespace Erdos142Lean.Bohr

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The Bohr set `B(Γ, ρ)`. -/
noncomputable def bohr (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : Finset G := by
  classical exact Finset.univ.filter fun x => ∀ γ ∈ Γ, ‖γ x - 1‖ ≤ ρ

omit [DecidableEq G] in
/-- Membership in a Bohr set. -/
lemma mem_bohr {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G} :
    x ∈ bohr Γ ρ ↔ ∀ γ ∈ Γ, ‖γ x - 1‖ ≤ ρ := by
  classical simp [bohr]

omit [DecidableEq G] [Fintype G] in
/-- Values of a character of a finite group have norm `1`. -/
lemma norm_char [Finite G] (γ : AddChar G ℂ) (x : G) : ‖γ x‖ = 1 := AddChar.norm_apply γ x

omit [DecidableEq G] [Fintype G] in
/-- Values of a character of a finite group are nonzero. -/
lemma char_ne_zero [Finite G] (γ : AddChar G ℂ) (x : G) : γ x ≠ 0 := by
  intro h; have := norm_char γ x; simp [h] at this

omit [DecidableEq G] [Fintype G] in
/-- `‖γ(x - y) - 1‖ = ‖γ x - γ y‖`. -/
lemma norm_char_sub [Finite G] (γ : AddChar G ℂ) (x y : G) : ‖γ (x - y) - 1‖ = ‖γ x - γ y‖ := by
  rw [AddChar.map_sub_eq_div]
  have hy := char_ne_zero γ y
  rw [show γ x / γ y - 1 = (γ x - γ y) / γ y by field_simp, norm_div, norm_char, div_one]

omit [DecidableEq G] [Fintype G] in
/-- Triangle inequality for `‖γ x - 1‖`. -/
lemma norm_char_add_le [Finite G] (γ : AddChar G ℂ) (x y : G) :
    ‖γ (x + y) - 1‖ ≤ ‖γ x - 1‖ + ‖γ y - 1‖ := by
  rw [AddChar.map_add_eq_mul]
  calc ‖γ x * γ y - 1‖ = ‖γ x * (γ y - 1) + (γ x - 1)‖ := by ring_nf
    _ ≤ ‖γ x * (γ y - 1)‖ + ‖γ x - 1‖ := norm_add_le _ _
    _ = ‖γ x - 1‖ + ‖γ y - 1‖ := by rw [norm_mul, norm_char, one_mul, add_comm]

omit [DecidableEq G] [Fintype G] in
/-- `‖γ (-x) - 1‖ = ‖γ x - 1‖`. -/
lemma norm_char_neg [Finite G] (γ : AddChar G ℂ) (x : G) : ‖γ (-x) - 1‖ = ‖γ x - 1‖ := by
  have := norm_char_sub γ 0 x
  rw [zero_sub, AddChar.map_zero_eq_one] at this
  rw [this, norm_sub_rev]

omit [DecidableEq G] in
/-- `0` lies in every Bohr set of nonnegative radius. -/
lemma zero_mem_bohr (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) : (0 : G) ∈ bohr Γ ρ := by
  rw [mem_bohr]; intro γ _; simp [hρ]

omit [DecidableEq G] in
/-- Bohr sets are symmetric. -/
lemma neg_mem_bohr {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G} (hx : x ∈ bohr Γ ρ) :
    -x ∈ bohr Γ ρ := by
  rw [mem_bohr] at hx ⊢; intro γ hγ; rw [norm_char_neg]; exact hx γ hγ

omit [DecidableEq G] in
/-- `B(Γ, ρ) + B(Γ, ρ') ⊆ B(Γ, ρ + ρ')`. -/
lemma add_mem_bohr {Γ : Finset (AddChar G ℂ)} {ρ ρ' : ℝ} {x y : G} (hx : x ∈ bohr Γ ρ)
    (hy : y ∈ bohr Γ ρ') : x + y ∈ bohr Γ (ρ + ρ') := by
  rw [mem_bohr] at hx hy ⊢
  intro γ hγ; exact (norm_char_add_le γ x y).trans (add_le_add (hx γ hγ) (hy γ hγ))

omit [DecidableEq G] in
/-- `B(Γ, ρ) - B(Γ, ρ') ⊆ B(Γ, ρ + ρ')`. -/
lemma sub_mem_bohr {Γ : Finset (AddChar G ℂ)} {ρ ρ' : ℝ} {x y : G} (hx : x ∈ bohr Γ ρ)
    (hy : y ∈ bohr Γ ρ') : x - y ∈ bohr Γ (ρ + ρ') := by
  rw [sub_eq_add_neg]; exact add_mem_bohr hx (neg_mem_bohr hy)

omit [DecidableEq G] in
/-- Bohr sets are monotone in the radius. -/
lemma bohr_mono {Γ : Finset (AddChar G ℂ)} {ρ ρ' : ℝ} (h : ρ ≤ ρ') : bohr Γ ρ ⊆ bohr Γ ρ' := by
  intro x hx; rw [mem_bohr] at hx ⊢; intro γ hγ; exact (hx γ hγ).trans h

omit [DecidableEq G] in
/-- Bohr sets are antitone in the frequency set. -/
lemma bohr_anti {Γ Γ' : Finset (AddChar G ℂ)} {ρ : ℝ} (h : Γ ⊆ Γ') : bohr Γ' ρ ⊆ bohr Γ ρ := by
  intro x hx; rw [mem_bohr] at hx ⊢; intro γ hγ; exact hx γ (h hγ)

omit [DecidableEq G] in
/-- The Bohr set of radius `2` is everything, since `‖γ x - 1‖ ≤ 2`. -/
lemma bohr_two (Γ : Finset (AddChar G ℂ)) : bohr Γ 2 = Finset.univ := by
  ext x; simp only [mem_bohr, Finset.mem_univ, iff_true]
  intro γ _
  calc ‖γ x - 1‖ ≤ ‖γ x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_char, norm_one]; norm_num

/-- Discretisation of `γ x - 1` into squares of side `s`. -/
noncomputable def cell (Γ : Finset (AddChar G ℂ)) (s : ℝ) (x : G) : Γ → ℤ × ℤ :=
  fun γ => (⌊((γ.1 x).re - 1) / s⌋, ⌊(γ.1 x).im / s⌋)

/-- If `|a| ≤ R` then `⌊a / s⌋` lies in `[-⌈R / s⌉, ⌈R / s⌉]`. -/
lemma floor_bound {a R s : ℝ} (hs : 0 < s) (ha : |a| ≤ R) :
    ⌊a / s⌋ ∈ Finset.Icc (-(⌈R / s⌉ : ℤ)) ⌈R / s⌉ := by
  rw [Finset.mem_Icc]
  rw [abs_le] at ha
  constructor
  · have h1 : -(R / s) ≤ a / s := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right ha.1 hs.le
    have h2 : (((-(⌈R / s⌉ : ℤ)) : ℤ) : ℝ) ≤ a / s := by
      push_cast; linarith [Int.le_ceil (R / s)]
    exact Int.le_floor.mpr h2
  · have h1 : a / s ≤ R / s := div_le_div_of_nonneg_right ha.2 hs.le
    exact (Int.floor_le_floor h1).trans (Int.floor_le_ceil _)

/-- Two reals in the same cell of the grid `s ℤ` are within distance `s`. -/
lemma sub_lt_of_floor_eq {a b s : ℝ} (hs : 0 < s) (h : ⌊a / s⌋ = ⌊b / s⌋) : |a - b| < s := by
  have h1 := Int.floor_le (a / s)
  have h2 := Int.lt_floor_add_one (a / s)
  have h3 := Int.floor_le (b / s)
  have h4 := Int.lt_floor_add_one (b / s)
  rw [h] at h1 h2
  have : |a / s - b / s| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at this
  exact this

omit [Fintype G] [DecidableEq G] in
/-- Points in the same cell have character values within distance `2s`. -/
lemma norm_sub_lt_of_cell_eq {Γ : Finset (AddChar G ℂ)} {s : ℝ} (hs : 0 < s) {x y : G}
    (h : cell Γ s x = cell Γ s y) (γ : Γ) : ‖γ.1 x - γ.1 y‖ < 2 * s := by
  have h' := congrFun h γ
  simp only [cell, Prod.mk.injEq] at h'
  have h1 := sub_lt_of_floor_eq hs h'.1
  have h2 := sub_lt_of_floor_eq hs h'.2
  calc ‖γ.1 x - γ.1 y‖ ≤ |(γ.1 x - γ.1 y).re| + |(γ.1 x - γ.1 y).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ < s + s := by
        rw [Complex.sub_re, Complex.sub_im]
        have : (γ.1 x).re - 1 - ((γ.1 y).re - 1) = (γ.1 x).re - (γ.1 y).re := by ring
        rw [this] at h1
        linarith
    _ = 2 * s := by ring

omit [DecidableEq G] in
/-- **Covering lemma.** `|B(Γ,R)| ≤ (2⌈R/s⌉+1)^(2|Γ|) · |B(Γ,2s)|`. -/
theorem card_bohr_le_mul (Γ : Finset (AddChar G ℂ)) {R s : ℝ} (hs : 0 < s) :
    (bohr Γ R).card ≤ (2 * ⌈R / s⌉.toNat + 1) ^ (2 * Γ.card) * (bohr Γ (2 * s)).card := by
  classical
  classical
  set n : ℤ := ⌈R / s⌉
  set T : Finset (ℤ × ℤ) := Finset.Icc (-n) n ×ˢ Finset.Icc (-n) n
  set t : Finset (Γ → ℤ × ℤ) := Fintype.piFinset fun _ => T
  have hmaps : ∀ x ∈ bohr Γ R, cell Γ s x ∈ t := by
    intro x hx
    rw [mem_bohr] at hx
    simp only [t, Fintype.mem_piFinset]
    intro γ
    have hγ := hx γ.1 γ.2
    simp only [T, cell, Finset.mem_product]
    constructor
    · apply floor_bound hs
      calc |(γ.1 x).re - 1| = |(γ.1 x - 1).re| := by simp
        _ ≤ ‖γ.1 x - 1‖ := Complex.abs_re_le_norm _
        _ ≤ R := hγ
    · apply floor_bound hs
      calc |(γ.1 x).im| = |(γ.1 x - 1).im| := by simp
        _ ≤ ‖γ.1 x - 1‖ := Complex.abs_im_le_norm _
        _ ≤ R := hγ
  have hfib : ∀ c ∈ t,
      ((bohr Γ R).filter fun x => cell Γ s x = c).card ≤ (bohr Γ (2 * s)).card := by
    intro c _
    set F := (bohr Γ R).filter fun x => cell Γ s x = c
    rcases F.eq_empty_or_nonempty with hF | ⟨x₀, hx₀⟩
    · rw [hF]; exact Nat.zero_le _
    · have hsub : F.image (fun x => x - x₀) ⊆ bohr Γ (2 * s) := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        rw [mem_bohr]
        intro γ hγ
        have hxc := (Finset.mem_filter.mp hx).2
        have hx₀c := (Finset.mem_filter.mp hx₀).2
        rw [norm_char_sub]
        exact (norm_sub_lt_of_cell_eq hs (hxc.trans hx₀c.symm) ⟨γ, hγ⟩).le
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ (sub_left_injective)] at this
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have htcard : t.card ≤ (2 * n.toNat + 1) ^ (2 * Γ.card) := by
    simp only [t, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, T, Finset.card_product, Int.card_Icc]
    rw [← sq, ← pow_mul, mul_comm 2 Γ.card]
    apply Nat.pow_le_pow_left
    omega
  calc ∑ c ∈ t, ((bohr Γ R).filter fun x => cell Γ s x = c).card
      ≤ ∑ _c ∈ t, (bohr Γ (2 * s)).card := Finset.sum_le_sum hfib
    _ = t.card * (bohr Γ (2 * s)).card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ htcard

omit [DecidableEq G] in
/-- Bohr sets of nonnegative radius are nonempty. -/
lemma bohr_nonempty (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) : (bohr Γ ρ).Nonempty :=
  ⟨0, zero_mem_bohr Γ hρ⟩

omit [DecidableEq G] in
/-- **Dilation bound.** For `0 < ρ'`, `|B(Γ,ρ)| ≤ (2⌈2ρ/ρ'⌉+1)^(2|Γ|) |B(Γ,ρ')|`. -/
theorem card_bohr_le_of_pos (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) {ρ' : ℝ} (hρ' : 0 < ρ') :
    (bohr Γ ρ).card ≤ (2 * ⌈2 * ρ / ρ'⌉.toNat + 1) ^ (2 * Γ.card) * (bohr Γ ρ').card := by
  classical
  have := card_bohr_le_mul Γ (R := ρ) (s := ρ' / 2) (by positivity)
  rwa [show ρ / (ρ' / 2) = 2 * ρ / ρ' by field_simp, show 2 * (ρ' / 2) = ρ' by ring] at this

omit [DecidableEq G] in
/-- **Doubling.** `|B(Γ,2ρ)| ≤ 81^|Γ| |B(Γ,ρ)|` for `ρ > 0`. -/
theorem card_bohr_two_mul_le (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 < ρ) :
    (bohr Γ (2 * ρ)).card ≤ 81 ^ Γ.card * (bohr Γ ρ).card := by
  classical
  have := card_bohr_le_of_pos Γ (2 * ρ) hρ
  rwa [show 2 * (2 * ρ) / ρ = 4 by field_simp; ring, show ⌈(4 : ℝ)⌉.toNat = 4 by norm_num; rfl,
    pow_mul, show (2 * 4 + 1) ^ 2 = 81 by norm_num] at this

omit [DecidableEq G] in
/-- **Size lower bound.** `|G| ≤ (2⌈4/ρ⌉+1)^(2|Γ|) |B(Γ,ρ)|` for `ρ > 0`. -/
theorem card_univ_le_bohr (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 < ρ) :
    Fintype.card G ≤ (2 * ⌈4 / ρ⌉.toNat + 1) ^ (2 * Γ.card) * (bohr Γ ρ).card := by
  classical
  have := card_bohr_le_of_pos Γ 2 hρ
  rwa [bohr_two, Finset.card_univ, show 2 * (2 : ℝ) / ρ = 4 / ρ by ring] at this

omit [DecidableEq G] in
/-- **Size lower bound, `ρ^d` form.** For `0 < ρ ≤ 1`, `(ρ/11)^(2|Γ|) |G| ≤ |B(Γ,ρ)|`. -/
theorem card_bohr_ge (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (ρ / 11) ^ (2 * Γ.card) * Fintype.card G ≤ (bohr Γ ρ).card := by
  classical
  have h := card_univ_le_bohr Γ hρ
  have hR : (Fintype.card G : ℝ) ≤
      ((2 * ⌈4 / ρ⌉.toNat + 1 : ℕ) : ℝ) ^ (2 * Γ.card) * (bohr Γ ρ).card := by exact_mod_cast h
  have hc : ((2 * ⌈4 / ρ⌉.toNat + 1 : ℕ) : ℝ) ≤ 11 / ρ := by
    have h0 : (0 : ℝ) ≤ 4 / ρ := by positivity
    have h1 : ((⌈4 / ρ⌉.toNat : ℕ) : ℝ) < 4 / ρ + 1 := by
      have : ((⌈4 / ρ⌉.toNat : ℕ) : ℝ) = ((⌈4 / ρ⌉ : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.ceil_nonneg h0)]
      rw [this]; exact Int.ceil_lt_add_one _
    have h2 : (1 : ℝ) ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
    push_cast
    have : 11 / ρ = 8 / ρ + 3 * (1 / ρ) := by field_simp; norm_num
    rw [this]
    have : 2 * (4 / ρ) = 8 / ρ := by ring
    linarith
  have hpow : ((2 * ⌈4 / ρ⌉.toNat + 1 : ℕ) : ℝ) ^ (2 * Γ.card) ≤ (11 / ρ) ^ (2 * Γ.card) :=
    pow_le_pow_left₀ (by positivity) hc _
  have hB : (0 : ℝ) ≤ (bohr Γ ρ).card := by positivity
  have h3 : (Fintype.card G : ℝ) ≤ (11 / ρ) ^ (2 * Γ.card) * (bohr Γ ρ).card :=
    hR.trans (mul_le_mul_of_nonneg_right hpow hB)
  have h4 : (ρ / 11) ^ (2 * Γ.card) * (11 / ρ) ^ (2 * Γ.card) = 1 := by
    rw [← mul_pow, show ρ / 11 * (11 / ρ) = 1 by field_simp, one_pow]
  calc (ρ / 11) ^ (2 * Γ.card) * Fintype.card G
      ≤ (ρ / 11) ^ (2 * Γ.card) * ((11 / ρ) ^ (2 * Γ.card) * (bohr Γ ρ).card) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (bohr Γ ρ).card := by rw [← mul_assoc, h4, one_mul]

/-- **Ratio pigeonhole.** A positive sequence with `a J ≤ K a 0` has a step
`a (j+1) ≤ K^(1/J) a j`. -/
lemma exists_ratio_le (a : ℕ → ℝ) {J : ℕ} (hJ : 0 < J) (hpos : ∀ j ≤ J, 0 < a j) {K : ℝ}
    (hK : a J ≤ K * a 0) : ∃ j < J, a (j + 1) ≤ K ^ ((J : ℝ)⁻¹) * a j := by
  have hK0 : 0 ≤ K := by
    by_contra h; push Not at h
    have := hpos J le_rfl
    have : K * a 0 < 0 := mul_neg_of_neg_of_pos h (hpos 0 (Nat.zero_le _))
    linarith
  by_contra hcon
  push Not at hcon
  set r := K ^ ((J : ℝ)⁻¹)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hK0 _
  have key : ∀ j ≤ J, r ^ j * a 0 ≤ a j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hcon j (by omega)
      calc r ^ (j + 1) * a 0 = r * (r ^ j * a 0) := by ring
        _ ≤ r * a j := mul_le_mul_of_nonneg_left h1 hr0
        _ ≤ a (j + 1) := h2.le
  -- strictness at the last step
  have hlast : r ^ J * a 0 < a J := by
    obtain ⟨m, rfl⟩ : ∃ m, J = m + 1 := ⟨J - 1, by omega⟩
    have h1 := key m (by omega)
    have h2 := hcon m (by omega)
    calc r ^ (m + 1) * a 0 = r * (r ^ m * a 0) := by ring
      _ ≤ r * a m := mul_le_mul_of_nonneg_left h1 hr0
      _ < a (m + 1) := h2
  have hrJ : r ^ J = K := Real.rpow_inv_natCast_pow hK0 hJ.ne'
  rw [hrJ] at hlast
  linarith

omit [DecidableEq G] in
/-- **Regular radius (pigeonhole form).** For `ρ > 0` and `J ≥ 1` there is `j < J` such that the
Bohr sets at the consecutive radii `ρ(1 + j/J)` and `ρ(1 + (j+1)/J)` have
`|B_{ρ(1+(j+1)/J)}| ≤ (81^|Γ|)^(1/J) |B_{ρ(1+j/J)}|`. -/
theorem exists_regular_radius (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 < ρ) {J : ℕ}
    (hJ : 0 < J) :
    ∃ j < J, ((bohr Γ (ρ * (1 + (j + 1 : ℕ) / J))).card : ℝ) ≤
      ((81 : ℝ) ^ Γ.card) ^ ((J : ℝ)⁻¹) * (bohr Γ (ρ * (1 + j / J))).card := by
  classical
  set a : ℕ → ℝ := fun j => ((bohr Γ (ρ * (1 + j / J))).card : ℝ)
  have hpos : ∀ j ≤ J, 0 < a j := by
    intro j _
    simp only [a]
    exact_mod_cast (bohr_nonempty Γ (by positivity)).card_pos
  have hJR : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  have hK : a J ≤ (81 : ℝ) ^ Γ.card * a 0 := by
    simp only [a]
    rw [div_self hJR, show ρ * (1 + 1) = 2 * ρ by ring, Nat.cast_zero, zero_div, add_zero,
      mul_one]
    exact_mod_cast card_bohr_two_mul_le Γ hρ
  obtain ⟨j, hj, h⟩ := exists_ratio_le a hJ hpos hK
  exact ⟨j, hj, h⟩

/-- `(81^d)^(1/J) ≤ 1 + 9d/J` once `J ≥ 9d`. -/
lemma rpow_81_le (d J : ℕ) (hJ : 0 < J) (hdJ : 9 * d ≤ J) :
    ((81 : ℝ) ^ d) ^ ((J : ℝ)⁻¹) ≤ 1 + 9 * d / J := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hdJR : (9 : ℝ) * d ≤ J := by exact_mod_cast hdJ
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
  have hl81 : Real.log 81 < 4.3945 := by
    rw [show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow]
    have := Real.log_three_lt_d9; push_cast; linarith
  have hl0 : 0 ≤ Real.log 81 := Real.log_nonneg (by norm_num)
  set x := (d : ℝ) * Real.log 81 * (J : ℝ)⁻¹
  have hx0 : 0 ≤ x := by positivity
  have hxle : x ≤ 4.3945 * d / J := by
    simp only [x]; rw [← div_eq_mul_inv, div_le_div_iff_of_pos_right hJR]; nlinarith
  have hdJ' : (d : ℝ) / J ≤ 1 / 9 := by
    rw [div_le_div_iff₀ hJR (by norm_num)]; linarith
  have hx12 : x ≤ 1 / 2 := by
    have : 4.3945 * (d : ℝ) / J = 4.3945 * (d / J) := by ring
    rw [this] at hxle; linarith
  have h1 := Real.exp_bound_div_one_sub_of_interval hx0 (by linarith)
  have h2 : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have : 2 * x ≤ 9 * d / J := by
    have : 4.3945 * (d : ℝ) / J = 4.3945 * (d / J) := by ring
    have h9 : 9 * (d : ℝ) / J = 9 * (d / J) := by ring
    rw [this] at hxle; rw [h9]
    have : (0 : ℝ) ≤ d / J := by positivity
    linarith
  linarith

omit [DecidableEq G] in
/-- **Regular radius.** For `ρ > 0` and `J ≥ 9|Γ|` there is a radius `ρ₁ ∈ [ρ, 2ρ)` with
`|B(Γ, ρ₁ + ρ/J)| ≤ (1 + 9|Γ|/J) |B(Γ, ρ₁)|`. -/
theorem exists_regular_radius' (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 < ρ) {J : ℕ}
    (hJ : 0 < J) (hdJ : 9 * Γ.card ≤ J) :
    ∃ ρ₁ : ℝ, ρ ≤ ρ₁ ∧ ρ₁ < 2 * ρ ∧
      ((bohr Γ (ρ₁ + ρ / J)).card : ℝ) ≤ (1 + 9 * Γ.card / J) * (bohr Γ ρ₁).card := by
  classical
  obtain ⟨j, hj, h⟩ := exists_regular_radius Γ hρ hJ
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hjR : (j : ℝ) < J := by exact_mod_cast hj
  refine ⟨ρ * (1 + j / J), ?_, ?_, ?_⟩
  · have : (0 : ℝ) ≤ j / J := by positivity
    nlinarith
  · have : (j : ℝ) / J < 1 := by rw [div_lt_one hJR]; exact hjR
    nlinarith
  · have he : ρ * (1 + j / J) + ρ / J = ρ * (1 + ((j + 1 : ℕ) : ℝ) / J) := by
      push_cast; field_simp; ring
    rw [he]
    refine h.trans (mul_le_mul_of_nonneg_right (rpow_81_le _ _ hJ hdJ) (by positivity))

end Erdos142Lean.Bohr
