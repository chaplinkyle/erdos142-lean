/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bohr.Basic
import Erdos142Lean.Roth.Incr

/-!
# Density increment on a translate of a (small) Bohr set

The `L²→L∞` step of the Bohr-set (Bourgain) iteration: if the balanced function
`f = 1_A - α 1_B` of `A ⊆ B` correlates with a character `ψ` that is nearly constant on `S`
(e.g. `S = B(Γ ∪ {ψ}, ε)`), then `A` has increased density on some translate `y + S`, up to the
boundary term `|S| (|B - S| - |B|)`, which is small when `B` is regular.

## Main results

* `Erdos142Lean.Bourgain.exists_translate_increment`: the increment on a translate of `S`.
* `Erdos142Lean.Bourgain.exists_increment_on_bohr_set`: the same with `S` a Bohr set of rank
  one more.
* `Erdos142Lean.Bourgain.exists_large_relative_coeff`: for 3AP-free `A`, a large Fourier
  coefficient of `1_{A'} - c 1_{B'}` relative to `threeAPSum(1_A, 1_{B'}, 1_A)`.

## References

* J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9 (1999), no. 5,
  968–984.
-/

namespace Erdos142Lean.Bourgain

open Finset Erdos142Lean.Bohr

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- Translation averaging: `∑_y ∑_{s∈S} F(y+s) = |S| ∑_x F x`. -/
lemma sum_translates {M : Type*} [AddCommMonoid M] (S : Finset G) (F : G → M) :
    ∑ y, ∑ s ∈ S, F (y + s) = S.card • ∑ x, F x := by
  rw [Finset.sum_comm, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)

/-- The balanced function `1_A - α 1_B`. -/
noncomputable def balF (A B : Finset G) (α : ℝ) (x : G) : ℝ :=
  (if x ∈ A then 1 else 0) - α * (if x ∈ B then 1 else 0)

/-- Translate counts `|A ∩ (y + S)|`, as `#{s ∈ S | y + s ∈ A}`. -/
def cnt (A S : Finset G) (y : G) : ℕ := (S.filter fun s => y + s ∈ A).card

omit [Fintype G] in
/-- `cnt A S y` as a sum of indicators. -/
lemma cnt_eq_sum (A S : Finset G) (y : G) :
    (cnt A S y : ℝ) = ∑ s ∈ S, (if y + s ∈ A then (1 : ℝ) else 0) := by
  unfold cnt; rw [Finset.card_filter]; push_cast; rfl

/-- `∑_y |A ∩ (y + S)| = |S| |A|`. -/
lemma sum_cnt (A S : Finset G) : ∑ y, (cnt A S y : ℝ) = S.card * A.card := by
  simp_rw [cnt_eq_sum]
  rw [sum_translates S (fun x => if x ∈ A then (1 : ℝ) else 0), nsmul_eq_mul, Finset.sum_boole]
  simp

omit [Fintype G] in
/-- Sums of the balanced function over a translate `y + S`. -/
lemma sum_balF_eq (A B S : Finset G) (α : ℝ) (y : G) :
    ∑ s ∈ S, balF A B α (y + s) = cnt A S y - α * cnt B S y := by
  simp only [balF, Finset.sum_sub_distrib, ← Finset.mul_sum, cnt, Finset.sum_boole]

omit [Fintype G] in
/-- `|A ∩ (y + S)| ≤ |S|`. -/
lemma cnt_le (A S : Finset G) (y : G) : cnt A S y ≤ S.card := Finset.card_filter_le _ _

/-- **Increment on a translate.** Let `A ⊆ B`, `α = |A|/|B|`, `ψ` a character with
`‖ψ s - 1‖ ≤ ε` on `S`, `Φ = ‖∑ (1_A - α 1_B) ψ‖`, `Y = B - S`, and
`Z = |S|(Φ - 2ε|A|)/2 - |S|(|Y| - |B|)`. If `Z > 0` then some translate `y + S` (`y ∈ Y`)
has `|A ∩ (y + S)| ≥ α|S| + Z/|Y|`. -/
theorem exists_translate_increment (A B S : Finset G) (hAB : A ⊆ B) (hB : B.Nonempty)
    (ψ : AddChar G ℂ) {ε : ℝ} (hS : ∀ s ∈ S, ‖ψ s - 1‖ ≤ ε)
    (hZ : 0 < (S.card * (‖∑ x, (balF A B ((A.card : ℝ) / B.card) x : ℂ) * ψ x‖ -
        2 * ε * A.card)) / 2 -
        S.card * (((B ×ˢ S).image fun p => p.1 - p.2).card - (B.card : ℝ))) :
    ∃ y ∈ (B ×ˢ S).image (fun p => p.1 - p.2),
      ((A.card : ℝ) / B.card) * S.card +
        ((S.card * (‖∑ x, (balF A B ((A.card : ℝ) / B.card) x : ℂ) * ψ x‖ -
        2 * ε * A.card)) / 2 -
        S.card * (((B ×ˢ S).image fun p => p.1 - p.2).card - (B.card : ℝ))) /
        ((B ×ˢ S).image fun p => p.1 - p.2).card ≤ cnt A S y := by
  set α : ℝ := (A.card : ℝ) / B.card with hα
  set f := balF A B α
  set Φ := ‖∑ x, (f x : ℂ) * ψ x‖
  set Y := (B ×ˢ S).image fun p => p.1 - p.2
  set D : G → ℝ := fun y => ∑ s ∈ S, f (y + s)
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one hBpos]; exact_mod_cast Finset.card_le_card hAB
  have hε : 0 ≤ ε ∨ S = ∅ := by
    rcases S.eq_empty_or_nonempty with h | ⟨s, hs⟩
    · exact Or.inr h
    · exact Or.inl ((norm_nonneg _).trans (hS s hs))
  -- (a) approximation
  have hf1 : ∑ x, |f x| ≤ 2 * A.card := by
    have : ∀ x, |f x| ≤ (if x ∈ A then 1 else 0) + α * (if x ∈ B then 1 else 0) := by
      intro x
      simp only [f, balF]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by split_ifs <;> norm_num),
        abs_of_nonneg (mul_nonneg hα0 (by split_ifs <;> norm_num))]
    refine (Finset.sum_le_sum fun x _ => this x).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hα]; field_simp; ring
  have happrox : S.card * Φ - ε * S.card * ∑ x, |f x| ≤ ‖∑ y, ψ y * (D y : ℂ)‖ := by
    have h1 := sum_translates S (fun x => (f x : ℂ) * ψ x)
    have h2 := sum_translates S (fun x => |f x|)
    rw [nsmul_eq_mul] at h1 h2
    have hdiff : ‖∑ y, ∑ s ∈ S, (f (y + s) : ℂ) * ψ (y + s) - ∑ y, ψ y * (D y : ℂ)‖ ≤
        ε * ∑ y, ∑ s ∈ S, |f (y + s)| := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      simp only [D]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
      rw [show (f (y + s) : ℂ) * ψ (y + s) - ψ y * (f (y + s) : ℂ) =
          (f (y + s) : ℂ) * ψ y * (ψ s - 1) by rw [AddChar.map_add_eq_mul]; ring,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_char, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hS s hs) (abs_nonneg _)
    rw [h1, h2] at hdiff
    have hn : ‖(S.card : ℂ) * ∑ x, (f x : ℂ) * ψ x‖ = S.card * Φ := by
      rw [norm_mul, Complex.norm_natCast]
    have := norm_sub_norm_le ((S.card : ℂ) * ∑ x, (f x : ℂ) * ψ x) (∑ y, ψ y * (D y : ℂ))
    rw [hn] at this
    nlinarith [this, hdiff]
  -- (b) positive part
  have hDsum : ∑ y, D y = 0 := by
    have := sum_translates S f
    simp only [D]; rw [this, nsmul_eq_mul]
    have : ∑ x, f x = 0 := by
      simp only [f, balF, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hα]; field_simp; ring
    rw [this, mul_zero]
  have hpos := Erdos142Lean.Roth.sum_pos_part_ge Finset.univ D ψ (norm_char ψ) hDsum
  set X := (S.card * (Φ - 2 * ε * A.card)) / 2
  have hXle : X ≤ ∑ y, max (D y) 0 := by
    have hεS : ε * S.card * ∑ x, |f x| ≤ ε * S.card * (2 * A.card) := by
      rcases hε with h | h
      · exact mul_le_mul_of_nonneg_left hf1 (by positivity)
      · simp [h]
    simp only [X]; nlinarith
  -- (c) support in `Y`
  have hY : ∀ y, y ∉ Y → ∀ s ∈ S, y + s ∉ B := by
    intro y hy s hs hB'
    apply hy
    exact Finset.mem_image.mpr ⟨(y + s, s), Finset.mem_product.mpr ⟨hB', hs⟩, by simp⟩
  have hcntB0 : ∀ y, y ∉ Y → cnt B S y = 0 := by
    intro y hy
    simp only [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun s hs => hY y hy s hs
  have hcntA0 : ∀ y, y ∉ Y → cnt A S y = 0 := by
    intro y hy
    simp only [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun s hs h => hY y hy s hs (hAB h)
  have hDY : ∀ y, y ∉ Y → D y = 0 := by
    intro y hy; simp only [D, f]; rw [sum_balF_eq, hcntA0 y hy, hcntB0 y hy]; simp
  have hXY : X ≤ ∑ y ∈ Y, max (D y) 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ Y) (fun y _ hy => by simp [hDY y hy])] at hXle
    exact hXle
  -- (d) pass to `cnt A S y - α |S|`
  set D' : G → ℝ := fun y => cnt A S y - α * S.card
  have hD'ge : ∀ y, max (D y) 0 - (S.card - cnt B S y) ≤ max (D' y) 0 := by
    intro y
    have hDy : D y = cnt A S y - α * cnt B S y := by simp only [D, f]; rw [sum_balF_eq]
    have hc : (cnt B S y : ℝ) ≤ S.card := by exact_mod_cast cnt_le B S y
    have : D y - (S.card - cnt B S y) ≤ D' y := by
      simp only [D']; rw [hDy]; nlinarith
    rcases le_total (D y) 0 with h | h
    · rw [max_eq_right h]; linarith [le_max_right (D' y) 0]
    · rw [max_eq_left h]; linarith [le_max_left (D' y) 0]
  have hsumB : ∑ y ∈ Y, (cnt B S y : ℝ) = S.card * B.card := by
    rw [Finset.sum_subset (Finset.subset_univ Y) (fun y _ hy => by simp [hcntB0 y hy])]
    exact sum_cnt B S
  have hZsum : X - S.card * (Y.card - (B.card : ℝ)) ≤ ∑ y ∈ Y, max (D' y) 0 := by
    have h1 : ∑ y ∈ Y, (max (D y) 0 - (S.card - cnt B S y)) ≤ ∑ y ∈ Y, max (D' y) 0 :=
      Finset.sum_le_sum fun y _ => hD'ge y
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hsumB] at h1
    linarith
  -- (e) pigeonhole
  set Z := X - S.card * (Y.card - (B.card : ℝ))
  have hYne : Y.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hZsum
    linarith
  obtain ⟨y, hy, hmax⟩ := Y.exists_max_image (fun y => max (D' y) 0) hYne
  refine ⟨y, hy, ?_⟩
  have hle : ∑ y ∈ Y, max (D' y) 0 ≤ Y.card * max (D' y) 0 := by
    have := Finset.sum_le_card_nsmul Y (fun y => max (D' y) 0) _ hmax
    rwa [nsmul_eq_mul] at this
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hYne.card_pos
  have hDpos : 0 < max (D' y) 0 := by
    by_contra h; push Not at h
    have : (Y.card : ℝ) * max (D' y) 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hYpos.le h
    linarith
  have hDy : max (D' y) 0 = D' y := by
    rcases le_total (D' y) 0 with h | h
    · rw [max_eq_right h] at hDpos; linarith
    · exact max_eq_left h
  rw [hDy] at hle
  have : Z / Y.card ≤ D' y := by rw [div_le_iff₀ hYpos]; linarith
  simp only [D'] at this
  linarith

/-- **Increment on a translate of a Bohr set.** Let `A ⊆ B = B(Γ, ρ)`, `ψ` a character,
`S = B(Γ ∪ {ψ}, ε)` and `W = |B(Γ, ρ + ε)|`. With `Φ = ‖∑ (1_A - α 1_B) ψ‖` and
`Z = |S|(Φ - 2ε|A|)/2 - |S|(W - |B|) > 0`, some translate `y + S` has
`|A ∩ (y + S)| ≥ α|S| + Z/W`. (For regular `B`, `W - |B|` is small; see
`Erdos142Lean.Bohr.exists_regular_radius`.) -/
theorem exists_increment_on_bohr_set (Γ : Finset (AddChar G ℂ)) (ψ : AddChar G ℂ) {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (A : Finset G) (hAB : A ⊆ bohr Γ ρ)
    (hZ : 0 < ((bohr (insert ψ Γ) ε).card *
        (‖∑ x, (balF A (bohr Γ ρ) ((A.card : ℝ) / (bohr Γ ρ).card) x : ℂ) * ψ x‖ -
          2 * ε * A.card)) / 2 -
        (bohr (insert ψ Γ) ε).card * ((bohr Γ (ρ + ε)).card - ((bohr Γ ρ).card : ℝ))) :
    ∃ y : G,
      ((A.card : ℝ) / (bohr Γ ρ).card) * (bohr (insert ψ Γ) ε).card +
        (((bohr (insert ψ Γ) ε).card *
        (‖∑ x, (balF A (bohr Γ ρ) ((A.card : ℝ) / (bohr Γ ρ).card) x : ℂ) * ψ x‖ -
          2 * ε * A.card)) / 2 -
        (bohr (insert ψ Γ) ε).card * ((bohr Γ (ρ + ε)).card - ((bohr Γ ρ).card : ℝ))) /
        (bohr Γ (ρ + ε)).card ≤ cnt A (bohr (insert ψ Γ) ε) y := by
  set B := bohr Γ ρ
  set S := bohr (insert ψ Γ) ε
  set W := ((bohr Γ (ρ + ε)).card : ℝ)
  set Y := (B ×ˢ S).image fun p => p.1 - p.2
  have hBne : B.Nonempty := bohr_nonempty Γ hρ
  have hSψ : ∀ s ∈ S, ‖ψ s - 1‖ ≤ ε := fun s hs =>
    (mem_bohr.mp hs) ψ (Finset.mem_insert_self _ _)
  have hYW : (Y.card : ℝ) ≤ W := by
    have : Y ⊆ bohr Γ (ρ + ε) := by
      intro z hz
      obtain ⟨⟨b, s⟩, hbs, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hb, hs⟩ := Finset.mem_product.mp hbs
      exact sub_mem_bohr hb (bohr_anti (Finset.subset_insert _ _) hs)
    simp only [W]; exact_mod_cast Finset.card_le_card this
  set X := ((S.card : ℝ) * (‖∑ x, (balF A B ((A.card : ℝ) / B.card) x : ℂ) * ψ x‖ -
      2 * ε * A.card)) / 2
  have hS0 : (0 : ℝ) ≤ S.card := by positivity
  have hZY : X - S.card * (W - B.card) ≤ X - S.card * (Y.card - (B.card : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hYW hS0
    linarith
  obtain ⟨y, hy, hcnt⟩ := exists_translate_increment A B S hAB hBne ψ hSψ (hZ.trans_le hZY)
  refine ⟨y, le_trans ?_ hcnt⟩
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast (Finset.card_pos.mpr ⟨y, hy⟩)
  have hWpos : 0 < W := lt_of_lt_of_le hYpos hYW
  have key : (X - S.card * (W - B.card)) / W ≤ (X - S.card * (Y.card - (B.card : ℝ))) / Y.card :=
    calc (X - S.card * (W - B.card)) / W ≤ (X - S.card * (W - B.card)) / Y.card :=
          div_le_div_of_nonneg_left hZ.le hYpos hYW
      _ ≤ _ := div_le_div_of_nonneg_right hZY hYpos.le
  linarith [key]

/- ### 3-AP counting relative to a Bohr set (middle variable at the smaller scale) -/

open Erdos142Lean.Fourier

omit [DecidableEq G] in
/-- `threeAPSum` is linear in the middle argument. -/
lemma threeAPSum_middle_sub (f g₁ g₂ h : G → ℂ) (c : ℂ) :
    threeAPSum f (g₁ - c • g₂) h = threeAPSum f g₁ h - c * threeAPSum f g₂ h := by
  simp only [threeAPSum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by ring

/-- **Relative counting lemma.** If every coefficient of `1_{A'} - c 1_{B'}` is at most `S`, then
`threeAPSum(1_A, 1_{A'}, 1_A)` is `c · threeAPSum(1_A, 1_{B'}, 1_A)` up to `S |A|`. -/
theorem norm_threeAPSum_relative_le (A A' B' : Finset G) (c : ℂ) {S : ℝ}
    (hS : ∀ ψ, ‖fhat (ind A' - c • ind B') ψ‖ ≤ S) :
    ‖threeAPSum (ind A) (ind A') (ind A) - c * threeAPSum (ind A) (ind B') (ind A)‖ ≤
      S * A.card := by
  rw [← threeAPSum_middle_sub]
  have := norm_threeAPSum_le_middle (ind A) (ind A' - c • ind B') (ind A) hS
  rwa [l2NormSq_ind, mul_assoc, Real.mul_self_sqrt (by positivity)] at this

/-- For 3-AP-free `A` and `A' ⊆ A`, `threeAPSum(1_A, 1_{A'}, 1_A) = |A'|` (only trivial
progressions). -/
theorem threeAPSum_middle_of_threeAPFree (A A' : Finset G) (hA : ThreeAPFree (A : Set G))
    (hA' : A' ⊆ A) : threeAPSum (ind A) (ind A') (ind A) = A'.card := by
  unfold threeAPSum
  have : ∀ x, ∑ d, ind A x * ind A' (x + d) * ind A (x + 2 • d) = ind A' x := by
    intro x
    rw [Finset.sum_eq_single 0]
    · simp only [add_zero, smul_zero]; unfold ind
      by_cases h : x ∈ A'
      · simp [h, hA' h]
      · simp [h]
    · intro d _ hd
      unfold ind
      split_ifs with h1 h2 h3 <;> try simp only [mul_one, mul_zero]
      exfalso; apply hd
      have := hA h1 (hA' h2) h3 (by rw [two_nsmul]; abel)
      have : x + d = x := this.symm
      simpa using this
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [this]; simp [ind, Finset.sum_ite_mem]

/-- **Large relative coefficient.** Let `A` be 3-AP-free and nonempty, `A' ⊆ A`, `B'` any set
and `c : ℂ`. Some character `ψ` has
`‖(1_{A'} - c 1_{B'})^(ψ)‖ ≥ (‖c‖ ‖threeAPSum(1_A, 1_{B'}, 1_A)‖ - |A'|) / |A|`. -/
theorem exists_large_relative_coeff (A A' B' : Finset G) (hA : ThreeAPFree (A : Set G))
    (hAne : A.Nonempty) (hA' : A' ⊆ A) (c : ℂ) :
    ∃ ψ : AddChar G ℂ, (‖c‖ * ‖threeAPSum (ind A) (ind B') (ind A)‖ - A'.card) / A.card ≤
      ‖fhat (ind A' - c • ind B') ψ‖ := by
  obtain ⟨ψ, -, hψ⟩ := (Finset.univ : Finset (AddChar G ℂ)).exists_max_image
    (fun ψ => ‖fhat (ind A' - c • ind B') ψ‖) Finset.univ_nonempty
  refine ⟨ψ, ?_⟩
  have hb := norm_threeAPSum_relative_le A A' B' c (fun φ => hψ φ (Finset.mem_univ _))
  rw [threeAPSum_middle_of_threeAPFree A A' hA hA'] at hb
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  rw [div_le_iff₀ hApos]
  have := norm_sub_norm_le (c * threeAPSum (ind A) (ind B') (ind A)) (A'.card : ℂ)
  rw [norm_sub_rev] at hb
  rw [norm_mul, Complex.norm_natCast] at this
  linarith

end Erdos142Lean.Bourgain
