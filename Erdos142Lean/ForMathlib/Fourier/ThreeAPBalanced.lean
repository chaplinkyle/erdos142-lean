/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Fourier.ThreeAP

/-!
# Balanced-function estimates for three-term progressions

Trilinear estimates for `threeAPSum` on a finite abelian group of odd order, and their
application to the balanced function `1_A - c 1_B` of a 3AP-free set `A ⊆ B`.

## Main definitions

* `Erdos142Lean.Fourier.l2NormSq`: the squared `ℓ²` norm `∑_x ‖g x‖²`.

## Main results

* `Erdos142Lean.Fourier.sum_norm_dilated_sq`: Parseval for the dilated coefficient.
* `Erdos142Lean.Fourier.norm_threeAPSum_le_left` (and `_middle`, `_right`):
  `‖threeAPSum f g h‖ ≤ (sup ‖f̂‖) ‖g‖₂ ‖h‖₂`, in each slot.
* `Erdos142Lean.Fourier.threeAPSum_telescope`:
  `T(a,a,a) - T(b,b,b) = T(a-b,a,a) + T(b,a-b,a) + T(b,b,a-b)`.
* `Erdos142Lean.Fourier.exists_large_balanced_coeff`: if `A ⊆ B` is 3AP-free with relative
  density `c` and `c³ ‖T(1_B)‖ > |A|`, the balanced function has a non-trivial Fourier
  coefficient of size `≥ (c³ ‖T(1_B)‖ - |A|) / (3 |B|)`.
-/

namespace Erdos142Lean.Fourier

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `‖g‖₂²`. -/
noncomputable def l2NormSq (g : G → ℂ) : ℝ := ∑ x, ‖g x‖ ^ 2

omit [AddCommGroup G] [DecidableEq G] in
/-- `‖g‖₂²` is non-negative. -/
lemma l2NormSq_nonneg (g : G → ℂ) : 0 ≤ l2NormSq g := Finset.sum_nonneg fun _ _ => by positivity

omit [DecidableEq G] in
/-- Dilation of characters by `-2` is injective on a group of odd order. -/
lemma compNegTwo_injective (hodd : Odd (Fintype.card G)) :
    Function.Injective (fun ψ : AddChar G ℂ => ψ.compAddMonoidHom negTwo) := by
  intro ψ₁ ψ₂ h
  ext z
  obtain ⟨y, rfl⟩ := negTwo_surjective hodd z
  have := congrArg (fun χ : AddChar G ℂ => χ y) h
  simpa using this

omit [DecidableEq G] in
/-- The dilated sum `∑ g y ψ(-2y)` is a Fourier coefficient of `g`. -/
lemma dilated_eq_fhat (g : G → ℂ) (ψ : AddChar G ℂ) :
    ∑ y, g y * ψ (-(2 • y)) = fhat g (ψ.compAddMonoidHom negTwo) := by
  simp [fhat]

omit [DecidableEq G] in
/-- Parseval for the dilated coefficient (odd order). -/
theorem sum_norm_dilated_sq (hodd : Odd (Fintype.card G)) (g : G → ℂ) :
    ∑ ψ : AddChar G ℂ, ‖∑ y, g y * ψ (-(2 • y))‖ ^ 2 = Fintype.card G * l2NormSq g := by
  simp_rw [dilated_eq_fhat]
  have hbij : Function.Bijective (fun ψ : AddChar G ℂ => ψ.compAddMonoidHom negTwo) :=
    (compNegTwo_injective hodd).bijective_of_finite
  rw [Fintype.sum_bijective _ hbij (fun ψ => ‖fhat g (ψ.compAddMonoidHom negTwo)‖ ^ 2)
    (fun ψ => ‖fhat g ψ‖ ^ 2) (fun _ => rfl), parseval]
  rfl

omit [AddCommGroup G] [DecidableEq G] in
/-- `√(|G| a) = √|G| √a`. -/
lemma sqrt_card_mul (a : ℝ) (_ha : 0 ≤ a) :
    √((Fintype.card G : ℝ) * a) = √(Fintype.card G : ℝ) * √a := Real.sqrt_mul (by positivity) a

/-- Hölder-type estimate `‖∑ u v w‖ ≤ (sup ‖u‖) ‖v‖₂ ‖w‖₂` over a finite non-empty index type;
the core estimate shared by the three slots of `threeAPSum`. -/
lemma card_mul_norm_threeAPSum_le_aux {ι : Type*} [Fintype ι] [Nonempty ι] (u v w : ι → ℂ)
    {S : ℝ} (hS : ∀ ψ, ‖u ψ‖ ≤ S) {X Y : ℝ} (hv : ∑ ψ, ‖v ψ‖ ^ 2 = X)
    (hw : ∑ ψ, ‖w ψ‖ ^ 2 = Y) :
    ‖∑ ψ, u ψ * v ψ * w ψ‖ ≤ S * √X * √Y := by
  have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hS (Classical.arbitrary ι))
  calc ‖∑ ψ, u ψ * v ψ * w ψ‖ ≤ ∑ ψ, ‖u ψ * v ψ * w ψ‖ := norm_sum_le _ _
    _ ≤ ∑ ψ, S * (‖v ψ‖ * ‖w ψ‖) := by
        refine Finset.sum_le_sum fun ψ _ => ?_
        rw [norm_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hS ψ) (by positivity)
    _ = S * ∑ ψ, ‖v ψ‖ * ‖w ψ‖ := by rw [Finset.mul_sum]
    _ ≤ S * (√(∑ ψ, ‖v ψ‖ ^ 2) * √(∑ ψ, ‖w ψ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hS0
    _ = S * √X * √Y := by rw [hv, hw]; ring

omit [DecidableEq G] in
/-- **Trilinear bound, first slot.** -/
theorem norm_threeAPSum_le_left (hodd : Odd (Fintype.card G)) (f g h : G → ℂ) {S : ℝ}
    (hS : ∀ ψ, ‖fhat f ψ‖ ≤ S) : ‖threeAPSum f g h‖ ≤ S * √(l2NormSq g) * √(l2NormSq h) := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have key := card_mul_norm_threeAPSum_le_aux (ι := AddChar G ℂ) (fun ψ => fhat f ψ)
    (fun ψ => ∑ y, g y * ψ (-(2 • y)))
    (fun ψ => fhat h ψ) hS (sum_norm_dilated_sq hodd g) (parseval h)
  rw [← threeAPCount_fourier, norm_mul, Complex.norm_natCast,
    sqrt_card_mul _ (l2NormSq_nonneg g), sqrt_card_mul _ (by positivity)] at key
  have hs : √(Fintype.card G : ℝ) * √(Fintype.card G : ℝ) = Fintype.card G :=
    Real.mul_self_sqrt hG.le
  have : (Fintype.card G : ℝ) * ‖threeAPSum f g h‖ ≤
      (Fintype.card G : ℝ) * (S * √(l2NormSq g) * √(l2NormSq h)) := by
    calc (Fintype.card G : ℝ) * ‖threeAPSum f g h‖ ≤ _ := key
      _ = _ := by
        unfold l2NormSq
        linear_combination (S * √(∑ x, ‖g x‖ ^ 2) * √(∑ x, ‖h x‖ ^ 2)) * hs
  exact le_of_mul_le_mul_left this hG

omit [DecidableEq G] in
/-- `threeAPSum` is symmetric under reversing progressions. -/
theorem threeAPSum_comm (f g h : G → ℂ) : threeAPSum f g h = threeAPSum h g f := by
  unfold threeAPSum
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun d => ?_
  refine Fintype.sum_equiv (Equiv.addRight (2 • d)) _ _ fun x => ?_
  simp only [Equiv.neg_apply, Equiv.coe_addRight, smul_neg]
  have h1 : x + 2 • d + -d = x + d := by rw [two_nsmul]; abel
  have h2 : x + 2 • d + -(2 • d) = x := by abel
  rw [h1, h2]; ring

omit [DecidableEq G] in
/-- **Trilinear bound, third slot.** -/
theorem norm_threeAPSum_le_right (hodd : Odd (Fintype.card G)) (f g h : G → ℂ) {S : ℝ}
    (hS : ∀ ψ, ‖fhat h ψ‖ ≤ S) : ‖threeAPSum f g h‖ ≤ S * √(l2NormSq g) * √(l2NormSq f) := by
  rw [threeAPSum_comm]; exact norm_threeAPSum_le_left hodd h g f hS

omit [DecidableEq G] in
/-- **Trilinear bound, middle slot.** -/
theorem norm_threeAPSum_le_middle (f g h : G → ℂ) {S : ℝ}
    (hS : ∀ ψ, ‖fhat g ψ‖ ≤ S) : ‖threeAPSum f g h‖ ≤ S * √(l2NormSq f) * √(l2NormSq h) := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hS' : ∀ ψ : AddChar G ℂ, ‖∑ y, g y * ψ (-(2 • y))‖ ≤ S := fun ψ => by
    rw [dilated_eq_fhat]; exact hS _
  have key := card_mul_norm_threeAPSum_le_aux (ι := AddChar G ℂ) (fun ψ => ∑ y, g y * ψ (-(2 • y)))
    (fun ψ => fhat f ψ) (fun ψ => fhat h ψ) hS' (parseval f) (parseval h)
  have hre : ∑ ψ : AddChar G ℂ, (∑ y, g y * ψ (-(2 • y))) * fhat f ψ * fhat h ψ =
      ∑ ψ : AddChar G ℂ, fhat f ψ * (∑ y, g y * ψ (-(2 • y))) * fhat h ψ :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hre, ← threeAPCount_fourier, norm_mul, Complex.norm_natCast,
    sqrt_card_mul _ (by positivity), sqrt_card_mul _ (by positivity)] at key
  have hs : √(Fintype.card G : ℝ) * √(Fintype.card G : ℝ) = Fintype.card G :=
    Real.mul_self_sqrt hG.le
  have : (Fintype.card G : ℝ) * ‖threeAPSum f g h‖ ≤
      (Fintype.card G : ℝ) * (S * √(l2NormSq f) * √(l2NormSq h)) := by
    calc (Fintype.card G : ℝ) * ‖threeAPSum f g h‖ ≤ _ := key
      _ = _ := by
        unfold l2NormSq
        linear_combination (S * √(∑ x, ‖f x‖ ^ 2) * √(∑ x, ‖h x‖ ^ 2)) * hs
  exact le_of_mul_le_mul_left this hG

omit [DecidableEq G] in
/-- Telescoping identity for the trilinear form. -/
theorem threeAPSum_telescope (a b : G → ℂ) :
    threeAPSum a a a - threeAPSum b b b =
      threeAPSum (a - b) a a + threeAPSum b (a - b) a + threeAPSum b b (a - b) := by
  simp only [threeAPSum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Pi.sub_apply]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by ring

omit [DecidableEq G] in
/-- `threeAPSum` is homogeneous of degree three. -/
lemma threeAPSum_smul (c : ℂ) (b : G → ℂ) :
    threeAPSum (c • b) (c • b) (c • b) = c ^ 3 * threeAPSum b b b := by
  simp only [threeAPSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by ring

omit [AddCommGroup G] in
/-- `‖1_A‖₂² = |A|`. -/
lemma l2NormSq_ind (A : Finset G) : l2NormSq (ind A) = A.card := sum_norm_ind_sq A

omit [AddCommGroup G] in
/-- `‖c 1_B‖₂² = c² |B|`. -/
lemma l2NormSq_smul_ind (c : ℝ) (B : Finset G) :
    l2NormSq ((c : ℂ) • ind B) = c ^ 2 * B.card := by
  unfold l2NormSq
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  rw [← Finset.mul_sum]
  have := sum_norm_ind_sq B
  rw [this]

/-- The balanced function `1_A - (|A| / |B|) 1_B` has vanishing mean. -/
lemma fhat_balanced_zero {A B : Finset G} (hB : B.Nonempty) :
    fhat (ind A - (((A.card : ℝ) / B.card : ℝ) : ℂ) • ind B : G → ℂ) 0 = 0 := by
  have hBc : (B.card : ℂ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  unfold fhat
  simp only [AddChar.zero_apply, mul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ x, ind A x = A.card := by simpa [fhat] using fhat_ind_zero A
  have h2 : ∑ x, ind B x = B.card := by simpa [fhat] using fhat_ind_zero B
  rw [h1, h2]
  push_cast
  field_simp; ring

/-- **Large balanced Fourier coefficient.** Let `G` have odd order, `A ⊆ B` with `A` 3-AP-free,
`c = |A|/|B|`, and `f = 1_A - c 1_B`. If `c³ ‖threeAPSum(1_B)‖ > |A|` then some non-trivial `ψ` has
`‖f̂(ψ)‖ ≥ (c³ ‖threeAPSum(1_B)‖ - |A|) / (3|B|)`. -/
theorem exists_large_balanced_coeff (hodd : Odd (Fintype.card G)) {A B : Finset G}
    (hAB : A ⊆ B) (hA : ThreeAPFree (A : Set G))
    (hgain : (A.card : ℝ) < ((A.card : ℝ) / B.card) ^ 3 * ‖threeAPSum (ind B) (ind B) (ind B)‖) :
    ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧
      (((A.card : ℝ) / B.card) ^ 3 * ‖threeAPSum (ind B) (ind B) (ind B)‖ - A.card) / (3 * B.card) ≤
        ‖fhat (ind A - (((A.card : ℝ) / B.card : ℝ) : ℂ) • ind B : G → ℂ) ψ‖ := by
  have hBne : B.Nonempty := by
    rcases B.eq_empty_or_nonempty with h | h
    · subst h
      simp only [card_empty, Nat.cast_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul] at hgain
      exact absurd hgain (not_lt.mpr (Nat.cast_nonneg _))
    · exact h
  set c : ℝ := (A.card : ℝ) / B.card with hc
  set f : G → ℂ := ind A - (c : ℂ) • ind B with hf
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hBne.card_pos
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one hBpos]; exact_mod_cast Finset.card_le_card hAB
  by_contra hcon
  push Not at hcon
  set S := (c ^ 3 * ‖threeAPSum (ind B) (ind B) (ind B)‖ - A.card) / (3 * B.card)
  have hSpos : 0 < S := div_pos (by linarith) (by positivity)
  have hS : ∀ ψ, ‖fhat f ψ‖ ≤ S := by
    intro ψ
    by_cases hψ : ψ = 0
    · subst hψ; rw [hf, fhat_balanced_zero hBne, norm_zero]; exact hSpos.le
    · exact (hcon ψ hψ).le
  -- the three error terms
  have hNA : l2NormSq (ind A) ≤ B.card := by
    rw [l2NormSq_ind]; exact_mod_cast Finset.card_le_card hAB
  have hNB : l2NormSq ((c : ℂ) • ind B) ≤ B.card := by
    rw [l2NormSq_smul_ind]
    have : c ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hsq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ B.card → y ≤ B.card → √x * √y ≤ B.card := by
    intro x y hx hy hxB hyB
    rw [← Real.sqrt_mul hx]
    calc √(x * y) ≤ √((B.card : ℝ) * B.card) :=
          Real.sqrt_le_sqrt (mul_le_mul hxB hyB hy hBpos.le)
      _ = B.card := Real.sqrt_mul_self hBpos.le
  have e1 := norm_threeAPSum_le_left hodd f (ind A) (ind A) hS
  have e2 := norm_threeAPSum_le_middle ((c : ℂ) • ind B) f (ind A) hS
  have e3 := norm_threeAPSum_le_right hodd ((c : ℂ) • ind B) ((c : ℂ) • ind B) f hS
  have b1 : ‖threeAPSum f (ind A) (ind A)‖ ≤ S * B.card := by
    refine e1.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hsq _ _ (l2NormSq_nonneg _) (l2NormSq_nonneg _) hNA hNA) hSpos.le
  have b2 : ‖threeAPSum ((c : ℂ) • ind B) f (ind A)‖ ≤ S * B.card := by
    refine e2.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hsq _ _ (l2NormSq_nonneg _) (l2NormSq_nonneg _) hNB hNA) hSpos.le
  have b3 : ‖threeAPSum ((c : ℂ) • ind B) ((c : ℂ) • ind B) f‖ ≤ S * B.card := by
    refine e3.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hsq _ _ (l2NormSq_nonneg _) (l2NormSq_nonneg _) hNB hNB) hSpos.le
  have htel := threeAPSum_telescope (ind A) ((c : ℂ) • ind B)
  rw [threeAPSum_smul, threeAPSum_ind_of_threeAPFree A hA] at htel
  have hsub : ind A - (c : ℂ) • ind B = f := rfl
  rw [hsub] at htel
  have hnorm : ‖(A.card : ℂ) - (c : ℂ) ^ 3 * threeAPSum (ind B) (ind B) (ind B)‖ ≤
      3 * (S * B.card) := by
    rw [htel]
    calc _ ≤ ‖threeAPSum f (ind A) (ind A) + threeAPSum ((c : ℂ) • ind B) f (ind A)‖ +
          ‖threeAPSum ((c : ℂ) • ind B) ((c : ℂ) • ind B) f‖ := norm_add_le _ _
      _ ≤ ‖threeAPSum f (ind A) (ind A)‖ + ‖threeAPSum ((c : ℂ) • ind B) f (ind A)‖ +
          ‖threeAPSum ((c : ℂ) • ind B) ((c : ℂ) • ind B) f‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 3 * (S * B.card) := by linarith
  have hlow : c ^ 3 * ‖threeAPSum (ind B) (ind B) (ind B)‖ - A.card ≤
      ‖(A.card : ℂ) - (c : ℂ) ^ 3 * threeAPSum (ind B) (ind B) (ind B)‖ := by
    have := norm_sub_norm_le ((c : ℂ) ^ 3 * threeAPSum (ind B) (ind B) (ind B)) (A.card : ℂ)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0,
      Complex.norm_natCast, norm_sub_rev] at this
    exact this
  have hSdef : 3 * (S * B.card) = c ^ 3 * ‖threeAPSum (ind B) (ind B) (ind B)‖ - A.card := by
    simp only [S]; field_simp
  -- equality case is not a contradiction yet; use strictness via a smaller `S`
  obtain ⟨S', hS'lt, hS'⟩ : ∃ S' < S, ∀ ψ, ‖fhat f ψ‖ ≤ S' := by
    obtain ⟨ψ₀, -, hmax⟩ := (Finset.univ : Finset (AddChar G ℂ)).exists_max_image
      (fun ψ => ‖fhat f ψ‖) Finset.univ_nonempty
    refine ⟨max ‖fhat f ψ₀‖ (S / 2), max_lt ?_ (by linarith), fun ψ =>
      (hmax ψ (Finset.mem_univ _)).trans (le_max_left _ _)⟩
    by_cases h0 : ψ₀ = 0
    · subst h0; rw [hf, fhat_balanced_zero hBne, norm_zero]; exact hSpos
    · exact hcon ψ₀ h0
  have hS'pos : 0 ≤ S' := le_trans (norm_nonneg _) (hS' 0)
  have e1' := norm_threeAPSum_le_left hodd f (ind A) (ind A) hS'
  have e2' := norm_threeAPSum_le_middle ((c : ℂ) • ind B) f (ind A) hS'
  have e3' := norm_threeAPSum_le_right hodd ((c : ℂ) • ind B) ((c : ℂ) • ind B) f hS'
  have b1' : ‖threeAPSum f (ind A) (ind A)‖ ≤ S' * B.card := by
    refine e1'.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsq _ _ (l2NormSq_nonneg _) (l2NormSq_nonneg _) hNA hNA) hS'pos
  have b2' : ‖threeAPSum ((c : ℂ) • ind B) f (ind A)‖ ≤ S' * B.card := by
    refine e2'.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsq _ _ (l2NormSq_nonneg _) (l2NormSq_nonneg _) hNB hNA) hS'pos
  have b3' : ‖threeAPSum ((c : ℂ) • ind B) ((c : ℂ) • ind B) f‖ ≤ S' * B.card := by
    refine e3'.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsq _ _ (l2NormSq_nonneg _) (l2NormSq_nonneg _) hNB hNB) hS'pos
  have hnorm' : ‖(A.card : ℂ) - (c : ℂ) ^ 3 * threeAPSum (ind B) (ind B) (ind B)‖ ≤
      3 * (S' * B.card) := by
    rw [htel]
    calc _ ≤ ‖threeAPSum f (ind A) (ind A) + threeAPSum ((c : ℂ) • ind B) f (ind A)‖ +
          ‖threeAPSum ((c : ℂ) • ind B) ((c : ℂ) • ind B) f‖ := norm_add_le _ _
      _ ≤ ‖threeAPSum f (ind A) (ind A)‖ + ‖threeAPSum ((c : ℂ) • ind B) f (ind A)‖ +
          ‖threeAPSum ((c : ℂ) • ind B) ((c : ℂ) • ind B) f‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 3 * (S' * B.card) := by linarith
  have : S' * B.card < S * B.card := mul_lt_mul_of_pos_right hS'lt hBpos
  linarith

/-- **Large balanced Fourier coefficient, sharp form** (denominator `3|A|`, giving the classical
`≳ c² n` size). Let `G` have odd order, `A ⊆ B` with `A` 3-AP-free,
`c = |A|/|B|`, and `f = 1_A - c 1_B`. If `c³ ‖threeAPSum(1_B)‖ > |A|` then some non-trivial `ψ` has
`‖f̂(ψ)‖ ≥ (c³ ‖threeAPSum(1_B)‖ - |A|) / (3|A|)`. -/
theorem exists_large_balanced_coeff' (hodd : Odd (Fintype.card G)) {A B : Finset G}
    (hAB : A ⊆ B) (hA : ThreeAPFree (A : Set G))
    (hgain : (A.card : ℝ) < ((A.card : ℝ) / B.card) ^ 3 * ‖threeAPSum (ind B) (ind B) (ind B)‖) :
    ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧
      (((A.card : ℝ) / B.card) ^ 3 * ‖threeAPSum (ind B) (ind B) (ind B)‖ - A.card) / (3 * A.card) ≤
        ‖fhat (ind A - (((A.card : ℝ) / B.card : ℝ) : ℂ) • ind B : G → ℂ) ψ‖ := by
  have hBne : B.Nonempty := by
    rcases B.eq_empty_or_nonempty with h | h
    · subst h
      simp only [card_empty, Nat.cast_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul] at hgain
      exact absurd hgain (not_lt.mpr (Nat.cast_nonneg _))
    · exact h
  set c : ℝ := (A.card : ℝ) / B.card with hc
  set f : G → ℂ := ind A - (c : ℂ) • ind B with hf
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hBne.card_pos
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one hBpos]; exact_mod_cast Finset.card_le_card hAB
  by_contra hcon
  push Not at hcon
  have hApos : (0 : ℝ) < A.card := by
    rcases Nat.eq_zero_or_pos A.card with h | h
    · rw [hc, h] at hgain; simp at hgain
    · exact_mod_cast h
  set S := (c ^ 3 * ‖threeAPSum (ind B) (ind B) (ind B)‖ - A.card) / (3 * A.card)
  have hSpos : 0 < S := div_pos (by linarith) (by positivity)
  have hS : ∀ ψ, ‖fhat f ψ‖ ≤ S := by
    intro ψ
    by_cases hψ : ψ = 0
    · subst hψ; rw [hf, fhat_balanced_zero hBne, norm_zero]; exact hSpos.le
    · exact (hcon ψ hψ).le
  -- the three error terms
  have hNA : l2NormSq (ind A) ≤ A.card := by
    rw [l2NormSq_ind]
  have hNB : l2NormSq ((c : ℂ) • ind B) ≤ A.card := by
    rw [l2NormSq_smul_ind]
    have : c ^ 2 * B.card = c * A.card := by rw [hc]; field_simp
    rw [this]; nlinarith
  have hsq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ A.card → y ≤ A.card → √x * √y ≤ A.card := by
    intro x y hx hy hxB hyB
    rw [← Real.sqrt_mul hx]
    calc √(x * y) ≤ √((A.card : ℝ) * A.card) :=
          Real.sqrt_le_sqrt (mul_le_mul hxB hyB hy hApos.le)
      _ = A.card := Real.sqrt_mul_self hApos.le
  have e1 := norm_threeAPSum_le_left hodd f (ind A) (ind A) hS
  have e2 := norm_threeAPSum_le_middle ((c : ℂ) • ind B) f (ind A) hS
  have e3 := norm_threeAPSum_le_right hodd ((c : ℂ) • ind B) ((c : ℂ) • ind B) f hS
  have b1 : ‖threeAPSum f (ind A) (ind A)‖ ≤ S * A.card := by
    refine e1.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hsq _ _ (l2NormSq_nonneg _) (l2NormSq_nonneg _) hNA hNA) hSpos.le
  have b2 : ‖threeAPSum ((c : ℂ) • ind B) f (ind A)‖ ≤ S * A.card := by
    refine e2.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hsq _ _ (l2NormSq_nonneg _) (l2NormSq_nonneg _) hNB hNA) hSpos.le
  have b3 : ‖threeAPSum ((c : ℂ) • ind B) ((c : ℂ) • ind B) f‖ ≤ S * A.card := by
    refine e3.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hsq _ _ (l2NormSq_nonneg _) (l2NormSq_nonneg _) hNB hNB) hSpos.le
  have htel := threeAPSum_telescope (ind A) ((c : ℂ) • ind B)
  rw [threeAPSum_smul, threeAPSum_ind_of_threeAPFree A hA] at htel
  have hsub : ind A - (c : ℂ) • ind B = f := rfl
  rw [hsub] at htel
  have hnorm : ‖(A.card : ℂ) - (c : ℂ) ^ 3 * threeAPSum (ind B) (ind B) (ind B)‖ ≤
      3 * (S * A.card) := by
    rw [htel]
    calc _ ≤ ‖threeAPSum f (ind A) (ind A) + threeAPSum ((c : ℂ) • ind B) f (ind A)‖ +
          ‖threeAPSum ((c : ℂ) • ind B) ((c : ℂ) • ind B) f‖ := norm_add_le _ _
      _ ≤ ‖threeAPSum f (ind A) (ind A)‖ + ‖threeAPSum ((c : ℂ) • ind B) f (ind A)‖ +
          ‖threeAPSum ((c : ℂ) • ind B) ((c : ℂ) • ind B) f‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 3 * (S * A.card) := by linarith
  have hlow : c ^ 3 * ‖threeAPSum (ind B) (ind B) (ind B)‖ - A.card ≤
      ‖(A.card : ℂ) - (c : ℂ) ^ 3 * threeAPSum (ind B) (ind B) (ind B)‖ := by
    have := norm_sub_norm_le ((c : ℂ) ^ 3 * threeAPSum (ind B) (ind B) (ind B)) (A.card : ℂ)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0,
      Complex.norm_natCast, norm_sub_rev] at this
    exact this
  have hSdef : 3 * (S * A.card) = c ^ 3 * ‖threeAPSum (ind B) (ind B) (ind B)‖ - A.card := by
    simp only [S]; field_simp
  -- equality case is not a contradiction yet; use strictness via a smaller `S`
  obtain ⟨S', hS'lt, hS'⟩ : ∃ S' < S, ∀ ψ, ‖fhat f ψ‖ ≤ S' := by
    obtain ⟨ψ₀, -, hmax⟩ := (Finset.univ : Finset (AddChar G ℂ)).exists_max_image
      (fun ψ => ‖fhat f ψ‖) Finset.univ_nonempty
    refine ⟨max ‖fhat f ψ₀‖ (S / 2), max_lt ?_ (by linarith), fun ψ =>
      (hmax ψ (Finset.mem_univ _)).trans (le_max_left _ _)⟩
    by_cases h0 : ψ₀ = 0
    · subst h0; rw [hf, fhat_balanced_zero hBne, norm_zero]; exact hSpos
    · exact hcon ψ₀ h0
  have hS'pos : 0 ≤ S' := le_trans (norm_nonneg _) (hS' 0)
  have e1' := norm_threeAPSum_le_left hodd f (ind A) (ind A) hS'
  have e2' := norm_threeAPSum_le_middle ((c : ℂ) • ind B) f (ind A) hS'
  have e3' := norm_threeAPSum_le_right hodd ((c : ℂ) • ind B) ((c : ℂ) • ind B) f hS'
  have b1' : ‖threeAPSum f (ind A) (ind A)‖ ≤ S' * A.card := by
    refine e1'.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsq _ _ (l2NormSq_nonneg _) (l2NormSq_nonneg _) hNA hNA) hS'pos
  have b2' : ‖threeAPSum ((c : ℂ) • ind B) f (ind A)‖ ≤ S' * A.card := by
    refine e2'.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsq _ _ (l2NormSq_nonneg _) (l2NormSq_nonneg _) hNB hNA) hS'pos
  have b3' : ‖threeAPSum ((c : ℂ) • ind B) ((c : ℂ) • ind B) f‖ ≤ S' * A.card := by
    refine e3'.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsq _ _ (l2NormSq_nonneg _) (l2NormSq_nonneg _) hNB hNB) hS'pos
  have hnorm' : ‖(A.card : ℂ) - (c : ℂ) ^ 3 * threeAPSum (ind B) (ind B) (ind B)‖ ≤
      3 * (S' * A.card) := by
    rw [htel]
    calc _ ≤ ‖threeAPSum f (ind A) (ind A) + threeAPSum ((c : ℂ) • ind B) f (ind A)‖ +
          ‖threeAPSum ((c : ℂ) • ind B) ((c : ℂ) • ind B) f‖ := norm_add_le _ _
      _ ≤ ‖threeAPSum f (ind A) (ind A)‖ + ‖threeAPSum ((c : ℂ) • ind B) f (ind A)‖ +
          ‖threeAPSum ((c : ℂ) • ind B) ((c : ℂ) • ind B) f‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 3 * (S' * A.card) := by linarith
  have : S' * A.card < S * A.card := mul_lt_mul_of_pos_right hS'lt hApos
  linarith

end Erdos142Lean.Fourier
