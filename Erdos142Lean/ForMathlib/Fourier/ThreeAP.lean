/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Combinatorics.Additive.AP.Three.Defs
/-!
# Fourier analysis of three-term progressions on a finite abelian group

Let `G` be a finite abelian group. We use unnormalised Fourier coefficients
`fhat f ψ = ∑ x, f x * ψ x` with respect to the complex characters `ψ : AddChar G ℂ`.

## Main definitions

* `Erdos142Lean.Fourier.fhat`: the unnormalised Fourier coefficient.
* `Erdos142Lean.Fourier.threeAPSum`: the weighted progression count
  `∑_{x,d} f x g (x + d) h (x + 2d)`.
* `Erdos142Lean.Fourier.ind`, `Erdos142Lean.Fourier.dilatedCoeff`: indicators and the dilated
  coefficient `∑_y 1_A(y) ψ(-2y)`.
* `Erdos142Lean.Fourier.level`, `Erdos142Lean.Fourier.disc`: the level sets (cosets of `ker χ`)
  of a character and the discrepancy of `A` on them.

## Main results

* `Erdos142Lean.Fourier.threeAPCount_fourier`: the counting identity
  `|G| · threeAPSum f g h = ∑_ψ f̂ ψ · (∑_y g y ψ(-2y)) · ĥ ψ`.
* `Erdos142Lean.Fourier.parseval`: `∑_ψ ‖f̂ ψ‖² = |G| ∑_x ‖f x‖²`.
* `Erdos142Lean.Fourier.exists_large_fourier_coeff`: a 3AP-free set `A` in a group of odd order
  with `|G| < |A|²` has a non-trivial Fourier coefficient of size `≥ |A|²/|G| - 1`.
* `Erdos142Lean.Fourier.density_increment`: the Roth–Meshulam density increment on a coset of
  the kernel of a character.

## References

* K. F. Roth, *On certain sets of integers*, J. London Math. Soc. 28 (1953), 104–109.
* R. Meshulam, *On subsets of finite abelian groups with no 3-term arithmetic progressions*,
  J. Combin. Theory Ser. A 71 (1995), 168–172.
-/

namespace Erdos142Lean.Fourier

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Unnormalised Fourier coefficient. -/
noncomputable def fhat (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ := ∑ x, f x * ψ x

/-- Weighted 3-AP count `∑_{x,d} f x g (x+d) h (x+2d)` (including trivial `d = 0`). -/
def threeAPSum (f g h : G → ℂ) : ℂ := ∑ x, ∑ d, f x * g (x + d) * h (x + 2 • d)

omit [DecidableEq G] in
/-- `threeAPSum` rewritten as a sum over the first two terms `x, y` of the progression. -/
lemma threeAPSum_eq_sum_xy (f g h : G → ℂ) :
    threeAPSum f g h = ∑ x, ∑ y, f x * g y * h (2 • y - x) := by
  unfold threeAPSum
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun d => ?_
  simp only [Equiv.coe_addLeft]
  congr 2
  rw [smul_add]; abel

omit [DecidableEq G] in
/-- **3-AP counting identity (Fourier form).** -/
theorem threeAPCount_fourier (f g h : G → ℂ) :
    (Fintype.card G : ℂ) * threeAPSum f g h =
      ∑ ψ : AddChar G ℂ, fhat f ψ * (∑ y, g y * ψ (-(2 • y))) * fhat h ψ := by
  classical
  have hR : ∀ ψ : AddChar G ℂ, fhat f ψ * (∑ y, g y * ψ (-(2 • y))) * fhat h ψ =
      ∑ x, ∑ y, ∑ z, f x * g y * h z * ψ (x + -(2 • y) + z) := by
    intro ψ
    rw [fhat, fhat, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  have hswap : ∀ F : AddChar G ℂ → G → G → G → ℂ,
      ∑ ψ, ∑ x, ∑ y, ∑ z, F ψ x y z = ∑ x, ∑ y, ∑ z, ∑ ψ, F ψ x y z := by
    intro F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun ψ _ => hR ψ, hswap, threeAPSum_eq_sum_xy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  rw [Finset.sum_eq_single (2 • y - x)]
  · rw [if_pos (by abel)]; ring
  · intro z _ hz
    rw [if_neg]; · ring
    intro h0; apply hz
    rw [← sub_eq_zero, ← h0]; abel
  · intro h; exact absurd (Finset.mem_univ _) h

omit [DecidableEq G] in
/-- **Parseval.** -/
theorem parseval (f : G → ℂ) :
    ∑ ψ : AddChar G ℂ, ‖fhat f ψ‖ ^ 2 = (Fintype.card G : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  classical
  have key : (∑ ψ : AddChar G ℂ, (‖fhat f ψ‖ ^ 2 : ℂ)) =
      ((Fintype.card G : ℝ) * ∑ x, ‖f x‖ ^ 2 : ℝ) := by
    have h1 : ∀ ψ : AddChar G ℂ, (‖fhat f ψ‖ ^ 2 : ℂ) =
        ∑ x, ∑ y, f x * (starRingEnd ℂ) (f y) * ψ (x - y) := by
      intro ψ
      rw [← Complex.mul_conj', fhat, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, ← AddChar.map_neg_eq_conj, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [fun x : G => Finset.sum_comm (s := (Finset.univ : Finset (AddChar G ℂ)))
      (t := (Finset.univ : Finset G)) (f := fun ψ y => f x * (starRingEnd ℂ) (f y) * ψ (x - y))]
    simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [if_neg (Ne.symm hy)]; ring)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [if_pos rfl, Complex.mul_conj']
    ring
  exact_mod_cast key

/- ### The large-Fourier-coefficient lemma (Roth / Meshulam, step 1) -/

/-- Indicator of a finset, valued in `ℂ`. -/
def ind (A : Finset G) : G → ℂ := fun x => if x ∈ A then 1 else 0

/-- The "dilated" coefficient `B ψ = ∑_y 1_A(y) ψ(-2y)` appearing in the counting identity. -/
noncomputable def dilatedCoeff (A : Finset G) (ψ : AddChar G ℂ) : ℂ := ∑ y, ind A y * ψ (-(2 • y))

/-- The Fourier coefficient of an indicator at the trivial character is the cardinality. -/
lemma fhat_ind_zero (A : Finset G) : fhat (ind A) 0 = A.card := by
  simp [fhat, ind, Finset.sum_ite_mem]

/-- The dilated coefficient at the trivial character is the cardinality. -/
lemma dilatedCoeff_zero (A : Finset G) : dilatedCoeff A 0 = A.card := by
  simp [dilatedCoeff, ind, Finset.sum_ite_mem]

omit [AddCommGroup G] in
/-- `‖1_A‖₂² = |A|`. -/
lemma sum_norm_ind_sq (A : Finset G) : ∑ x, ‖ind A x‖ ^ 2 = A.card := by
  have : ∀ x, ‖ind A x‖ ^ 2 = if x ∈ A then (1 : ℝ) else 0 := by
    intro x; unfold ind; split_ifs <;> simp
  simp_rw [this]; simp [Finset.sum_ite_mem]

/-- Parseval's identity for the indicator of a finset. -/
lemma parseval_ind (A : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖fhat (ind A) ψ‖ ^ 2 = (Fintype.card G : ℝ) * A.card := by
  rw [parseval, sum_norm_ind_sq]

/-- **Main-term / error decomposition.** If every non-trivial `B ψ` has norm `≤ M`, the
3-AP count of `A` is within `M |G| |A|` of the random count `|A|³`. -/
theorem threeAP_count_error (A : Finset G) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖dilatedCoeff A ψ‖ ≤ M) :
    ‖(Fintype.card G : ℂ) * threeAPSum (ind A) (ind A) (ind A) - (A.card : ℂ) ^ 3‖ ≤
      M * Fintype.card G * A.card := by
  rw [threeAPCount_fourier]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar G ℂ))]
  have h0 : fhat (ind A) 0 * (∑ y, ind A y * (0 : AddChar G ℂ) (-(2 • y))) * fhat (ind A) 0
      = (A.card : ℂ) ^ 3 := by
    have := dilatedCoeff_zero A; unfold dilatedCoeff at this
    rw [this, fhat_ind_zero]; ring
  rw [h0, add_sub_cancel_left]
  calc ‖∑ ψ ∈ Finset.univ.erase 0, fhat (ind A) ψ * (∑ y, ind A y * ψ (-(2 • y))) *
          fhat (ind A) ψ‖
      ≤ ∑ ψ ∈ Finset.univ.erase 0, ‖fhat (ind A) ψ * (∑ y, ind A y * ψ (-(2 • y))) *
          fhat (ind A) ψ‖ := norm_sum_le _ _
    _ ≤ ∑ ψ ∈ Finset.univ.erase 0, M * ‖fhat (ind A) ψ‖ ^ 2 := by
        refine Finset.sum_le_sum fun ψ hψ => ?_
        have hne : ψ ≠ 0 := Finset.ne_of_mem_erase hψ
        have := hB ψ hne; unfold dilatedCoeff at this
        rw [norm_mul, norm_mul]
        have h1 := norm_nonneg (fhat (ind A) ψ)
        nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg h1 h1)]
    _ ≤ ∑ ψ : AddChar G ℂ, M * ‖fhat (ind A) ψ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => by positivity)
    _ = M * Fintype.card G * A.card := by
        rw [← Finset.mul_sum, parseval_ind]; ring

omit [DecidableEq G] in
/-- A 3-AP-free set has only trivial progressions: `threeAPSum 1_A 1_A 1_A = |A|`. -/
theorem threeAPSum_ind_of_threeAPFree [DecidableEq G] (A : Finset G)
    (hA : ThreeAPFree (A : Set G)) :
    threeAPSum (ind A) (ind A) (ind A) = A.card := by
  unfold threeAPSum
  have : ∀ x, ∑ d, ind A x * ind A (x + d) * ind A (x + 2 • d) = ind A x := by
    intro x
    rw [Finset.sum_eq_single 0]
    · simp only [add_zero, smul_zero]; unfold ind; split_ifs <;> simp
    · intro d _ hd
      unfold ind
      split_ifs with h1 h2 h3 <;> try simp only [mul_one, mul_zero]
      exfalso; apply hd
      have := hA h1 h2 h3 (by rw [two_nsmul]; abel)
      have : x + d = x := this.symm
      simpa using this
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [this]; simp [ind, Finset.sum_ite_mem]

/-- **Large coefficient lemma.** If `A` is 3-AP-free and `|G| < |A|²`, some non-trivial
character has `‖B ψ‖ ≥ |A|²/|G| - 1` (that is, `≥ α²|G| - 1` with `α = |A|/|G|`). -/
theorem exists_large_dilatedCoeff (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hbig : (Fintype.card G : ℝ) < (A.card : ℝ) ^ 2) :
    ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧
      (A.card : ℝ) ^ 2 / Fintype.card G - 1 ≤ ‖dilatedCoeff A ψ‖ := by
  by_contra hcon
  push Not at hcon
  set M := (A.card : ℝ) ^ 2 / Fintype.card G - 1 with hMdef
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hApos : (0 : ℝ) < A.card := by
    rcases Nat.eq_zero_or_pos A.card with h | h
    · rw [h] at hbig; simp at hbig; linarith
    · exact_mod_cast h
  have hM : 0 ≤ M := by
    rw [hMdef, sub_nonneg, le_div_iff₀ hGpos]; linarith
  have herr := threeAP_count_error A hM (fun ψ hψ => (hcon ψ hψ).le)
  rw [threeAPSum_ind_of_threeAPFree A hA] at herr
  -- `‖|G||A| - |A|³‖ = |A|³ - |G||A|`
  have hval : ‖(Fintype.card G : ℂ) * (A.card : ℂ) - (A.card : ℂ) ^ 3‖ =
      (A.card : ℝ) ^ 3 - Fintype.card G * A.card := by
    have : (Fintype.card G : ℂ) * (A.card : ℂ) - (A.card : ℂ) ^ 3 =
        (((Fintype.card G : ℝ) * A.card - (A.card : ℝ) ^ 3 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
    · ring
    · nlinarith
  rw [hval] at herr
  have hMG : M * Fintype.card G * A.card = (A.card : ℝ) ^ 3 - Fintype.card G * A.card := by
    rw [hMdef]; field_simp
  -- Use strictness via a slightly smaller bound
  obtain ⟨M', hM'lt, hM'⟩ : ∃ M' : ℝ, M' < M ∧ 0 ≤ M' ∧
      ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖dilatedCoeff A ψ‖ ≤ M' := by
    set S := (Finset.univ.erase (0 : AddChar G ℂ))
    by_cases hS : S.Nonempty
    · obtain ⟨ψ₀, hψ₀, hmax⟩ := S.exists_max_image (fun ψ => ‖dilatedCoeff A ψ‖) hS
      refine ⟨max ‖dilatedCoeff A ψ₀‖ 0, ?_, le_max_right _ _, fun ψ hψ => ?_⟩
      · rcases le_total ‖dilatedCoeff A ψ₀‖ 0 with h | h
        · rw [max_eq_right h]
          -- M > 0 strictly since |A|² > |G|
          rw [hMdef, sub_pos, lt_div_iff₀ hGpos]; linarith
        · rw [max_eq_left h]; exact hcon ψ₀ (Finset.ne_of_mem_erase hψ₀)
      · exact (hmax ψ (Finset.mem_erase.mpr ⟨hψ, Finset.mem_univ _⟩)).trans (le_max_left _ _)
    · refine ⟨0, ?_, le_rfl, fun ψ hψ => ?_⟩
      · rw [hMdef, sub_pos, lt_div_iff₀ hGpos]; linarith
      · exact absurd ⟨ψ, Finset.mem_erase.mpr ⟨hψ, Finset.mem_univ _⟩⟩ hS
  have herr' := threeAP_count_error A hM'.1 hM'.2
  rw [threeAPSum_ind_of_threeAPFree A hA, hval] at herr'
  have : M' * Fintype.card G * A.card < M * Fintype.card G * A.card := by
    have := mul_pos hGpos hApos
    nlinarith
  linarith

/- ### Odd order: `B ψ` is a genuine non-trivial Fourier coefficient -/

/-- The map `y ↦ -(2 • y)`. -/
def negTwo : G →+ G := -(2 • AddMonoidHom.id G)

omit [Fintype G] [DecidableEq G] in
/-- `negTwo y = -(2 • y)`. -/
@[simp] lemma negTwo_apply (y : G) : negTwo y = -(2 • y) := by
  simp [negTwo]

omit [DecidableEq G] in
/-- Multiplication by `-2` is injective on a group of odd order. -/
lemma negTwo_injective (hodd : Odd (Fintype.card G)) : Function.Injective (negTwo : G → G) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  simp only [negTwo_apply, neg_eq_zero] at hy
  have h1 : addOrderOf y ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero hy
  have h2 : addOrderOf y ∣ Fintype.card G := addOrderOf_dvd_card
  have hcop : Nat.Coprime 2 (Fintype.card G) := (Nat.coprime_two_left).mpr hodd
  have : addOrderOf y ∣ 1 := by
    have := Nat.dvd_gcd h1 h2; rwa [hcop] at this
  rw [Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at this
  exact this

omit [DecidableEq G] in
/-- Multiplication by `-2` is surjective on a finite group of odd order. -/
lemma negTwo_surjective (hodd : Odd (Fintype.card G)) : Function.Surjective (negTwo : G → G) :=
  Finite.surjective_of_injective (negTwo_injective hodd)

/-- The dilated coefficient is the Fourier coefficient at the dilated character `ψ ∘ (-2)`. -/
lemma dilatedCoeff_eq_fhat (A : Finset G) (ψ : AddChar G ℂ) :
    dilatedCoeff A ψ = fhat (ind A) (ψ.compAddMonoidHom negTwo) := by
  simp [dilatedCoeff, fhat]

omit [DecidableEq G] in
/-- Dilating a non-trivial character by `-2` gives a non-trivial character (odd order). -/
lemma compAddMonoidHom_negTwo_ne_zero (hodd : Odd (Fintype.card G)) {ψ : AddChar G ℂ}
    (hψ : ψ ≠ 0) : ψ.compAddMonoidHom negTwo ≠ 0 := by
  rw [AddChar.ne_zero_iff] at hψ ⊢
  obtain ⟨z, hz⟩ := hψ
  obtain ⟨y, rfl⟩ := negTwo_surjective hodd z
  exact ⟨y, by simpa using hz⟩

/-- **Roth–Meshulam large Fourier coefficient lemma (odd order).** Let `G` be a finite abelian
group of odd order and `A ⊆ G` 3-AP-free with `|G| < |A|²`. Then some non-trivial character
`χ` has `‖1̂_A(χ)‖ ≥ |A|²/|G| - 1`, i.e. `≥ α²|G| - 1` where `α = |A|/|G|`. -/
theorem exists_large_fourier_coeff (hodd : Odd (Fintype.card G)) (A : Finset G)
    (hA : ThreeAPFree (A : Set G)) (hbig : (Fintype.card G : ℝ) < (A.card : ℝ) ^ 2) :
    ∃ χ : AddChar G ℂ, χ ≠ 0 ∧
      (A.card : ℝ) ^ 2 / Fintype.card G - 1 ≤ ‖fhat (ind A) χ‖ := by
  obtain ⟨ψ, hψ, hle⟩ := exists_large_dilatedCoeff A hA hbig
  exact ⟨_, compAddMonoidHom_negTwo_ne_zero hodd hψ, by rwa [← dilatedCoeff_eq_fhat]⟩

/- ### Density increment on a coset of `ker χ` -/

/-- The level set `{a | χ a = χ x}` (the coset `x + ker χ`). -/
noncomputable def level (χ : AddChar G ℂ) (x : G) : Finset G :=
  Finset.univ.filter (fun a => χ a = χ x)

omit [DecidableEq G] in
/-- All level sets of a character have the same cardinality. -/
lemma card_level (χ : AddChar G ℂ) (x : G) : (level χ x).card = (level χ 0).card := by
  refine Finset.card_bij (fun a _ => a - x) ?_ ?_ ?_
  · intro a ha
    simp only [level, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have hx0 : χ x ≠ 0 := by
      intro h; have := AddChar.norm_apply χ x; simp [h] at this
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, ha, AddChar.map_neg_eq_inv,
      mul_inv_cancel₀ hx0]
    simp
  · intro a _ b _ h; simpa using h
  · intro b hb
    refine ⟨b + x, ?_, by simp⟩
    simp only [level, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [AddChar.map_add_eq_mul, hb]; simp

/-- Discrepancy of `A` on the level set through `x`. -/
noncomputable def disc (A : Finset G) (χ : AddChar G ℂ) (x : G) : ℝ :=
  ((A.filter (fun a => χ a = χ x)).card : ℝ) -
    (A.card : ℝ) / Fintype.card G * (level χ x).card

omit [DecidableEq G] in
/-- Summing `|A ∩ level χ x|` over all `x` counts `A` with multiplicity `|level χ 0|`. -/
lemma sum_card_filter_level (A : Finset G) (χ : AddChar G ℂ) :
    ∑ x, ((A.filter (fun a => χ a = χ x)).card : ℝ) = A.card * (level χ 0).card := by
  classical
  have : ∀ x, ((A.filter (fun a => χ a = χ x)).card : ℝ) =
      ∑ a ∈ A, if χ x = χ a then (1 : ℝ) else 0 := by
    intro x; rw [Finset.sum_boole]; congr 2; ext a; simp [eq_comm]
  simp_rw [this]
  rw [Finset.sum_comm]
  have h2 : ∀ a ∈ A, (∑ x : G, if χ x = χ a then (1 : ℝ) else 0) = (level χ 0).card := by
    intro a _
    rw [Finset.sum_boole, ← card_level χ a]; rfl
  rw [Finset.sum_congr rfl h2]; simp

omit [DecidableEq G] in
/-- The discrepancies of `A` over the level sets of `χ` sum to zero. -/
lemma sum_disc (A : Finset G) (χ : AddChar G ℂ) : ∑ x, disc A χ x = 0 := by
  classical
  unfold disc
  rw [Finset.sum_sub_distrib, sum_card_filter_level]
  simp_rw [card_level χ]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp; ring

/-- The `χ`-weighted sum of the discrepancies is a multiple of the Fourier coefficient of `1_A`. -/
lemma sum_char_mul_disc (A : Finset G) {χ : AddChar G ℂ} (hχ : χ ≠ 0) :
    ∑ x, χ x * (disc A χ x : ℂ) = ((level χ 0).card : ℂ) * fhat (ind A) χ := by
  unfold disc
  push_cast
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have hz : ∑ x, χ x * ((A.card : ℂ) / Fintype.card G * ((level χ x).card : ℂ)) = 0 := by
    simp_rw [card_level χ]
    rw [← Finset.sum_mul, (AddChar.sum_eq_zero_iff_ne_zero).mpr hχ, zero_mul]
  rw [hz, sub_zero]
  have : ∀ x, χ x * (((A.filter (fun a => χ a = χ x)).card : ℕ) : ℂ) =
      ∑ a ∈ A, if χ x = χ a then χ a else 0 := by
    intro x
    rw [← Finset.sum_filter, Finset.sum_congr rfl (g := fun _ => χ x)]
    · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 3; ext a; simp [eq_comm]
    · intro a ha; simp only [Finset.mem_filter] at ha; exact ha.2.symm
  simp_rw [this]
  rw [Finset.sum_comm, fhat, Finset.mul_sum]
  simp only [ind]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun a => a ∉ A))
    (fun a ha => by simp only [Finset.mem_filter] at ha; simp [ha.2])]
  rw [add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    if_pos ha, one_mul, ← card_level χ a]
  rfl

/-- **Density increment.** For any non-trivial character `χ`, some coset of `ker χ` carries
an excess of at least `|ker χ| ‖1̂_A(χ)‖ / (2|G|)` elements of `A` over its average share. -/
theorem exists_disc_ge (A : Finset G) {χ : AddChar G ℂ} (hχ : χ ≠ 0) :
    ∃ x, ((level χ 0).card : ℝ) * ‖fhat (ind A) χ‖ / (2 * Fintype.card G) ≤ disc A χ x := by
  by_contra hcon
  push Not at hcon
  set t := ((level χ 0).card : ℝ) * ‖fhat (ind A) χ‖ / (2 * Fintype.card G)
  have hsum := sum_disc A χ
  have hne : (Finset.univ : Finset G).Nonempty := Finset.univ_nonempty
  have ht : 0 < t := by
    by_contra h; push Not at h
    have : ∑ x, disc A χ x < 0 :=
      Finset.sum_neg (fun x _ => (hcon x).trans_le h) hne
    linarith
  -- `‖c Â‖ ≤ ∑ |disc|`
  have h1 : ((level χ 0).card : ℝ) * ‖fhat (ind A) χ‖ ≤ ∑ x, |disc A χ x| := by
    have := sum_char_mul_disc A hχ
    have h := norm_sum_le Finset.univ (fun x => χ x * (disc A χ x : ℂ))
    rw [this, norm_mul] at h
    simpa [Complex.norm_real, Real.norm_eq_abs] using h
  -- `|d| = 2 max d 0 - d`
  have h2 : ∑ x, |disc A χ x| = 2 * ∑ x, max (disc A χ x) 0 - ∑ x, disc A χ x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases le_total (disc A χ x) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  have h3 : ∑ x, max (disc A χ x) 0 < ∑ _x : G, t :=
    Finset.sum_lt_sum_of_nonempty hne (fun x _ => max_lt (hcon x) ht)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have : 2 * (Fintype.card G : ℝ) * t = ((level χ 0).card : ℝ) * ‖fhat (ind A) χ‖ := by
    simp only [t]; field_simp
  linarith

omit [DecidableEq G] in
/-- **Roth–Meshulam density-increment step (odd order).** If `A ⊆ G` is 3-AP-free,
`|G|` is odd and `|G| < |A|²`, then there is a non-trivial character `χ` and a coset `C` of
`ker χ` (a proper subgroup, `C = level χ x`) on which `A` has density at least
`α + α²/2 - 1/(2|G|)`, where `α = |A|/|G|`. -/
theorem density_increment (hodd : Odd (Fintype.card G)) (A : Finset G)
    (hA : ThreeAPFree (A : Set G)) (hbig : (Fintype.card G : ℝ) < (A.card : ℝ) ^ 2) :
    ∃ χ : AddChar G ℂ, χ ≠ 0 ∧ ∃ x : G,
      ((A.card : ℝ) / Fintype.card G + ((A.card : ℝ) / Fintype.card G) ^ 2 / 2 -
          1 / (2 * Fintype.card G)) * (level χ x).card ≤
        ((A.filter (fun a => χ a = χ x)).card : ℝ) := by
  classical
  obtain ⟨χ, hχ, hlarge⟩ := exists_large_fourier_coeff hodd A hA hbig
  obtain ⟨x, hx⟩ := exists_disc_ge A hχ
  refine ⟨χ, hχ, x, ?_⟩
  unfold disc at hx
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hc : (0 : ℝ) ≤ (level χ 0).card := by positivity
  rw [card_level χ x]
  rw [card_level χ x] at hx
  have key : ((A.card : ℝ) ^ 2 / Fintype.card G - 1) * (level χ 0).card / (2 * Fintype.card G)
      ≤ ((level χ 0).card : ℝ) * ‖fhat (ind A) χ‖ / (2 * Fintype.card G) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlarge hc
  have expand : ((A.card : ℝ) / Fintype.card G + ((A.card : ℝ) / Fintype.card G) ^ 2 / 2 -
      1 / (2 * Fintype.card G)) * (level χ 0).card =
      (A.card : ℝ) / Fintype.card G * (level χ 0).card +
      ((A.card : ℝ) ^ 2 / Fintype.card G - 1) * (level χ 0).card / (2 * Fintype.card G) := by
    field_simp
    ring
  rw [expand]
  linarith

end Erdos142Lean.Fourier
