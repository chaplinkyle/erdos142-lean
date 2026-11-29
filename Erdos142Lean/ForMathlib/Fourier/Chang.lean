/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Fourier.SpectralPositivity
import Erdos142Lean.ForMathlib.Combinatorics.SamplingHoeffding

/-!
# Rudin's inequality and Chang's lemma

A finite set `Λ` of characters of a finite abelian group `G` is *dissociated* if no nontrivial
`{0, ±1}`-combination of its elements is the trivial character. We encode a combination by
`T ⊆ S ⊆ Λ`: the characters in `T` get exponent `+1`, those in `S \ T` get `-1`.

* `Erdos142Lean.Fourier.sum_prod_riesz`: the Riesz product identity
  `∑ₓ ∏_{γ ∈ Λ} (a + u_γ γ(x) + v_γ γ(-x)) = |G| a^|Λ|` for dissociated `Λ`.
* `Erdos142Lean.Fourier.sum_exp_le_of_dissociated` (**Rudin's inequality**, exponential form):
  for unit coefficients `c_γ`, `∑ₓ exp (t ∑_γ Re (c_γ γ(x))) ≤ |G| exp (t² |Λ| / 2)`.
* `Erdos142Lean.Fourier.chang_card` (**Chang's bound**): if every `γ ∈ Λ` has
  `‖∑_{x ∈ A} γ(x)‖ ≥ δ |A|`, then `δ² |Λ| ≤ 2 log (|G| / |A|)`.
* `Erdos142Lean.Fourier.chang` (**Chang's lemma**): the `δ`-large spectrum of `A` is spanned,
  by `{0, ±1}`-combinations, by a dissociated subset of size `≤ 2 δ⁻² log (|G| / |A|)`.

## References

* M.-C. Chang, *A polynomial bound in Freiman's theorem*, Duke Math. J. 113 (2002).
* W. Rudin, *Fourier analysis on groups*, 1962.
* T. Tao, V. Vu, *Additive combinatorics*, §4.5.
-/

namespace Erdos142Lean.Fourier

open Finset Real ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The character `x ↦ ∏_{γ ∈ T} γ(x) ∏_{γ ∈ S \ T} γ(-x)`. -/
noncomputable def patt (S T : Finset (AddChar G ℂ)) (x : G) : ℂ :=
  (∏ γ ∈ T, γ x) * ∏ γ ∈ S \ T, γ (-x)

/-- `Λ` is dissociated: no nontrivial `{0, ±1}`-combination of characters in `Λ` is trivial. -/
def Dissociated (Λ : Finset (AddChar G ℂ)) : Prop :=
  ∀ S ⊆ Λ, ∀ T ⊆ S, (∀ x, patt S T x = 1) → S = ∅

omit [Fintype G] in
lemma char_mul_neg (γ : AddChar G ℂ) (x : G) : γ x * γ (-x) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

omit [Fintype G] in
lemma patt_add (S T : Finset (AddChar G ℂ)) (x y : G) :
    patt S T (x + y) = patt S T x * patt S T y := by
  simp only [patt, neg_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
  ring

omit [Fintype G] in
/-- A multiplicative function which is not identically one sums to zero. -/
lemma sum_eq_zero_of_mul [Fintype G] (φ : G → ℂ) (h : ∀ x y, φ (x + y) = φ x * φ y)
    (y : G) (hy : φ y ≠ 1) : ∑ x, φ x = 0 := by
  have : ∑ x, φ x = φ y * ∑ x, φ x := by
    rw [Finset.mul_sum, ← Fintype.sum_equiv (Equiv.addRight y) (fun x => φ (x + y)) φ
      (fun x => rfl)]
    exact Finset.sum_congr rfl fun x _ => by rw [h, mul_comm]
  have h2 : (1 - φ y) * ∑ x, φ x = 0 := by rw [sub_mul, one_mul, ← this, sub_self]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (sub_eq_zero.1 h3).symm hy
  · exact h3

lemma sum_patt_eq_zero {Λ S T : Finset (AddChar G ℂ)} (hΛ : Dissociated Λ) (hS : S ⊆ Λ)
    (hT : T ⊆ S) (hne : S ≠ ∅) : ∑ x, patt S T x = 0 := by
  by_contra h
  apply hne (hΛ S hS T hT fun x => ?_)
  by_contra hx
  exact h (sum_eq_zero_of_mul _ (patt_add S T) x hx)

omit [Fintype G] in
/-- Expansion of a Riesz product into characters `patt t T`. -/
lemma prod_riesz_expand (Λ : Finset (AddChar G ℂ)) (a : ℂ)
    (u v : AddChar G ℂ → ℂ) (x : G) :
    ∏ γ ∈ Λ, (a + (u γ * γ x + v γ * γ (-x))) =
      ∑ t ∈ Λ.powerset, ∑ T ∈ t.powerset,
        ((∏ γ ∈ T, u γ) * (∏ γ ∈ t \ T, v γ) * a ^ (Λ \ t).card) * patt t T x := by
  simp_rw [add_comm a]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_add, Finset.sum_mul, Finset.prod_const]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [patt, Finset.prod_mul_distrib]
  ring

/-- **Riesz product identity.** For dissociated `Λ`,
`∑ₓ ∏_{γ ∈ Λ} (a + u_γ γ(x) + v_γ γ(-x)) = |G| a^|Λ|`. -/
theorem sum_prod_riesz {Λ : Finset (AddChar G ℂ)}
    (hΛ : Dissociated Λ) (a : ℂ) (u v : AddChar G ℂ → ℂ) :
    ∑ x, ∏ γ ∈ Λ, (a + (u γ * γ x + v γ * γ (-x))) = Fintype.card G * a ^ Λ.card := by
  simp_rw [prod_riesz_expand]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun t _ => Finset.sum_comm).trans ?_
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single (∅ : Finset (AddChar G ℂ))]
  · simp [patt]
    ring
  · intro t ht hne
    refine Finset.sum_eq_zero fun T hT => ?_
    rw [sum_patt_eq_zero hΛ (Finset.mem_powerset.1 ht) (Finset.mem_powerset.1 hT) hne,
      mul_zero]
  · intro h; exact absurd (Finset.empty_mem_powerset Λ) h

/-- **Rudin's inequality**, exponential form. For dissociated `Λ` and unit coefficients `c_γ`,
`∑ₓ exp (t ∑_{γ ∈ Λ} Re (c_γ γ(x))) ≤ |G| exp (t² |Λ| / 2)`. -/
theorem sum_exp_le_of_dissociated {Λ : Finset (AddChar G ℂ)} (hΛ : Dissociated Λ)
    (c : AddChar G ℂ → ℂ) (hc : ∀ γ, ‖c γ‖ = 1) (t : ℝ) :
    ∑ x, exp (t * ∑ γ ∈ Λ, (c γ * γ x).re) ≤
      Fintype.card G * exp (t ^ 2 / 2 * Λ.card) := by
  have hre : ∀ γ : AddChar G ℂ, ∀ x, |(c γ * γ x).re| ≤ 1 := fun γ x =>
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hc, AddChar.norm_apply, one_mul])
  have step : ∀ x, exp (t * ∑ γ ∈ Λ, (c γ * γ x).re) ≤
      ∏ γ ∈ Λ, (cosh t + sinh t * (c γ * γ x).re) := by
    intro x
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => (exp_pos _).le) fun γ _ => ?_
    calc exp (t * (c γ * γ x).re)
        ≤ (1 + (c γ * γ x).re) / 2 * exp t + (1 - (c γ * γ x).re) / 2 * exp (-t) :=
          Sampling.exp_mul_le t (hre γ x)
      _ = cosh t + sinh t * (c γ * γ x).re := by rw [cosh_eq, sinh_eq]; ring
  have heq : ∑ x, ∏ γ ∈ Λ, (cosh t + sinh t * (c γ * γ x).re) =
      Fintype.card G * cosh t ^ Λ.card := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [← sum_prod_riesz hΛ (cosh t : ℂ) (fun γ => (sinh t : ℂ) / 2 * c γ)
      (fun γ => (sinh t : ℂ) / 2 * conj (c γ))]
    refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun γ _ => ?_
    rw [Complex.re_eq_add_conj, map_mul, conj_addChar_apply]
    ring
  calc ∑ x, exp (t * ∑ γ ∈ Λ, (c γ * γ x).re)
      ≤ ∑ x, ∏ γ ∈ Λ, (cosh t + sinh t * (c γ * γ x).re) :=
        Finset.sum_le_sum fun x _ => step x
    _ = Fintype.card G * cosh t ^ Λ.card := heq
    _ ≤ Fintype.card G * exp (t ^ 2 / 2) ^ Λ.card := by
        gcongr
        exact cosh_le_exp_half_sq t
    _ = Fintype.card G * exp (t ^ 2 / 2 * Λ.card) := by
        rw [← Real.exp_nat_mul]; ring_nf

/-- **Chang's bound.** If every character of a dissociated `Λ` has
`‖∑_{x ∈ A} γ(x)‖ ≥ δ |A|`, then `δ² |Λ| ≤ 2 log (|G| / |A|)`. -/
theorem chang_card (A : Finset G) (hA : A.Nonempty) {Λ : Finset (AddChar G ℂ)}
    (hΛ : Dissociated Λ) {δ : ℝ} (hδ : 0 < δ)
    (hspec : ∀ γ ∈ Λ, δ * A.card ≤ ‖∑ x ∈ A, γ x‖) :
    δ ^ 2 * Λ.card ≤ 2 * log (Fintype.card G / A.card) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : AddChar G ℂ → ℂ, s = fun γ => ∑ x ∈ A, γ x := ⟨_, rfl⟩
  let c : AddChar G ℂ → ℂ := fun γ => if s γ = 0 then 1 else conj (s γ) / (‖s γ‖ : ℂ)
  have hc : ∀ γ, ‖c γ‖ = 1 := by
    intro γ
    by_cases h : s γ = 0
    · simp [c, h]
    · have : ‖s γ‖ ≠ 0 := norm_ne_zero_iff.2 h
      simp only [c, h, if_false, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm]
      exact div_self this
  have hcs : ∀ γ, (c γ * s γ).re = ‖s γ‖ := by
    intro γ
    by_cases h : s γ = 0
    · simp [c, h]
    · have : (‖s γ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
      simp only [c, h, if_false]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self this, mul_one,
        Complex.ofReal_re]
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  obtain ⟨F, hF⟩ : ∃ F : G → ℝ, F = fun x => ∑ γ ∈ Λ, (c γ * γ x).re := ⟨_, rfl⟩
  have hsumF : δ * A.card * Λ.card ≤ ∑ x ∈ A, F x := by
    have : ∑ x ∈ A, F x = ∑ γ ∈ Λ, ‖s γ‖ := by
      rw [hF]; simp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← hcs γ, hs, Finset.mul_sum, Complex.re_sum]
    rw [this]
    have := Finset.card_nsmul_le_sum Λ (fun γ => ‖s γ‖) (δ * A.card) fun γ hγ => by
      rw [hs]; exact hspec γ hγ
    rw [nsmul_eq_mul] at this
    linarith
  have hjensen := (convexOn_exp).map_sum_le (t := A) (w := fun _ => 1 / (A.card : ℝ))
    (p := fun x => δ * F x) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen
  have hrudin : ∑ x, exp (δ * F x) ≤ Fintype.card G * exp (δ ^ 2 / 2 * Λ.card) := by
    rw [hF]; exact sum_exp_le_of_dissociated hΛ c hc δ
  have h1 : δ ^ 2 * Λ.card ≤ ∑ x ∈ A, 1 / (A.card : ℝ) * (δ * F x) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [show 1 / (A.card : ℝ) * (δ * ∑ x ∈ A, F x) = δ * ((∑ x ∈ A, F x) / A.card) by ring]
    rw [sq, mul_assoc]
    gcongr
    rw [le_div_iff₀ hA0]; linarith
  have h2 : ∑ x ∈ A, 1 / (A.card : ℝ) * exp (δ * F x) ≤
      1 / A.card * (Fintype.card G * exp (δ ^ 2 / 2 * Λ.card)) := by
    rw [← Finset.mul_sum]
    gcongr
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      fun _ _ _ => (exp_pos _).le).trans hrudin
  have h3 : exp (δ ^ 2 * Λ.card) ≤ Fintype.card G / A.card * exp (δ ^ 2 / 2 * Λ.card) := by
    calc exp (δ ^ 2 * Λ.card) ≤ _ := exp_le_exp.2 h1
      _ ≤ _ := hjensen
      _ ≤ _ := h2
      _ = _ := by ring
  have h4 : exp (δ ^ 2 / 2 * Λ.card) ≤ Fintype.card G / A.card := by
    have he : exp (δ ^ 2 * Λ.card) = exp (δ ^ 2 / 2 * Λ.card) * exp (δ ^ 2 / 2 * Λ.card) := by
      rw [← Real.exp_add]; ring_nf
    rw [he] at h3
    exact le_of_mul_le_mul_right h3 (exp_pos _)
  have hNA : (0 : ℝ) < Fintype.card G / A.card := by
    have : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
    positivity
  have := (Real.le_log_iff_exp_le hNA).2 h4
  linarith

omit [Fintype G] in
lemma dissociated_empty : Dissociated (∅ : Finset (AddChar G ℂ)) :=
  fun _ hS _ _ _ => Finset.subset_empty.1 hS

omit [Fintype G] in
lemma patt_mul_patt_compl {S T : Finset (AddChar G ℂ)} (hT : T ⊆ S) (x : G) :
    patt S (S \ T) x * patt S T x = 1 := by
  simp only [patt, Finset.sdiff_sdiff_eq_self hT]
  calc (∏ γ ∈ S \ T, γ x) * (∏ γ ∈ T, γ (-x)) * ((∏ γ ∈ T, γ x) * ∏ γ ∈ S \ T, γ (-x))
      = (∏ γ ∈ S \ T, γ x * γ (-x)) * ∏ γ ∈ T, γ x * γ (-x) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
    _ = 1 := by simp [char_mul_neg]

omit [Fintype G] in
/-- If `Λ ∪ {γ}` is not dissociated but `Λ` is, then `γ` is a `{0, ±1}`-combination of `Λ`. -/
lemma exists_patt_of_not_dissociated {Λ : Finset (AddChar G ℂ)} (hΛ : Dissociated Λ)
    {γ : AddChar G ℂ} (hγ : ¬ Dissociated (insert γ Λ)) :
    ∃ S ⊆ Λ, ∃ T ⊆ S, ∀ x, γ x = patt S T x := by
  classical
  simp only [Dissociated, not_forall] at hγ
  obtain ⟨S, hS, T, hT, h1, hne⟩ := hγ
  have hγS : γ ∈ S := by
    by_contra h
    refine hne (hΛ S (fun y hy => ?_) T hT h1)
    rcases Finset.mem_insert.1 (hS hy) with rfl | h'
    · exact absurd hy h
    · exact h'
  have hS' : S.erase γ ⊆ Λ := fun y hy => by
    rcases Finset.mem_insert.1 (hS (Finset.mem_of_mem_erase hy)) with rfl | h'
    · exact absurd rfl (Finset.ne_of_mem_erase hy)
    · exact h'
  by_cases hγT : γ ∈ T
  · have hT' : T.erase γ ⊆ S.erase γ := Finset.erase_subset_erase γ hT
    refine ⟨S.erase γ, hS', (S.erase γ) \ (T.erase γ), Finset.sdiff_subset, fun x => ?_⟩
    have hsd : S \ T = S.erase γ \ T.erase γ := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => h2 (h ▸ hγT), h1⟩, fun h => h2 h.2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, fun h => h3 ⟨h1, h⟩⟩
    have hp : patt S T x = γ x * patt (S.erase γ) (T.erase γ) x := by
      rw [patt, patt, ← Finset.mul_prod_erase T (fun χ => χ x) hγT, hsd, mul_assoc]
    have := patt_mul_patt_compl hT' x
    calc γ x = γ x * (patt (S.erase γ) (T.erase γ) x *
          patt (S.erase γ) (S.erase γ \ T.erase γ) x) := by rw [mul_comm (patt _ _ x), this,
            mul_one]
      _ = patt S T x * patt (S.erase γ) (S.erase γ \ T.erase γ) x := by rw [hp]; ring
      _ = _ := by rw [h1, one_mul]
  · have hT' : T ⊆ S.erase γ := fun y hy =>
      Finset.mem_erase.2 ⟨fun h => hγT (h ▸ hy), hT hy⟩
    refine ⟨S.erase γ, hS', T, hT', fun x => ?_⟩
    have hsd : (S \ T).erase γ = S.erase γ \ T := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hp : patt S T x = γ (-x) * patt (S.erase γ) T x := by
      rw [patt, patt, ← Finset.mul_prod_erase (S \ T) (fun χ => χ (-x))
        (Finset.mem_sdiff.2 ⟨hγS, hγT⟩), hsd]
      ring
    calc γ x = γ x * (γ (-x) * patt (S.erase γ) T x) := by rw [← hp, h1, mul_one]
      _ = patt (S.erase γ) T x := by rw [← mul_assoc, char_mul_neg, one_mul]

/-- **Chang's lemma.** Let `Γ` be a set of characters with `‖∑_{x ∈ A} γ(x)‖ ≥ δ |A|`
(for instance the whole `δ`-large spectrum of `A`). Then `Γ` contains a dissociated `Λ` with
`δ² |Λ| ≤ 2 log (|G| / |A|)` such that every `γ ∈ Γ` is a `{0, ±1}`-combination of `Λ`. -/
theorem chang (A : Finset G) (hA : A.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (Γ : Finset (AddChar G ℂ)) (hΓ : ∀ γ ∈ Γ, δ * A.card ≤ ‖∑ x ∈ A, γ x‖) :
    ∃ Λ ⊆ Γ, Dissociated Λ ∧ δ ^ 2 * Λ.card ≤ 2 * log (Fintype.card G / A.card) ∧
      ∀ γ ∈ Γ, ∃ S ⊆ Λ, ∃ T ⊆ S, ∀ x, γ x = patt S T x := by
  classical
  obtain ⟨Λ, hΛmem, hmax⟩ := Finset.exists_max_image (Γ.powerset.filter Dissociated)
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset Γ, dissociated_empty⟩⟩
  obtain ⟨hΛΓ, hΛ⟩ := Finset.mem_filter.1 hΛmem
  have hΛΓ := Finset.mem_powerset.1 hΛΓ
  refine ⟨Λ, hΛΓ, hΛ, chang_card A hA hΛ hδ fun γ hγ => hΓ γ (hΛΓ hγ), fun γ hγ => ?_⟩
  by_cases hγΛ : γ ∈ Λ
  · refine ⟨{γ}, Finset.singleton_subset_iff.2 hγΛ, {γ}, subset_rfl, fun x => ?_⟩
    simp [patt]
  · refine exists_patt_of_not_dissociated hΛ fun hd => ?_
    have := hmax (insert γ Λ) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (Finset.insert_subset hγ hΛΓ), hd⟩)
    rw [Finset.card_insert_of_notMem hγΛ] at this
    omega

end Erdos142Lean.Fourier
