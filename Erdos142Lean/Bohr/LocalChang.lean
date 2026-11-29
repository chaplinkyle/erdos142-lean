/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bohr.ChangBogolyubov

/-!
# A local Rudin inequality and a local Chang lemma

Chang's lemma (`Erdos142Lean.Fourier.chang`) loses `log (|G| / |X|)`. Inside a Bohr set this is
far too much: for `X ⊆ S = B(Γ, ρ)` the relevant loss is `log (|S| / |X|)`, independent of the
rank of `S`. This file proves such a local version.

A set `Λ` of characters is `(S, η)`-*dissociated* (`LocDissociated S η Λ`) if every nontrivial
`{0, ±1}`-combination `χ` of characters in `Λ` has `‖∑_{x ∈ S} χ(x)‖ ≤ η |S|`.

* `sum_exp_le_of_locDissociated` (**local Rudin**): for `t ≥ 0` and unit coefficients `c_γ`,
  `∑_{x ∈ S} exp (t ∑_γ Re (c_γ γ(x))) ≤ |S| (exp (t² |Λ| / 2) + η exp (t |Λ|))`.
* `locChang_card`: if `X ⊆ S` and every `γ ∈ Λ` has `‖∑_{x ∈ X} γ(x)‖ ≥ δ|X|`, then
  `exp (δ² |Λ|) ≤ (|S| / |X|) (exp (δ² |Λ| / 2) + η exp (δ |Λ|))`.
* `local_chang` (**local Chang lemma**): if `2 log (2|S|/|X|) < δ² M` and `η exp (δ M) ≤ 1`,
  every set `Γ` of `δ`-large characters of `X` contains an `(S, η)`-dissociated `Λ` with
  `|Λ| < M` such that every `γ ∈ Γ` becomes, after multiplying `γ(±x)` by a `{0, ±1}`-combination
  of `Λ`, a character with `S`-sum larger than `η |S|`.
* `norm_sub_one_le_of_sum` and `local_chang_bohr`: characters with a large `S`-sum are nearly
  `1` on `B(Γ₀, s)` when `|B(Γ₀, ρ + s)| ≤ (1 + κ)|S|` for `S = B(Γ₀, ρ)` (regularity). Hence
  `B(Γ₀, s) ∩ B(Λ, r) ⊆ B(Γ, 2κ/η + |Λ| r)`, so the large spectrum of `X` is controlled by a
  Bohr set whose rank grows only by `|Λ| < M ≈ 2 δ⁻² log (2 |S| / |X|)`.

## References

* T. Sanders, *Local versions of Chang's lemma*, 2011 (unpublished note); see also
  T. F. Bloom, O. Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, Essent. Number Theory 2 (2023).
* W. Rudin, *Fourier analysis on groups*, 1962.
-/

namespace Erdos142Lean.Bohr

open Finset Real Erdos142Lean.Fourier ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `Λ` is `(S, η)`-dissociated: every nontrivial `{0, ±1}`-combination of characters in `Λ`
has `S`-sum of norm at most `η |S|`. -/
def LocDissociated (S : Finset G) (η : ℝ) (Λ : Finset (AddChar G ℂ)) : Prop :=
  ∀ R ⊆ Λ, ∀ T ⊆ R, R ≠ ∅ → ‖∑ x ∈ S, patt R T x‖ ≤ η * S.card

omit [Fintype G] [DecidableEq G] in
/-- Subsets of `(S, η)`-dissociated sets are `(S, η)`-dissociated. -/
lemma LocDissociated.mono {S : Finset G} {η : ℝ} {Λ Λ' : Finset (AddChar G ℂ)}
    (h : LocDissociated S η Λ) (h' : Λ' ⊆ Λ) : LocDissociated S η Λ' :=
  fun R hR T hT hne => h R (hR.trans h') T hT hne

omit [Fintype G] [DecidableEq G] in
/-- The empty set is `(S, η)`-dissociated. -/
lemma locDissociated_empty (S : Finset G) (η : ℝ) : LocDissociated S η ∅ :=
  fun _ hR _ _ hne => absurd (Finset.subset_empty.1 hR) hne

/-- Expansion of `∏ (a + (u_γ + v_γ))` over pairs `T ⊆ s ⊆ Λ`. -/
lemma prod_add_add_expand {ι R : Type*} [DecidableEq ι] [CommRing R] (Λ : Finset ι) (a : R)
    (u v : ι → R) :
    ∏ γ ∈ Λ, (a + (u γ + v γ)) =
      ∑ s ∈ Λ.powerset, ∑ T ∈ s.powerset,
        (∏ γ ∈ T, u γ) * (∏ γ ∈ s \ T, v γ) * a ^ (Λ \ s).card := by
  simp_rw [add_comm a]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_add, Finset.sum_mul, Finset.prod_const]

omit [Fintype G] [DecidableEq G] in
/-- The trivial combination is `1`. -/
lemma patt_empty (x : G) : patt (∅ : Finset (AddChar G ℂ)) ∅ x = 1 := by simp [patt]

omit [Fintype G] [DecidableEq G] in
/-- **Local Rudin inequality.** For `(S, η)`-dissociated `Λ` (`η ≥ 0`), unit coefficients `c_γ`
and `t ≥ 0`, `∑_{x ∈ S} exp (t ∑_γ Re (c_γ γ(x))) ≤ |S| (exp (t² |Λ| / 2) + η exp (t |Λ|))`. -/
theorem sum_exp_le_of_locDissociated [Finite G] {S : Finset G} {η : ℝ} (hη : 0 ≤ η)
    {Λ : Finset (AddChar G ℂ)} (hΛ : LocDissociated S η Λ)
    (c : AddChar G ℂ → ℂ) (hc : ∀ γ, ‖c γ‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x ∈ S, exp (t * ∑ γ ∈ Λ, (c γ * γ x).re) ≤
      S.card * (exp (t ^ 2 / 2 * Λ.card) + η * exp (t * Λ.card)) := by
  classical
  set a : ℝ := cosh t with ha
  set b : ℝ := sinh t / 2 with hb
  have hb0 : 0 ≤ b := by
    have h := exp_le_exp.2 (show -t ≤ t by linarith); rw [hb, sinh_eq]; linarith
  have ha0 : 0 < a := cosh_pos t
  have hre : ∀ γ : AddChar G ℂ, ∀ x, |(c γ * γ x).re| ≤ 1 := fun γ x =>
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hc, AddChar.norm_apply, one_mul])
  have step : ∀ x, exp (t * ∑ γ ∈ Λ, (c γ * γ x).re) ≤
      ∏ γ ∈ Λ, (a + sinh t * (c γ * γ x).re) := by
    intro x
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => (exp_pos _).le) fun γ _ => ?_
    calc exp (t * (c γ * γ x).re)
        ≤ (1 + (c γ * γ x).re) / 2 * exp t + (1 - (c γ * γ x).re) / 2 * exp (-t) :=
          Sampling.exp_mul_le t (hre γ x)
      _ = a + sinh t * (c γ * γ x).re := by rw [ha, cosh_eq, sinh_eq]; ring
  set u : AddChar G ℂ → ℂ := fun γ => (b : ℂ) * c γ with hu
  set v : AddChar G ℂ → ℂ := fun γ => (b : ℂ) * conj (c γ) with hv
  set coef : Finset (AddChar G ℂ) → Finset (AddChar G ℂ) → ℂ := fun s T =>
    (∏ γ ∈ T, u γ) * (∏ γ ∈ s \ T, v γ) * (a : ℂ) ^ (Λ \ s).card with hcoef
  have hpt : ∀ x, ((∏ γ ∈ Λ, (a + sinh t * (c γ * γ x).re) : ℝ) : ℂ) =
      ∑ s ∈ Λ.powerset, ∑ T ∈ s.powerset, coef s T * patt s T x := by
    intro x
    rw [hcoef]
    simp only
    rw [← prod_riesz_expand]
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun γ _ => ?_
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.re_eq_add_conj, map_mul,
      conj_addChar_apply]
    simp only [hu, hv, hb, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hsum : ((∑ x ∈ S, ∏ γ ∈ Λ, (a + sinh t * (c γ * γ x).re) : ℝ) : ℂ) =
      ∑ s ∈ Λ.powerset, ∑ T ∈ s.powerset, coef s T * ∑ x ∈ S, patt s T x := by
    rw [Complex.ofReal_sum]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have hsplit := Finset.add_sum_erase Λ.powerset
    (fun s => ∑ T ∈ s.powerset, coef s T * ∑ x ∈ S, patt s T x) (Finset.empty_mem_powerset Λ)
  have h0 : (∑ T ∈ (∅ : Finset (AddChar G ℂ)).powerset, coef ∅ T * ∑ x ∈ S, patt ∅ T x) =
      (a : ℂ) ^ Λ.card * S.card := by
    simp [hcoef, patt_empty]
  have hcoefn : ∀ s T, ‖coef s T‖ = (∏ γ ∈ T, b) * (∏ γ ∈ s \ T, b) * a ^ (Λ \ s).card := by
    intro s T
    simp only [hcoef, norm_mul, norm_prod, norm_pow, hu, hv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hb0, hc, Complex.norm_conj, mul_one, abs_of_pos ha0]
  have hE : ∏ _γ ∈ Λ, (a + (b + b)) = exp (t * Λ.card) := by
    rw [Finset.prod_const]
    have : a + (b + b) = exp t := by rw [ha, hb, cosh_eq, sinh_eq]; ring
    rw [this, ← Real.exp_nat_mul]; ring_nf
  have htot : ∑ s ∈ Λ.powerset, ∑ T ∈ s.powerset, ‖coef s T‖ = exp (t * Λ.card) := by
    have := prod_add_add_expand Λ a (fun _ => b) (fun _ => b)
    rw [hE] at this
    simp_rw [hcoefn]
    exact this.symm
  have hηS : 0 ≤ η * S.card := by positivity
  have hrest : ‖∑ s ∈ Λ.powerset.erase ∅, ∑ T ∈ s.powerset, coef s T * ∑ x ∈ S, patt s T x‖ ≤
      η * S.card * exp (t * Λ.card) := by
    calc _ ≤ ∑ s ∈ Λ.powerset.erase ∅, ∑ T ∈ s.powerset, ‖coef s T‖ * (η * S.card) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T hT => ?_)
          rw [norm_mul]
          have hsΛ := Finset.mem_powerset.1 (Finset.mem_of_mem_erase hs)
          have hne := Finset.ne_of_mem_erase hs
          exact mul_le_mul_of_nonneg_left (hΛ s hsΛ T (Finset.mem_powerset.1 hT) hne)
            (norm_nonneg _)
      _ ≤ ∑ s ∈ Λ.powerset, ∑ T ∈ s.powerset, ‖coef s T‖ * (η * S.card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun s _ _ =>
            Finset.sum_nonneg fun T _ => mul_nonneg (norm_nonneg _) hηS
      _ = η * S.card * exp (t * Λ.card) := by
          simp_rw [← Finset.sum_mul]; rw [htot]; ring
  have hreal : ∑ x ∈ S, ∏ γ ∈ Λ, (a + sinh t * (c γ * γ x).re) ≤
      S.card * a ^ Λ.card + η * S.card * exp (t * Λ.card) := by
    have h1 := congrArg Complex.re hsum
    rw [Complex.ofReal_re, ← hsplit, h0, Complex.add_re] at h1
    rw [h1]
    have h2 : ((a : ℂ) ^ Λ.card * S.card).re = S.card * a ^ Λ.card := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.ofReal_re]; ring
    rw [h2]
    have := Complex.re_le_norm (∑ s ∈ Λ.powerset.erase ∅, ∑ T ∈ s.powerset,
      coef s T * ∑ x ∈ S, patt s T x)
    linarith
  have hcosh : a ^ Λ.card ≤ exp (t ^ 2 / 2 * Λ.card) := by
    calc a ^ Λ.card ≤ exp (t ^ 2 / 2) ^ Λ.card :=
          pow_le_pow_left₀ ha0.le (cosh_le_exp_half_sq t) _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  calc ∑ x ∈ S, exp (t * ∑ γ ∈ Λ, (c γ * γ x).re)
      ≤ ∑ x ∈ S, ∏ γ ∈ Λ, (a + sinh t * (c γ * γ x).re) :=
        Finset.sum_le_sum fun x _ => step x
    _ ≤ S.card * a ^ Λ.card + η * S.card * exp (t * Λ.card) := hreal
    _ ≤ S.card * exp (t ^ 2 / 2 * Λ.card) + η * S.card * exp (t * Λ.card) := by
        gcongr
    _ = _ := by ring

omit [Fintype G] [DecidableEq G] in
/-- **Local Chang bound.** Let `X ⊆ S` be nonempty, `η ≥ 0`, `Λ` `(S, η)`-dissociated and
`δ > 0` with `‖∑_{x ∈ X} γ(x)‖ ≥ δ |X|` for `γ ∈ Λ`. Then
`exp (δ² |Λ|) ≤ (|S| / |X|) (exp (δ² |Λ| / 2) + η exp (δ |Λ|))`. -/
theorem locChang_card [Finite G] {X S : Finset G} (hXS : X ⊆ S) (hX : X.Nonempty) {η : ℝ}
    (hη : 0 ≤ η) {Λ : Finset (AddChar G ℂ)} (hΛ : LocDissociated S η Λ) {δ : ℝ} (hδ : 0 < δ)
    (hspec : ∀ γ ∈ Λ, δ * X.card ≤ ‖∑ x ∈ X, γ x‖) :
    exp (δ ^ 2 * Λ.card) ≤
      S.card / X.card * (exp (δ ^ 2 / 2 * Λ.card) + η * exp (δ * Λ.card)) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : AddChar G ℂ → ℂ, s = fun γ => ∑ x ∈ X, γ x := ⟨_, rfl⟩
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
  have hX0 : (0 : ℝ) < X.card := Nat.cast_pos.2 hX.card_pos
  obtain ⟨F, hF⟩ : ∃ F : G → ℝ, F = fun x => ∑ γ ∈ Λ, (c γ * γ x).re := ⟨_, rfl⟩
  have hsumF : δ * X.card * Λ.card ≤ ∑ x ∈ X, F x := by
    have : ∑ x ∈ X, F x = ∑ γ ∈ Λ, ‖s γ‖ := by
      rw [hF]; simp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← hcs γ, hs, Finset.mul_sum, Complex.re_sum]
    rw [this]
    have := Finset.card_nsmul_le_sum Λ (fun γ => ‖s γ‖) (δ * X.card) fun γ hγ => by
      rw [hs]; exact hspec γ hγ
    rw [nsmul_eq_mul] at this
    linarith
  have hjensen := (convexOn_exp).map_sum_le (t := X) (w := fun _ => 1 / (X.card : ℝ))
    (p := fun x => δ * F x) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen
  have hrudin : ∑ x ∈ S, exp (δ * F x) ≤
      S.card * (exp (δ ^ 2 / 2 * Λ.card) + η * exp (δ * Λ.card)) := by
    rw [hF]; exact sum_exp_le_of_locDissociated hη hΛ c hc hδ.le
  have h1 : δ ^ 2 * Λ.card ≤ ∑ x ∈ X, 1 / (X.card : ℝ) * (δ * F x) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [show 1 / (X.card : ℝ) * (δ * ∑ x ∈ X, F x) = δ * ((∑ x ∈ X, F x) / X.card) by ring]
    rw [sq, mul_assoc]
    gcongr
    rw [le_div_iff₀ hX0]; linarith
  have h2 : ∑ x ∈ X, 1 / (X.card : ℝ) * exp (δ * F x) ≤
      1 / X.card * (S.card * (exp (δ ^ 2 / 2 * Λ.card) + η * exp (δ * Λ.card))) := by
    rw [← Finset.mul_sum]
    gcongr
    exact (Finset.sum_le_sum_of_subset_of_nonneg hXS fun _ _ _ => (exp_pos _).le).trans hrudin
  calc exp (δ ^ 2 * Λ.card) ≤ _ := exp_le_exp.2 h1
    _ ≤ _ := hjensen
    _ ≤ _ := h2
    _ = _ := by ring

omit [Fintype G] [DecidableEq G] in
/-- **Local Chang lemma.** Let `X ⊆ S` be nonempty, `δ > 0`, `0 ≤ η < 1`, and `M` with
`2 log (2|S|/|X|) < δ² M` and `η exp (δ M) ≤ 1`. Every set `Γ` of characters with
`‖∑_{x ∈ X} γ(x)‖ ≥ δ|X|` contains an `(S, η)`-dissociated `Λ` with `|Λ| < M` such that for
every `γ ∈ Γ` there is a `{0, ±1}`-combination `patt R T` of `Λ` for which `γ(x) patt R T x` or
`γ(-x) patt R T x` has `S`-sum of norm `> η |S|`. -/
theorem local_chang [Finite G] (X S : Finset G) (hXS : X ⊆ S) (hX : X.Nonempty) {δ η : ℝ}
    (hδ : 0 < δ) (hη0 : 0 ≤ η) (hη1 : η < 1) (M : ℕ)
    (hM : 2 * log (2 * S.card / X.card) < δ ^ 2 * M) (hηM : η * exp (δ * M) ≤ 1)
    (Γ : Finset (AddChar G ℂ)) (hΓ : ∀ γ ∈ Γ, δ * X.card ≤ ‖∑ x ∈ X, γ x‖) :
    ∃ Λ ⊆ Γ, LocDissociated S η Λ ∧ Λ.card < M ∧ ∀ γ ∈ Γ, ∃ R ⊆ Λ, ∃ T ⊆ R,
      η * S.card < ‖∑ x ∈ S, γ x * patt R T x‖ ∨
        η * S.card < ‖∑ x ∈ S, γ (-x) * patt R T x‖ := by
  classical
  obtain ⟨Λ, hΛmem, hmax⟩ := Finset.exists_max_image
    (Γ.powerset.filter (LocDissociated S η)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset Γ, locDissociated_empty S η⟩⟩
  obtain ⟨hΛΓ, hΛ⟩ := Finset.mem_filter.1 hΛmem
  have hΛΓ := Finset.mem_powerset.1 hΛΓ
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast (hX.mono hXS).card_pos
  refine ⟨Λ, hΛΓ, hΛ, ?_, fun γ hγ => ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨Λ', hΛ'Λ, hΛ'card⟩ := Finset.exists_subset_card_eq hcon
    have hc := locChang_card hXS hX hη0 (hΛ.mono hΛ'Λ) hδ
      (fun γ hγ => hΓ γ (hΛΓ (hΛ'Λ hγ)))
    rw [hΛ'card] at hc
    have h1 : (1 : ℝ) ≤ exp (δ ^ 2 / 2 * M) := one_le_exp (by positivity)
    have h2 : exp (δ ^ 2 * M) ≤ S.card / X.card * (2 * exp (δ ^ 2 / 2 * M)) := by
      refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)); linarith
    have he : exp (δ ^ 2 * M) = exp (δ ^ 2 / 2 * M) * exp (δ ^ 2 / 2 * M) := by
      rw [← Real.exp_add]; ring_nf
    rw [he] at h2
    have h3 : exp (δ ^ 2 / 2 * M) ≤ 2 * S.card / X.card := by
      have : exp (δ ^ 2 / 2 * M) * exp (δ ^ 2 / 2 * M) ≤
          (2 * S.card / X.card) * exp (δ ^ 2 / 2 * M) := by
        calc _ ≤ _ := h2
          _ = _ := by ring
      exact le_of_mul_le_mul_right this (exp_pos _)
    have h4 := (Real.le_log_iff_exp_le (by positivity)).2 h3
    linarith
  · by_cases hγΛ : γ ∈ Λ
    · refine ⟨{γ}, Finset.singleton_subset_iff.2 hγΛ, ∅, Finset.empty_subset _, Or.inl ?_⟩
      have h1 : ∀ x, γ x * patt {γ} ∅ x = 1 := fun x => by simp [patt, char_mul_neg]
      simp_rw [h1]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
      have := mul_lt_mul_of_pos_right hη1 hSpos
      linarith
    · have hnd : ¬ LocDissociated S η (insert γ Λ) := fun hd => by
        have := hmax (insert γ Λ) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
          (Finset.insert_subset hγ hΛΓ), hd⟩)
        rw [Finset.card_insert_of_notMem hγΛ] at this
        omega
      unfold LocDissociated at hnd
      push Not at hnd
      obtain ⟨R, hR, T, hT, hne, hbig⟩ := hnd
      have hγR : γ ∈ R := by
        by_contra h
        have hR' : R ⊆ Λ := fun y hy => by
          rcases Finset.mem_insert.1 (hR hy) with rfl | h'
          · exact absurd hy h
          · exact h'
        exact absurd (hΛ R hR' T hT hne.ne_empty) (not_le.2 hbig)
      have hR' : R.erase γ ⊆ Λ := fun y hy => by
        rcases Finset.mem_insert.1 (hR (Finset.mem_of_mem_erase hy)) with rfl | h'
        · exact absurd rfl (Finset.ne_of_mem_erase hy)
        · exact h'
      by_cases hγT : γ ∈ T
      · refine ⟨R.erase γ, hR', T.erase γ, Finset.erase_subset_erase γ hT, Or.inl ?_⟩
        have hsd : R \ T = R.erase γ \ T.erase γ := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_erase]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => h2 (h ▸ hγT), h1⟩, fun h => h2 h.2⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, fun h => h3 ⟨h1, h⟩⟩
        have hp : ∀ x, patt R T x = γ x * patt (R.erase γ) (T.erase γ) x := fun x => by
          rw [patt, patt, ← Finset.mul_prod_erase T (fun χ => χ x) hγT, hsd, mul_assoc]
        simp_rw [← hp]; exact hbig
      · refine ⟨R.erase γ, hR', T, fun y hy => Finset.mem_erase.2
          ⟨fun h => hγT (h ▸ hy), hT hy⟩, Or.inr ?_⟩
        have hsd : (R \ T).erase γ = R.erase γ \ T := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
        have hp : ∀ x, patt R T x = γ (-x) * patt (R.erase γ) T x := fun x => by
          rw [patt, patt, ← Finset.mul_prod_erase (R \ T) (fun χ => χ (-x))
            (Finset.mem_sdiff.2 ⟨hγR, hγT⟩), hsd]
          ring
        simp_rw [← hp]; exact hbig

omit [DecidableEq G] in
/-- **Large Bohr-set sums force near-invariance.** Let `S = B(Γ₀, ρ)` with
`|B(Γ₀, ρ + s)| ≤ (1 + κ)|S|` (`s ≥ 0`), and let `φ` be multiplicative with `‖φ‖ ≤ 1`. Then
every `y ∈ B(Γ₀, s)` satisfies `‖φ(y) - 1‖ ‖∑_{x ∈ S} φ(x)‖ ≤ 2κ|S|`. -/
theorem norm_sub_one_mul_sum_le (Γ₀ : Finset (AddChar G ℂ)) {ρ s κ : ℝ} (hs : 0 ≤ s)
    (hreg : ((bohr Γ₀ (ρ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ).card)
    (φ : G → ℂ) (hmul : ∀ x y, φ (x + y) = φ x * φ y) (hnorm : ∀ x, ‖φ x‖ ≤ 1)
    {y : G} (hy : y ∈ bohr Γ₀ s) :
    ‖φ y - 1‖ * ‖∑ x ∈ bohr Γ₀ ρ, φ x‖ ≤ 2 * κ * (bohr Γ₀ ρ).card := by
  classical
  set S := bohr Γ₀ ρ with hS
  set S' := S.image (· + y) with hS'
  have hS'card : S'.card = S.card := Finset.card_image_of_injective _ (add_left_injective y)
  have hshift : ∑ x ∈ S, φ (x + y) = ∑ z ∈ S', φ z :=
    (Finset.sum_image fun a _ b _ h => add_right_cancel h).symm
  have key : (φ y - 1) * ∑ x ∈ S, φ x =
      ∑ z ∈ S' \ S, φ z - ∑ z ∈ S \ S', φ z := by
    rw [Finset.sum_sdiff_sub_sum_sdiff, ← hshift, sub_mul, one_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [hmul, mul_comm]
  have hle : ∀ U : Finset G, ‖∑ z ∈ U, φ z‖ ≤ U.card := fun U =>
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => hnorm z).trans (by simp))
  have hU : ((S ∪ S').card : ℝ) ≤ (1 + κ) * S.card := by
    refine le_trans ?_ hreg
    have hsub : S ∪ S' ⊆ bohr Γ₀ (ρ + s) := fun z hz => by
      rcases Finset.mem_union.1 hz with hz | hz
      · exact bohr_mono (by linarith) hz
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        exact add_mem_bohr hx hy
    exact_mod_cast Finset.card_le_card hsub
  have hc1 : ((S' \ S).card : ℝ) + S.card = (S ∪ S').card := by
    rw [Finset.union_comm]; exact_mod_cast Finset.card_sdiff_add_card S' S
  have hc2 : ((S \ S').card : ℝ) + S'.card = (S ∪ S').card := by
    exact_mod_cast Finset.card_sdiff_add_card S S'
  have hS'c : (S'.card : ℝ) = S.card := by exact_mod_cast hS'card
  rw [← norm_mul, key]
  calc ‖∑ z ∈ S' \ S, φ z - ∑ z ∈ S \ S', φ z‖
      ≤ ‖∑ z ∈ S' \ S, φ z‖ + ‖∑ z ∈ S \ S', φ z‖ := norm_sub_le _ _
    _ ≤ (S' \ S).card + (S \ S').card := add_le_add (hle _) (hle _)
    _ ≤ 2 * κ * S.card := by linarith

omit [Fintype G] [DecidableEq G] in
/-- `{0, ±1}`-combinations of characters have modulus one. -/
lemma norm_patt [Finite G] (R T : Finset (AddChar G ℂ)) (x : G) : ‖patt R T x‖ = 1 := by
  simp [patt, norm_prod, AddChar.norm_apply]

omit [DecidableEq G] in
/-- A multiplicative `φ` with `‖φ‖ ≤ 1` and `‖∑_{x ∈ S} φ(x)‖ > η|S|` (`η > 0`) moves by at most
`2κ/η` on `B(Γ₀, s)`, when `S = B(Γ₀, ρ)` and `|B(Γ₀, ρ + s)| ≤ (1 + κ)|S|`. -/
lemma norm_sub_one_le_of_large_sum (Γ₀ : Finset (AddChar G ℂ)) {ρ s κ η : ℝ} (hs : 0 ≤ s)
    (hη : 0 < η) (hreg : ((bohr Γ₀ (ρ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ).card)
    (φ : G → ℂ) (hmul : ∀ x y, φ (x + y) = φ x * φ y) (hnorm : ∀ x, ‖φ x‖ ≤ 1)
    (hbig : η * (bohr Γ₀ ρ).card < ‖∑ x ∈ bohr Γ₀ ρ, φ x‖) {y : G} (hy : y ∈ bohr Γ₀ s) :
    ‖φ y - 1‖ ≤ 2 * κ / η := by
  have h1 := norm_sub_one_mul_sum_le Γ₀ hs hreg φ hmul hnorm hy
  have hS : (0 : ℝ) < (bohr Γ₀ ρ).card := by
    by_contra h
    push Not at h
    have h0 : ((bohr Γ₀ ρ).card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    have : (bohr Γ₀ ρ) = ∅ := by exact_mod_cast Finset.card_eq_zero.1 (by exact_mod_cast h0)
    rw [this, Finset.sum_empty, norm_zero, Finset.card_empty, Nat.cast_zero, mul_zero] at hbig
    exact lt_irrefl _ hbig
  have h2 : ‖φ y - 1‖ * (η * (bohr Γ₀ ρ).card) ≤ 2 * κ * (bohr Γ₀ ρ).card :=
    (mul_le_mul_of_nonneg_left hbig.le (norm_nonneg _)).trans h1
  rw [le_div_iff₀ hη]
  have h3 : (‖φ y - 1‖ * η) * (bohr Γ₀ ρ).card ≤ (2 * κ) * (bohr Γ₀ ρ).card := by
    linarith [h2]
  exact le_of_mul_le_mul_right h3 hS

omit [DecidableEq G] in
/-- **Local Chang lemma, Bohr-set form.** Let `S = B(Γ₀, ρ)` with
`|B(Γ₀, ρ + s)| ≤ (1 + κ)|S|` (`s ≥ 0`), `X ⊆ S` nonempty, `δ > 0`, `0 < η < 1`, and `M` with
`2 log (2|S|/|X|) < δ² M`, `η exp (δ M) ≤ 1`. For every set `Γ` of characters with
`‖∑_{x ∈ X} γ(x)‖ ≥ δ|X|` there is `Λ ⊆ Γ` with `|Λ| < M` such that every
`y ∈ B(Γ₀, s) ∩ B(Λ, r)` has `‖γ(y) - 1‖ ≤ 2κ/η + |Λ| r` for all `γ ∈ Γ`. -/
theorem local_chang_bohr (X : Finset G) (Γ₀ : Finset (AddChar G ℂ)) {ρ s κ δ η r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hX : X.Nonempty) (hXS : X ⊆ bohr Γ₀ ρ)
    (hreg : ((bohr Γ₀ (ρ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ).card)
    (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1) (M : ℕ)
    (hM : 2 * log (2 * (bohr Γ₀ ρ).card / X.card) < δ ^ 2 * M) (hηM : η * exp (δ * M) ≤ 1)
    (Γ : Finset (AddChar G ℂ)) (hΓ : ∀ γ ∈ Γ, δ * X.card ≤ ‖∑ x ∈ X, γ x‖) :
    ∃ Λ ⊆ Γ, Λ.card < M ∧ ∀ y ∈ bohr Γ₀ s, y ∈ bohr Λ r → ∀ γ ∈ Γ,
      ‖γ y - 1‖ ≤ 2 * κ / η + Λ.card * r := by
  classical
  obtain ⟨Λ, hΛΓ, -, hΛM, hspan⟩ :=
    local_chang X (bohr Γ₀ ρ) hXS hX hδ hη0.le hη1 M hM hηM Γ hΓ
  refine ⟨Λ, hΛΓ, hΛM, fun y hy hyΛ γ hγ => ?_⟩
  obtain ⟨R, hRΛ, T, hTR, h⟩ := hspan γ hγ
  have hP : ‖patt R (R \ T) y - 1‖ ≤ Λ.card * r := by
    refine (norm_patt_sub_one_le Finset.sdiff_subset y).trans ?_
    calc ∑ γ ∈ R, ‖γ y - 1‖ ≤ ∑ _γ ∈ R, r :=
          Finset.sum_le_sum fun χ hχ => (mem_bohr.1 hyΛ) χ (hRΛ hχ)
      _ = R.card * r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Λ.card * r := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card hRΛ) hr
  have hcompl : ∀ x, patt R T x * patt R (R \ T) x = 1 := fun x => by
    rw [mul_comm]; exact patt_mul_patt_compl hTR x
  rcases h with h | h
  · set φ : G → ℂ := fun x => γ x * patt R T x with hφ
    have hmul : ∀ x z, φ (x + z) = φ x * φ z := fun x z => by
      simp only [hφ, AddChar.map_add_eq_mul, patt_add]; ring
    have hnorm : ∀ x, ‖φ x‖ ≤ 1 := fun x => by
      simp only [hφ, norm_mul, AddChar.norm_apply, norm_patt, mul_one, le_refl]
    have hφy := norm_sub_one_le_of_large_sum Γ₀ hs hη0 hreg φ hmul hnorm h hy
    have hγ : γ y = φ y * patt R (R \ T) y := by
      simp only [hφ]; rw [mul_assoc, hcompl, mul_one]
    rw [hγ]
    exact (norm_mul_sub_one_le (hnorm y)).trans (add_le_add hφy hP)
  · set φ : G → ℂ := fun x => γ (-x) * patt R T x with hφ
    have hmul : ∀ x z, φ (x + z) = φ x * φ z := fun x z => by
      simp only [hφ, neg_add, AddChar.map_add_eq_mul, patt_add]; ring
    have hnorm : ∀ x, ‖φ x‖ ≤ 1 := fun x => by
      simp only [hφ, norm_mul, AddChar.norm_apply, norm_patt, mul_one, le_refl]
    have hφy := norm_sub_one_le_of_large_sum Γ₀ hs hη0 hreg φ hmul hnorm h hy
    have hγ : γ (-y) = φ y * patt R (R \ T) y := by
      simp only [hφ]; rw [mul_assoc, hcompl, mul_one]
    rw [← norm_char_neg, hγ]
    exact (norm_mul_sub_one_le (hnorm y)).trans (add_le_add hφy hP)

omit [DecidableEq G] in
/-- Inclusion form of `local_chang_bohr`: `B(Γ₀ ∪ Λ, min s r) ⊆ B(Γ, 2κ/η + |Λ| r)`. -/
theorem local_chang_bohr_subset [DecidableEq (AddChar G ℂ)] (X : Finset G)
    (Γ₀ : Finset (AddChar G ℂ)) {ρ s κ δ η r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hX : X.Nonempty) (hXS : X ⊆ bohr Γ₀ ρ)
    (hreg : ((bohr Γ₀ (ρ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ).card)
    (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1) (M : ℕ)
    (hM : 2 * log (2 * (bohr Γ₀ ρ).card / X.card) < δ ^ 2 * M) (hηM : η * exp (δ * M) ≤ 1)
    (Γ : Finset (AddChar G ℂ)) (hΓ : ∀ γ ∈ Γ, δ * X.card ≤ ‖∑ x ∈ X, γ x‖) :
    ∃ Λ ⊆ Γ, Λ.card < M ∧
      bohr (Γ₀ ∪ Λ) (min s r) ⊆ bohr Γ (2 * κ / η + Λ.card * r) := by
  obtain ⟨Λ, hΛΓ, hΛM, h⟩ :=
    local_chang_bohr X Γ₀ hs hr hX hXS hreg hδ hη0 hη1 M hM hηM Γ hΓ
  refine ⟨Λ, hΛΓ, hΛM, fun y hy => ?_⟩
  have hy' := mem_bohr.1 hy
  refine mem_bohr.2 fun γ hγ => h y (mem_bohr.2 fun χ hχ => ?_) (mem_bohr.2 fun χ hχ => ?_) γ hγ
  · exact (hy' χ (Finset.mem_union_left _ hχ)).trans (min_le_left _ _)
  · exact (hy' χ (Finset.mem_union_right _ hχ)).trans (min_le_right _ _)

end Erdos142Lean.Bohr
