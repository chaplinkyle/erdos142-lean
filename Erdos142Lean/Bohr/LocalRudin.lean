/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bohr.ChangBogolyubov

/-!
# Local Rudin and Chang bounds for pushed-forward counting measures

Let `Ω` be a finite set and `φ : Ω → G`. We work with the measure `∑_{ω ∈ Ω} δ_{φ(ω)}`, the
push-forward of counting measure on `Ω`. Taking `Ω = S` and `φ = id` recovers sums over `S`;
taking `Ω = S₁ × S₂^L` and `φ(a, b) = a + b₁ + ⋯ + b_L` gives an iterated convolution of
Bohr sets, whose Fourier coefficients are `L`-th powers. This is what allows a local Chang lemma
with polynomial width (`Erdos142Lean.Bohr.LocalChangPoly`).

A set `Λ` of characters is `(Ω, φ, η)`-*dissociated* (`LocDissociatedOn Ω φ η Λ`) if every
nontrivial `{0, ±1}`-combination `χ` of characters in `Λ` has `‖∑_{ω ∈ Ω} χ(φ ω)‖ ≤ η |Ω|`.

* `sum_exp_le_of_locDissociatedOn` (**local Rudin**): for `t ≥ 0` and unit coefficients `c_γ`,
  `∑_{ω ∈ Ω} exp (t ∑_γ Re (c_γ γ(φ ω))) ≤ |Ω| (exp (t² |Λ| / 2) + η exp (t |Λ|))`.
* `locChang_card_on`: if the measure dominates `m` times counting measure on `X`, and every
  `γ ∈ Λ` has `‖∑_{x ∈ X} γ(x)‖ ≥ δ|X|`, then
  `exp (δ² |Λ|) ≤ (|Ω| / (m |X|)) (exp (δ² |Λ| / 2) + η exp (δ |Λ|))`.
* `local_chang_on` (**local Chang lemma**): if `(|Ω|/(m|X|)) (exp (δ² M / 2) + 1) < exp (δ² M)`
  and `η exp (δ M) ≤ 1`,
  every set `Γ` of `δ`-large characters of `X` contains an `(Ω, φ, η)`-dissociated `Λ` with
  `|Λ| < M` such that every `γ ∈ Γ`, multiplied by a `{0, ±1}`-combination of `Λ`, has
  `(Ω, φ)`-sum larger than `η |Ω|`.

## References

* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012), §6.
* W. Rudin, *Fourier analysis on groups*, 1962.
-/

namespace Erdos142Lean.Bohr

open Finset Real Erdos142Lean.Fourier ComplexConjugate

variable {G : Type*} [AddCommGroup G] {H : Type*}

/-- `Λ` is `(Ω, φ, η)`-dissociated: every nontrivial `{0, ±1}`-combination `χ` of characters in
`Λ` has `‖∑_{ω ∈ Ω} χ(φ ω)‖ ≤ η |Ω|`. -/
def LocDissociatedOn (Ω : Finset H) (φ : H → G) (η : ℝ) (Λ : Finset (AddChar G ℂ)) : Prop :=
  ∀ R ⊆ Λ, ∀ T ⊆ R, R ≠ ∅ → ‖∑ ω ∈ Ω, patt R T (φ ω)‖ ≤ η * Ω.card

/-- Subsets of `(Ω, φ, η)`-dissociated sets are `(Ω, φ, η)`-dissociated. -/
lemma LocDissociatedOn.mono {Ω : Finset H} {φ : H → G} {η : ℝ} {Λ Λ' : Finset (AddChar G ℂ)}
    (h : LocDissociatedOn Ω φ η Λ) (h' : Λ' ⊆ Λ) : LocDissociatedOn Ω φ η Λ' :=
  fun R hR T hT hne => h R (hR.trans h') T hT hne

/-- The empty set is `(Ω, φ, η)`-dissociated. -/
lemma locDissociatedOn_empty (Ω : Finset H) (φ : H → G) (η : ℝ) :
    LocDissociatedOn Ω φ η ∅ :=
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

/-- The trivial combination is `1`. -/
lemma patt_empty (x : G) : patt (∅ : Finset (AddChar G ℂ)) ∅ x = 1 := by simp [patt]

/-- **Local Rudin inequality.** For `(Ω, φ, η)`-dissociated `Λ` (`η ≥ 0`), unit coefficients
`c_γ` and `t ≥ 0`,
`∑_{ω ∈ Ω} exp (t ∑_γ Re (c_γ γ(φ ω))) ≤ |Ω| (exp (t² |Λ| / 2) + η exp (t |Λ|))`. -/
theorem sum_exp_le_of_locDissociatedOn [Finite G] {Ω : Finset H} {φ : H → G} {η : ℝ}
    (hη : 0 ≤ η) {Λ : Finset (AddChar G ℂ)} (hΛ : LocDissociatedOn Ω φ η Λ)
    (c : AddChar G ℂ → ℂ) (hc : ∀ γ, ‖c γ‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∑ ω ∈ Ω, exp (t * ∑ γ ∈ Λ, (c γ * γ (φ ω)).re) ≤
      Ω.card * (exp (t ^ 2 / 2 * Λ.card) + η * exp (t * Λ.card)) := by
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
  have hsum : ((∑ ω ∈ Ω, ∏ γ ∈ Λ, (a + sinh t * (c γ * γ (φ ω)).re) : ℝ) : ℂ) =
      ∑ s ∈ Λ.powerset, ∑ T ∈ s.powerset, coef s T * ∑ ω ∈ Ω, patt s T (φ ω) := by
    rw [Complex.ofReal_sum]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have hsplit := Finset.add_sum_erase Λ.powerset
    (fun s => ∑ T ∈ s.powerset, coef s T * ∑ ω ∈ Ω, patt s T (φ ω))
    (Finset.empty_mem_powerset Λ)
  have h0 : (∑ T ∈ (∅ : Finset (AddChar G ℂ)).powerset,
      coef ∅ T * ∑ ω ∈ Ω, patt ∅ T (φ ω)) = (a : ℂ) ^ Λ.card * Ω.card := by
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
  have hηS : 0 ≤ η * Ω.card := by positivity
  have hrest : ‖∑ s ∈ Λ.powerset.erase ∅, ∑ T ∈ s.powerset,
      coef s T * ∑ ω ∈ Ω, patt s T (φ ω)‖ ≤ η * Ω.card * exp (t * Λ.card) := by
    calc _ ≤ ∑ s ∈ Λ.powerset.erase ∅, ∑ T ∈ s.powerset, ‖coef s T‖ * (η * Ω.card) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T hT => ?_)
          rw [norm_mul]
          have hsΛ := Finset.mem_powerset.1 (Finset.mem_of_mem_erase hs)
          have hne := Finset.ne_of_mem_erase hs
          exact mul_le_mul_of_nonneg_left (hΛ s hsΛ T (Finset.mem_powerset.1 hT) hne)
            (norm_nonneg _)
      _ ≤ ∑ s ∈ Λ.powerset, ∑ T ∈ s.powerset, ‖coef s T‖ * (η * Ω.card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun s _ _ =>
            Finset.sum_nonneg fun T _ => mul_nonneg (norm_nonneg _) hηS
      _ = η * Ω.card * exp (t * Λ.card) := by
          simp_rw [← Finset.sum_mul]; rw [htot]; ring
  have hreal : ∑ ω ∈ Ω, ∏ γ ∈ Λ, (a + sinh t * (c γ * γ (φ ω)).re) ≤
      Ω.card * a ^ Λ.card + η * Ω.card * exp (t * Λ.card) := by
    have h1 := congrArg Complex.re hsum
    rw [Complex.ofReal_re, ← hsplit, h0, Complex.add_re] at h1
    rw [h1]
    have h2 : ((a : ℂ) ^ Λ.card * Ω.card).re = Ω.card * a ^ Λ.card := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.ofReal_re]; ring
    rw [h2]
    have := Complex.re_le_norm (∑ s ∈ Λ.powerset.erase ∅, ∑ T ∈ s.powerset,
      coef s T * ∑ ω ∈ Ω, patt s T (φ ω))
    linarith
  have hcosh : a ^ Λ.card ≤ exp (t ^ 2 / 2 * Λ.card) := by
    calc a ^ Λ.card ≤ exp (t ^ 2 / 2) ^ Λ.card :=
          pow_le_pow_left₀ ha0.le (cosh_le_exp_half_sq t) _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have hS0 : (0 : ℝ) ≤ Ω.card := Nat.cast_nonneg _
  calc ∑ ω ∈ Ω, exp (t * ∑ γ ∈ Λ, (c γ * γ (φ ω)).re)
      ≤ ∑ ω ∈ Ω, ∏ γ ∈ Λ, (a + sinh t * (c γ * γ (φ ω)).re) :=
        Finset.sum_le_sum fun ω _ => step (φ ω)
    _ ≤ Ω.card * a ^ Λ.card + η * Ω.card * exp (t * Λ.card) := hreal
    _ ≤ Ω.card * exp (t ^ 2 / 2 * Λ.card) + η * Ω.card * exp (t * Λ.card) := by
        gcongr
    _ = _ := by ring

/-- **Local Chang bound.** Let `X` be nonempty, `m > 0` with `m ∑_{x ∈ X} F(x) ≤ ∑_{ω ∈ Ω} F(φ ω)`
for every `F ≥ 0`, `η ≥ 0`, `Λ` `(Ω, φ, η)`-dissociated and `δ > 0` with
`‖∑_{x ∈ X} γ(x)‖ ≥ δ |X|` for `γ ∈ Λ`. Then
`exp (δ² |Λ|) ≤ (|Ω| / (m |X|)) (exp (δ² |Λ| / 2) + η exp (δ |Λ|))`. -/
theorem locChang_card_on [Finite G] {X : Finset G} (hX : X.Nonempty) {Ω : Finset H}
    {φ : H → G} {m : ℝ} (hm : 0 < m)
    (hcov : ∀ F : G → ℝ, (∀ x, 0 ≤ F x) → m * ∑ x ∈ X, F x ≤ ∑ ω ∈ Ω, F (φ ω)) {η : ℝ}
    (hη : 0 ≤ η) {Λ : Finset (AddChar G ℂ)} (hΛ : LocDissociatedOn Ω φ η Λ) {δ : ℝ}
    (hδ : 0 < δ) (hspec : ∀ γ ∈ Λ, δ * X.card ≤ ‖∑ x ∈ X, γ x‖) :
    exp (δ ^ 2 * Λ.card) ≤
      Ω.card / (m * X.card) * (exp (δ ^ 2 / 2 * Λ.card) + η * exp (δ * Λ.card)) := by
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
  have hrudin : ∑ ω ∈ Ω, exp (δ * F (φ ω)) ≤
      Ω.card * (exp (δ ^ 2 / 2 * Λ.card) + η * exp (δ * Λ.card)) := by
    rw [hF]; exact sum_exp_le_of_locDissociatedOn hη hΛ c hc hδ.le
  have h1 : δ ^ 2 * Λ.card ≤ ∑ x ∈ X, 1 / (X.card : ℝ) * (δ * F x) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [show 1 / (X.card : ℝ) * (δ * ∑ x ∈ X, F x) = δ * ((∑ x ∈ X, F x) / X.card) by ring]
    rw [sq, mul_assoc]
    gcongr
    rw [le_div_iff₀ hX0]; linarith
  have hcovF := hcov (fun x => exp (δ * F x)) fun _ => (exp_pos _).le
  have h2 : ∑ x ∈ X, 1 / (X.card : ℝ) * exp (δ * F x) ≤
      1 / (m * X.card) * (Ω.card * (exp (δ ^ 2 / 2 * Λ.card) + η * exp (δ * Λ.card))) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hX0
      (by positivity)]
    have := mul_le_mul_of_nonneg_right (hcovF.trans hrudin) hX0.le
    nlinarith
  calc exp (δ ^ 2 * Λ.card) ≤ _ := exp_le_exp.2 h1
    _ ≤ _ := hjensen
    _ ≤ _ := h2
    _ = _ := by ring

/-- **Local Chang lemma.** Let `X` be nonempty, `m > 0` with `m ∑_{x ∈ X} F(x) ≤ ∑_{ω ∈ Ω} F(φ ω)`
for every `F ≥ 0`, `δ > 0`, `0 ≤ η < 1`, and `M` with
`(|Ω|/(m|X|)) (exp (δ² M / 2) + 1) < exp (δ² M)` and `η exp (δ M) ≤ 1`. Every set `Γ` of
characters with `‖∑_{x ∈ X} γ(x)‖ ≥ δ|X|` contains an
`(Ω, φ, η)`-dissociated `Λ` with `|Λ| < M` such that for every `γ ∈ Γ` there is a
`{0, ±1}`-combination `patt R T` of `Λ` for which `γ(φ ω) patt R T (φ ω)` or
`γ(-φ ω) patt R T (φ ω)` has `Ω`-sum of norm `> η |Ω|`. -/
theorem local_chang_on [Finite G] {X : Finset G} (hX : X.Nonempty) {Ω : Finset H}
    {φ : H → G} {m : ℝ} (hm : 0 < m)
    (hcov : ∀ F : G → ℝ, (∀ x, 0 ≤ F x) → m * ∑ x ∈ X, F x ≤ ∑ ω ∈ Ω, F (φ ω)) {δ η : ℝ}
    (hδ : 0 < δ) (hη0 : 0 ≤ η) (hη1 : η < 1) (M : ℕ)
    (hM : Ω.card / (m * X.card) * (exp (δ ^ 2 / 2 * M) + 1) < exp (δ ^ 2 * M))
    (hηM : η * exp (δ * M) ≤ 1)
    (Γ : Finset (AddChar G ℂ)) (hΓ : ∀ γ ∈ Γ, δ * X.card ≤ ‖∑ x ∈ X, γ x‖) :
    ∃ Λ ⊆ Γ, LocDissociatedOn Ω φ η Λ ∧ Λ.card < M ∧ ∀ γ ∈ Γ, ∃ R ⊆ Λ, ∃ T ⊆ R,
      η * Ω.card < ‖∑ ω ∈ Ω, γ (φ ω) * patt R T (φ ω)‖ ∨
        η * Ω.card < ‖∑ ω ∈ Ω, γ (-φ ω) * patt R T (φ ω)‖ := by
  classical
  obtain ⟨Λ, hΛmem, hmax⟩ := Finset.exists_max_image
    (Γ.powerset.filter (LocDissociatedOn Ω φ η)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset Γ, locDissociatedOn_empty Ω φ η⟩⟩
  obtain ⟨hΛΓ, hΛ⟩ := Finset.mem_filter.1 hΛmem
  have hΛΓ := Finset.mem_powerset.1 hΛΓ
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hSpos : (0 : ℝ) < Ω.card := by
    have h1 := hcov (fun _ => 1) fun _ => zero_le_one
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    nlinarith
  refine ⟨Λ, hΛΓ, hΛ, ?_, fun γ hγ => ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨Λ', hΛ'Λ, hΛ'card⟩ := Finset.exists_subset_card_eq hcon
    have hc := locChang_card_on hX hm hcov hη0 (hΛ.mono hΛ'Λ) hδ
      (fun γ hγ => hΓ γ (hΛΓ (hΛ'Λ hγ)))
    rw [hΛ'card] at hc
    have : exp (δ ^ 2 / 2 * M) + η * exp (δ * M) ≤ exp (δ ^ 2 / 2 * M) + 1 := by linarith
    have := hc.trans (mul_le_mul_of_nonneg_left this (by positivity))
    linarith
  · by_cases hγΛ : γ ∈ Λ
    · refine ⟨{γ}, Finset.singleton_subset_iff.2 hγΛ, ∅, Finset.empty_subset _, Or.inl ?_⟩
      have h1 : ∀ x, γ x * patt {γ} ∅ x = 1 := fun x => by simp [patt, char_mul_neg]
      simp_rw [h1]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
      have := mul_lt_mul_of_pos_right hη1 hSpos
      linarith
    · have hnd : ¬ LocDissociatedOn Ω φ η (insert γ Λ) := fun hd => by
        have := hmax (insert γ Λ) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
          (Finset.insert_subset hγ hΛΓ), hd⟩)
        rw [Finset.card_insert_of_notMem hγΛ] at this
        omega
      unfold LocDissociatedOn at hnd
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

/-- The counting condition of `local_chang_on` from a logarithmic one: if `1 ≤ r`,
`2 log (2r) < 2a` and `c ≤ (5/4) r`, then `c (exp a + 1) < exp (2a)`. -/
lemma count_lt_of_log {r c a : ℝ} (hr : 1 ≤ r) (h : 2 * log (2 * r) < 2 * a)
    (hc : c ≤ 5 / 4 * r) : c * (exp a + 1) < exp (2 * a) := by
  have hea : 2 * r < exp a := by
    rw [← exp_log (by positivity : (0 : ℝ) < 2 * r)]; exact exp_lt_exp.2 (by linarith)
  have h2 : exp (2 * a) = exp a * exp a := by rw [← exp_add]; ring_nf
  have hc0 : c * (exp a + 1) ≤ 5 / 4 * r * (exp a + 1) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  rw [h2]; nlinarith

end Erdos142Lean.Bohr
