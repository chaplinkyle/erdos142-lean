/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.ThetaBohrSpectral

/-!
# Theorem Q for theta-Bohr data: what is proved and what remains (`docs/BIGJUMP_GENERAL.md` §32)

* `glc_theta`: Theorem GLC for `ThetaData`, where re-smoothing is only required on births of
  smooth data (`ThetaQ`), not on every datum. The spectral fields are those of
  `ThetaBohrSpectral`.
* `ThetaQMix.toThetaQ`: a finite non-negative mixture of smooth data (Theorem Q's output form)
  gives `ThetaQ`; the ratio field is the mixture lemma.
* `exists_relRatio_ge_of_tsum_mixture`: the mixture lemma for countable mixtures.
* `tbG`, `tbG_mul_tbG`: the real-variable theta `G_w(t) = w^{-1/2} Σ_n e^{-π(t-n)²/w}` and the
  exact rank-one quotient identity (two equal frequencies merge into a countable non-negative
  mixture of one frequency at width `w₁w₂/(w₁+w₂)` with real phases).
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset Real

noncomputable section

variable {N : ℕ} [NeZero N]

/-! ### Final radius from explicit spectral data -/

/-- **Final radius, unbundled (§17.2(d)).** -/
theorem final_radius_core {ι : Type*} (F : Finset ι) (q : ι → ℝ) {nh bp ε c ν η : ℝ}
    (hpoisson : nh ≤ (1 - ε)⁻¹ * ∑ v ∈ F, Real.exp (-q v))
    (hhalf : ∑ v ∈ F, Real.exp (-(q v / 2)) ≤ 1 + ε)
    (hcap : ∀ v ∈ F, Real.exp (-(c ^ 2 * q v)) / (1 + ε) ≤ bp)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεν : ε ≤ ν / 2) (hη : 0 < η)
    (hc : c ^ 2 * (2 * Real.log (2 * (1 + ε) / ((1 - ε) * η))) ≤ ν / 2)
    (hφ : η / 2 ≤ nh) : 1 - ν ≤ bp := by
  have h1 : 0 < 1 - ε := by linarith
  have hτ : 0 < (1 - ε) * η / 2 := by positivity
  have hmass : (1 - ε) * η / 2 ≤ ∑ v ∈ F, Real.exp (-q v) := by
    have h := hφ.trans hpoisson
    rw [le_inv_mul_iff₀ h1] at h
    linarith
  obtain ⟨v, hv, hqv⟩ := exists_short_of_mass F q hτ hmass hhalf
  have heq : (1 + ε) / ((1 - ε) * η / 2) = 2 * (1 + ε) / ((1 - ε) * η) := by
    field_simp
  rw [heq] at hqv
  have hcq : c ^ 2 * q v ≤ ν / 2 := (mul_le_mul_of_nonneg_left hqv (sq_nonneg c)).trans hc
  have hexp : 1 - ν / 2 ≤ Real.exp (-(c ^ 2 * q v)) := by
    have := Real.add_one_le_exp (-(c ^ 2 * q v)); linarith
  have hε' : 0 < 1 + ε := by
    have : 0 ≤ ∑ v ∈ F, Real.exp (-(q v / 2)) := sum_nonneg fun _ _ => (Real.exp_pos _).le
    have h0 : 0 < ∑ v ∈ F, Real.exp (-(q v / 2)) :=
      sum_pos (fun _ _ => Real.exp_pos _) ⟨v, hv⟩
    linarith
  have h2 : (1 - ν / 2) / (1 + ε) ≤ Real.exp (-(c ^ 2 * q v)) / (1 + ε) :=
    div_le_div_of_nonneg_right hexp hε'.le
  have h3 : 1 - ν ≤ (1 - ν / 2) / (1 + ε) := by
    rw [le_div_iff₀ hε']
    rcases le_or_gt ν 1 with hν | hν
    · nlinarith [mul_nonneg hε0 (sub_nonneg.mpr hν)]
    · nlinarith [mul_nonneg hε0 (sub_nonneg.mpr hν.le)]
  linarith [hcap v hv]

/-- **Final radius for smooth theta-Bohr data.** -/
theorem theta_final_radius (d : ThetaData N) {ε c ν η : ℝ} (hsm : tbSmooth N ε c d)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεν : ε ≤ ν / 2) (hη : 0 < η) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hc : c ^ 2 * (2 * Real.log (2 * (1 + ε) / ((1 - ε) * η))) ≤ ν / 2) (φ : ZMod N)
    (hφ : η / 2 ≤ ‖nrmHat d.wt φ‖) :
    1 - ν ≤ (nrmHat (d.pf (pow_pos hc0 2)).wt φ).re :=
  final_radius_core ((tbCoset N d.γ φ).map (tbEmb N d.n)) (tbQ N d)
    ((norm_nrmHat_wt_le d hε1 hsm.1 φ).trans_eq (congrArg _ (sum_exp_tbQ d φ).symm))
    ((sum_exp_half_tbQ_le d φ).trans hsm.2.1) (fun v hv => capture_pf d hc0 hc1 hsm.2.2 φ v hv)
    hε0 hε1 hεν hη hc hφ

/-- **Smoothness is phase-free.** All phase-shifted copies of a datum (in particular all
components of a quotient mixture with common widths) have the same smoothness status. -/
theorem tbSmooth_phase_iff {ε c : ℝ} (n : ℕ) (γ : Fin n → ZMod N) (w : Fin n → ℝ)
    (a a' : Fin n → ZMod N) (hw : ∀ i, 0 < w i) :
    tbSmooth N ε c ⟨n, γ, w, a, hw⟩ ↔ tbSmooth N ε c ⟨n, γ, w, a', hw⟩ := Iff.rfl

/-! ### Re-smoothing only on births of smooth data -/

variable (N) in
/-- **Theorem Q on reached data.** A re-smoothing of every birth of a smooth datum, smooth and
with no loss of relative mass on `X`. (Compare `GLCSystem`, which asks this of every datum.) -/
structure ThetaQ (X : Finset (ZMod N)) (ε c : ℝ) where
  /-- the re-smoothed birth `requot d θ s` -/
  requot : ThetaData N → ZMod N → ZMod N → ThetaData N
  smooth : ∀ d θ s, tbSmooth N ε c d → tbSmooth N ε c (requot d θ s)
  ratio : ∀ d θ s, tbSmooth N ε c d →
    relRatio X (d.birth θ s).wt ≤ relRatio X (requot d θ s).wt

namespace ThetaQ

variable {X : Finset (ZMod N)} {ε c : ℝ} (Q : ThetaQ N X ε c)

/-- One step: birth of a smooth datum followed by re-smoothing. -/
def Step (d t : ThetaData N) : Prop := tbSmooth N ε c d ∧ ∃ θ s, t = Q.requot d θ s

/-- The step on smooth data. -/
def SStep (d t : {d : ThetaData N // tbSmooth N ε c d}) : Prop := Q.Step d.1 t.1

theorem reachIn_val : ∀ (m : ℕ) (d t : {d : ThetaData N // tbSmooth N ε c d}),
    ReachIn Q.SStep m d t → ReachIn Q.Step m d.1 t.1
  | 0, d, t, h => by
    change d = t at h
    subst h; rfl
  | m + 1, d, t, ⟨u, hu, h⟩ => ⟨u.1, hu, reachIn_val m u t h⟩

end ThetaQ

/-- **Theorem GLC for theta-Bohr data, conditional only on `ThetaQ`.** -/
theorem glc_theta (hN : 2 < N) (X : Finset (ZMod N)) {ε c ν η ξ : ℝ} (Q : ThetaQ N X ε c)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεν : ε ≤ ν / 2) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : c ^ 2 * (2 * Real.log (2 * (1 + ε) / ((1 - ε) * η))) ≤ ν / 2)
    (d₀ : ThetaData N) (hd₀ : tbSmooth N ε c d₀) (hξ0 : 0 < ξ)
    (hξ : ξ ≤ relRatio X d₀.wt) :
    ∃ m : ℕ, ∃ d : ThetaData N, ReachIn Q.Step m d₀ d ∧ tbSmooth N ε c d ∧
      ξ * (1 + glcKappa0 * η ^ 2) ^ m ≤ relRatio X d.wt ∧
      (m : ℝ) ≤ 2 * Real.log (1 / ξ) / (glcKappa0 * η ^ 2) ∧
      (∀ φ, η ≤ ‖relHat X d.wt φ‖ → η / 2 ≤ ‖nrmHat d.wt φ‖) ∧
      (∀ φ, η ≤ ‖relHat X d.wt φ‖ → 1 - ν ≤ (nrmHat (d.pf (pow_pos hc0 2)).wt φ).re) := by
  set κ := glcKappa0 * η ^ 2 with hκdef
  have hκ : 0 < κ := by have := glcKappa0_pos; positivity
  have hκ1 : κ ≤ 1 := by
    have h1 := glcKappa0_le_one
    have h2 : η ^ 2 ≤ 1 := by nlinarith
    calc κ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := by ring
  let P : {d : ThetaData N // tbSmooth N ε c d} → ℝ := fun d => relRatio X d.1.wt
  let bad : {d : ThetaData N // tbSmooth N ε c d} → Prop := fun d =>
    ∃ θ, η ≤ ‖relHat X d.1.wt θ‖ ∧ ‖nrmHat d.1.wt θ‖ < η / 2
  have hP1 : ∀ d, P d ≤ 1 := fun d =>
    relRatio_le_one X (fun x => (d.1.wt_pos x).le) d.1.sum_wt_pos
  have hstep : ∀ d, bad d → ∃ t, Q.SStep d t ∧ (1 + κ) * P d ≤ P t := by
    rintro ⟨d, hd⟩ ⟨θ, hμ, hν⟩
    obtain ⟨s, -, hs⟩ := glc_step hN d.wt (fun x => (d.wt_pos x).le) d.sum_wt_pos X θ hη hη1
      hμ hν
    refine ⟨⟨Q.requot d θ s, Q.smooth d θ s hd⟩, ⟨hd, θ, s, rfl⟩, ?_⟩
    have hb : (d.birth θ s).wt = fun x => d.wt x * tbFac N 1 (θ * x - s) :=
      funext fun x => d.wt_birth θ s x
    calc (1 + κ) * relRatio X d.wt ≤ relRatio X (d.birth θ s).wt := by rw [hb]; exact hs.le
      _ ≤ _ := Q.ratio d θ s hd
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ξ) (by linarith : (1 : ℝ) < 1 + κ)
  have hn' : 1 < (1 + κ) ^ n * ξ := by
    rw [div_lt_iff₀ hξ0] at hn; linarith
  obtain ⟨m, -, ⟨d, hd⟩, hR, hgood, hgain⟩ := exists_terminal_reachIn Q.SStep bad P hκ.le hP1
    hstep n ⟨d₀, hd₀⟩ ξ hξ0.le hξ hn'
  have hspec : ∀ φ, η ≤ ‖relHat X d.wt φ‖ → η / 2 ≤ ‖nrmHat d.wt φ‖ := by
    intro φ hφ
    by_contra hlt
    exact hgood ⟨φ, hφ, lt_of_not_ge hlt⟩
  refine ⟨m, d, Q.reachIn_val m _ _ hR, hd, hgain,
    (iter_count_le m hξ0 hκ hκ1 (hgain.trans (hP1 _))).2, hspec, fun φ hφ =>
    theta_final_radius d hd hε0 hε1 hεν hη hc0 hc1 hc φ (hspec φ hφ)⟩

/-! ### Theorem Q's output form: a non-negative mixture of smooth data -/

variable (N) in
/-- **Theorem Q as a mixture.** Every birth of a smooth datum is a finite non-negative
combination of smooth theta-Bohr data. -/
structure ThetaQMix (ε c : ℝ) where
  /-- index set of the decomposition -/
  J : ThetaData N → ZMod N → ZMod N → Type
  instJ : ∀ d θ s, Fintype (J d θ s)
  /-- components -/
  comp : (d : ThetaData N) → (θ s : ZMod N) → J d θ s → ThetaData N
  /-- coefficients -/
  coef : (d : ThetaData N) → (θ s : ZMod N) → J d θ s → ℝ
  coef_nonneg : ∀ d θ s j, 0 ≤ coef d θ s j
  comp_smooth : ∀ d θ s j, tbSmooth N ε c d → tbSmooth N ε c (comp d θ s j)
  decomp : ∀ d θ s, tbSmooth N ε c d → ∀ x,
    (d.birth θ s).wt x = ∑ j, coef d θ s j * (comp d θ s j).wt x

namespace ThetaQMix

variable {ε c : ℝ} (M : ThetaQMix N ε c)

attribute [instance] ThetaQMix.instJ

theorem exists_good (X : Finset (ZMod N)) (d : ThetaData N) (θ s : ZMod N)
    (hd : tbSmooth N ε c d) :
    ∃ j, relRatio X (d.birth θ s).wt ≤ relRatio X (M.comp d θ s j).wt := by
  obtain ⟨j, -, -, h⟩ := exists_relRatio_ge_of_mixture X (d.birth θ s).wt (M.coef d θ s)
    (fun j => (M.comp d θ s j).wt) (M.coef_nonneg d θ s) (fun j x => ((M.comp d θ s j).wt_pos x).le)
    (M.decomp d θ s hd) (d.birth θ s).sum_wt_pos
  exact ⟨j, h⟩

open Classical in
/-- The best component (any component if `d` is not smooth). -/
def pick (X : Finset (ZMod N)) (d : ThetaData N) (θ s : ZMod N) : ThetaData N :=
  if hd : tbSmooth N ε c d then M.comp d θ s (M.exists_good X d θ s hd).choose else d

/-- A mixture-form Theorem Q gives `ThetaQ`. -/
def toThetaQ (X : Finset (ZMod N)) : ThetaQ N X ε c where
  requot := M.pick X
  smooth d θ s hd := by
    unfold pick; rw [dif_pos hd]; exact M.comp_smooth d θ s _ hd
  ratio d θ s hd := by
    unfold pick; rw [dif_pos hd]; exact (M.exists_good X d θ s hd).choose_spec

end ThetaQMix

/-! ### Countable mixtures -/

/-- **Mixture lemma, countable form.** If `f = Σ'_j p_j f_j` pointwise with `p_j, f_j ≥ 0` and
`Σ f > 0`, some component has `p_j > 0`, `Σ f_j > 0` and relative mass on `X` at least that
of `f`. -/
theorem exists_relRatio_ge_of_tsum_mixture {J : Type*} (X : Finset (ZMod N))
    (f : ZMod N → ℝ) (p : J → ℝ) (fj : J → ZMod N → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hfj : ∀ j x, 0 ≤ fj j x) (hs : ∀ x, Summable fun j => p j * fj j x)
    (hdec : ∀ x, f x = ∑' j, p j * fj j x) (hZ : 0 < ∑ x, f x) :
    ∃ j, 0 < p j ∧ 0 < ∑ x, fj j x ∧ relRatio X f ≤ relRatio X (fj j) := by
  set r := relRatio X f with hr
  set A : J → ℝ := fun j => p j * ∑ x ∈ X, fj j x
  set B : J → ℝ := fun j => p j * ∑ x, fj j x
  have hsum : ∀ T : Finset (ZMod N), Summable (fun j => p j * ∑ x ∈ T, fj j x) ∧
      ∑ x ∈ T, f x = ∑' j, p j * ∑ x ∈ T, fj j x := by
    intro T
    have hs' : ∀ x ∈ T, Summable fun j => p j * fj j x := fun x _ => hs x
    refine ⟨(summable_sum hs').congr fun j => by rw [Finset.mul_sum], ?_⟩
    simp_rw [hdec]
    rw [← Summable.tsum_finsetSum hs']
    congr 1; funext j; rw [Finset.mul_sum]
  obtain ⟨hA, eA⟩ := hsum X
  obtain ⟨hB, eB⟩ := hsum univ
  have hB0 : ∀ j, 0 ≤ B j := fun j => mul_nonneg (hp j) (sum_nonneg fun x _ => hfj j x)
  have hAB : ∀ j, A j ≤ B j := fun j => mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun x _ _ => hfj j x)) (hp j)
  have hBpos : ∃ j, 0 < B j := by
    by_contra h
    push Not at h
    have : ∑' j, B j = 0 := by
      rw [tsum_congr fun j => le_antisymm (h j) (hB0 j)]; simp
    rw [← eB] at this; linarith
  by_contra hcon
  push Not at hcon
  have hlt : ∀ j, A j ≤ r * B j := by
    intro j
    rcases (hB0 j).lt_or_eq with hb | hb
    · have hpj : 0 < p j := by
        rcases (hp j).lt_or_eq with h | h
        · exact h
        · simp [B, ← h] at hb
      have hsj : 0 < ∑ x, fj j x := by
        by_contra h; push Not at h
        have : B j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp j) h
        linarith
      have h1 := hcon j hpj hsj
      unfold relRatio at h1
      rw [div_lt_iff₀ hsj] at h1
      have : A j = p j * ∑ x ∈ X, fj j x := rfl
      nlinarith
    · have : A j ≤ 0 := hb ▸ hAB j
      have hA0 : 0 ≤ A j := mul_nonneg (hp j) (sum_nonneg fun x _ => hfj j x)
      rw [← hb]; linarith
  obtain ⟨j₀, hj₀⟩ := hBpos
  have hstrict : A j₀ < r * B j₀ := by
    have hpj : 0 < p j₀ := by
      rcases (hp j₀).lt_or_eq with h | h
      · exact h
      · simp [B, ← h] at hj₀
    have hsj : 0 < ∑ x, fj j₀ x := by
      by_contra h; push Not at h
      have : B j₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp j₀) h
      linarith
    have h1 := hcon j₀ hpj hsj
    unfold relRatio at h1
    rw [div_lt_iff₀ hsj] at h1
    have : A j₀ = p j₀ * ∑ x ∈ X, fj j₀ x := rfl
    nlinarith
  have := Summable.tsum_lt_tsum (f := A) (g := fun j => r * B j) hlt hstrict hA (hB.mul_left r)
  rw [tsum_mul_left, ← eA, ← eB] at this
  have hrr : r * ∑ x, f x = ∑ x ∈ X, f x := by
    rw [hr, relRatio, div_mul_cancel₀ _ hZ.ne']
  linarith

/-! ### The real-variable theta and the rank-one quotient identity -/

/-- The real-variable theta `G_w(t) = w^{-1/2} Σ_n e^{-π(n-t)²/w}` (period `1` in `t`). -/
def tbG (w t : ℝ) : ℝ := (√w)⁻¹ * ∑' n : ℤ, Real.exp (-(π / w * ((n : ℝ) - t) ^ 2))

theorem tbG_pos {w : ℝ} (hw : 0 < w) (t : ℝ) : 0 < tbG w t :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hw))
    ((summable_shifted_gauss hw t).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _))

/-- The finite factor `g_w` is the real theta at `t = y.val / N`. -/
theorem tbFac_eq_tbG {w : ℝ} (hw : 0 < w) (y : ZMod N) :
    tbFac N w y = tbG w ((y.val : ℝ) / N) := by
  rw [tbFac, tbFacC_poisson hw, Complex.ofReal_re, tbG, Real.sqrt_eq_rpow]

/-- Completing the square for two Gaussians. -/
theorem gauss_mul_gauss {w₁ w₂ : ℝ} (h₁ : 0 < w₁) (h₂ : 0 < w₂) (t u₁ u₂ : ℝ) :
    Real.exp (-(π / w₁ * (u₁ - t) ^ 2)) * Real.exp (-(π / w₂ * (u₂ - t) ^ 2)) =
      Real.exp (-(π / (w₁ + w₂) * (u₁ - u₂) ^ 2)) *
        Real.exp (-(π / (w₁ * w₂ / (w₁ + w₂)) *
          ((w₂ * u₁ + w₁ * u₂) / (w₁ + w₂) - t) ^ 2)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- **Rank-one quotient identity.** Two theta factors at the same frequency merge into a
countable non-negative mixture of one factor at width `w' = w₁w₂/(w₁+w₂)`:
`G_{w₁}(t-a₁) G_{w₂}(t-a₂) = Σ_m (w₁+w₂)^{-1/2} e^{-π(a₁-a₂-m)²/(w₁+w₂)} G_{w'}(t - b_m)`,
`b_m = (w₂a₁ + w₁(a₂+m))/(w₁+w₂)`. -/
theorem tbG_mul_tbG {w₁ w₂ : ℝ} (h₁ : 0 < w₁) (h₂ : 0 < w₂) (t a₁ a₂ : ℝ) :
    tbG w₁ (t - a₁) * tbG w₂ (t - a₂) =
      ∑' m : ℤ, (√(w₁ + w₂))⁻¹ * Real.exp (-(π / (w₁ + w₂) * (a₁ - a₂ - m) ^ 2)) *
        tbG (w₁ * w₂ / (w₁ + w₂)) (t - (w₂ * a₁ + w₁ * (a₂ + m)) / (w₁ + w₂)) := by
  have h12 : 0 < w₁ + w₂ := by linarith
  have hw' : 0 < w₁ * w₂ / (w₁ + w₂) := by positivity
  set f₁ : ℤ → ℝ := fun n => Real.exp (-(π / w₁ * ((n : ℝ) - (t - a₁)) ^ 2))
  set f₂ : ℤ → ℝ := fun n => Real.exp (-(π / w₂ * ((n : ℝ) - (t - a₂)) ^ 2))
  have hs₁ : Summable f₁ := summable_shifted_gauss h₁ _
  have hs₂ : Summable f₂ := summable_shifted_gauss h₂ _
  have hprod : (∑' n, f₁ n) * (∑' n, f₂ n) = ∑' z : ℤ × ℤ, f₁ z.1 * f₂ z.2 :=
    tsum_mul_tsum_of_summable_norm (hs₁.norm) (hs₂.norm)
  have hsp : Summable (fun z : ℤ × ℤ => f₁ z.1 * f₂ z.2) :=
    hs₁.mul_of_nonneg hs₂ (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun z => (z.2, z.2 + z.1)
      invFun := fun z => (z.2 - z.1, z.1)
      left_inv := fun z => by ext <;> simp
      right_inv := fun z => by ext <;> simp }
  have hre : ∑' z : ℤ × ℤ, f₁ z.1 * f₂ z.2 = ∑' z : ℤ × ℤ, f₁ (e z).1 * f₂ (e z).2 :=
    (e.tsum_eq (fun z => f₁ z.1 * f₂ z.2)).symm
  have hse : Summable (fun z : ℤ × ℤ => f₁ (e z).1 * f₂ (e z).2) :=
    (e.summable_iff (f := fun z : ℤ × ℤ => f₁ z.1 * f₂ z.2)).mpr hsp
  have hiter := hse.tsum_prod
  -- pointwise identity for fixed `m` and `n`
  have hpt : ∀ m n : ℤ, f₁ (e (m, n)).1 * f₂ (e (m, n)).2 =
      Real.exp (-(π / (w₁ + w₂) * (a₁ - a₂ - m) ^ 2)) *
        Real.exp (-(π / (w₁ * w₂ / (w₁ + w₂)) * ((n : ℝ) -
          (t - (w₂ * a₁ + w₁ * (a₂ + m)) / (w₁ + w₂))) ^ 2)) := by
    intro m n
    change f₁ n * f₂ (n + m) = _
    simp only [f₁, f₂]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hsq : √(w₁ * w₂ / (w₁ + w₂)) = √w₁ * √w₂ / √(w₁ + w₂) := by
    rw [Real.sqrt_div' _ h12.le, Real.sqrt_mul h₁.le]
  have hsq1 := Real.sqrt_pos.mpr h₁
  have hsq2 := Real.sqrt_pos.mpr h₂
  have hsq12 := Real.sqrt_pos.mpr h12
  calc tbG w₁ (t - a₁) * tbG w₂ (t - a₂)
      = (√w₁)⁻¹ * (√w₂)⁻¹ * ((∑' n, f₁ n) * (∑' n, f₂ n)) := by
        simp only [tbG, f₁, f₂]; ring
    _ = (√w₁)⁻¹ * (√w₂)⁻¹ * ∑' m : ℤ, ∑' n : ℤ, f₁ (e (m, n)).1 * f₂ (e (m, n)).2 := by
        rw [hprod, hre, hiter]
    _ = ∑' m : ℤ, (√(w₁ + w₂))⁻¹ * Real.exp (-(π / (w₁ + w₂) * (a₁ - a₂ - m) ^ 2)) *
        tbG (w₁ * w₂ / (w₁ + w₂)) (t - (w₂ * a₁ + w₁ * (a₂ + m)) / (w₁ + w₂)) := by
        rw [← tsum_mul_left]
        congr 1; funext m
        simp_rw [hpt m]
        rw [tsum_mul_left, tbG, hsq]
        field_simp

end

end Erdos142Lean.CapSet.BigJump
