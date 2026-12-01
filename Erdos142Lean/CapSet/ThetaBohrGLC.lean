/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Erdos142Lean.CapSet.FourierIncrement
import Erdos142Lean.CapSet.AmbientPeriods

/-!
# Theta-Bohr data on `ZMod N` and the assembled GLC statement (`docs/BIGJUMP_GENERAL.md` §26)

Part A (unconditional): the one-dimensional theta-Bohr factor
`g_w(y) = Σ_{m ∈ ℤ} e^{-π w m²} e(m y / N)` on `ZMod N`, its residue-class Fourier coefficients
`Ψ_w(ζ) = Σ_{m ≡ ζ} e^{-π w m²}`, the Fourier identity used by `exists_phase_increment_zmod`,
the bounds `0 ≤ Ψ`, `Ψ(±1) ≥ e^{-π w}`, `Ψ(0) < θ(w)`, `g_w ≤ θ(w)`, and `0 < g_w` (via the
one-dimensional Poisson summation formula `Complex.tsum_exp_neg_quadratic`). Phase-shifted data
with frequencies, per-frequency widths and phases, and the birth identity.

Part B: the assembled statement `glc_assembled`, conditional only on the fields of
`GLCSystem` (Theorem Q re-smoothing with the mixture step) and `GLCSpectral` (the lattice
Poisson representation of a smooth datum).
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset Real

noncomputable section

/-! ### Part A: the one-dimensional theta-Bohr factor -/

/-- The Gaussian weight `e^{-π w m²}`. -/
def tbGw (w : ℝ) (m : ℤ) : ℝ := Real.exp (-(π * w * (m : ℝ) ^ 2))

theorem tbGw_pos (w : ℝ) (m : ℤ) : 0 < tbGw w m := Real.exp_pos _

theorem tbGw_neg (w : ℝ) (m : ℤ) : tbGw w (-m) = tbGw w m := by
  simp [tbGw]

theorem summable_tbGw {w : ℝ} (hw : 0 < w) : Summable (tbGw w) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0 hw 0
  refine h.congr fun n => ?_
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero, tbGw]
  ring_nf

/-- The one-dimensional theta value `θ(w) = Σ_m e^{-π w m²}`. -/
def tbTheta (w : ℝ) : ℝ := ∑' m : ℤ, tbGw w m

theorem one_le_tbTheta {w : ℝ} (hw : 0 < w) : 1 ≤ tbTheta w := by
  have h := (summable_tbGw hw).le_tsum 0 (fun j _ => (tbGw_pos w j).le)
  simpa [tbGw, tbTheta] using h

variable (N : ℕ) [NeZero N]

/-- Residue-class Gaussian mass `Ψ_w(ζ) = Σ_{m ≡ ζ (mod N)} e^{-π w m²}`. -/
def tbPsi (w : ℝ) (ζ : ZMod N) : ℝ := ∑' m : ℤ, if (m : ZMod N) = ζ then tbGw w m else 0

variable {N}

omit [NeZero N] in
theorem summable_tbPsi_term {w : ℝ} (hw : 0 < w) (ζ : ZMod N) :
    Summable (fun m : ℤ => if (m : ZMod N) = ζ then tbGw w m else 0) :=
  Summable.of_nonneg_of_le (fun m => by split_ifs <;> simp [(tbGw_pos w m).le])
    (fun m => by split_ifs <;> simp [(tbGw_pos w m).le]) (summable_tbGw hw)

omit [NeZero N] in
theorem tbPsi_nonneg (w : ℝ) (ζ : ZMod N) : 0 ≤ tbPsi N w ζ :=
  tsum_nonneg fun m => by split_ifs <;> simp [(tbGw_pos w m).le]

omit [NeZero N] in
theorem le_tbPsi {w : ℝ} (hw : 0 < w) (m : ℤ) : tbGw w m ≤ tbPsi N w (m : ZMod N) := by
  have h := (summable_tbPsi_term (N := N) hw (m : ZMod N)).le_tsum m
    (fun j _ => by split_ifs <;> simp [(tbGw_pos w j).le])
  simpa [tbPsi] using h

omit [NeZero N] in
theorem exp_le_tbPsi_one {w : ℝ} (hw : 0 < w) : Real.exp (-(π * w)) ≤ tbPsi N w 1 := by
  have h := le_tbPsi (N := N) hw 1
  simpa [tbGw] using h

omit [NeZero N] in
theorem exp_le_tbPsi_neg_one {w : ℝ} (hw : 0 < w) : Real.exp (-(π * w)) ≤ tbPsi N w (-1) := by
  have h := le_tbPsi (N := N) hw (-1)
  simpa [tbGw] using h

omit [NeZero N] in
theorem tbPsi_neg {w : ℝ} (ζ : ZMod N) : tbPsi N w (-ζ) = tbPsi N w ζ := by
  unfold tbPsi
  rw [← (Equiv.neg ℤ).tsum_eq]
  congr 1; funext m
  simp only [Equiv.neg_apply, Int.cast_neg, neg_inj, tbGw_neg]

/-- Regrouping a summable series over `ℤ` by residues mod `N`. -/
theorem sum_tsum_residue {w : ℝ} (hw : 0 < w) (f : ZMod N → ℂ) :
    ∑ ζ : ZMod N, (tbPsi N w ζ : ℂ) * f ζ = ∑' m : ℤ, (tbGw w m : ℂ) * f (m : ZMod N) := by
  have hs : ∀ ζ ∈ (univ : Finset (ZMod N)), Summable
      (fun m : ℤ => (((if (m : ZMod N) = ζ then tbGw w m else 0 : ℝ)) : ℂ) * f ζ) :=
    fun ζ _ => (Complex.summable_ofReal.mpr (summable_tbPsi_term hw ζ)).mul_right _
  have h1 : ∀ ζ : ZMod N, (tbPsi N w ζ : ℂ) * f ζ =
      ∑' m : ℤ, (((if (m : ZMod N) = ζ then tbGw w m else 0 : ℝ)) : ℂ) * f ζ := by
    intro ζ
    rw [Summable.tsum_mul_right _ (Complex.summable_ofReal.mpr (summable_tbPsi_term hw ζ)), tbPsi,
      Complex.ofReal_tsum]
  simp_rw [h1]
  rw [← Summable.tsum_finsetSum hs]
  congr 1; funext m
  simp [apply_ite]

theorem sum_tbPsi {w : ℝ} (hw : 0 < w) : ∑ ζ : ZMod N, tbPsi N w ζ = tbTheta w := by
  have h := sum_tsum_residue (N := N) hw (fun _ => 1)
  simp only [mul_one] at h
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_sum] at h
  exact_mod_cast h

theorem tbPsi_zero_lt (hN : 2 ≤ N) {w : ℝ} (hw : 0 < w) : tbPsi N w 0 < tbTheta w := by
  have h01 : (0 : ZMod N) ≠ 1 := by
    have : Fact (1 < N) := ⟨by omega⟩
    exact zero_ne_one
  have hsub : ({0, 1} : Finset (ZMod N)) ⊆ univ := subset_univ _
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ζ _ _ => tbPsi_nonneg (N := N) w ζ)
  rw [Finset.sum_pair h01, sum_tbPsi hw] at h
  have h1 := exp_le_tbPsi_one (N := N) hw
  have := Real.exp_pos (-(π * w))
  linarith

variable (N) in
/-- Complex form of the theta-Bohr factor: `Σ_ζ Ψ_w(ζ) e(ζ y / N)`. -/
def tbFacC (w : ℝ) (y : ZMod N) : ℂ := ∑ ζ : ZMod N, (tbPsi N w ζ : ℂ) * ZMod.stdAddChar (ζ * y)

variable (N) in
/-- The one-dimensional theta-Bohr factor `g_w(y) = Σ_{m ∈ ℤ} e^{-π w m²} e(m y / N)`. -/
def tbFac (w : ℝ) (y : ZMod N) : ℝ := (tbFacC N w y).re

theorem stdAddChar_intCast_mul (m : ℤ) (y : ZMod N) :
    ZMod.stdAddChar ((m : ZMod N) * y) =
      Complex.exp (2 * π * Complex.I * (m * (y.val : ℝ) / N : ℝ)) := by
  have hy : (m : ZMod N) * y = ((m * (y.val : ℤ) : ℤ) : ZMod N) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hy, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

theorem tbFacC_eq_tsum {w : ℝ} (hw : 0 < w) (y : ZMod N) :
    tbFacC N w y = ∑' m : ℤ, Complex.exp (-π * (w : ℂ) * (m : ℂ) ^ 2 +
      2 * π * (Complex.I * ((y.val : ℝ) / N : ℝ)) * m) := by
  rw [tbFacC, sum_tsum_residue hw (fun ζ => ZMod.stdAddChar (ζ * y))]
  congr 1; funext m
  rw [stdAddChar_intCast_mul, tbGw, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem summable_shifted_gauss {w : ℝ} (hw : 0 < w) (t : ℝ) :
    Summable (fun n : ℤ => Real.exp (-(π / w * ((n : ℝ) - t) ^ 2))) := by
  have h := ((summable_jacobiTheta₂_term_iff (-(Complex.I * (t / w : ℝ)))
    (Complex.I * (1 / w : ℝ))).mpr (by simp [hw])).norm
  refine (h.mul_left (Real.exp (-(π * t ^ 2 / w)))).congr fun n => ?_
  rw [norm_jacobiTheta₂_term, ← Real.exp_add]
  congr 1
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_im]
  field_simp
  ring

/-- One-dimensional Poisson summation for the theta-Bohr factor. -/
theorem tbFacC_poisson {w : ℝ} (hw : 0 < w) (y : ZMod N) :
    tbFacC N w y = (((w ^ (1 / 2 : ℝ))⁻¹ *
      ∑' n : ℤ, Real.exp (-(π / w * ((n : ℝ) - (y.val : ℝ) / N) ^ 2)) : ℝ) : ℂ) := by
  rw [tbFacC_eq_tsum hw, Complex.tsum_exp_neg_quadratic (by simpa using hw)]
  rw [Complex.ofReal_mul, Complex.ofReal_tsum, Complex.ofReal_inv,
    Complex.ofReal_cpow hw.le, one_div]
  congr 1
  · push_cast; ring_nf
  · congr 1; funext n
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    have h4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
    ring_nf
    rw [h4, Complex.I_sq]
    ring

theorem ofReal_tbFac {w : ℝ} (hw : 0 < w) (y : ZMod N) :
    (tbFac N w y : ℂ) = tbFacC N w y := by
  rw [tbFac, tbFacC_poisson hw, Complex.ofReal_re]

/-- The Fourier identity in the form used by `exists_phase_increment_zmod`. -/
theorem tbFac_fourier {w : ℝ} (hw : 0 < w) (y : ZMod N) :
    (tbFac N w y : ℂ) = ∑ ζ : ZMod N, (tbPsi N w ζ : ℂ) * ZMod.stdAddChar (ζ * y) :=
  ofReal_tbFac hw y

/-- Positivity of the theta-Bohr factor (from Poisson summation). -/
theorem tbFac_pos {w : ℝ} (hw : 0 < w) (y : ZMod N) : 0 < tbFac N w y := by
  rw [tbFac, tbFacC_poisson hw, Complex.ofReal_re]
  refine mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos hw _)) ?_
  exact (summable_shifted_gauss hw _).tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)

theorem tbFac_le {w : ℝ} (hw : 0 < w) (y : ZMod N) : tbFac N w y ≤ tbTheta w := by
  rw [← sum_tbPsi (N := N) hw]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (tbPsi_nonneg w ζ)]

/-! ### Phase-shifted theta-Bohr data (diagonal widths, `S = 0`) -/

variable (N) in
/-- Phase-shifted theta-Bohr data on `ZMod N`: frequencies `γᵢ`, per-frequency widths `wᵢ > 0`
(weight `e^{-π wᵢ m²}`) and phases `aᵢ`. The weight is
`x ↦ ∏ᵢ g_{wᵢ}(γᵢ x - aᵢ) = Σ_{k ∈ ℤⁿ} e^{-π Σ wᵢ kᵢ²} e(k·(γx - a)/N)`. -/
structure ThetaData where
  /-- number of frequencies -/
  n : ℕ
  /-- frequencies -/
  γ : Fin n → ZMod N
  /-- per-frequency widths -/
  w : Fin n → ℝ
  /-- phases -/
  a : Fin n → ZMod N
  w_pos : ∀ i, 0 < w i

namespace ThetaData

/-- The (unnormalised) phase-shifted theta-Bohr weight. -/
def wt (d : ThetaData N) (x : ZMod N) : ℝ := ∏ i, tbFac N (d.w i) (d.γ i * x - d.a i)

theorem wt_pos (d : ThetaData N) (x : ZMod N) : 0 < d.wt x :=
  prod_pos fun i _ => tbFac_pos (d.w_pos i) _

theorem sum_wt_pos (d : ThetaData N) : 0 < ∑ x, d.wt x :=
  sum_pos (fun x _ => d.wt_pos x) univ_nonempty

/-- Birth of a new frequency `θ` at width `1` and phase `s`; the old block is unchanged. -/
def birth (d : ThetaData N) (θ s : ZMod N) : ThetaData N where
  n := d.n + 1
  γ := Fin.snoc d.γ θ
  w := Fin.snoc d.w 1
  a := Fin.snoc d.a s
  w_pos := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa using d.w_pos j

theorem wt_birth (d : ThetaData N) (θ s x : ZMod N) :
    (d.birth θ s).wt x = d.wt x * tbFac N 1 (θ * x - s) := by
  unfold wt birth
  rw [Fin.prod_univ_castSucc]
  simp

end ThetaData

/-! ### Part B: the assembled GLC statement -/

/-- Normalised Fourier coefficient `ν̂(θ) = Σ_x ν(x) e(θx/N)` of `ν = f / Σ f`. -/
def nrmHat (f : ZMod N → ℝ) (θ : ZMod N) : ℂ :=
  (∑ x, (f x : ℂ) * ZMod.stdAddChar (θ * x)) / ((∑ x, f x : ℝ) : ℂ)

/-- Fourier coefficient of the relative measure `μ' = 1_X f / Σ_X f`. -/
def relHat (X : Finset (ZMod N)) (f : ZMod N → ℝ) (θ : ZMod N) : ℂ :=
  (∑ x ∈ X, (f x : ℂ) * ZMod.stdAddChar (θ * x)) / ((∑ x ∈ X, f x : ℝ) : ℂ)

/-- The relative mass `ν(X) = Σ_X f / Σ f`. -/
def relRatio (X : Finset (ZMod N)) (f : ZMod N → ℝ) : ℝ := (∑ x ∈ X, f x) / ∑ x, f x

/-- The increment constant `κ₀ = e^{-2π} / (4 θ₁²)`, `θ₁ = Σ_m e^{-π m²}`. -/
def glcKappa0 : ℝ := Real.exp (-(2 * π)) / (4 * tbTheta 1 ^ 2)

theorem glcKappa0_pos : 0 < glcKappa0 := by
  unfold glcKappa0
  have := one_le_tbTheta (w := 1) one_pos
  positivity

theorem glcKappa0_le_one : glcKappa0 ≤ 1 := by
  unfold glcKappa0
  have h1 := one_le_tbTheta (w := 1) one_pos
  have h2 : Real.exp (-(2 * π)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [pi_pos])
  rw [div_le_one (by positivity)]
  nlinarith

theorem relRatio_le_one (X : Finset (ZMod N)) {f : ZMod N → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hZ : 0 < ∑ x, f x) : relRatio X f ≤ 1 := by
  unfold relRatio
  rw [div_le_one hZ]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun x _ _ => hf x)

/-- The centred character sum of `ν = f / Σ f` relative to `X` equals `ξ (μ̂' - ν̂)`. -/
theorem centred_sum_eq (X : Finset (ZMod N)) (f : ZMod N → ℝ) (θ : ZMod N)
    (hZ : (∑ x, f x) ≠ 0) (hZX : (∑ x ∈ X, f x) ≠ 0) :
    ∑ x, ((((if x ∈ X then 1 else 0) - relRatio X f) * (f x / ∑ y, f y) : ℝ) : ℂ) *
        ZMod.stdAddChar (θ * x) =
      (relRatio X f : ℂ) * (relHat X f θ - nrmHat f θ) := by
  have hZc : ((∑ x, f x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hZ
  have hZXc : ((∑ x ∈ X, f x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hZX
  have hterm : ∀ x, ((((if x ∈ X then 1 else 0) - relRatio X f) * (f x / ∑ y, f y) : ℝ) : ℂ) *
      ZMod.stdAddChar (θ * x) =
      (if x ∈ X then (f x : ℂ) * ZMod.stdAddChar (θ * x) else 0) / ((∑ y, f y : ℝ) : ℂ) -
        (relRatio X f : ℂ) * ((f x : ℂ) * ZMod.stdAddChar (θ * x)) / ((∑ y, f y : ℝ) : ℂ) := by
    intro x
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  unfold relHat nrmHat relRatio
  rw [Complex.ofReal_div]
  field_simp

/-- **One refinement step (§17.2(a)).** If `|μ̂'(θ)| ≥ η` and `|ν̂(θ)| < η/2`, a birth at
frequency `θ`, width `1` and a suitable phase `s` raises the relative mass by `1 + κ₀η²`. -/
theorem glc_step (hN : 2 < N) (f : ZMod N → ℝ) (hf : ∀ x, 0 ≤ f x) (hZ : 0 < ∑ x, f x)
    (X : Finset (ZMod N)) (θ : ZMod N) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hμ : η ≤ ‖relHat X f θ‖) (hν : ‖nrmHat f θ‖ < η / 2) :
    ∃ s, 0 < ∑ x, f x * tbFac N 1 (θ * x - s) ∧
      (1 + glcKappa0 * η ^ 2) * relRatio X f <
        relRatio X (fun x => f x * tbFac N 1 (θ * x - s)) := by
  set Z := ∑ x, f x with hZdef
  set ZX := ∑ x ∈ X, f x with hZXdef
  have hZX0 : 0 ≤ ZX := sum_nonneg fun x _ => hf x
  have hZX : 0 < ZX := by
    rcases hZX0.lt_or_eq with h | h
    · exact h
    · exfalso
      have : relHat X f θ = 0 := by simp [relHat, ← hZXdef, ← h]
      rw [this, norm_zero] at hμ; linarith
  set ξ := relRatio X f with hξdef
  have hξ0 : 0 < ξ := div_pos hZX hZ
  set κ := glcKappa0 * η ^ 2 with hκdef
  have hκ0 : 0 ≤ κ := by have := glcKappa0_pos; positivity
  have hκ1 : κ ≤ 1 := by
    have h1 := glcKappa0_le_one
    have h2 : η ^ 2 ≤ 1 := by nlinarith
    calc κ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := by ring
  have hθ1 := one_le_tbTheta (w := 1) one_pos
  -- the key Fourier inequality
  have hE := centred_sum_eq X f θ hZ.ne' hZX.ne'
  have hD : η / 2 < ‖relHat X f θ - nrmHat f θ‖ := by
    have := norm_sub_norm_le (relHat X f θ) (nrmHat f θ); linarith
  have hnormE : ‖∑ x, ((((if x ∈ X then 1 else 0) - ξ) * (f x / Z) : ℝ) : ℂ) *
      ZMod.stdAddChar (θ * x)‖ = ξ * ‖relHat X f θ - nrmHat f θ‖ := by
    rw [hE, norm_mul, Complex.norm_real, Real.norm_of_nonneg hξ0.le]
  have hPsi0 : tbPsi N 1 0 ≤ tbTheta 1 := (tbPsi_zero_lt (by omega) one_pos).le
  have hexp : Real.exp (-(π * 1)) ^ 2 = Real.exp (-(2 * π)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hkey : ξ ^ 2 * tbTheta 1 * κ * tbPsi N 1 0 < Real.exp (-(π * 1)) ^ 2 *
      ‖∑ x, ((((if x ∈ X then 1 else 0) - ξ) * (f x / Z) : ℝ) : ℂ) *
        ZMod.stdAddChar (θ * x)‖ ^ 2 := by
    rw [hnormE, hexp]
    set D := ‖relHat X f θ - nrmHat f θ‖
    have hK : tbTheta 1 * glcKappa0 * tbTheta 1 = Real.exp (-(2 * π)) / 4 := by
      unfold glcKappa0; field_simp
    have he := Real.exp_pos (-(2 * π))
    have h1 : ξ ^ 2 * tbTheta 1 * κ * tbPsi N 1 0 ≤ ξ ^ 2 * η ^ 2 * (Real.exp (-(2 * π)) / 4) := by
      rw [← hK, hκdef]
      have : 0 ≤ ξ ^ 2 * tbTheta 1 * glcKappa0 * η ^ 2 := by
        have := glcKappa0_pos; positivity
      calc ξ ^ 2 * tbTheta 1 * (glcKappa0 * η ^ 2) * tbPsi N 1 0
          = (ξ ^ 2 * tbTheta 1 * glcKappa0 * η ^ 2) * tbPsi N 1 0 := by ring
        _ ≤ (ξ ^ 2 * tbTheta 1 * glcKappa0 * η ^ 2) * tbTheta 1 :=
          mul_le_mul_of_nonneg_left hPsi0 this
        _ = ξ ^ 2 * η ^ 2 * (tbTheta 1 * glcKappa0 * tbTheta 1) := by ring
    have h2 : η ^ 2 / 4 < D ^ 2 := by nlinarith
    have h3 : ξ ^ 2 * η ^ 2 * (Real.exp (-(2 * π)) / 4) <
        Real.exp (-(2 * π)) * (ξ * D) ^ 2 := by
      have hξ2 : 0 < ξ ^ 2 := by positivity
      nlinarith [mul_lt_mul_of_pos_left h2 (mul_pos hξ2 he)]
    linarith
  obtain ⟨s, hs0, hs⟩ := exists_phase_increment_zmod hN (fun x => f x / Z) (tbFac N 1)
    (tbPsi N 1) X θ (M := tbTheta 1) (w := Real.exp (-(π * 1))) (κ := κ)
    (fun x => div_nonneg (hf x) hZ.le) (by rw [← Finset.sum_div, div_self hZ.ne'])
    (by rw [← Finset.sum_div]; rfl) hξ0 (fun y => tbFac_fourier one_pos y)
    (fun y => (tbFac_pos one_pos y).le) (fun y => tbFac_le one_pos y) (Real.exp_pos _).le
    (exp_le_tbPsi_one one_pos) (exp_le_tbPsi_neg_one one_pos) hκ0 hκ1 hkey
  have hA : ∀ T : Finset (ZMod N), ∑ x ∈ T, f x / Z * tbFac N 1 (θ * x - s) =
      (∑ x ∈ T, f x * tbFac N 1 (θ * x - s)) / Z := by
    intro T; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_; ring
  rw [hA, hA] at hs
  rw [hA] at hs0
  have hB : 0 < ∑ x, f x * tbFac N 1 (θ * x - s) := by
    have := (div_pos_iff_of_pos_right hZ).mp hs0; exact this
  refine ⟨s, hB, ?_⟩
  unfold relRatio
  rw [lt_div_iff₀ hB]
  have := (div_lt_div_iff_of_pos_right hZ).mp (by
    calc ξ * (1 + κ) * (∑ x, f x * tbFac N 1 (θ * x - s)) / Z
        = ξ * (1 + κ) * ((∑ x, f x * tbFac N 1 (θ * x - s)) / Z) := by ring
      _ < _ := hs)
  simp only
  linarith

variable (N) in
/-- **Inputs of Theorem GLC.** A family of data (`D`) with non-negative weights, a birth
operation whose weight identity is the theta-Bohr factor at width `1`, and a re-smoothing map.

Named hypotheses (not proved here; see `docs/BIGJUMP_GENERAL.md` §26):
* `requot_smooth`: Theorem Q (§12) at threshold `T` returns a smooth datum;
* `ratio_requot`: the quotient mixture lemma (§17.2(b), `exists_ratio_ge_of_le`) picks a
  component whose relative mass on `X` is at least the old one.
For `ThetaData` the weight, positivity and birth fields are discharged (`ThetaData.toGLCSystem`). -/
structure GLCSystem (X : Finset (ZMod N)) where
  /-- data -/
  D : Type
  /-- unnormalised weight of a datum -/
  wt : D → ZMod N → ℝ
  wt_nonneg : ∀ d x, 0 ≤ wt d x
  wt_sum_pos : ∀ d, 0 < ∑ x, wt d x
  /-- birth of a frequency `θ` at width `1` and phase `s` -/
  birth : D → ZMod N → ZMod N → D
  wt_birth : ∀ d θ s x, wt (birth d θ s) x = wt d x * tbFac N 1 (θ * x - s)
  /-- smoothness predicate (`ε`-smooth at `W`, `W/2` and `c²W`) -/
  Smooth : D → Prop
  /-- Theorem Q re-smoothing followed by the mixture choice -/
  requot : D → D
  requot_smooth : ∀ d, Smooth (requot d)
  ratio_requot : ∀ d, relRatio X (wt d) ≤ relRatio X (wt (requot d))

namespace GLCSystem

variable {X : Finset (ZMod N)} (S : GLCSystem N X)

/-- One GLC step: a birth followed by re-smoothing. -/
def Step (d t : S.D) : Prop := ∃ θ s, t = S.requot (S.birth d θ s)

/-- The refinable predicate: some `θ` is in the `η`-large spectrum of `μ'` but has
`|ν̂(θ)| < η/2`. -/
def Bad (η : ℝ) (d : S.D) : Prop :=
  ∃ θ, η ≤ ‖relHat X (S.wt d) θ‖ ∧ ‖nrmHat (S.wt d) θ‖ < η / 2

theorem reachIn_smooth : ∀ (m : ℕ) (d t : S.D), S.Smooth d → ReachIn S.Step m d t → S.Smooth t
  | 0, d, t, hd, h => by rw [← show d = t from h]; exact hd
  | m + 1, d, t, _, ⟨u, ⟨θ, s, hu⟩, h⟩ => by
    refine reachIn_smooth m u t ?_ h
    rw [hu]; exact S.requot_smooth _

theorem step_gain (hN : 2 < N) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (d : S.D) (hd : S.Bad η d) :
    ∃ t, S.Step d t ∧
      (1 + glcKappa0 * η ^ 2) * relRatio X (S.wt d) ≤ relRatio X (S.wt t) := by
  obtain ⟨θ, hμ, hν⟩ := hd
  obtain ⟨s, -, hs⟩ := glc_step hN (S.wt d) (S.wt_nonneg d) (S.wt_sum_pos d) X θ hη hη1 hμ hν
  refine ⟨S.requot (S.birth d θ s), ⟨θ, s, rfl⟩, ?_⟩
  have hb : S.wt (S.birth d θ s) = fun x => S.wt d x * tbFac N 1 (θ * x - s) :=
    funext fun x => S.wt_birth d θ s x
  calc (1 + glcKappa0 * η ^ 2) * relRatio X (S.wt d)
      ≤ relRatio X (S.wt (S.birth d θ s)) := by rw [hb]; exact hs.le
    _ ≤ _ := S.ratio_requot _

/-- **Theorem GLC, iteration part (§17.1 items 1–3).** Starting from `d₀` with `ν₀(X) ≥ ξ > 0`,
after `m ≤ 2 log(1/ξ)/(κ₀η²)` birth-plus-re-smoothing steps one reaches a datum `d` with
`ν(X) ≥ ξ (1+κ₀η²)^m`, every `θ` with `|μ̂'(θ)| ≥ η` has `|ν̂(θ)| ≥ η/2`, and `d` is smooth if
`d₀` is. Conditional only on the fields of `GLCSystem`. -/
theorem glc_iterate (hN : 2 < N) {η ξ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (d₀ : S.D)
    (hξ0 : 0 < ξ) (hξ : ξ ≤ relRatio X (S.wt d₀)) :
    ∃ m : ℕ, ∃ d, ReachIn S.Step m d₀ d ∧
      ξ * (1 + glcKappa0 * η ^ 2) ^ m ≤ relRatio X (S.wt d) ∧
      (m : ℝ) ≤ 2 * Real.log (1 / ξ) / (glcKappa0 * η ^ 2) ∧
      (∀ θ, η ≤ ‖relHat X (S.wt d) θ‖ → η / 2 ≤ ‖nrmHat (S.wt d) θ‖) ∧
      (S.Smooth d₀ → S.Smooth d) := by
  set κ := glcKappa0 * η ^ 2 with hκdef
  have hκ : 0 < κ := by have := glcKappa0_pos; positivity
  have hκ1 : κ ≤ 1 := by
    have h1 := glcKappa0_le_one
    have h2 : η ^ 2 ≤ 1 := by nlinarith
    calc κ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := by ring
  have hP1 : ∀ d, relRatio X (S.wt d) ≤ 1 :=
    fun d => relRatio_le_one X (S.wt_nonneg d) (S.wt_sum_pos d)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ξ) (by linarith : (1 : ℝ) < 1 + κ)
  have hn' : 1 < (1 + κ) ^ n * ξ := by
    rw [div_lt_iff₀ hξ0] at hn; linarith
  obtain ⟨m, -, d, hR, hgood, hgain⟩ := exists_terminal_reachIn S.Step (S.Bad η)
    (fun d => relRatio X (S.wt d)) hκ.le hP1 (fun d hd => S.step_gain hN hη hη1 d hd)
    n d₀ ξ hξ0.le hξ hn'
  refine ⟨m, d, hR, hgain, (iter_count_le m hξ0 hκ hκ1 (hgain.trans (hP1 d))).2, ?_,
    fun h0 => S.reachIn_smooth m d₀ d h0 hR⟩
  intro θ hθ
  by_contra hlt
  exact hgood ⟨θ, hθ, lt_of_not_ge hlt⟩

end GLCSystem

variable (N) in
/-- **Spectral inputs (lattice Poisson representation, §17.2(d)).** For a smooth datum `d`
and a frequency `φ` there is a finite set `F` (a lattice coset `π(k₀ + L)`) with Gaussian
exponents `q v = π|v|²` such that (P1) `|ν̂(φ)| ≤ (1-ε)⁻¹ Σ_F e^{-q}`, (P2) the half-width
mass `Σ_F e^{-q/2} ≤ 1+ε`, and (P3) the narrowed measure `B'` (widths `c²W`) has
`Re ν̂_{B'}(φ) ≥ e^{-c² q v}/(1+ε)` for each `v ∈ F`. These are named hypotheses here. -/
structure GLCSpectral {X : Finset (ZMod N)} (S : GLCSystem N X) (ε c : ℝ) where
  /-- index type of lattice points -/
  ι : Type
  /-- the coset of lattice points carrying `ν̂(φ)` -/
  F : S.D → ZMod N → Finset ι
  /-- Gaussian exponent `π|v|²` -/
  q : S.D → ι → ℝ
  /-- the narrowed measure `B'` of a datum -/
  Bp : S.D → ZMod N → ℝ
  poisson : ∀ d, S.Smooth d → ∀ φ,
    ‖nrmHat (S.wt d) φ‖ ≤ (1 - ε)⁻¹ * ∑ v ∈ F d φ, Real.exp (-q d v)
  half : ∀ d, S.Smooth d → ∀ φ, ∑ v ∈ F d φ, Real.exp (-(q d v / 2)) ≤ 1 + ε
  capture : ∀ d, S.Smooth d → ∀ φ, ∀ v ∈ F d φ,
    Real.exp (-(c ^ 2 * q d v)) / (1 + ε) ≤ (nrmHat (Bp d) φ).re

/-- **Final radius (§17.2(d)).** If `|ν̂(φ)| ≥ η/2` at a smooth datum, then
`Re ν̂_{B'}(φ) ≥ 1 - ν`, provided `ε ≤ ν/2` and `c² · 2 log(2(1+ε)/((1-ε)η)) ≤ ν/2`. -/
theorem glc_final_radius {X : Finset (ZMod N)} {S : GLCSystem N X} {ε c ν η : ℝ}
    (Sp : GLCSpectral N S ε c) (hε0 : 0 < ε) (hε1 : ε < 1) (hεν : ε ≤ ν / 2)
    (hη : 0 < η) (hc : c ^ 2 * (2 * Real.log (2 * (1 + ε) / ((1 - ε) * η))) ≤ ν / 2)
    (d : S.D) (hd : S.Smooth d) (φ : ZMod N) (hφ : η / 2 ≤ ‖nrmHat (S.wt d) φ‖) :
    1 - ν ≤ (nrmHat (Sp.Bp d) φ).re := by
  have hτ : 0 < (1 - ε) * η / 2 := by
    have : 0 < 1 - ε := by linarith
    positivity
  have hmass : (1 - ε) * η / 2 ≤ ∑ v ∈ Sp.F d φ, Real.exp (-Sp.q d v) := by
    have h := hφ.trans (Sp.poisson d hd φ)
    have h1 : 0 < 1 - ε := by linarith
    rw [le_inv_mul_iff₀ h1] at h
    linarith
  obtain ⟨v, hv, hqv⟩ := exists_short_of_mass (Sp.F d φ) (Sp.q d) hτ hmass (Sp.half d hd φ)
  have heq : (1 + ε) / ((1 - ε) * η / 2) = 2 * (1 + ε) / ((1 - ε) * η) := by
    field_simp
  rw [heq] at hqv
  have hcq : c ^ 2 * Sp.q d v ≤ ν / 2 :=
    (mul_le_mul_of_nonneg_left hqv (sq_nonneg c)).trans hc
  have hexp : 1 - ν / 2 ≤ Real.exp (-(c ^ 2 * Sp.q d v)) := by
    have := Real.add_one_le_exp (-(c ^ 2 * Sp.q d v)); linarith
  have hcap := Sp.capture d hd φ v hv
  have hε' : 0 < 1 + ε := by linarith
  have h2 : (1 - ν / 2) / (1 + ε) ≤ Real.exp (-(c ^ 2 * Sp.q d v)) / (1 + ε) :=
    div_le_div_of_nonneg_right hexp hε'.le
  have h3 : 1 - ν ≤ (1 - ν / 2) / (1 + ε) := by
    rw [le_div_iff₀ hε']
    nlinarith
  linarith

/-- **Theorem GLC, assembled (§17.1 items 1–4).** Combines `glc_iterate` and
`glc_final_radius`: from a smooth `d₀` with `ν₀(X) ≥ ξ`, after
`m ≤ 2 log(1/ξ)/(κ₀η²)` steps one reaches a smooth datum `d` with `ν(X) ≥ ξ(1+κ₀η²)^m` such that
every `φ` with `|μ̂'(φ)| ≥ η` has `Re ν̂_{B'}(φ) ≥ 1 - ν`. Conditional only on the fields of
`GLCSystem` and `GLCSpectral`. -/
theorem glc_assembled (hN : 2 < N) {X : Finset (ZMod N)} (S : GLCSystem N X) {ε c ν η ξ : ℝ}
    (Sp : GLCSpectral N S ε c) (hε0 : 0 < ε) (hε1 : ε < 1) (hεν : ε ≤ ν / 2)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : c ^ 2 * (2 * Real.log (2 * (1 + ε) / ((1 - ε) * η))) ≤ ν / 2)
    (d₀ : S.D) (hd₀ : S.Smooth d₀) (hξ0 : 0 < ξ) (hξ : ξ ≤ relRatio X (S.wt d₀)) :
    ∃ m : ℕ, ∃ d, ReachIn S.Step m d₀ d ∧ S.Smooth d ∧
      ξ * (1 + glcKappa0 * η ^ 2) ^ m ≤ relRatio X (S.wt d) ∧
      (m : ℝ) ≤ 2 * Real.log (1 / ξ) / (glcKappa0 * η ^ 2) ∧
      (∀ φ, η ≤ ‖relHat X (S.wt d) φ‖ → η / 2 ≤ ‖nrmHat (S.wt d) φ‖) ∧
      (∀ φ, η ≤ ‖relHat X (S.wt d) φ‖ → 1 - ν ≤ (nrmHat (Sp.Bp d) φ).re) := by
  obtain ⟨m, d, hR, hgain, hm, hspec, hsm⟩ := S.glc_iterate hN hη hη1 d₀ hξ0 hξ
  have hd := hsm hd₀
  exact ⟨m, d, hR, hd, hgain, hm, hspec, fun φ hφ =>
    glc_final_radius Sp hε0 hε1 hεν hη hc d hd φ (hspec φ hφ)⟩

/-! ### The mixture step (§17.2(b)) -/

/-- **Mixture lemma for relative masses.** If `f = Σ_j λ_j f_j` with `λ_j, f_j ≥ 0` and
`Σ f > 0`, some component has `Σ f_j > 0`, `λ_j > 0` and relative mass on `X` at least that
of `f`. -/
theorem exists_relRatio_ge_of_mixture {J : Type*} [Fintype J] (X : Finset (ZMod N))
    (f : ZMod N → ℝ) (lam : J → ℝ) (fj : J → ZMod N → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hfj : ∀ j x, 0 ≤ fj j x) (hdec : ∀ x, f x = ∑ j, lam j * fj j x) (hZ : 0 < ∑ x, f x) :
    ∃ j, 0 < lam j ∧ 0 < ∑ x, fj j x ∧ relRatio X f ≤ relRatio X (fj j) := by
  set P : J → ℝ := fun j => lam j * ∑ x ∈ X, fj j x
  set Q : J → ℝ := fun j => lam j * ∑ x, fj j x
  have hP : ∀ j, 0 ≤ P j := fun j => mul_nonneg (hlam j) (sum_nonneg fun x _ => hfj j x)
  have hPQ : ∀ j, P j ≤ Q j := fun j => mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun x _ _ => hfj j x)) (hlam j)
  have hsum : ∀ T : Finset (ZMod N), ∑ x ∈ T, f x = ∑ j, lam j * ∑ x ∈ T, fj j x := by
    intro T
    simp_rw [hdec, Finset.mul_sum]
    exact Finset.sum_comm
  have hQ : 0 < ∑ j, Q j := by simpa [Q, ← hsum] using hZ
  obtain ⟨j, hQj, hj⟩ := exists_ratio_ge_of_le P Q hP hPQ hQ
  have hlj : 0 < lam j := by
    rcases (hlam j).lt_or_eq with h | h
    · exact h
    · simp [Q, ← h] at hQj
  have hZj : 0 < ∑ x, fj j x := by
    by_contra h
    push Not at h
    have : Q j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hlam j) h
    linarith
  refine ⟨j, hlj, hZj, ?_⟩
  unfold relRatio
  rw [div_le_div_iff₀ hZ hZj]
  have e1 : ∑ x ∈ X, f x = ∑ j, P j := hsum X
  have e2 : ∑ x, f x = ∑ j, Q j := hsum univ
  rw [e1, e2]
  have : (∑ b, P b) * Q j ≤ (∑ b, Q b) * P j := hj
  simp only [P, Q] at this
  nlinarith

variable (N) in
/-- **Inputs of Theorem GLC with the mixture step discharged.** As `GLCSystem`, but the
re-smoothing is given as Theorem Q's output: every datum is a non-negative combination of smooth
data (`decomp`, `comp_smooth`). The component choice is then made by
`exists_relRatio_ge_of_mixture`. The named hypotheses are `comp_smooth` and `decomp`. -/
structure GLCQuotient (X : Finset (ZMod N)) where
  /-- data -/
  D : Type
  /-- unnormalised weight of a datum -/
  wt : D → ZMod N → ℝ
  wt_nonneg : ∀ d x, 0 ≤ wt d x
  wt_sum_pos : ∀ d, 0 < ∑ x, wt d x
  /-- birth of a frequency `θ` at width `1` and phase `s` -/
  birth : D → ZMod N → ZMod N → D
  wt_birth : ∀ d θ s x, wt (birth d θ s) x = wt d x * tbFac N 1 (θ * x - s)
  /-- smoothness predicate -/
  Smooth : D → Prop
  /-- index set of the Theorem Q decomposition of a datum -/
  J : D → Type
  instJ : ∀ d, Fintype (J d)
  /-- components -/
  comp : (d : D) → J d → D
  /-- mixture coefficients -/
  coef : (d : D) → J d → ℝ
  coef_nonneg : ∀ d j, 0 ≤ coef d j
  comp_smooth : ∀ d j, Smooth (comp d j)
  decomp : ∀ d x, wt d x = ∑ j, coef d j * wt (comp d j) x

namespace GLCQuotient

variable {X : Finset (ZMod N)} (S : GLCQuotient N X)

attribute [instance] GLCQuotient.instJ

theorem exists_good_comp (d : S.D) :
    ∃ j, relRatio X (S.wt d) ≤ relRatio X (S.wt (S.comp d j)) := by
  obtain ⟨j, -, -, h⟩ := exists_relRatio_ge_of_mixture X (S.wt d) (S.coef d)
    (fun j => S.wt (S.comp d j)) (S.coef_nonneg d) (fun j => S.wt_nonneg _)
    (S.decomp d) (S.wt_sum_pos d)
  exact ⟨j, h⟩

/-- The re-smoothing map: the best Theorem Q component. -/
noncomputable def requot (d : S.D) : S.D := S.comp d (S.exists_good_comp d).choose

/-- `GLCQuotient` gives a `GLCSystem` (the mixture field is proved). -/
noncomputable def toGLCSystem : GLCSystem N X where
  D := S.D
  wt := S.wt
  wt_nonneg := S.wt_nonneg
  wt_sum_pos := S.wt_sum_pos
  birth := S.birth
  wt_birth := S.wt_birth
  Smooth := S.Smooth
  requot := S.requot
  requot_smooth d := S.comp_smooth d _
  ratio_requot d := (S.exists_good_comp d).choose_spec

end GLCQuotient

namespace ThetaData

/-- `ThetaData` as a `GLCSystem`: weights, positivity and the birth identity are discharged;
only the re-smoothing map and its two properties are supplied. -/
def toGLCSystem (X : Finset (ZMod N)) (Smooth : ThetaData N → Prop)
    (requot : ThetaData N → ThetaData N) (hsm : ∀ d, Smooth (requot d))
    (hratio : ∀ d, relRatio X d.wt ≤ relRatio X (requot d).wt) : GLCSystem N X where
  D := ThetaData N
  wt := wt
  wt_nonneg d x := (d.wt_pos x).le
  wt_sum_pos := sum_wt_pos
  birth := birth
  wt_birth := wt_birth
  Smooth := Smooth
  requot := requot
  requot_smooth := hsm
  ratio_requot := hratio

end ThetaData

end

end Erdos142Lean.CapSet.BigJump
