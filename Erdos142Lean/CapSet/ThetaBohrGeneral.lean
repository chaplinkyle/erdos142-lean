/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.ThetaBohrQuotient

/-!
# General theta-Bohr data (`docs/BIGJUMP_GENERAL.md` §34)

* `GData`: a datum given by its finite Fourier expansion over residue classes, with complex
  (phased) coefficients `c` and phase-free class masses `P t` at width scale `t`. The fields
  are the Gaussian invariants used by the spectral argument; they hold for the §17.1 datum
  (real phases, quotient directions, widths from a positive semidefinite form), and are proved
  here for `ThetaData` (`GData.ofTheta`).
* The spectral facts (Poisson, half, capture) and `glc_general`: Theorem GLC on `GData`,
  conditional only on `GQ` (re-smoothing of births of smooth data).
* `gqPoint`, `glc_general_point`: on `GData`, `GQ` is discharged by point masses, so
  `glc_general` holds unconditionally; this exposes that the GLC statement carries no size
  conclusion. `GQSized` adds the size field (Theorem Q(iv)) and `glc_general_sized` tracks it.
* `tbG_prod_mixture`: the merge identity for any finite family of equal frequencies (the
  relation lattice spanned by the differences `eᵢ - eⱼ`).
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset Real

noncomputable section

variable {N : ℕ} [NeZero N]

/-- **Finite Fourier expansion to coset sums.** -/
theorem sum_char_of_expansion {n : ℕ} (γ : Fin n → ZMod N) (g : (Fin n → ZMod N) → ℂ)
    (f : ZMod N → ℝ)
    (hf : ∀ x, (f x : ℂ) = ∑ ζ, g ζ * ZMod.stdAddChar ((∑ i, ζ i * γ i) * x)) (φ : ZMod N) :
    ∑ x, (f x : ℂ) * ZMod.stdAddChar (φ * x) = (N : ℂ) * ∑ ζ ∈ tbCoset N γ φ, g ζ := by
  simp_rw [hf, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum, tbCoset, Finset.sum_filter]
  refine sum_congr rfl fun ζ _ => ?_
  have h2 : ∀ x : ZMod N, g ζ * ZMod.stdAddChar (∑ i, ζ i * γ i * x) *
      ZMod.stdAddChar (φ * x) = g ζ * ZMod.stdAddChar ((∑ i, ζ i * γ i + φ) * x) := by
    intro x
    rw [add_mul, AddChar.map_add_eq_mul, Finset.sum_mul]
    ring
  simp_rw [h2]
  rw [← Finset.mul_sum, sum_stdAddChar_mul]
  split_ifs <;> ring

variable (N) in
/-- **General theta-Bohr datum.** `wt(x) = Σ_ζ c(ζ) e(ζ·γ x)` with phase-free class masses
`P t ζ` (widths scaled by `t`) and phase-free weights `pfwt t`, subject to the Gaussian
invariants: positivity, `|c| ≤ P_1`, `Re c(0) ≥ 2 - P_1(0)` and `P_1^t ≤ P_t` (`t ≤ 1`). -/
structure GData where
  /-- number of frequencies -/
  n : ℕ
  /-- frequencies -/
  γ : Fin n → ZMod N
  /-- phased Fourier coefficients on residue classes -/
  c : (Fin n → ZMod N) → ℂ
  /-- phase-free class masses at width scale `t` -/
  P : ℝ → (Fin n → ZMod N) → ℝ
  /-- the weight -/
  wt : ZMod N → ℝ
  /-- the phase-free weight at width scale `t` -/
  pfwt : ℝ → ZMod N → ℝ
  wt_nonneg : ∀ x, 0 ≤ wt x
  wt_eq : ∀ x, (wt x : ℂ) = ∑ ζ, c ζ * ZMod.stdAddChar ((∑ i, ζ i * γ i) * x)
  pfwt_nonneg : ∀ t, 0 < t → ∀ x, 0 ≤ pfwt t x
  pfwt_eq : ∀ t, 0 < t → ∀ x,
    (pfwt t x : ℂ) = ∑ ζ, (P t ζ : ℂ) * ZMod.stdAddChar ((∑ i, ζ i * γ i) * x)
  P_pos : ∀ t, 0 < t → ∀ ζ, 0 < P t ζ
  norm_c_le : ∀ ζ, ‖c ζ‖ ≤ P 1 ζ
  re_c_zero : 2 - P 1 0 ≤ (c 0).re
  rpow_le : ∀ t, 0 < t → t ≤ 1 → ∀ ζ, P 1 ζ ^ t ≤ P t ζ

namespace GData

variable (d : GData N)

/-- Coset mass `T_t(φ) = Σ_{ζ ∈ Z_φ} P_t(ζ)`. -/
def gT (t : ℝ) (φ : ZMod N) : ℝ := ∑ ζ ∈ tbCoset N d.γ φ, d.P t ζ

/-- Gaussian exponent `q(ζ) = -log P_1(ζ)`. -/
def gQ (ζ : Fin d.n → ZMod N) : ℝ := -Real.log (d.P 1 ζ)

theorem sum_wt_char (φ : ZMod N) :
    ∑ x, (d.wt x : ℂ) * ZMod.stdAddChar (φ * x) =
      (N : ℂ) * ∑ ζ ∈ tbCoset N d.γ φ, d.c ζ :=
  sum_char_of_expansion _ _ _ d.wt_eq φ

theorem norm_sum_wt_char_le (φ : ZMod N) :
    ‖∑ x, (d.wt x : ℂ) * ZMod.stdAddChar (φ * x)‖ ≤ N * d.gT 1 φ := by
  rw [sum_wt_char, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (sum_le_sum fun ζ _ => d.norm_c_le ζ)) (Nat.cast_nonneg _)

theorem sum_wt_ge : N * (2 - d.gT 1 0) ≤ ∑ x, d.wt x := by
  have hE := d.sum_wt_char 0
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one] at hE
  have hre := congrArg Complex.re hE
  rw [← Complex.ofReal_sum, Complex.ofReal_re, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul, Complex.re_sum] at hre
  rw [hre]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h0 := zero_mem_tbCoset (N := N) d.γ
  rw [gT, ← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
  have : -∑ ζ ∈ (tbCoset N d.γ 0).erase 0, d.P 1 ζ ≤
      ∑ ζ ∈ (tbCoset N d.γ 0).erase 0, (d.c ζ).re := by
    rw [← Finset.sum_neg_distrib]
    refine sum_le_sum fun ζ _ => ?_
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (d.c ζ))).1
    linarith [d.norm_c_le ζ]
  linarith [d.re_c_zero]

theorem gT_nonneg {t : ℝ} (ht : 0 < t) (φ : ZMod N) : 0 ≤ d.gT t φ :=
  sum_nonneg fun ζ _ => (d.P_pos t ht ζ).le

theorem gT_zero_pos {t : ℝ} (ht : 0 < t) : 0 < d.gT t 0 :=
  (d.P_pos t ht 0).trans_le
    (Finset.single_le_sum (fun ζ _ => (d.P_pos t ht ζ).le) (zero_mem_tbCoset d.γ))

theorem sum_pfwt_char {t : ℝ} (ht : 0 < t) (φ : ZMod N) :
    ∑ x, (d.pfwt t x : ℂ) * ZMod.stdAddChar (φ * x) = (N : ℂ) * (d.gT t φ : ℂ) := by
  rw [sum_char_of_expansion _ _ _ (d.pfwt_eq t ht) φ, gT, Complex.ofReal_sum]

theorem sum_pfwt {t : ℝ} (ht : 0 < t) : ∑ x, d.pfwt t x = N * d.gT t 0 := by
  have h := d.sum_pfwt_char ht 0
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one] at h
  exact_mod_cast h

/-- **Coset mass at most lattice mass.** -/
theorem gT_le_zero {t : ℝ} (ht : 0 < t) (φ : ZMod N) : d.gT t φ ≤ d.gT t 0 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h := congrArg norm (d.sum_pfwt_char ht φ)
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (d.gT_nonneg ht φ)] at h
  have hle : ‖∑ x, (d.pfwt t x : ℂ) * ZMod.stdAddChar (φ * x)‖ ≤ ∑ x, d.pfwt t x := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
    rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (d.pfwt_nonneg t ht x)]
  rw [h, d.sum_pfwt ht] at hle
  exact le_of_mul_le_mul_left hle hN

theorem nrmHat_pfwt {t : ℝ} (ht : 0 < t) (φ : ZMod N) :
    nrmHat (d.pfwt t) φ = ((d.gT t φ / d.gT t 0 : ℝ) : ℂ) := by
  have hT' : (d.gT t 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (d.gT_zero_pos ht).ne'
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [nrmHat, d.sum_pfwt_char ht, d.sum_pfwt ht]
  push_cast
  field_simp

theorem exp_mul_gQ (r : ℝ) (ζ : Fin d.n → ZMod N) :
    Real.exp (-(r * d.gQ ζ)) = d.P 1 ζ ^ r := by
  rw [gQ, Real.rpow_def_of_pos (d.P_pos 1 one_pos ζ)]
  ring_nf

theorem sum_exp_gQ (φ : ZMod N) :
    ∑ ζ ∈ tbCoset N d.γ φ, Real.exp (-d.gQ ζ) = d.gT 1 φ := by
  refine sum_congr rfl fun ζ _ => ?_
  have h := d.exp_mul_gQ 1 ζ
  rwa [one_mul, Real.rpow_one] at h

/-- **Poisson field.** -/
theorem norm_nrmHat_wt_le {ε : ℝ} (hε1 : ε < 1) (hsm : d.gT 1 0 ≤ 1 + ε) (φ : ZMod N) :
    ‖nrmHat d.wt φ‖ ≤ (1 - ε)⁻¹ * d.gT 1 φ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hε' : 0 < 1 - ε := by linarith
  have hden : N * (1 - ε) ≤ ∑ x, d.wt x :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hN.le) d.sum_wt_ge
  have hdpos : 0 < ∑ x, d.wt x := (mul_pos hN hε').trans_le hden
  have hT : 0 ≤ d.gT 1 φ := d.gT_nonneg one_pos φ
  rw [nrmHat, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdpos,
    div_le_iff₀ hdpos]
  calc ‖∑ x, (d.wt x : ℂ) * ZMod.stdAddChar (φ * x)‖ ≤ N * d.gT 1 φ :=
        d.norm_sum_wt_char_le φ
    _ = (1 - ε)⁻¹ * d.gT 1 φ * (N * (1 - ε)) := by field_simp
    _ ≤ (1 - ε)⁻¹ * d.gT 1 φ * ∑ x, d.wt x :=
        mul_le_mul_of_nonneg_left hden (by positivity)

/-- **Half field.** -/
theorem sum_exp_half_gQ_le (φ : ZMod N) :
    ∑ ζ ∈ tbCoset N d.γ φ, Real.exp (-(d.gQ ζ / 2)) ≤ d.gT (1 / 2) 0 := by
  refine le_trans ?_ (d.gT_le_zero (by norm_num) φ)
  refine sum_le_sum fun ζ _ => ?_
  rw [show d.gQ ζ / 2 = 1 / 2 * d.gQ ζ by ring, exp_mul_gQ]
  exact d.rpow_le _ (by norm_num) (by norm_num) ζ

/-- **Capture field.** -/
theorem capture {ε c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hsm : d.gT (c ^ 2) 0 ≤ 1 + ε)
    (φ : ZMod N) (ζ : Fin d.n → ZMod N) (hζ : ζ ∈ tbCoset N d.γ φ) :
    Real.exp (-(c ^ 2 * d.gQ ζ)) / (1 + ε) ≤ (nrmHat (d.pfwt (c ^ 2)) φ).re := by
  have hc2 : 0 < c ^ 2 := pow_pos hc0 2
  have hT0 := d.gT_zero_pos hc2
  rw [d.nrmHat_pfwt hc2, Complex.ofReal_re, exp_mul_gQ]
  calc d.P 1 ζ ^ c ^ 2 / (1 + ε) ≤ d.gT (c ^ 2) φ / (1 + ε) :=
        div_le_div_of_nonneg_right ((d.rpow_le _ hc2 (pow_le_one₀ hc0.le hc1) ζ).trans
          (Finset.single_le_sum (fun ζ _ => (d.P_pos _ hc2 ζ).le) hζ)) (hT0.trans_le hsm).le
    _ ≤ _ := div_le_div_of_nonneg_left (d.gT_nonneg hc2 φ) hT0 hsm

end GData

variable (N) in
/-- `ε`-smoothness of a general datum at width scales `1`, `1/2`, `c²`. -/
def gSmooth (ε c : ℝ) (d : GData N) : Prop :=
  d.gT 1 0 ≤ 1 + ε ∧ d.gT (1 / 2) 0 ≤ 1 + ε ∧ d.gT (c ^ 2) 0 ≤ 1 + ε

theorem GData.sum_wt_pos (d : GData N) {ε c : ℝ} (hε1 : ε < 1) (hd : gSmooth N ε c d) :
    0 < ∑ x, d.wt x := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine lt_of_lt_of_le ?_ d.sum_wt_ge
  exact mul_pos hN (by linarith [hd.1])

/-- **Final radius for smooth general data.** -/
theorem GData.final_radius (d : GData N) {ε c ν η : ℝ} (hsm : gSmooth N ε c d)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεν : ε ≤ ν / 2) (hη : 0 < η) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hc : c ^ 2 * (2 * Real.log (2 * (1 + ε) / ((1 - ε) * η))) ≤ ν / 2) (φ : ZMod N)
    (hφ : η / 2 ≤ ‖nrmHat d.wt φ‖) : 1 - ν ≤ (nrmHat (d.pfwt (c ^ 2)) φ).re :=
  final_radius_core (tbCoset N d.γ φ) d.gQ
    ((d.norm_nrmHat_wt_le hε1 hsm.1 φ).trans_eq (congrArg _ (d.sum_exp_gQ φ).symm))
    ((d.sum_exp_half_gQ_le φ).trans hsm.2.1) (fun ζ hζ => d.capture hc0 hc1 hsm.2.2 φ ζ hζ)
    hε0 hε1 hεν hη hc hφ

/-! ### Theorem GLC on general data -/

variable (N) in
/-- **Theorem Q on reached general data.** A re-smoothing of every birth of a smooth datum,
smooth and with no loss of relative mass on `X`. -/
structure GQ (X : Finset (ZMod N)) (ε c : ℝ) where
  /-- the re-smoothed birth -/
  requot : GData N → ZMod N → ZMod N → GData N
  smooth : ∀ d θ s, gSmooth N ε c d → gSmooth N ε c (requot d θ s)
  ratio : ∀ d θ s, gSmooth N ε c d →
    relRatio X (fun x => d.wt x * tbFac N 1 (θ * x - s)) ≤ relRatio X (requot d θ s).wt

namespace GQ

variable {X : Finset (ZMod N)} {ε c : ℝ} (Q : GQ N X ε c)

/-- One step: birth of a smooth datum followed by re-smoothing. -/
def Step (d t : GData N) : Prop := gSmooth N ε c d ∧ ∃ θ s, t = Q.requot d θ s

/-- The step on smooth data. -/
def SStep (d t : {d : GData N // gSmooth N ε c d}) : Prop := Q.Step d.1 t.1

theorem reachIn_val : ∀ (m : ℕ) (d t : {d : GData N // gSmooth N ε c d}),
    ReachIn Q.SStep m d t → ReachIn Q.Step m d.1 t.1
  | 0, d, t, h => by
    change d = t at h
    subst h; rfl
  | m + 1, d, t, ⟨u, hu, h⟩ => ⟨u.1, hu, reachIn_val m u t h⟩

end GQ

/-- **Theorem GLC for general theta-Bohr data, conditional only on `GQ`.** -/
theorem glc_general (hN : 2 < N) (X : Finset (ZMod N)) {ε c ν η ξ : ℝ} (Q : GQ N X ε c)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεν : ε ≤ ν / 2) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : c ^ 2 * (2 * Real.log (2 * (1 + ε) / ((1 - ε) * η))) ≤ ν / 2)
    (d₀ : GData N) (hd₀ : gSmooth N ε c d₀) (hξ0 : 0 < ξ) (hξ : ξ ≤ relRatio X d₀.wt) :
    ∃ m : ℕ, ∃ d : GData N, ReachIn Q.Step m d₀ d ∧ gSmooth N ε c d ∧
      ξ * (1 + glcKappa0 * η ^ 2) ^ m ≤ relRatio X d.wt ∧
      (m : ℝ) ≤ 2 * Real.log (1 / ξ) / (glcKappa0 * η ^ 2) ∧
      (∀ φ, η ≤ ‖relHat X d.wt φ‖ → η / 2 ≤ ‖nrmHat d.wt φ‖) ∧
      (∀ φ, η ≤ ‖relHat X d.wt φ‖ → 1 - ν ≤ (nrmHat (d.pfwt (c ^ 2)) φ).re) := by
  set κ := glcKappa0 * η ^ 2 with hκdef
  have hκ : 0 < κ := by have := glcKappa0_pos; positivity
  have hκ1 : κ ≤ 1 := by
    have h1 := glcKappa0_le_one
    have h2 : η ^ 2 ≤ 1 := by nlinarith
    calc κ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := by ring
  let P : {d : GData N // gSmooth N ε c d} → ℝ := fun d => relRatio X d.1.wt
  let bad : {d : GData N // gSmooth N ε c d} → Prop := fun d =>
    ∃ θ, η ≤ ‖relHat X d.1.wt θ‖ ∧ ‖nrmHat d.1.wt θ‖ < η / 2
  have hP1 : ∀ d, P d ≤ 1 := fun d =>
    relRatio_le_one X d.1.wt_nonneg (d.1.sum_wt_pos hε1 d.2)
  have hstep : ∀ d, bad d → ∃ t, Q.SStep d t ∧ (1 + κ) * P d ≤ P t := by
    rintro ⟨d, hd⟩ ⟨θ, hμ, hν⟩
    obtain ⟨s, -, hs⟩ := glc_step hN d.wt d.wt_nonneg (d.sum_wt_pos hε1 hd) X θ hη hη1 hμ hν
    exact ⟨⟨Q.requot d θ s, Q.smooth d θ s hd⟩, ⟨hd, θ, s, rfl⟩,
      hs.le.trans (Q.ratio d θ s hd)⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ξ) (by linarith : (1 : ℝ) < 1 + κ)
  have hn' : 1 < (1 + κ) ^ n * ξ := by
    rw [div_lt_iff₀ hξ0] at hn; linarith
  obtain ⟨m, -, ⟨d, hd⟩, hR, hgood, hgain⟩ := exists_terminal_reachIn Q.SStep bad P hκ.le hP1
    hstep n ⟨d₀, hd₀⟩ ξ hξ0.le hξ hn'
  have hspec : ∀ φ, η ≤ ‖relHat X d.wt φ‖ → η / 2 ≤ ‖nrmHat d.wt φ‖ := by
    intro φ hφ
    by_contra hlt
    exact hgood ⟨φ, hφ, lt_of_not_ge hlt⟩
  exact ⟨m, d, Q.reachIn_val m _ _ hR, hd, hgain,
    (iter_count_le m hξ0 hκ hκ1 (hgain.trans (hP1 _))).2, hspec, fun φ hφ =>
    d.final_radius hd hε0 hε1 hεν hη hc0 hc1 hc φ (hspec φ hφ)⟩

/-! ### Theta-Bohr data are general data -/

theorem ThetaData.wt_expand (d : ThetaData N) (x : ZMod N) :
    (d.wt x : ℂ) = ∑ ζ : Fin d.n → ZMod N,
      (tbP N d.w ζ : ℂ) * ZMod.stdAddChar ((∑ i, ζ i * d.γ i) * x) *
        ZMod.stdAddChar (-(∑ i, ζ i * d.a i)) := by
  unfold ThetaData.wt
  push_cast
  simp_rw [tbFac_fourier (d.w_pos _)]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun ζ _ => ?_
  rw [Finset.prod_mul_distrib, tbP, ← addChar_sum_eq_prod]
  push_cast
  rw [mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- `ThetaData` (diagonal widths, phases in `ZMod N`) as a general datum. -/
def GData.ofTheta (d : ThetaData N) : GData N where
  n := d.n
  γ := d.γ
  c ζ := (tbP N d.w ζ : ℂ) * ZMod.stdAddChar (-(∑ i, ζ i * d.a i))
  P t ζ := tbP N (fun i => t * d.w i) ζ
  wt := d.wt
  pfwt t := if h : 0 < t then (d.pf h).wt else fun _ => 0
  wt_nonneg x := (d.wt_pos x).le
  wt_eq x := by rw [d.wt_expand x]; exact sum_congr rfl fun ζ _ => by ring
  pfwt_nonneg t ht x := by rw [dif_pos ht]; exact ((d.pf ht).wt_pos x).le
  pfwt_eq t ht x := by
    rw [dif_pos ht, (d.pf ht).wt_expand x]
    refine sum_congr rfl fun ζ _ => ?_
    simp only [ThetaData.pf, Pi.zero_apply, mul_zero, sum_const_zero, neg_zero,
      AddChar.map_zero_eq_one, mul_one]
    rfl
  P_pos t ht ζ := tbP_pos (fun i => mul_pos ht (d.w_pos i)) ζ
  norm_c_le ζ := by
    simp only [one_mul]
    rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (tbP_pos d.w_pos ζ)]
  re_c_zero := by
    simp only [one_mul, Pi.zero_apply, zero_mul, sum_const_zero, neg_zero,
      AddChar.map_zero_eq_one, mul_one, Complex.ofReal_re]
    linarith [one_le_tbP_zero (N := N) d.w_pos]
  rpow_le t ht ht1 ζ := by simp only [one_mul]; exact tbP_rpow_le d.w_pos ht ht1 ζ

theorem GData.ofTheta_wt (d : ThetaData N) : (GData.ofTheta d).wt = d.wt := rfl

theorem GData.ofTheta_smooth_iff (d : ThetaData N) {ε c : ℝ} :
    gSmooth N ε c (GData.ofTheta d) ↔ tbSmooth N ε c d := by
  simp only [gSmooth, tbSmooth, GData.gT, tbT, GData.ofTheta, one_mul]

/-! ### Point masses: `GQ` is discharged, so the GLC statement needs a size field -/

theorem point_expansion (x₀ x : ZMod N) :
    (((if x = x₀ then (N : ℝ) else 0 : ℝ)) : ℂ) = ∑ ζ : Fin 1 → ZMod N,
      ZMod.stdAddChar (-(ζ 0 * x₀)) *
        ZMod.stdAddChar ((∑ i, ζ i * (fun _ : Fin 1 => (1 : ZMod N)) i) * x) := by
  have h : ∀ ζ : Fin 1 → ZMod N, ZMod.stdAddChar (-(ζ 0 * x₀)) *
      ZMod.stdAddChar ((∑ i, ζ i * (fun _ : Fin 1 => (1 : ZMod N)) i) * x) =
        ZMod.stdAddChar ((x - x₀) * ζ 0) := by
    intro ζ
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [Fin.sum_univ_one, mul_one]
    ring
  rw [Finset.sum_congr rfl fun ζ _ => h ζ,
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod N))
      (fun ζ : Fin 1 → ZMod N => ZMod.stdAddChar ((x - x₀) * ζ 0))
      (fun y => ZMod.stdAddChar ((x - x₀) * y)) (fun ζ => rfl), sum_stdAddChar_mul]
  by_cases hx : x = x₀
  · simp [hx]
  · simp [hx, sub_eq_zero]

/-- The point mass `N·1_{x₀}` as a general datum (one frequency, all class masses `1`). -/
def gPoint (x₀ : ZMod N) : GData N where
  n := 1
  γ := fun _ => 1
  c ζ := ZMod.stdAddChar (-(ζ 0 * x₀))
  P _ _ := 1
  wt x := if x = x₀ then (N : ℝ) else 0
  pfwt _ x := if x = 0 then (N : ℝ) else 0
  wt_nonneg x := by split_ifs <;> positivity
  wt_eq x := point_expansion x₀ x
  pfwt_nonneg _ _ x := by split_ifs <;> positivity
  pfwt_eq _ _ x := by rw [point_expansion 0 x]; simp
  P_pos _ _ _ := one_pos
  norm_c_le _ := (AddChar.norm_apply _ _).le
  re_c_zero := by norm_num
  rpow_le _ _ _ _ := by simp

theorem gPoint_smooth (x₀ : ZMod N) {ε c : ℝ} (hε0 : 0 ≤ ε) : gSmooth N ε c (gPoint x₀) := by
  have hz : ∀ a ∈ tbCoset N (fun _ : Fin 1 => (1 : ZMod N)) 0, a = 0 := by
    intro a ha
    simp only [tbCoset, mem_filter, mem_univ, true_and, Fin.sum_univ_one, mul_one,
      add_zero] at ha
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact ha
  have key : ∀ t, (gPoint (N := N) x₀).gT t 0 ≤ 1 := by
    intro t
    simp only [GData.gT, gPoint, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_one.mpr fun a ha b hb => (hz a ha).trans (hz b hb).symm
  exact ⟨by linarith [key 1], by linarith [key (1 / 2)], by linarith [key (c ^ 2)]⟩

theorem relRatio_gPoint {X : Finset (ZMod N)} {x₀ : ZMod N} (hx : x₀ ∈ X) :
    relRatio X (gPoint x₀).wt = 1 := by
  simp only [relRatio, gPoint]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos hx, if_pos (mem_univ _)]
  exact div_self (Nat.cast_ne_zero.mpr (NeZero.ne N))

theorem relRatio_le_one' (X : Finset (ZMod N)) {f : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x) :
    relRatio X f ≤ 1 := by
  rcases (sum_nonneg fun x _ => hf x : 0 ≤ ∑ x, f x).eq_or_lt with h | h
  · simp [relRatio, ← h]
  · exact relRatio_le_one X hf h

/-- **`GQ` by point masses.** For any `x₀ ∈ X`, sending every birth to `N·1_{x₀}` is a valid
re-smoothing: it is smooth and has relative mass `1`. -/
def gqPoint (X : Finset (ZMod N)) {ε c : ℝ} (x₀ : ZMod N) (hx : x₀ ∈ X) (hε0 : 0 ≤ ε) :
    GQ N X ε c where
  requot _ _ _ := gPoint x₀
  smooth _ _ _ _ := gPoint_smooth x₀ hε0
  ratio d θ s _ := by
    rw [relRatio_gPoint hx]
    exact relRatio_le_one' X fun x => mul_nonneg (d.wt_nonneg x) (tbFac_pos one_pos _).le

/-- **`glc_general` without hypotheses on re-smoothing.** Unconditional on `GData`, by
`gqPoint`; the terminal datum may be a point mass, so the content of Theorem Q lies in a size
bound (`GQSized`), not in `GQ`. -/
theorem glc_general_point (hN : 2 < N) (X : Finset (ZMod N)) {ε c ν η ξ : ℝ} (x₀ : ZMod N)
    (hx : x₀ ∈ X) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεν : ε ≤ ν / 2) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : c ^ 2 * (2 * Real.log (2 * (1 + ε) / ((1 - ε) * η))) ≤ ν / 2)
    (d₀ : GData N) (hd₀ : gSmooth N ε c d₀) (hξ0 : 0 < ξ) (hξ : ξ ≤ relRatio X d₀.wt) :
    ∃ m : ℕ, ∃ d : GData N, ReachIn (gqPoint X x₀ hx hε0 (c := c)).Step m d₀ d ∧
      gSmooth N ε c d ∧ ξ * (1 + glcKappa0 * η ^ 2) ^ m ≤ relRatio X d.wt ∧
      (m : ℝ) ≤ 2 * Real.log (1 / ξ) / (glcKappa0 * η ^ 2) ∧
      (∀ φ, η ≤ ‖relHat X d.wt φ‖ → η / 2 ≤ ‖nrmHat d.wt φ‖) ∧
      (∀ φ, η ≤ ‖relHat X d.wt φ‖ → 1 - ν ≤ (nrmHat (d.pfwt (c ^ 2)) φ).re) :=
  glc_general hN X _ hε0 hε1 hεν hc0 hc1 hη hη1 hc d₀ hd₀ hξ0 hξ

/-- Effective support fraction `(Σ wt)² / (N Σ wt²)` (equal to `1/N` for a point mass). -/
def gColl (d : GData N) : ℝ := (∑ x, d.wt x) ^ 2 / (N * ∑ x, d.wt x ^ 2)

theorem gColl_gPoint (x₀ : ZMod N) : gColl (gPoint x₀) = 1 / N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsq : ∀ x : ZMod N, (if x = x₀ then (N : ℝ) else 0) ^ 2 =
      if x = x₀ then (N : ℝ) ^ 2 else 0 := fun x => by split_ifs <;> simp
  simp only [gColl, gPoint]
  simp_rw [hsq]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (mem_univ _), if_pos (mem_univ _)]
  field_simp

variable (N) in
/-- **Theorem Q with size (§12(iv)).** `GQ` plus a lower bound on the effective support of
the re-smoothed datum, by a factor `K` per step. -/
structure GQSized (X : Finset (ZMod N)) (ε c K : ℝ) extends GQ N X ε c where
  size : ∀ d θ s, gSmooth N ε c d → K * gColl d ≤ gColl (requot d θ s)

theorem GQSized.reachIn_size {X : Finset (ZMod N)} {ε c K : ℝ} (Q : GQSized N X ε c K)
    (hK : 0 ≤ K) : ∀ (m : ℕ) (d t : GData N), ReachIn Q.toGQ.Step m d t →
      K ^ m * gColl d ≤ gColl t
  | 0, d, t, h => by
    change d = t at h
    subst h; simp
  | m + 1, d, t, ⟨u, ⟨hd, θ, s, hu⟩, h⟩ => by
    subst hu
    calc K ^ (m + 1) * gColl d = K ^ m * (K * gColl d) := by ring
      _ ≤ K ^ m * gColl (Q.requot d θ s) :=
          mul_le_mul_of_nonneg_left (Q.size d θ s hd) (pow_nonneg hK m)
      _ ≤ gColl t := Q.reachIn_size hK m _ t h

/-- **Theorem GLC with size, conditional only on `GQSized`.** -/
theorem glc_general_sized (hN : 2 < N) (X : Finset (ZMod N)) {ε c ν η ξ K : ℝ}
    (Q : GQSized N X ε c K) (hK : 0 ≤ K)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεν : ε ≤ ν / 2) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : c ^ 2 * (2 * Real.log (2 * (1 + ε) / ((1 - ε) * η))) ≤ ν / 2)
    (d₀ : GData N) (hd₀ : gSmooth N ε c d₀) (hξ0 : 0 < ξ) (hξ : ξ ≤ relRatio X d₀.wt) :
    ∃ m : ℕ, ∃ d : GData N, ReachIn Q.toGQ.Step m d₀ d ∧ gSmooth N ε c d ∧
      ξ * (1 + glcKappa0 * η ^ 2) ^ m ≤ relRatio X d.wt ∧
      K ^ m * gColl d₀ ≤ gColl d ∧
      (m : ℝ) ≤ 2 * Real.log (1 / ξ) / (glcKappa0 * η ^ 2) ∧
      (∀ φ, η ≤ ‖relHat X d.wt φ‖ → η / 2 ≤ ‖nrmHat d.wt φ‖) ∧
      (∀ φ, η ≤ ‖relHat X d.wt φ‖ → 1 - ν ≤ (nrmHat (d.pfwt (c ^ 2)) φ).re) := by
  obtain ⟨m, d, hR, hd, hg, hm, h1, h2⟩ :=
    glc_general hN X Q.toGQ hε0 hε1 hεν hc0 hc1 hη hη1 hc d₀ hd₀ hξ0 hξ
  exact ⟨m, d, hR, hd, hg, Q.reachIn_size hK m d₀ d hR, hm, h1, h2⟩

/-! ### Merging any finite family of equal frequencies -/

/-- Summability of the rank-one merge series. -/
theorem summable_tbG_merge {w₁ w₂ : ℝ} (h₁ : 0 < w₁) (h₂ : 0 < w₂) (t a₁ a₂ : ℝ) :
    Summable fun m : ℤ => (√(w₁ + w₂))⁻¹ * Real.exp (-(π / (w₁ + w₂) * (a₁ - a₂ - m) ^ 2)) *
      tbG (w₁ * w₂ / (w₁ + w₂)) (t - (w₂ * a₁ + w₁ * (a₂ + m)) / (w₁ + w₂)) := by
  have h12 : 0 < w₁ + w₂ := by linarith
  set f₁ : ℤ → ℝ := fun n => Real.exp (-(π / w₁ * ((n : ℝ) - (t - a₁)) ^ 2))
  set f₂ : ℤ → ℝ := fun n => Real.exp (-(π / w₂ * ((n : ℝ) - (t - a₂)) ^ 2))
  have hs₁ : Summable f₁ := summable_shifted_gauss h₁ _
  have hs₂ : Summable f₂ := summable_shifted_gauss h₂ _
  have hsp : Summable (fun z : ℤ × ℤ => f₁ z.1 * f₂ z.2) :=
    hs₁.mul_of_nonneg hs₂ (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun z => (z.2, z.2 + z.1)
      invFun := fun z => (z.2 - z.1, z.1)
      left_inv := fun z => by ext <;> simp
      right_inv := fun z => by ext <;> simp }
  have hse : Summable (fun z : ℤ × ℤ => f₁ (e z).1 * f₂ (e z).2) :=
    (e.summable_iff (f := fun z : ℤ × ℤ => f₁ z.1 * f₂ z.2)).mpr hsp
  have hout := ((summable_prod_of_nonneg (fun z => mul_nonneg (Real.exp_pos _).le
    (Real.exp_pos _).le)).mp hse).2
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
  refine (hout.mul_left ((√w₁)⁻¹ * (√w₂)⁻¹)).congr fun m => ?_
  change (√w₁)⁻¹ * (√w₂)⁻¹ * ∑' n : ℤ, f₁ (e (m, n)).1 * f₂ (e (m, n)).2 = _
  simp_rw [hpt m]
  rw [tsum_mul_left, tbG, hsq]
  field_simp

/-- **Merge identity for `k+1` equal frequencies.** A product of theta factors at one
frequency with real phases is a countable non-negative mixture of single factors at the
harmonic width `W`, `W⁻¹ = Σ wᵢ⁻¹`, with real phases. -/
theorem tbG_prod_mixture : ∀ (k : ℕ) (w a : Fin (k + 1) → ℝ), (∀ i, 0 < w i) →
    ∃ (ι : Type) (W : ℝ) (p b : ι → ℝ), 0 < W ∧ W⁻¹ = ∑ i, (w i)⁻¹ ∧ (∀ j, 0 ≤ p j) ∧
      ∀ t, Summable (fun j => p j * tbG W (t - b j)) ∧
        ∏ i, tbG (w i) (t - a i) = ∑' j, p j * tbG W (t - b j)
  | 0, w, a, hw => by
    refine ⟨Unit, w 0, fun _ => 1, fun _ => a 0, hw 0, by simp, fun _ => zero_le_one,
      fun t => ⟨(hasSum_fintype _).summable, ?_⟩⟩
    simp
  | k + 1, w, a, hw => by
    obtain ⟨ι, W, p, b, hW, hWinv, hp, hmix⟩ :=
      tbG_prod_mixture k (fun i => w i.succ) (fun i => a i.succ) (fun i => hw i.succ)
    have h0 := hw 0
    let q : ι × ℤ → ℝ := fun z => p z.1 * ((√(W + w 0))⁻¹ *
      Real.exp (-(π / (W + w 0) * (b z.1 - a 0 - z.2) ^ 2)))
    let b' : ι × ℤ → ℝ := fun z => (w 0 * b z.1 + W * (a 0 + z.2)) / (W + w 0)
    have hW' : 0 < W * w 0 / (W + w 0) := by positivity
    refine ⟨ι × ℤ, W * w 0 / (W + w 0), q, b', hW', ?_, fun z => ?_, fun t => ?_⟩
    · rw [Fin.sum_univ_succ, ← hWinv]
      field_simp
    · have := hp z.1
      positivity
    · have hterm : ∀ z : ι × ℤ, q z * tbG (W * w 0 / (W + w 0)) (t - b' z) =
          p z.1 * ((√(W + w 0))⁻¹ * Real.exp (-(π / (W + w 0) * (b z.1 - a 0 - z.2) ^ 2)) *
            tbG (W * w 0 / (W + w 0)) (t - (w 0 * b z.1 + W * (a 0 + z.2)) / (W + w 0))) :=
        fun z => by simp only [q, b']; ring
      have hinner : ∀ j : ι, ∑' m : ℤ, q (j, m) * tbG (W * w 0 / (W + w 0)) (t - b' (j, m)) =
          p j * tbG W (t - b j) * tbG (w 0) (t - a 0) := by
        intro j
        simp_rw [hterm]
        rw [tsum_mul_left, ← tbG_mul_tbG hW h0]
        ring
      have hnn : 0 ≤ fun z : ι × ℤ => q z * tbG (W * w 0 / (W + w 0)) (t - b' z) := by
        intro z
        have := hp z.1
        have := tbG_pos hW' (t - b' z)
        simp only [Pi.zero_apply, q]
        positivity
      have hS : Summable fun z : ι × ℤ => q z * tbG (W * w 0 / (W + w 0)) (t - b' z) := by
        refine (summable_prod_of_nonneg hnn).mpr ⟨fun j => ?_, ?_⟩
        · simp_rw [hterm]
          exact (summable_tbG_merge hW h0 t (b j) (a 0)).mul_left (p j)
        · simp_rw [hinner]
          exact ((hmix t).1.mul_right (tbG (w 0) (t - a 0)))
      refine ⟨hS, ?_⟩
      rw [Fin.prod_univ_succ, (hmix t).2, hS.tsum_prod]
      simp_rw [hinner]
      rw [← tsum_mul_left]
      exact tsum_congr fun j => by ring

end

end Erdos142Lean.CapSet.BigJump
