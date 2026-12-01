/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.ThetaBohrGLC

/-!
# The spectral inputs of Theorem GLC for theta-Bohr data (`docs/BIGJUMP_GENERAL.md` §30)

`ThetaBohrGLC` reduces Theorem GLC for theta-Bohr data to the three spectral fields of
`GLCSpectral` (`poisson`, `half`, `capture`) and the re-smoothing map (Theorem Q). This file
proves the spectral fields, using finite residue-class sums in place of multi-dimensional
Poisson summation.

* `sum_wt_char`: `Σ_x wt(x) e(φx/N) = N Σ_{ζ ∈ Z_φ} P_w(ζ) e(-ζ·a/N)`, where
  `P_w(ζ) = ∏ᵢ Ψ_{wᵢ}(ζᵢ)` and `Z_φ = {ζ : Σ ζᵢ γᵢ + φ = 0}`.
* `tbPsi_rpow_le`: `Ψ_w(ζ)^p ≤ Ψ_{pw}(ζ)` for `0 < p ≤ 1`.
* `sum_wt_ge`, `tbT_le_zero`: the denominator and coset-versus-lattice bounds.
* `thetaGLCSpectral`: the `GLCSpectral` structure for `ThetaData` under `tbSmooth`.
* `glc_assembled_theta`: Theorem GLC for theta-Bohr data, conditional only on Theorem Q.
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset Real

noncomputable section

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem addChar_sum_eq_prod {ι : Type*} (s : Finset ι) (ψ : AddChar (ZMod N) ℂ)
    (t : ι → ZMod N) : ψ (∑ i ∈ s, t i) = ∏ i ∈ s, ψ (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, AddChar.map_add_eq_mul, ih]

variable (N) in
/-- Residue-class product weight `P_u(ζ) = ∏ᵢ Ψ_{uᵢ}(ζᵢ)`. -/
def tbP {n : ℕ} (u : Fin n → ℝ) (ζ : Fin n → ZMod N) : ℝ := ∏ i, tbPsi N (u i) (ζ i)

variable (N) in
/-- The residue coset `Z_φ = {ζ : ∑ ζᵢ γᵢ + φ = 0}`. -/
def tbCoset {n : ℕ} (γ : Fin n → ZMod N) (φ : ZMod N) : Finset (Fin n → ZMod N) :=
  univ.filter fun ζ => ∑ i, ζ i * γ i + φ = 0

theorem sum_stdAddChar_mul (b : ZMod N) :
    ∑ x : ZMod N, ZMod.stdAddChar (b * x) = if b = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod N) ℂ)) b
    (ZMod.isPrimitive_stdAddChar N)
  simp_rw [mul_comm b]
  rw [h, ZMod.card]
  split_ifs <;> simp

/-- **Finite Fourier expansion of a theta-Bohr weight.** -/
theorem sum_wt_char (d : ThetaData N) (φ : ZMod N) :
    ∑ x, (d.wt x : ℂ) * ZMod.stdAddChar (φ * x) =
      (N : ℂ) * ∑ ζ ∈ tbCoset N d.γ φ,
        (tbP N d.w ζ : ℂ) * ZMod.stdAddChar (-(∑ i, ζ i * d.a i)) := by
  have h1 : ∀ x, (d.wt x : ℂ) = ∑ ζ : Fin d.n → ZMod N,
      (tbP N d.w ζ : ℂ) * ZMod.stdAddChar ((∑ i, ζ i * d.γ i) * x) *
        ZMod.stdAddChar (-(∑ i, ζ i * d.a i)) := by
    intro x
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
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum, tbCoset, Finset.sum_filter]
  refine sum_congr rfl fun ζ _ => ?_
  have h2 : ∀ x : ZMod N, (tbP N d.w ζ : ℂ) * ZMod.stdAddChar (∑ i, ζ i * d.γ i * x) *
      ZMod.stdAddChar (-(∑ i, ζ i * d.a i)) * ZMod.stdAddChar (φ * x) =
      ((tbP N d.w ζ : ℂ) * ZMod.stdAddChar (-(∑ i, ζ i * d.a i))) *
        ZMod.stdAddChar ((∑ i, ζ i * d.γ i + φ) * x) := by
    intro x
    rw [add_mul, AddChar.map_add_eq_mul, Finset.sum_mul]
    ring
  simp_rw [h2]
  rw [← Finset.mul_sum, sum_stdAddChar_mul]
  split_ifs <;> ring

/-! ### Residue-class weights -/

theorem tbPsi_pos {w : ℝ} (hw : 0 < w) (ζ : ZMod N) : 0 < tbPsi N w ζ := by
  have h := le_tbPsi (N := N) hw (ζ.val : ℤ)
  have hc : (((ζ.val : ℤ)) : ZMod N) = ζ := by simp
  rw [hc] at h
  exact (tbGw_pos w _).trans_le h

omit [NeZero N] in
theorem one_le_tbPsi_zero {w : ℝ} (hw : 0 < w) : 1 ≤ tbPsi N w 0 := by
  simpa [tbGw] using le_tbPsi (N := N) hw 0

theorem rpow_eq_mul_rpow_sub_one {x : ℝ} (hx : 0 < x) (p : ℝ) : x ^ p = x * x ^ (p - 1) := by
  conv_lhs => rw [show p = 1 + (p - 1) by ring]
  rw [Real.rpow_add hx, Real.rpow_one]

/-- **Subadditivity of residue masses.** `Ψ_w(ζ)^p ≤ Ψ_{pw}(ζ)` for `0 < p ≤ 1`. -/
theorem tbPsi_rpow_le {w p : ℝ} (hw : 0 < w) (hp0 : 0 < p) (hp1 : p ≤ 1) (ζ : ZMod N) :
    tbPsi N w ζ ^ p ≤ tbPsi N (p * w) ζ := by
  have hS : 0 < tbPsi N w ζ := tbPsi_pos hw ζ
  have hpw : 0 < p * w := mul_pos hp0 hw
  have hterm : ∀ m : ℤ, (if (m : ZMod N) = ζ then tbGw w m else 0) * tbPsi N w ζ ^ (p - 1) ≤
      (if (m : ZMod N) = ζ then tbGw (p * w) m else 0) := by
    intro m
    split_ifs with hm
    · have hle : tbGw w m ≤ tbPsi N w ζ := by
        have := le_tbPsi (N := N) hw m; rwa [hm] at this
      have hpos := tbGw_pos w m
      have h1 : tbPsi N w ζ ^ (p - 1) ≤ tbGw w m ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
      have h2 : tbGw (p * w) m = tbGw w m ^ p := by
        unfold tbGw; rw [← Real.exp_mul]; ring_nf
      rw [h2, rpow_eq_mul_rpow_sub_one hpos]
      exact mul_le_mul_of_nonneg_left h1 hpos.le
    · simp
  calc tbPsi N w ζ ^ p = tbPsi N w ζ * tbPsi N w ζ ^ (p - 1) := rpow_eq_mul_rpow_sub_one hS p
    _ = ∑' m : ℤ, (if (m : ZMod N) = ζ then tbGw w m else 0) * tbPsi N w ζ ^ (p - 1) := by
        rw [tsum_mul_right]; rfl
    _ ≤ ∑' m : ℤ, (if (m : ZMod N) = ζ then tbGw (p * w) m else 0) :=
        Summable.tsum_le_tsum hterm ((summable_tbPsi_term hw ζ).mul_right _)
          (summable_tbPsi_term hpw ζ)
    _ = tbPsi N (p * w) ζ := rfl

theorem tbP_pos {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) (ζ : Fin n → ZMod N) :
    0 < tbP N u ζ :=
  prod_pos fun i _ => tbPsi_pos (hu i) _

omit [NeZero N] in
theorem one_le_tbP_zero {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) : 1 ≤ tbP N u 0 := by
  have h := Finset.prod_le_prod (s := univ) (f := fun _ : Fin n => (1 : ℝ))
    (g := fun i => tbPsi N (u i) 0) (fun _ _ => zero_le_one)
    (fun i _ => one_le_tbPsi_zero (hu i))
  simpa [tbP] using h

theorem tbP_rpow_le {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (ζ : Fin n → ZMod N) : tbP N u ζ ^ p ≤ tbP N (fun i => p * u i) ζ := by
  rw [tbP, ← Real.finsetProd_rpow _ _ (fun i _ => tbPsi_nonneg _ _)]
  exact Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (tbPsi_nonneg _ _) _)
    (fun i _ => tbPsi_rpow_le (hu i) hp0 hp1 _)

variable (N) in
/-- The coset mass `T_u(φ) = Σ_{ζ ∈ Z_φ} P_u(ζ)`. -/
def tbT {n : ℕ} (u : Fin n → ℝ) (γ : Fin n → ZMod N) (φ : ZMod N) : ℝ :=
  ∑ ζ ∈ tbCoset N γ φ, tbP N u ζ

theorem zero_mem_tbCoset {n : ℕ} (γ : Fin n → ZMod N) : (0 : Fin n → ZMod N) ∈ tbCoset N γ 0 := by
  simp [tbCoset]

theorem tbP_le_tbT {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) {γ : Fin n → ZMod N}
    {φ : ZMod N} {ζ : Fin n → ZMod N} (hζ : ζ ∈ tbCoset N γ φ) : tbP N u ζ ≤ tbT N u γ φ :=
  Finset.single_le_sum (fun ζ _ => (tbP_pos hu ζ).le) hζ

/-! ### Consequences of the expansion -/

theorem norm_sum_wt_char_le (d : ThetaData N) (φ : ZMod N) :
    ‖∑ x, (d.wt x : ℂ) * ZMod.stdAddChar (φ * x)‖ ≤ N * tbT N d.w d.γ φ := by
  rw [sum_wt_char, norm_mul, Complex.norm_natCast, tbT]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (Nat.cast_nonneg _)
  refine sum_congr rfl fun ζ _ => ?_
  rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (tbP_pos d.w_pos ζ)]

/-- **Denominator bound.** `Σ_x wt(x) ≥ N (2 P_w(0) - T_w(0))`. -/
theorem sum_wt_ge (d : ThetaData N) :
    N * (2 * tbP N d.w 0 - tbT N d.w d.γ 0) ≤ ∑ x, d.wt x := by
  have hE := sum_wt_char d 0
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one] at hE
  have hre := congrArg Complex.re hE
  rw [← Complex.ofReal_sum, Complex.ofReal_re, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul, Complex.re_sum] at hre
  rw [hre]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h0 := zero_mem_tbCoset (N := N) d.γ
  rw [tbT, ← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, neg_zero, AddChar.map_zero_eq_one,
    mul_one, Complex.ofReal_re]
  have : -∑ ζ ∈ (tbCoset N d.γ 0).erase 0, tbP N d.w ζ ≤
      ∑ ζ ∈ (tbCoset N d.γ 0).erase 0,
        ((tbP N d.w ζ : ℂ) * ZMod.stdAddChar (-∑ i, ζ i * d.a i)).re := by
    rw [← Finset.sum_neg_distrib]
    refine sum_le_sum fun ζ _ => ?_
    rw [Complex.re_ofReal_mul]
    have h1 := Complex.abs_re_le_norm (ZMod.stdAddChar (-∑ i, ζ i * d.a i))
    rw [AddChar.norm_apply] at h1
    have h2 := (abs_le.mp h1).1
    have hp := (tbP_pos d.w_pos ζ).le
    nlinarith
  linarith

/-- Phase-free theta-Bohr data with widths `p w`. -/
def ThetaData.pf (d : ThetaData N) {p : ℝ} (hp : 0 < p) : ThetaData N :=
  ⟨d.n, d.γ, fun i => p * d.w i, 0, fun i => mul_pos hp (d.w_pos i)⟩

theorem sum_pf_char (d : ThetaData N) {p : ℝ} (hp : 0 < p) (φ : ZMod N) :
    ∑ x, ((d.pf hp).wt x : ℂ) * ZMod.stdAddChar (φ * x) =
      (N : ℂ) * (tbT N (fun i => p * d.w i) d.γ φ : ℂ) := by
  rw [sum_wt_char, tbT, Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun ζ _ => ?_
  simp [ThetaData.pf]

theorem sum_pf (d : ThetaData N) {p : ℝ} (hp : 0 < p) :
    ∑ x, (d.pf hp).wt x = N * tbT N (fun i => p * d.w i) d.γ 0 := by
  have h := sum_pf_char d hp 0
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one] at h
  exact_mod_cast h

/-- **Coset mass at most lattice mass.** -/
theorem tbT_le_zero (d : ThetaData N) {p : ℝ} (hp : 0 < p) (φ : ZMod N) :
    tbT N (fun i => p * d.w i) d.γ φ ≤ tbT N (fun i => p * d.w i) d.γ 0 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h := congrArg norm (sum_pf_char d hp φ)
  have hT : 0 ≤ tbT N (fun i => p * d.w i) d.γ φ :=
    sum_nonneg fun ζ _ => (tbP_pos (fun i => mul_pos hp (d.w_pos i)) ζ).le
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT] at h
  have hle : ‖∑ x, ((d.pf hp).wt x : ℂ) * ZMod.stdAddChar (φ * x)‖ ≤ ∑ x, (d.pf hp).wt x := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
    rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ((d.pf hp).wt_pos x)]
  rw [h, sum_pf] at hle
  exact le_of_mul_le_mul_left hle hN

/-! ### The three spectral fields -/

variable (N) in
/-- `ε`-smoothness at widths `w`, `w/2` and `c²w`: the lattice masses are at most `1+ε`. -/
def tbSmooth (ε c : ℝ) (d : ThetaData N) : Prop :=
  tbT N d.w d.γ 0 ≤ 1 + ε ∧ tbT N (fun i => (1 / 2) * d.w i) d.γ 0 ≤ 1 + ε ∧
    tbT N (fun i => c ^ 2 * d.w i) d.γ 0 ≤ 1 + ε

theorem tbT_zero_pos {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) (γ : Fin n → ZMod N) :
    0 < tbT N u γ 0 :=
  zero_lt_one.trans_le ((one_le_tbP_zero hu).trans (tbP_le_tbT hu (zero_mem_tbCoset γ)))

/-- **Poisson field.** `|ν̂(φ)| ≤ (1-ε)⁻¹ T_w(φ)` when `T_w(0) ≤ 1+ε`. -/
theorem norm_nrmHat_wt_le (d : ThetaData N) {ε : ℝ} (hε1 : ε < 1)
    (hsm : tbT N d.w d.γ 0 ≤ 1 + ε) (φ : ZMod N) :
    ‖nrmHat d.wt φ‖ ≤ (1 - ε)⁻¹ * tbT N d.w d.γ φ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hP := one_le_tbP_zero (N := N) d.w_pos
  have hε' : 0 < 1 - ε := by linarith
  have hden : N * (1 - ε) ≤ ∑ x, d.wt x := by
    refine le_trans ?_ (sum_wt_ge d)
    exact mul_le_mul_of_nonneg_left (by linarith) hN.le
  have hdpos : 0 < ∑ x, d.wt x := (mul_pos hN hε').trans_le hden
  have hT : 0 ≤ tbT N d.w d.γ φ := sum_nonneg fun ζ _ => (tbP_pos d.w_pos ζ).le
  rw [nrmHat, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdpos,
    div_le_iff₀ hdpos]
  calc ‖∑ x, (d.wt x : ℂ) * ZMod.stdAddChar (φ * x)‖ ≤ N * tbT N d.w d.γ φ :=
        norm_sum_wt_char_le d φ
    _ = (1 - ε)⁻¹ * tbT N d.w d.γ φ * (N * (1 - ε)) := by field_simp
    _ ≤ (1 - ε)⁻¹ * tbT N d.w d.γ φ * ∑ x, d.wt x :=
        mul_le_mul_of_nonneg_left hden (by positivity)

/-- Extension of `ζ : Fin n → ZMod N` by zero, to index all lattices in one type. -/
def tbExt {n : ℕ} (ζ : Fin n → ZMod N) : ℕ → ZMod N := fun k => if h : k < n then ζ ⟨k, h⟩ else 0

omit [NeZero N] in
theorem tbExt_restrict {n : ℕ} (ζ : Fin n → ZMod N) : (fun i : Fin n => tbExt ζ i) = ζ :=
  funext fun i => by simp [tbExt, i.isLt]

variable (N) in
/-- The embedding `ζ ↦ tbExt ζ`. -/
def tbEmb (n : ℕ) : (Fin n → ZMod N) ↪ (ℕ → ZMod N) :=
  ⟨tbExt, fun ζ ζ' h => by rw [← tbExt_restrict ζ, ← tbExt_restrict ζ', h]⟩

variable (N) in
/-- The Gaussian exponent `q(ζ) = -log P_w(ζ)`. -/
def tbQ (d : ThetaData N) (v : ℕ → ZMod N) : ℝ := -Real.log (tbP N d.w fun i : Fin d.n => v i)

omit [NeZero N] in
theorem tbQ_emb (d : ThetaData N) (ζ : Fin d.n → ZMod N) :
    tbQ N d (tbEmb N d.n ζ) = -Real.log (tbP N d.w ζ) := by
  change -Real.log (tbP N d.w fun i => tbExt ζ i) = _
  rw [tbExt_restrict]

theorem exp_mul_tbQ_emb (d : ThetaData N) (r : ℝ) (ζ : Fin d.n → ZMod N) :
    Real.exp (-(r * tbQ N d (tbEmb N d.n ζ))) = tbP N d.w ζ ^ r := by
  rw [tbQ_emb, Real.rpow_def_of_pos (tbP_pos d.w_pos ζ)]
  ring_nf

theorem sum_exp_tbQ (d : ThetaData N) (φ : ZMod N) :
    ∑ v ∈ (tbCoset N d.γ φ).map (tbEmb N d.n), Real.exp (-tbQ N d v) = tbT N d.w d.γ φ := by
  rw [Finset.sum_map, tbT]
  refine sum_congr rfl fun ζ _ => ?_
  have h := exp_mul_tbQ_emb d 1 ζ
  rw [one_mul, Real.rpow_one] at h
  exact h

/-- **Half field.** `Σ_F e^{-q/2} ≤ T_{w/2}(0)`. -/
theorem sum_exp_half_tbQ_le (d : ThetaData N) (φ : ZMod N) :
    ∑ v ∈ (tbCoset N d.γ φ).map (tbEmb N d.n), Real.exp (-(tbQ N d v / 2)) ≤
      tbT N (fun i => (1 / 2) * d.w i) d.γ 0 := by
  rw [Finset.sum_map]
  refine le_trans ?_ (tbT_le_zero d (by norm_num : (0 : ℝ) < 1 / 2) φ)
  refine sum_le_sum fun ζ _ => ?_
  have h := exp_mul_tbQ_emb d (1 / 2) ζ
  rw [show tbQ N d (tbEmb N d.n ζ) / 2 = 1 / 2 * tbQ N d (tbEmb N d.n ζ) by ring, h]
  exact tbP_rpow_le d.w_pos (by norm_num) (by norm_num) ζ

theorem nrmHat_pf (d : ThetaData N) {p : ℝ} (hp : 0 < p) (φ : ZMod N) :
    nrmHat (d.pf hp).wt φ =
      ((tbT N (fun i => p * d.w i) d.γ φ / tbT N (fun i => p * d.w i) d.γ 0 : ℝ) : ℂ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hT := (tbT_zero_pos (N := N) (fun i => mul_pos hp (d.w_pos i)) d.γ).ne'
  rw [nrmHat, sum_pf_char, sum_pf]
  push_cast
  have hT' : (tbT N (fun i => p * d.w i) d.γ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  field_simp

/-- **Capture field.** For `ζ ∈ Z_φ`, `Re ν̂_{B'}(φ) ≥ e^{-c² q(ζ)} / (1+ε)`. -/
theorem capture_pf (d : ThetaData N) {ε c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hsm : tbT N (fun i => c ^ 2 * d.w i) d.γ 0 ≤ 1 + ε) (φ : ZMod N)
    (v : ℕ → ZMod N) (hv : v ∈ (tbCoset N d.γ φ).map (tbEmb N d.n)) :
    Real.exp (-(c ^ 2 * tbQ N d v)) / (1 + ε) ≤ (nrmHat (d.pf (pow_pos hc0 2)).wt φ).re := by
  obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_map.mp hv
  have hc2 : 0 < c ^ 2 := pow_pos hc0 2
  have hc21 : c ^ 2 ≤ 1 := pow_le_one₀ hc0.le hc1
  have hu : ∀ i, 0 < c ^ 2 * d.w i := fun i => mul_pos hc2 (d.w_pos i)
  have hT0 := tbT_zero_pos (N := N) hu d.γ
  have hTφ : 0 ≤ tbT N (fun i => c ^ 2 * d.w i) d.γ φ :=
    sum_nonneg fun ζ _ => (tbP_pos hu ζ).le
  rw [nrmHat_pf, Complex.ofReal_re, exp_mul_tbQ_emb]
  calc tbP N d.w ζ ^ c ^ 2 / (1 + ε) ≤ tbT N (fun i => c ^ 2 * d.w i) d.γ φ / (1 + ε) :=
        div_le_div_of_nonneg_right ((tbP_rpow_le d.w_pos hc2 hc21 ζ).trans
          (tbP_le_tbT hu hζ)) (hT0.trans_le hsm).le
    _ ≤ _ := div_le_div_of_nonneg_left hTφ hT0 hsm

/-- **The spectral fields of Theorem GLC for theta-Bohr data, discharged.** Given any
re-smoothing map (Theorem Q), `ThetaData` with the smoothness predicate `tbSmooth` carries a
`GLCSpectral` structure: `poisson`, `half` and `capture` are all proved. -/
def thetaGLCSpectral (X : Finset (ZMod N)) {ε c : ℝ} (requot : ThetaData N → ThetaData N)
    (hsm : ∀ d, tbSmooth N ε c (requot d))
    (hratio : ∀ d, relRatio X d.wt ≤ relRatio X (requot d).wt)
    (hε1 : ε < 1) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    GLCSpectral N (ThetaData.toGLCSystem X (tbSmooth N ε c) requot hsm hratio) ε c where
  ι := ℕ → ZMod N
  F d φ := (tbCoset N (ThetaData.γ d) φ).map (tbEmb N (ThetaData.n d))
  q d v := tbQ N d v
  Bp d := (ThetaData.pf d (pow_pos hc0 2)).wt
  poisson d hd φ :=
    (norm_nrmHat_wt_le d hε1 hd.1 φ).trans_eq (congrArg _ (sum_exp_tbQ d φ).symm)
  half d hd φ := (sum_exp_half_tbQ_le d φ).trans hd.2.1
  capture d hd φ v hv := capture_pf d hc0 hc1 hd.2.2 φ v hv

/-- **Theorem GLC for theta-Bohr data, conditional on a global re-smoothing.** With the
spectral fields discharged by `thetaGLCSpectral`, the remaining inputs are the re-smoothing map
`requot` and its two properties (smoothness of the output, and no loss of relative mass).

*Superseded* by `glc_theta` (`ThetaBohrQuotient`, §32) and `glc_general` (`ThetaBohrGeneral`,
§34): the hypotheses here ask for re-smoothing of *every* datum, which appears unsatisfiable
within `ThetaData` (§32); `glc_theta` only asks it on births of smooth data. -/
theorem glc_assembled_theta (hN : 2 < N) (X : Finset (ZMod N)) {ε c ν η ξ : ℝ}
    (requot : ThetaData N → ThetaData N) (hsm : ∀ d, tbSmooth N ε c (requot d))
    (hratio : ∀ d, relRatio X d.wt ≤ relRatio X (requot d).wt)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hεν : ε ≤ ν / 2) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : c ^ 2 * (2 * Real.log (2 * (1 + ε) / ((1 - ε) * η))) ≤ ν / 2)
    (d₀ : ThetaData N) (hd₀ : tbSmooth N ε c d₀) (hξ0 : 0 < ξ)
    (hξ : ξ ≤ relRatio X d₀.wt) :
    ∃ m : ℕ, ∃ d : ThetaData N,
      ReachIn (ThetaData.toGLCSystem X (tbSmooth N ε c) requot hsm hratio).Step m d₀ d ∧
      tbSmooth N ε c d ∧
      ξ * (1 + glcKappa0 * η ^ 2) ^ m ≤ relRatio X d.wt ∧
      (m : ℝ) ≤ 2 * Real.log (1 / ξ) / (glcKappa0 * η ^ 2) ∧
      (∀ φ, η ≤ ‖relHat X d.wt φ‖ → η / 2 ≤ ‖nrmHat d.wt φ‖) ∧
      (∀ φ, η ≤ ‖relHat X d.wt φ‖ → 1 - ν ≤ (nrmHat (d.pf (pow_pos hc0 2)).wt φ).re) :=
  glc_assembled hN _ (thetaGLCSpectral X requot hsm hratio hε1 hc0 hc1) hε0 hε1 hεν hη hη1 hc
    d₀ hd₀ hξ0 hξ

end

end Erdos142Lean.CapSet.BigJump
