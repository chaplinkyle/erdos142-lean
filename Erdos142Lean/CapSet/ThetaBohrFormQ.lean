/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.ThetaBohrPlace

/-!
# Births, a packing-to-collision comparison, and tail smoothness for Theorem Q
(`docs/BIGJUMP_GENERAL.md` §50)

* `formTheta1`, `formTheta1_eq_tbFac`: the rank-one form theta is the
  one-dimensional theta-Bohr factor `tbFac`.
* `formTheta_block`: if the first row of `L` vanishes, the rank-`(n+1)` form
  theta factors as a product of a rank-one factor and a rank-`n` form theta.
* `FormData.append`, `FormData.birth`: append a new frequency (block-diagonal,
  positive definite) and realise a birth `wt · tbFac(θx-s)` as a `FormData`.
* `gColl_le_one`, `GData.sum_wt_le`, `gColl_ge_div_mass`: Cauchy-Schwarz and a
  packing mass `M` give an absolute lower bound on `gColl` in terms of `M` and
  `gT`. The majorant `M` is controlled by `formDetSize` via `tsum_gq_le_prod`.
  This is not a ratio `K` between two data of shape `T^{-r}`.
* `gColl_birth_ge`: a birth has `gColl` at least a constant factor times the
  old `gColl`, with explicit `K = (tbFac_ge / tbTheta 1)²`.
* `gT_le_theta_mass`, `gSmooth_of_theta_mass`, `gSmooth_of_packing`: smoothness
  follows from a bound on the three theta masses, and those masses are
  controlled by `form_tail_le_prod` under a packing hypothesis.
* `dropFirst_gSmooth`: fibre tails share `P` and `gT` (only the phase `a`
  depends on the fibre index), so the tail picked by `exists_fibre_ratio` is
  smooth iff the residual form is.
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset Matrix Real

noncomputable section

variable {N : ℕ} [NeZero N]

/-! ### Rank-one form theta and `tbFac` -/

/-- The rank-one real theta `Σ_k e^{-π c k²} cos(2π k u)`. -/
def formTheta1 (c u : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-(π * c * (k : ℝ) ^ 2)) * Real.cos (2 * π * (k : ℝ) * u)

omit [NeZero N] in
theorem funUnique_fin_one (k : Fin 1 → ℤ) :
    Equiv.funUnique (Fin 1) ℤ k = k 0 := by
  change k default = k 0
  rw [Fin.default_eq_zero]

omit [NeZero N] in
theorem formTheta_one (c : Fin 1 → ℝ) (L : Fin 1 → Fin 1 → ℝ) (u : Fin 1 → ℝ) :
    formTheta 1 c L u = formTheta1 (c 0) (u 0) := by
  unfold formTheta formTheta1
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  set f := fun a : ℤ =>
      Real.exp (-(π * c 0 * (a : ℝ) ^ 2)) *
        Real.cos (2 * π * (a : ℝ) * u 0)
  rw [← e.tsum_eq f]
  refine tsum_congr fun k => ?_
  have hgq : gq 1 c L k = c 0 * (k 0 : ℝ) ^ 2 := by simp [gq]
  have hsum : ∑ i, (k i : ℝ) * u i = (k 0 : ℝ) * u 0 :=
    Fin.sum_univ_one _
  have he : e k = k 0 := funUnique_fin_one k
  rw [hgq, hsum, he]
  -- Associations: `π * (c 0 * k²)` versus `π * c 0 * k²`, and likewise for the cosine.
  change Real.exp (-(π * (c 0 * (k 0 : ℝ) ^ 2))) *
      Real.cos (2 * π * ((k 0 : ℝ) * u 0)) = f (k 0)
  unfold f
  refine congr_arg₂ (· * ·) ?_ ?_ <;> congr 1 <;> ring

omit [NeZero N] in
theorem summable_formTheta1C {c : ℝ} (hc : 0 < c) (u : ℝ) :
    Summable fun k : ℤ =>
      Complex.exp (((-(π * c * (k : ℝ) ^ 2) : ℝ) : ℂ) +
        ((2 * π * (k : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  have h := summable_formTermC (c := fun _ : Fin 1 => c) (fun _ => hc)
    (fun _ _ => 0) (fun _ => u)
  refine (e.summable_iff (f := fun a : ℤ =>
      Complex.exp (((-(π * c * (a : ℝ) ^ 2) : ℝ) : ℂ) +
        ((2 * π * (a : ℝ) * u : ℝ) : ℂ) * Complex.I))).mp (h.congr fun k => ?_)
  have hgq : gq 1 (fun _ => c) (fun _ _ => 0) k = c * (k 0 : ℝ) ^ 2 := by
    simp [gq]
  have hsum : ∑ i, (k i : ℝ) * u = (k 0 : ℝ) * u := Fin.sum_univ_one _
  have he : e k = k 0 := funUnique_fin_one k
  simp only [formTermC, hgq, hsum, Function.comp_apply, he]
  congr 1
  push_cast
  ring

omit [NeZero N] in
theorem formTheta1_eq_re {c u : ℝ} (hc : 0 < c) :
    formTheta1 c u =
      (∑' k : ℤ, Complex.exp (((-(π * c * (k : ℝ) ^ 2) : ℝ) : ℂ) +
        ((2 * π * (k : ℝ) * u : ℝ) : ℂ) * Complex.I)).re := by
  have hs := summable_formTheta1C hc u
  rw [formTheta1, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hs]
  refine tsum_congr fun k => ?_
  rw [Complex.reCLM_apply, re_cexp_real]

omit [NeZero N] in
theorem cexp_gauss_eq {c θ : ℝ} (k : ℤ) :
    Complex.exp (-π * (c : ℂ) * (k : ℂ) ^ 2 +
      2 * π * (Complex.I * (θ : ℂ)) * k) =
      Complex.exp (((-(π * c * (k : ℝ) ^ 2) : ℝ) : ℂ) +
        ((2 * π * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
  congr 1
  push_cast
  ring

theorem formTheta1_eq_tbFac {w : ℝ} (hw : 0 < w) (y : ZMod N) :
    formTheta1 w ((y.val : ℝ) / N) = tbFac N w y := by
  have hs := summable_formTheta1C hw ((y.val : ℝ) / N)
  have hs' : Summable fun m : ℤ =>
      Complex.exp (-π * (w : ℂ) * (m : ℂ) ^ 2 +
        2 * π * (Complex.I * ((y.val : ℝ) / N : ℝ)) * m) :=
    hs.congr fun k => (cexp_gauss_eq k).symm
  rw [formTheta1_eq_re hw, tbFac, tbFacC_eq_tsum hw y]
  rw [← Complex.reCLM_apply, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hs,
    Complex.reCLM.map_tsum hs']
  refine tsum_congr fun k => ?_
  rw [Complex.reCLM_apply, Complex.reCLM_apply, cexp_gauss_eq]

omit [NeZero N] in
/-- Character form of a phase-shifted rank-one theta. -/
theorem formTheta1_shift_term {w : ℝ} (y : ZMod N) (α : ℝ) (k : ℤ) :
    Complex.exp (((-(π * w * (k : ℝ) ^ 2) : ℝ) : ℂ) +
      ((2 * π * (k : ℝ) * ((y.val : ℝ) / N - α) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(π * w * (k : ℝ) ^ 2) : ℝ) : ℂ) +
        ((2 * π * (k : ℝ) * (((y.val : ℝ) / N)) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(2 * π * (k : ℝ) * α) : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem stdAddChar_intCast_neg (k : ℤ) (s : ZMod N) :
    ZMod.stdAddChar ((k : ZMod N) * (-s)) =
      Complex.exp (((-(2 * π * (k : ℝ) * ((s.val : ℝ) / N)) : ℝ) : ℂ) *
        Complex.I) := by
  rw [mul_neg, AddChar.map_neg_eq_inv, stdAddChar_intCast_mul,
    ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem formTheta1_eq_tbFac_shift {w : ℝ} (hw : 0 < w) (y s : ZMod N) :
    formTheta1 w ((y.val : ℝ) / N - (s.val : ℝ) / N) = tbFac N w (y - s) := by
  have hs := summable_formTheta1C hw ((y.val : ℝ) / N - (s.val : ℝ) / N)
  have hy : Summable fun k : ℤ =>
      Complex.exp (((-(π * w * (k : ℝ) ^ 2) : ℝ) : ℂ) +
        ((2 * π * (k : ℝ) * ((y.val : ℝ) / N) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(2 * π * (k : ℝ) * ((s.val : ℝ) / N)) : ℝ) : ℂ) *
        Complex.I) :=
    hs.congr fun k => formTheta1_shift_term y ((s.val : ℝ) / N) k
  have hys : Summable fun m : ℤ =>
      Complex.exp (-π * (w : ℂ) * (m : ℂ) ^ 2 +
        2 * π * (Complex.I * ((((y - s).val : ℝ) / N : ℝ))) * m) := by
    have h := summable_formTheta1C hw (((y - s).val : ℝ) / N)
    exact h.congr fun k => (cexp_gauss_eq k).symm
  rw [formTheta1_eq_re hw, tbFac, tbFacC_eq_tsum hw (y - s)]
  rw [← Complex.reCLM_apply, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hs,
    Complex.reCLM.map_tsum hys]
  refine tsum_congr fun k => ?_
  rw [Complex.reCLM_apply, Complex.reCLM_apply, formTheta1_shift_term y
    ((s.val : ℝ) / N) k]
  -- Both sides are `Re( e^{-π w k²} e(k y / N) e(-k s / N) )`, written
  -- either with a fractional-part phase or with `stdAddChar (k · (y-s))`.
  have hchar :
      Complex.exp (((-(π * w * (k : ℝ) ^ 2) : ℝ) : ℂ) +
          ((2 * π * (k : ℝ) * ((y.val : ℝ) / N) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(2 * π * (k : ℝ) * ((s.val : ℝ) / N)) : ℝ) : ℂ) *
          Complex.I) =
      Complex.exp (-π * (w : ℂ) * (k : ℂ) ^ 2 +
        2 * π * (Complex.I * ((((y - s).val : ℝ) / N : ℝ))) * k) := by
    have hyk : Complex.exp (((-(π * w * (k : ℝ) ^ 2) : ℝ) : ℂ) +
          ((2 * π * (k : ℝ) * ((y.val : ℝ) / N) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(π * w * (k : ℝ) ^ 2) : ℝ) : ℂ)) *
          ZMod.stdAddChar ((k : ZMod N) * y) := by
      have h := stdAddChar_intCast_mul k y
      rw [h, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hsk : Complex.exp (((-(2 * π * (k : ℝ) * ((s.val : ℝ) / N)) : ℝ) : ℂ) *
          Complex.I) =
        ZMod.stdAddChar ((k : ZMod N) * (-s)) :=
      (stdAddChar_intCast_neg k s).symm
    have hrhs : Complex.exp (-π * (w : ℂ) * (k : ℂ) ^ 2 +
          2 * π * (Complex.I * ((((y - s).val : ℝ) / N : ℝ))) * k) =
        Complex.exp (((-(π * w * (k : ℝ) ^ 2) : ℝ) : ℂ)) *
          ZMod.stdAddChar ((k : ZMod N) * (y - s)) := by
      have h := stdAddChar_intCast_mul k (y - s)
      rw [h, cexp_gauss_eq, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hadd : (k : ZMod N) * (y - s) = (k : ZMod N) * y + (k : ZMod N) * (-s) := by
      ring
    rw [hyk, hsk, hrhs, hadd, AddChar.map_add_eq_mul]
    ring
  rw [hchar]

/-! ### Block-diagonal factorisation -/

omit [NeZero N] in
theorem gq_cons_block {n : ℕ} {c : Fin (n + 1) → ℝ}
    {L : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hL : ∀ j : Fin n, L 0 j.succ = 0) (k' : Fin n → ℤ) (a : ℤ) :
    gq (n + 1) c L (consEquiv n (k', a)) =
      c 0 * (a : ℝ) ^ 2 +
        gq n (fun i => c i.succ) (fun i j => L i.succ j.succ) k' := by
  rw [gq_cons]
  have hsum : ∑ j : Fin n, L 0 j.succ * (k' j : ℝ) = 0 :=
    sum_eq_zero fun j _ => by rw [hL j, zero_mul]
  rw [hsum, add_zero]

omit [NeZero N] in
theorem formTermC_cons_block {n : ℕ} {c : Fin (n + 1) → ℝ}
    {L : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hL : ∀ j : Fin n, L 0 j.succ = 0) (u : Fin (n + 1) → ℝ)
    (k' : Fin n → ℤ) (a : ℤ) :
    formTermC (n + 1) c L u (consEquiv n (k', a)) =
      formTermC 1 (fun _ => c 0) (fun _ _ => 0) (fun _ => u 0)
        (fun _ => a) *
      formTermC n (fun i => c i.succ) (fun i j => L i.succ j.succ)
        (fun i => u i.succ) k' := by
  simp only [formTermC]
  rw [gq_cons_block hL, sum_cons_mul]
  have hgq1 : gq 1 (fun _ => c 0) (fun _ _ => 0) (fun _ => a) =
      c 0 * (a : ℝ) ^ 2 := by simp [gq]
  have hsum1 : ∑ i : Fin 1, ((fun _ : Fin 1 => a) i : ℝ) * u 0 =
      (a : ℝ) * u 0 := Fin.sum_univ_one _
  rw [hgq1, hsum1]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

omit [NeZero N] in
theorem formTermC_one_funUnique (c : ℝ) (u : ℝ) (k : Fin 1 → ℤ) :
    formTermC 1 (fun _ => c) (fun _ _ => 0) (fun _ => u) k =
      formTermC 1 (fun _ => c) (fun _ _ => 0) (fun _ => u)
        (fun _ => k 0) := by
  have hk : k = fun _ => k 0 := by
    ext i
    fin_cases i
    rfl
  rw [hk]

omit [NeZero N] in
theorem formTheta_block {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : ∀ i, 0 < c i)
    {L : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hL : ∀ j : Fin n, L 0 j.succ = 0) (u : Fin (n + 1) → ℝ) :
    formTheta (n + 1) c L u =
      formTheta1 (c 0) (u 0) *
        formTheta n (fun i => c i.succ) (fun i j => L i.succ j.succ)
          (fun i => u i.succ) := by
  have hc0 : ∀ i : Fin 1, 0 < (fun _ : Fin 1 => c 0) i := fun _ => hc 0
  have hc' : ∀ i : Fin n, 0 < c i.succ := fun i => hc i.succ
  refine Complex.ofReal_inj.mp ?_
  rw [Complex.ofReal_mul, ← formThetaC_ofReal hc L u,
    ← formThetaC_ofReal hc' (fun i j => L i.succ j.succ) (fun i => u i.succ),
    ← formTheta_one (fun _ => c 0) (fun _ _ => 0) (fun _ => u 0),
    ← formThetaC_ofReal hc0 (fun _ _ => 0) (fun _ => u 0)]
  have hs := summable_formTermC hc L u
  have hs1 := summable_formTermC hc0 (fun _ _ => 0) (fun _ => u 0)
  have hsn := summable_formTermC hc' (fun i j => L i.succ j.succ)
    (fun i => u i.succ)
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  have hs1z : Summable fun a : ℤ =>
      formTermC 1 (fun _ => c 0) (fun _ _ => 0) (fun _ => u 0)
        (fun _ => a) :=
    (e.summable_iff (f := fun a : ℤ =>
      formTermC 1 (fun _ => c 0) (fun _ _ => 0) (fun _ => u 0)
        (fun _ => a))).mp (hs1.congr fun k => formTermC_one_funUnique _ _ k)
  have hs1n : Summable fun a : ℤ =>
      ‖formTermC 1 (fun _ => c 0) (fun _ _ => 0) (fun _ => u 0)
        (fun _ => a)‖ :=
    (e.summable_iff (f := fun a : ℤ =>
      ‖formTermC 1 (fun _ => c 0) (fun _ _ => 0) (fun _ => u 0)
        (fun _ => a)‖)).mp (hs1.norm.congr fun k =>
          congrArg norm (formTermC_one_funUnique _ _ k))
  have hprod := tsum_mul_tsum_of_summable_norm (R := ℂ) hs1n hsn.norm
  have h1e : ∑' k, formTermC 1 (fun _ => c 0) (fun _ _ => 0)
      (fun _ => u 0) k =
      ∑' a : ℤ, formTermC 1 (fun _ => c 0) (fun _ _ => 0) (fun _ => u 0)
        (fun _ => a) := by
    rw [← e.tsum_eq (fun a : ℤ =>
        formTermC 1 (fun _ => c 0) (fun _ _ => 0) (fun _ => u 0)
          (fun _ => a))]
    exact tsum_congr fun k => formTermC_one_funUnique _ _ k
  have hcons : ∑' k, formTermC (n + 1) c L u k =
      ∑' p : (Fin n → ℤ) × ℤ, formTermC 1 (fun _ => c 0) (fun _ _ => 0)
        (fun _ => u 0) (fun _ => p.2) *
        formTermC n (fun i => c i.succ) (fun i j => L i.succ j.succ)
          (fun i => u i.succ) p.1 := by
    rw [← (consEquiv n).tsum_eq (formTermC (n + 1) c L u)]
    exact tsum_congr fun p => formTermC_cons_block hL u p.1 p.2
  have hswap :
      ∑' p : (Fin n → ℤ) × ℤ, formTermC 1 (fun _ => c 0) (fun _ _ => 0)
          (fun _ => u 0) (fun _ => p.2) *
        formTermC n (fun i => c i.succ) (fun i j => L i.succ j.succ)
          (fun i => u i.succ) p.1 =
      ∑' q : ℤ × (Fin n → ℤ), formTermC 1 (fun _ => c 0) (fun _ _ => 0)
          (fun _ => u 0) (fun _ => q.1) *
        formTermC n (fun i => c i.succ) (fun i j => L i.succ j.succ)
          (fun i => u i.succ) q.2 :=
    (Equiv.prodComm (Fin n → ℤ) ℤ |>.tsum_eq
      (fun q => formTermC 1 (fun _ => c 0) (fun _ _ => 0) (fun _ => u 0)
        (fun _ => q.1) *
        formTermC n (fun i => c i.succ) (fun i j => L i.succ j.succ)
          (fun i => u i.succ) q.2))
  rw [hcons, hswap, ← hprod, h1e]

/-! ### Births as an enlarged `FormData` -/

/-- Block-diagonal enlargement of `L`: the new first row and column vanish. -/
def FormData.appendL (d : FormData N) :
    Fin (d.n + 1) → Fin (d.n + 1) → ℝ :=
  Fin.cons (fun _ => (0 : ℝ)) (fun i => Fin.cons (0 : ℝ) (d.L i))

omit [NeZero N] in
theorem FormData.appendL_zero_succ (d : FormData N) (j : Fin d.n) :
    d.appendL 0 j.succ = 0 := by
  simp [FormData.appendL]

/-- Append a new frequency of width `w > 0` and phase `α`, staying positive
definite (the new `c` is `w` cons the old diagonal). -/
def FormData.append (d : FormData N) (θ : ZMod N) {w : ℝ} (hw : 0 < w)
    (α : ℝ) : FormData N where
  n := d.n + 1
  γ := Fin.cons θ d.γ
  c := Fin.cons w d.c
  L := d.appendL
  a := Fin.cons α d.a
  c_pos := by
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [Fin.cons_zero]
      exact hw
    | succ j _ =>
      rw [Fin.cons_succ]
      exact d.c_pos j

theorem FormData.wt_append (d : FormData N) (θ : ZMod N) {w : ℝ} (hw : 0 < w)
    (α : ℝ) (x : ZMod N) :
    (d.append θ hw α).wt x =
      formTheta1 w (((θ * x).val : ℝ) / N - α) * d.wt x := by
  unfold FormData.wt
  dsimp only [FormData.append]
  have hc : ∀ i : Fin (d.n + 1),
      0 < (Fin.cons w d.c : Fin (d.n + 1) → ℝ) i := by
    intro i
    induction i using Fin.induction with
    | zero =>
      change 0 < w
      exact hw
    | succ j _ =>
      change 0 < d.c j
      exact d.c_pos j
  rw [formTheta_block hc d.appendL_zero_succ]
  have hc0 : (Fin.cons w d.c : Fin (d.n + 1) → ℝ) 0 = w := Fin.cons_zero _ _
  have hu0 :
      ((((Fin.cons θ d.γ : Fin (d.n + 1) → ZMod N) 0 * x).val : ℝ) / N -
          (Fin.cons α d.a : Fin (d.n + 1) → ℝ) 0) =
        ((θ * x).val : ℝ) / N - α := by
    simp [Fin.cons_zero]
  have htail :
      formTheta d.n (fun i => (Fin.cons w d.c : Fin (d.n + 1) → ℝ) i.succ)
        (fun i j => d.appendL i.succ j.succ)
        (fun i => (((Fin.cons θ d.γ : Fin (d.n + 1) → ZMod N) i.succ * x).val : ℝ) / N -
          (Fin.cons α d.a : Fin (d.n + 1) → ℝ) i.succ) =
      formTheta d.n d.c d.L
        (fun i => ((d.γ i * x).val : ℝ) / N - d.a i) := by
    have hc' : (fun i => (Fin.cons w d.c : Fin (d.n + 1) → ℝ) i.succ) = d.c := by
      funext i; exact Fin.cons_succ (α := fun _ => ℝ) w d.c i
    have hL' : (fun i j => d.appendL i.succ j.succ) = d.L := by
      funext i j
      simp [FormData.appendL, Fin.cons_succ]
    have hu' : (fun i =>
          (((Fin.cons θ d.γ : Fin (d.n + 1) → ZMod N) i.succ * x).val : ℝ) / N -
          (Fin.cons α d.a : Fin (d.n + 1) → ℝ) i.succ) =
        fun i => ((d.γ i * x).val : ℝ) / N - d.a i := by
      funext i
      simp [Fin.cons_succ]
    rw [hc', hL', hu']
  rw [hc0, hu0, htail]

/-- The birth of a `FormData` at frequency `θ` and phase `s`, as an enlarged
datum of width `1`. -/
def FormData.birth (d : FormData N) (θ s : ZMod N) : FormData N :=
  d.append θ one_pos ((s.val : ℝ) / N)

theorem FormData.wt_birth (d : FormData N) (θ s x : ZMod N) :
    (d.birth θ s).wt x = d.wt x * tbFac N 1 (θ * x - s) := by
  rw [FormData.birth, FormData.wt_append, formTheta1_eq_tbFac_shift one_pos,
    mul_comm]

/-! ### Packing mass and a `gColl` comparison -/

theorem val_div_N_mem (y : ZMod N) :
    0 ≤ ((y.val : ℝ) / N) ∧ ((y.val : ℝ) / N) < 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  exact (div_lt_one hN).mpr (Nat.cast_lt.mpr (ZMod.val_lt y))

/-- A uniform Poisson lower bound: the nearest lattice term is at distance
at most `1/2`. -/
theorem tbFac_ge {w : ℝ} (hw : 0 < w) (y : ZMod N) :
    (w ^ (1 / 2 : ℝ))⁻¹ *
      Real.exp (-(π / w * (1 / 2 : ℝ) ^ 2)) ≤ tbFac N w y := by
  rw [tbFac, tbFacC_poisson hw, Complex.ofReal_re]
  refine mul_le_mul_of_nonneg_left ?_
    (inv_nonneg.mpr (Real.rpow_nonneg hw.le _))
  set t := ((y.val : ℝ) / N)
  have ht := val_div_N_mem (N := N) y
  have hs := summable_shifted_gauss hw t
  have hπw : 0 ≤ π / w := div_nonneg Real.pi_pos.le hw.le
  by_cases hle : t ≤ (1 / 2 : ℝ)
  · have hsq : (((0 : ℤ) : ℝ) - t) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ ht.1 hle 2
      have heq : (((0 : ℤ) : ℝ) - t) ^ 2 = t ^ 2 := by ring
      rwa [heq]
    refine (hs.le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)).trans' ?_
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsq hπw))
  · have ht' : (1 / 2 : ℝ) < t := lt_of_not_ge hle
    have hsq : (((1 : ℤ) : ℝ) - t) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have : ((1 : ℝ) - t) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr ht.2.le) (by linarith [ht', ht.2]) 2
      have heq : (((1 : ℤ) : ℝ) - t) ^ 2 = ((1 : ℝ) - t) ^ 2 := by ring
      rwa [heq]
    refine (hs.le_tsum (1 : ℤ) (fun _ _ => (Real.exp_pos _).le)).trans' ?_
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsq hπw))

theorem gColl_le_one (d : GData N) : gColl d ≤ 1 := by
  unfold gColl
  have hCS : (∑ x, d.wt x) ^ 2 ≤ (N : ℝ) * ∑ x, d.wt x ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod N)))
      (f := d.wt)
    simpa [card_univ, ZMod.card N] using h
  by_cases h0 : ∑ x, d.wt x ^ 2 = 0
  · simp [h0]
  · have hden : 0 < (N : ℝ) * ∑ x, d.wt x ^ 2 :=
      mul_pos (Nat.cast_pos.mpr (NeZero.pos N))
        (lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0))
    exact (div_le_one hden).mpr hCS

theorem GData.sum_wt_le (d : GData N) :
    (∑ x, d.wt x : ℝ) ≤ (N : ℝ) * d.gT 1 0 := by
  have h : ‖∑ x, (d.wt x : ℂ) * ZMod.stdAddChar ((0 : ZMod N) * x)‖ ≤
      (N : ℝ) * d.gT 1 0 :=
    d.norm_sum_wt_char_le (0 : ZMod N)
  have hs : ∑ x, (d.wt x : ℂ) * ZMod.stdAddChar ((0 : ZMod N) * x) =
      ((∑ x, d.wt x : ℝ) : ℂ) := by
    trans ∑ x, (d.wt x : ℂ)
    · exact sum_congr rfl fun x _ => by
        rw [zero_mul, AddChar.map_zero_eq_one, mul_one]
    · exact (Complex.ofReal_sum _ _).symm
  rw [hs, Complex.norm_real, Real.norm_eq_abs] at h
  exact (le_abs_self (∑ x, d.wt x)).trans h

theorem GData.sum_wt_sq_le_mass (d : GData N) {M : ℝ}
    (hM : ∀ x, d.wt x ≤ M) (_hM0 : 0 ≤ M) :
    ∑ x, d.wt x ^ 2 ≤ M * ∑ x, d.wt x := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hM x) (d.wt_nonneg x)


/-- If `0 ≤ wt ≤ M` and `0 < gT 1 0 ≤ 2`, packing mass yields an absolute
lower bound on `gColl`. This is not a ratio `K` between two data. -/
theorem gColl_ge_div_mass (d : GData N) {M : ℝ}
    (hM : ∀ x, d.wt x ≤ M) (hM0 : 0 ≤ M)
    (hden : 0 < ∑ x, d.wt x ^ 2) (hgT : 0 < d.gT 1 0)
    (hT2 : d.gT 1 0 ≤ 2) :
    ((2 - d.gT 1 0) ^ 2) / (M * d.gT 1 0) ≤ gColl d := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum_nn : 0 ≤ ∑ x, d.wt x := sum_nonneg fun x _ => d.wt_nonneg x
  have hsum_pos : 0 < ∑ x, d.wt x := by
    contrapose! hden
    have hz : ∑ x, d.wt x = 0 := le_antisymm hden hsum_nn
    have hx : ∀ x ∈ univ, d.wt x = 0 :=
      (sum_eq_zero_iff_of_nonneg fun x _ => d.wt_nonneg x).mp hz
    exact le_of_eq (sum_eq_zero fun x hxu => by rw [hx x hxu]; ring)
  have hsq := d.sum_wt_sq_le_mass hM hM0
  have hMpos : 0 < M := by
    refine lt_of_le_of_ne hM0 ?_
    intro hM0'
    have hsq' := d.sum_wt_sq_le_mass hM hM0
    rw [← hM0', zero_mul] at hsq'
    exact hden.not_ge hsq'
  have h2 : 0 ≤ 2 - d.gT 1 0 := sub_nonneg.mpr hT2
  have hge := d.sum_wt_ge
  have hle := d.sum_wt_le
  have hdenN : 0 < N * ∑ x, d.wt x ^ 2 := mul_pos hN hden
  have hlow : (N * (2 - d.gT 1 0)) ^ 2 / (N * (M * ∑ x, d.wt x)) ≤
      gColl d := by
    unfold gColl
    refine div_le_div₀ (sq_nonneg _) ?_ hdenN ?_
    · exact pow_le_pow_left₀ (mul_nonneg hN.le h2) hge 2
    · exact mul_le_mul_of_nonneg_left hsq hN.le
  have hcmp : ((2 - d.gT 1 0) ^ 2) / (M * d.gT 1 0) ≤
      (N * (2 - d.gT 1 0)) ^ 2 / (N * (M * ∑ x, d.wt x)) := by
    have hsumN : 0 < N * (M * ∑ x, d.wt x) :=
      mul_pos hN (mul_pos hMpos hsum_pos)
    rw [div_le_div_iff₀ (mul_pos hMpos hgT) hsumN]
    calc (2 - d.gT 1 0) ^ 2 * (N * (M * ∑ x, d.wt x))
        = (2 - d.gT 1 0) ^ 2 * M * (N * ∑ x, d.wt x) := by ring
      _ ≤ (2 - d.gT 1 0) ^ 2 * M * (N * (N * d.gT 1 0)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hle hN.le)
            (mul_nonneg (sq_nonneg _) hM0)
      _ = (N * (2 - d.gT 1 0)) ^ 2 * (M * d.gT 1 0) := by ring
  exact hcmp.trans hlow

/-- The unnormalised theta mass `Σ_k e^{-π q(k)}`. -/
def formMass {n : ℕ} (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ) : ℝ :=
  ∑' k, Real.exp (-(π * gq n c L k))

omit [NeZero N] in
theorem formMass_le_prod {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) :
    formMass c L ≤
      ∏ i, (c i ^ (1 / 2 : ℝ))⁻¹ * tbTheta (c i)⁻¹ := by
  unfold formMass tbTheta tbGw
  exact tsum_gq_le_prod n c L hc

omit [NeZero N] in
theorem formDetSize_pos {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    0 < formDetSize c :=
  prod_pos fun i _ => Real.rpow_pos_of_pos (hc i) _

omit [NeZero N] in
theorem prod_inv_sqrt_eq {n : ℕ} {c : Fin n → ℝ} (_hc : ∀ i, 0 < c i) :
    (∏ i, (c i ^ (1 / 2 : ℝ))⁻¹) = (formDetSize c)⁻¹ := by
  rw [formDetSize, prod_inv_distrib]

omit [NeZero N] in
theorem formMass_le_det {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) :
    formMass c L ≤ (formDetSize c)⁻¹ * ∏ i, tbTheta (c i)⁻¹ := by
  refine (formMass_le_prod hc L).trans_eq ?_
  rw [← prod_inv_sqrt_eq hc, prod_mul_distrib]

omit [NeZero N] in
theorem FormData.wt_le_pack (d : FormData N) (x : ZMod N) :
    d.wt x ≤ (formDetSize d.c)⁻¹ * ∏ i, tbTheta (d.c i)⁻¹ :=
  (formTheta_le_mass d.c_pos d.L _).trans (formMass_le_det d.c_pos d.L)

/-- Packing-to-collision: the product majorant of `formDetSize` hooks into
`gColl_ge_div_mass`. -/
theorem FormData.gColl_ge_div_pack (d : FormData N)
    (hden : 0 < ∑ x, d.wt x ^ 2)
    (hgT : 0 < (GData.ofForm d).gT 1 0)
    (hT2 : (GData.ofForm d).gT 1 0 ≤ 2) :
    ((2 - (GData.ofForm d).gT 1 0) ^ 2) /
      (((formDetSize d.c)⁻¹ * ∏ i, tbTheta (d.c i)⁻¹) *
        (GData.ofForm d).gT 1 0) ≤
      gColl (GData.ofForm d) := by
  set M := (formDetSize d.c)⁻¹ * ∏ i, tbTheta (d.c i)⁻¹
  have hM0 : 0 ≤ M :=
    mul_nonneg (inv_nonneg.mpr (formDetSize_pos d.c_pos).le)
      (prod_nonneg fun i _ => le_of_lt (by
        have : 0 < (d.c i)⁻¹ := inv_pos.mpr (d.c_pos i)
        have h0 : tbGw (d.c i)⁻¹ 0 = 1 := by simp [tbGw]
        have hs := summable_tbGw this
        exact hs.tsum_pos (fun _ => (tbGw_pos _ _).le) 0 (by simp [tbGw])))
  exact gColl_ge_div_mass (GData.ofForm d) (fun x => d.wt_le_pack x) hM0
    (by simpa [GData.ofForm_wt] using hden) hgT hT2

/-- Concrete collision factor for a width-one birth:
`(e^{-π/4} / θ(1))²`. -/
def birthCollK : ℝ :=
  (Real.exp (-(π * (1 / 2 : ℝ) ^ 2)) / tbTheta 1) ^ 2

theorem birthCollK_eq :
    birthCollK =
      (Real.exp (-(π / 4)) / tbTheta 1) ^ 2 := by
  simp only [birthCollK]
  congr 3
  ring

theorem tbTheta_pos {w : ℝ} (hw : 0 < w) : 0 < tbTheta w := by
  have hs := summable_tbGw hw
  exact hs.tsum_pos (fun _ => (tbGw_pos _ _).le) 0 (by simp [tbGw])

theorem birthCollK_pos : 0 < birthCollK :=
  sq_pos_of_pos (div_pos (Real.exp_pos _) (tbTheta_pos one_pos))

/-- A pointwise bound `α ≤ g ≤ β` transfers to a constant factor on `gColl`. -/
theorem gColl_mul_ge (f g : ZMod N → ℝ) (hf : ∀ x, 0 ≤ f x) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hgα : ∀ x, α ≤ g x) (hgβ : ∀ x, g x ≤ β)
    (hden : 0 < ∑ x, f x ^ 2) :
    (α / β) ^ 2 * ((∑ x, f x) ^ 2 / (N * ∑ x, f x ^ 2)) ≤
      (∑ x, f x * g x) ^ 2 / (N * ∑ x, (f x * g x) ^ 2) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hfg : 0 < ∑ x, (f x * g x) ^ 2 := by
    have : ∑ x, (α * f x) ^ 2 ≤ ∑ x, (f x * g x) ^ 2 := by
      refine sum_le_sum fun x _ => ?_
      have : 0 ≤ f x := hf x
      have : 0 ≤ α * f x := mul_nonneg hα.le this
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg this, abs_of_nonneg (mul_nonneg (hf x) (le_trans hα.le (hgα x)))]
      have hswap : α * f x = f x * α := mul_comm _ _
      rw [hswap]
      exact mul_le_mul_of_nonneg_left (hgα x) (hf x)
    have hαsq : 0 < ∑ x, (α * f x) ^ 2 := by
      simp only [mul_pow, ← mul_sum]
      exact mul_pos (sq_pos_of_pos hα) hden
    exact lt_of_lt_of_le hαsq this
  have hnum : (α * ∑ x, f x) ^ 2 ≤ (∑ x, f x * g x) ^ 2 := by
    have hsum : α * ∑ x, f x ≤ ∑ x, f x * g x := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      calc α * f x
          = f x * α := mul_comm _ _
        _ ≤ f x * g x := mul_le_mul_of_nonneg_left (hgα x) (hf x)
    exact pow_le_pow_left₀ (mul_nonneg hα.le (sum_nonneg fun x _ => hf x))
      hsum 2
  have hden' : ∑ x, (f x * g x) ^ 2 ≤ β ^ 2 * ∑ x, f x ^ 2 := by
    calc ∑ x, (f x * g x) ^ 2
        = ∑ x, f x ^ 2 * g x ^ 2 :=
          sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x, f x ^ 2 * β ^ 2 :=
          sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
              have hg0 : 0 ≤ g x := le_trans hα.le (hgα x)
              rw [abs_of_nonneg hg0, abs_of_nonneg hβ.le]
              exact hgβ x)) (sq_nonneg _)
      _ = (∑ x, f x ^ 2) * β ^ 2 := (sum_mul univ (fun x => f x ^ 2) _).symm
      _ = β ^ 2 * ∑ x, f x ^ 2 := mul_comm _ _
  have hdenN : 0 < N * ∑ x, (f x * g x) ^ 2 := mul_pos hN hfg
  have hcmp : (α * ∑ x, f x) ^ 2 / (N * (β ^ 2 * ∑ x, f x ^ 2)) ≤
      (∑ x, f x * g x) ^ 2 / (N * ∑ x, (f x * g x) ^ 2) := by
    refine div_le_div₀ (sq_nonneg _) hnum hdenN ?_
    exact mul_le_mul_of_nonneg_left hden' hN.le
  refine le_trans ?_ hcmp
  have hβ0 : (β : ℝ) ≠ 0 := hβ.ne'
  have hN0 : (N : ℝ) ≠ 0 := hN.ne'
  have hd0 : ∑ x, f x ^ 2 ≠ 0 := hden.ne'
  field_simp [hβ0, hN0, hd0]
  rfl

theorem FormData.gColl_birth_ge (d : FormData N) (θ s : ZMod N)
    (hden : 0 < ∑ x, d.wt x ^ 2) :
    birthCollK * gColl (GData.ofForm d) ≤
      gColl (GData.ofForm (d.birth θ s)) := by
  have hα : 0 < Real.exp (-(π * (1 / 2 : ℝ) ^ 2)) := Real.exp_pos _
  have hβ : 0 < tbTheta 1 := tbTheta_pos one_pos
  have hge : ∀ x, Real.exp (-(π * (1 / 2 : ℝ) ^ 2)) ≤
      tbFac N 1 (θ * x - s) := fun x => by
    have h := tbFac_ge (N := N) one_pos (θ * x - s)
    have h1 : ((1 : ℝ) ^ (1 / 2 : ℝ))⁻¹ = 1 := by
      rw [Real.one_rpow, inv_one]
    rw [h1, one_mul] at h
    convert h using 2
    ring
  have hle : ∀ x, tbFac N 1 (θ * x - s) ≤ tbTheta 1 :=
    fun x => tbFac_le one_pos _
  have hwt : (GData.ofForm d).wt = d.wt := GData.ofForm_wt d
  have hwb : (GData.ofForm (d.birth θ s)).wt =
      fun x => d.wt x * tbFac N 1 (θ * x - s) := by
    funext x
    exact (GData.ofForm_wt (d.birth θ s)) ▸ d.wt_birth θ s x
  unfold gColl
  rw [hwt, hwb]
  simp only [birthCollK]
  exact gColl_mul_ge d.wt (fun x => tbFac N 1 (θ * x - s))
    (fun x => formTheta_nonneg d.c_pos d.L _) hα hβ hge hle hden


/-! ### Smoothness of a packed tail, including a picked fibre -/

theorem sum_formP {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    ∑ ζ : Fin n → ZMod N, formP (N := N) n c L t ζ =
      ∑' k, Real.exp (-(π * t * gq n c L k)) := by
  have hterm : ∀ ζ ∈ (univ : Finset (Fin n → ZMod N)),
      Summable fun k : Fin n → ℤ =>
        if (fun i => (k i : ZMod N)) = ζ then
          Real.exp (-(π * t * gq n c L k)) else 0 :=
    fun ζ _ => summable_formP_term (N := N) hc L ht ζ
  have hpart : ∀ k, ∑ ζ, (if (fun i => (k i : ZMod N)) = ζ then
      Real.exp (-(π * t * gq n c L k)) else 0) =
      Real.exp (-(π * t * gq n c L k)) := by
    intro k
    rw [sum_eq_single (fun i => (k i : ZMod N))]
    · simp
    · intro ζ _ hne
      simp [hne.symm]
    · intro h
      exact (h (mem_univ _)).elim
  unfold formP
  rw [← Summable.tsum_finsetSum hterm]
  exact tsum_congr hpart

theorem gT_ofForm_le_theta (d : FormData N) {t : ℝ} (ht : 0 < t)
    (φ : ZMod N) :
    (GData.ofForm d).gT t φ ≤
      ∑' k, Real.exp (-(π * t * gq d.n d.c d.L k)) := by
  have hsub : tbCoset N d.γ φ ⊆ univ := subset_univ _
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun ζ _ _ =>
    (formP_pos (N := N) d.c_pos d.L ht ζ).le)).trans_eq ?_
  exact sum_formP d.c_pos d.L ht

/-- The half-width product bound appearing in `form_tail_le_prod`. -/
def formPackBound {n : ℕ} (c : Fin n → ℝ) (t T : ℝ) : ℝ :=
  Real.exp (-(t * T ^ 2 / 2)) *
    ∏ i, (((1 / 2) * (t * c i)) ^ (1 / 2 : ℝ))⁻¹ *
      ∑' m : ℤ, Real.exp (-(π / ((1 / 2) * (t * c i)) * (m : ℝ) ^ 2))

omit [NeZero N] in
theorem FormData.theta_mass_le_of_packing (d : FormData N) {t T : ℝ}
    (ht : 0 < t)
    (hq : ∀ k : Fin d.n → ℤ, k ≠ 0 → T ^ 2 ≤ π * gq d.n d.c d.L k) :
    ∑' k, Real.exp (-(π * t * gq d.n d.c d.L k)) ≤
      1 + formPackBound d.c t T := by
  have hsc : ∀ i, 0 < t * d.c i := fun i => mul_pos ht (d.c_pos i)
  have hq' : ∀ k : Fin d.n → ℤ, k ≠ 0 →
      (Real.sqrt t * T) ^ 2 ≤
        π * gq d.n (fun i => t * d.c i) d.L k := by
    intro k hk
    rw [gq_smul]
    calc (Real.sqrt t * T) ^ 2
        = t * T ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.le]
      _ ≤ t * (π * gq d.n d.c d.L k) :=
          mul_le_mul_of_nonneg_left (hq k hk) ht.le
      _ = π * (t * gq d.n d.c d.L k) := by ring
  have h := form_tail_le_prod hsc d.L hq'
  have hmass : (∑' k, Real.exp (-(π * gq d.n (fun i => t * d.c i) d.L k))) =
      ∑' k, Real.exp (-(π * t * gq d.n d.c d.L k)) := by
    refine tsum_congr fun k => ?_
    rw [gq_smul]
    congr 1
    ring
  have hT : ((Real.sqrt t * T) ^ 2 / 2) = t * T ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt ht.le]
  unfold formPackBound
  rw [hmass, hT] at h
  exact (sub_le_iff_le_add').mp h

theorem FormData.gSmooth_of_theta_mass (d : FormData N) {ε ct : ℝ}
    (hct : 0 < ct ^ 2)
    (h1 : ∑' k, Real.exp (-(π * gq d.n d.c d.L k)) ≤ 1 + ε)
    (h2 : ∑' k, Real.exp (-(π * (1 / 2) * gq d.n d.c d.L k)) ≤ 1 + ε)
    (hc : ∑' k, Real.exp (-(π * ct ^ 2 * gq d.n d.c d.L k)) ≤ 1 + ε) :
    gSmooth N ε ct (GData.ofForm d) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1' : ∑' k, Real.exp (-(π * (1 : ℝ) * gq d.n d.c d.L k)) ≤ 1 + ε := by
      have : (∑' k, Real.exp (-(π * (1 : ℝ) * gq d.n d.c d.L k))) =
          ∑' k, Real.exp (-(π * gq d.n d.c d.L k)) :=
        tsum_congr fun k => by congr 1; ring
      exact this.trans_le h1
    exact (gT_ofForm_le_theta d one_pos 0).trans h1'
  · have ht : (0 : ℝ) < 1 / 2 := by norm_num
    exact (gT_ofForm_le_theta d ht 0).trans h2
  · exact (gT_ofForm_le_theta d hct 0).trans hc

/-- Under a packing hypothesis on the residual form, the three theta masses
are `≤ 1+ε`, hence the form is `gSmooth`. This applies in particular to a
fibre tail. -/
theorem FormData.gSmooth_of_packing (d : FormData N) {ε ct T : ℝ}
    (hct : 0 < ct ^ 2)
    (hq : ∀ k : Fin d.n → ℤ, k ≠ 0 → T ^ 2 ≤ π * gq d.n d.c d.L k)
    (h1 : formPackBound d.c 1 T ≤ ε)
    (h2 : formPackBound d.c (1 / 2) T ≤ ε)
    (hc : formPackBound d.c (ct ^ 2) T ≤ ε) :
    gSmooth N ε ct (GData.ofForm d) := by
  have ht2 : (0 : ℝ) < 1 / 2 := by norm_num
  refine d.gSmooth_of_theta_mass hct ?_ ?_ ?_
  · have h1' : 1 + formPackBound d.c 1 T ≤ 1 + ε := by linarith [h1]
    have hsame :
        (∑' k, Real.exp (-(π * gq d.n d.c d.L k))) =
          ∑' k, Real.exp (-(π * (1 : ℝ) * gq d.n d.c d.L k)) :=
      tsum_congr fun k => by congr 1; ring
    exact hsame.trans_le
      ((d.theta_mass_le_of_packing one_pos hq).trans h1')
  · have h2' : 1 + formPackBound d.c (1 / 2) T ≤ 1 + ε := by linarith [h2]
    exact (d.theta_mass_le_of_packing ht2 hq).trans h2'
  · have hc' : 1 + formPackBound d.c (ct ^ 2) T ≤ 1 + ε := by linarith [hc]
    exact (d.theta_mass_le_of_packing hct hq).trans hc'

omit [NeZero N] in
theorem FormData.dropFirst_γ (d : FormData N) [NeZero d.n] (m₁ m₂ : ℤ) :
    (d.dropFirst m₁).γ = (d.dropFirst m₂).γ := by
  simp [FormData.dropFirst]

theorem FormData.dropFirst_gT (d : FormData N) [NeZero d.n] (m₁ m₂ : ℤ)
    (t : ℝ) (φ : ZMod N) :
    (GData.ofForm (d.dropFirst m₁)).gT t φ =
      (GData.ofForm (d.dropFirst m₂)).gT t φ := by
  unfold GData.gT GData.ofForm
  have hc := d.dropFirst_c m₁ m₂
  have hL := d.dropFirst_L m₁ m₂
  have hγ := d.dropFirst_γ m₁ m₂
  simp only [hc, hL, hγ]
  rfl

theorem FormData.dropFirst_gSmooth (d : FormData N) [NeZero d.n]
    (m₁ m₂ : ℤ) {ε ct : ℝ} :
    gSmooth N ε ct (GData.ofForm (d.dropFirst m₁)) ↔
      gSmooth N ε ct (GData.ofForm (d.dropFirst m₂)) := by
  unfold gSmooth
  rw [d.dropFirst_gT m₁ m₂ 1 0, d.dropFirst_gT m₁ m₂ (1 / 2) 0,
    d.dropFirst_gT m₁ m₂ (ct ^ 2) 0]

/-- The tail picked by `exists_fibre_ratio` is smooth whenever the residual
form (any fibre: they share `P` and `gT`) is smooth. Combined with
`gSmooth_of_packing`, a packing bound on the residual form makes the picked
tail smooth. -/
theorem FormData.exists_fibre_ratio_smooth (X : Finset (ZMod N))
    (d : FormData N) [NeZero d.n] (hγ : d.γ 0 = 0)
    (hZ : 0 < ∑ x, d.wt x) {ε ct : ℝ}
    (hsm : gSmooth N ε ct (GData.ofForm (d.dropFirst 0))) :
    ∃ m : ℤ, relRatio X d.wt ≤ relRatio X (d.dropFirst m).wt ∧
      gSmooth N ε ct (GData.ofForm (d.dropFirst m)) := by
  obtain ⟨m, hm⟩ := exists_fibre_ratio X d hγ hZ
  exact ⟨m, hm, (d.dropFirst_gSmooth m 0).mpr hsm⟩

end

end Erdos142Lean.CapSet.BigJump
