/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.ThetaBohrFormQ

/-!
# Births as the `requot` of `FormCoordQ` (`docs/BIGJUMP_GENERAL.md` §53)

* `sum_wt_sq_pos_of_smooth`: a smooth datum has `Σ wt² > 0`.
* `FormData.birthQ`: given only the `smooth` field for births, the birth
  `d ↦ d.birth θ s` is a `FormCoordQ` with `K = birthCollK`. The `ratio` field
  holds with equality and the `size` field is `gColl_birth_ge`.
* `glc_form_sized_births`: `glc_form_sized` with `ratio` and `size` discharged;
  the only hypothesis left on the coordinate system is smoothness of births.
* `formP_block`, `FormData.P_append`: a block-diagonal row factorises the class
  masses, `P'(ζ₀, ζ) = ψ_{tw}(ζ₀) P(ζ)`.
* `FormData.gT_append`, `gT_append_split`: the relation mass of a birth is
  `gT'(t, φ) = Σ_{ζ₀} ψ_{tw}(ζ₀) gT(t, φ + ζ₀θ)`
  `= ψ_{tw}(0) gT(t, φ) + (birth defect)`.
* `one_lt_tbPsi_zero`, `gT_append_ge`, `append_not_smooth_of_tight`: the aliasing
  factor `ψ_{tw}(0) > 1`, so a datum with `gT(1,0) = 1 + ε` exactly has no
  `ε`-smooth birth. The fixed-`ε` `smooth` field is false in general.
* `gT_le_of_long`, `birthDefect_le_of_long`, `gSmooth_append_of_long`: if every
  relation through the new row has old part of form-length `≥ T`, the birth
  defect is at most `θ(tw) e^{-(t-s)T²} gT(s, 0)`. No independence of old
  directions is assumed. This is the comb error `E_J` of §52 for dependent
  directions.
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset Real

noncomputable section

variable {N : ℕ} [NeZero N]

/-! ### Birth factorisation of class masses and of the relation mass -/

omit [NeZero N] in
theorem cast_consEquiv (n : ℕ) (k' : Fin n → ℤ) (a : ℤ) :
    (fun i => ((consEquiv n (k', a) i : ℤ) : ZMod N)) =
      Fin.cons (a : ZMod N) (fun i => (k' i : ZMod N)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [consEquiv]
  · simp [consEquiv]

omit [NeZero N] in
theorem formP_block {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : ∀ i, 0 < c i)
    {L : Fin (n + 1) → Fin (n + 1) → ℝ} (hL : ∀ j : Fin n, L 0 j.succ = 0)
    {t : ℝ} (ht : 0 < t) (ζ0 : ZMod N) (ζ : Fin n → ZMod N) :
    formP (N := N) (n + 1) c L t (Fin.cons ζ0 ζ) =
      tbPsi N (t * c 0) ζ0 *
        formP (N := N) n (fun i => c i.succ) (fun i j => L i.succ j.succ) t ζ := by
  have hc' : ∀ i : Fin n, 0 < c i.succ := fun i => hc i.succ
  set f : ℤ → ℝ := fun a => if (a : ZMod N) = ζ0 then tbGw (t * c 0) a else 0 with hfdef
  set g : (Fin n → ℤ) → ℝ := fun k =>
    if (fun i => (k i : ZMod N)) = ζ then
      Real.exp (-(π * t * gq n (fun i => c i.succ) (fun i j => L i.succ j.succ) k))
    else 0 with hgdef
  have hw : 0 < t * c 0 := mul_pos ht (hc 0)
  have hf : Summable f := by
    refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) (summable_tbGw hw)
    · simp only [hfdef]; split_ifs
      · exact (tbGw_pos _ _).le
      · exact le_rfl
    · simp only [hfdef]; split_ifs
      · exact le_rfl
      · exact (tbGw_pos _ _).le
  have hg : Summable g := summable_formP_term (N := N) hc' _ ht ζ
  have hprod := tsum_mul_tsum_of_summable_norm (R := ℝ) hf.norm hg.norm
  have hpsi : tbPsi N (t * c 0) ζ0 = ∑' a, f a := rfl
  have hP : formP (N := N) n (fun i => c i.succ) (fun i j => L i.succ j.succ) t ζ =
      ∑' k, g k := rfl
  rw [hpsi, hP, hprod]
  unfold formP
  rw [← (consEquiv n).tsum_eq]
  rw [← (Equiv.prodComm (Fin n → ℤ) ℤ).tsum_eq]
  refine tsum_congr fun p => ?_
  obtain ⟨k', a⟩ := p
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [cast_consEquiv, gq_cons_block hL]
  simp only [hfdef, hgdef]
  by_cases h1 : (a : ZMod N) = ζ0 <;> by_cases h2 : (fun i => (k' i : ZMod N)) = ζ <;>
    simp only [h1, h2, Fin.cons_inj, and_self, and_true, and_false,
      if_true, if_false, mul_zero, zero_mul, tbGw]
  rw [← Real.exp_add]
  congr 1
  ring

omit [NeZero N] in
theorem FormData.append_c_pos (d : FormData N) {w : ℝ} (hw : 0 < w) :
    ∀ i, 0 < (Fin.cons w d.c : Fin (d.n + 1) → ℝ) i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hw
  · simpa using d.c_pos j

omit [NeZero N] in
theorem FormData.appendL_succ (d : FormData N) :
    (fun i j : Fin d.n => d.appendL i.succ j.succ) = d.L := by
  funext i j
  simp [FormData.appendL, Fin.cons_succ]

/-- Birth factorisation of the class masses: `P'(ζ₀, ζ) = ψ_{tw}(ζ₀) P(ζ)`. -/
theorem FormData.P_append (d : FormData N) (θ : ZMod N) {w : ℝ} (hw : 0 < w) (α : ℝ)
    {t : ℝ} (ht : 0 < t) (ζ0 : ZMod N) (ζ : Fin d.n → ZMod N) :
    (GData.ofForm (d.append θ hw α)).P t (Fin.cons ζ0 ζ) =
      tbPsi N (t * w) ζ0 * (GData.ofForm d).P t ζ := by
  change formP (N := N) (d.n + 1) (Fin.cons w d.c) d.appendL t (Fin.cons ζ0 ζ) =
    tbPsi N (t * w) ζ0 * formP (N := N) d.n d.c d.L t ζ
  rw [formP_block (d.append_c_pos hw) d.appendL_zero_succ ht, d.appendL_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- **Birth decomposition of the relation mass.**
`gT'(t, φ) = Σ_{ζ₀} ψ_{tw}(ζ₀) · gT(t, φ + ζ₀ θ)`. -/
theorem FormData.gT_append (d : FormData N) (θ : ZMod N) {w : ℝ} (hw : 0 < w) (α : ℝ)
    {t : ℝ} (ht : 0 < t) (φ : ZMod N) :
    (GData.ofForm (d.append θ hw α)).gT t φ =
      ∑ ζ0 : ZMod N, tbPsi N (t * w) ζ0 * (GData.ofForm d).gT t (φ + ζ0 * θ) := by
  classical
  change (∑ a ∈ tbCoset N (Fin.cons θ d.γ : Fin (d.n + 1) → ZMod N) φ,
      formP (N := N) (d.n + 1) (Fin.cons w d.c) d.appendL t a) =
    ∑ ζ0 : ZMod N, tbPsi N (t * w) ζ0 *
      ∑ ζ ∈ tbCoset N d.γ (φ + ζ0 * θ), formP (N := N) d.n d.c d.L t ζ
  rw [tbCoset, sum_filter]
  rw [← (Fin.consEquiv fun _ : Fin (d.n + 1) => ZMod N).sum_comp]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ζ0 _ => ?_
  rw [tbCoset, sum_filter, mul_sum]
  refine sum_congr rfl fun ζ _ => ?_
  have hcons : (Fin.consEquiv fun _ : Fin (d.n + 1) => ZMod N) (ζ0, ζ) = Fin.cons ζ0 ζ := rfl
  rw [hcons, formP_block (d.append_c_pos hw) d.appendL_zero_succ ht, d.appendL_succ,
    Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hiff : (ζ0 * θ + ∑ i, ζ i * d.γ i + φ = 0) ↔
      (∑ i, ζ i * d.γ i + (φ + ζ0 * θ) = 0) := by
    constructor <;> intro h <;> linear_combination h
  by_cases h : ∑ i, ζ i * d.γ i + (φ + ζ0 * θ) = 0
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]

omit [NeZero N] in
/-- Aliasing: `ψ_w(0) > 1` (the terms `m = 0` and `m = N`). -/
theorem one_lt_tbPsi_zero (hN : 0 < N) {w : ℝ} (hw : 0 < w) : 1 < tbPsi N w 0 := by
  have hs := summable_tbPsi_term (N := N) hw 0
  have hne : (0 : ℤ) ≠ (N : ℤ) := by exact_mod_cast hN.ne
  have h := hs.sum_le_tsum ({0, (N : ℤ)} : Finset ℤ)
    (fun j _ => by split_ifs <;> simp [(tbGw_pos w j).le])
  rw [sum_pair hne] at h
  have h0 : ((0 : ℤ) : ZMod N) = 0 := by simp
  have hN0 : (((N : ℤ)) : ZMod N) = 0 := by simp
  simp only [h0, hN0, if_true] at h
  have hg0 : tbGw w 0 = 1 := by simp [tbGw]
  have hgN := tbGw_pos w (N : ℤ)
  change _ ≤ tbPsi N w 0 at h
  linarith

/-- Split of `gT_append` at `ζ₀ = 0`. -/
theorem FormData.gT_append_split (d : FormData N) (θ : ZMod N) {w : ℝ} (hw : 0 < w) (α : ℝ)
    {t : ℝ} (ht : 0 < t) (φ : ZMod N) :
    (GData.ofForm (d.append θ hw α)).gT t φ =
      tbPsi N (t * w) 0 * (GData.ofForm d).gT t φ +
        ∑ ζ0 ∈ univ.erase 0, tbPsi N (t * w) ζ0 * (GData.ofForm d).gT t (φ + ζ0 * θ) := by
  rw [d.gT_append θ hw α ht, ← add_sum_erase _ _ (mem_univ (0 : ZMod N))]
  simp

/-- A birth never lowers the relation mass, and multiplies it by `ψ_{tw}(0) > 1`
at least. -/
theorem FormData.gT_append_ge (d : FormData N) (θ : ZMod N) {w : ℝ} (hw : 0 < w) (α : ℝ)
    {t : ℝ} (ht : 0 < t) (φ : ZMod N) :
    tbPsi N (t * w) 0 * (GData.ofForm d).gT t φ ≤ (GData.ofForm (d.append θ hw α)).gT t φ := by
  rw [d.gT_append_split θ hw α ht]
  have : 0 ≤ ∑ ζ0 ∈ univ.erase 0, tbPsi N (t * w) ζ0 * (GData.ofForm d).gT t (φ + ζ0 * θ) :=
    sum_nonneg fun ζ0 _ => mul_nonneg (tbPsi_nonneg _ _) ((GData.ofForm d).gT_nonneg ht _)
  linarith

/-- **The fixed-`ε` `smooth` field fails at the boundary.** If `gT(1,0) = 1 + ε`
exactly, no birth (of any width or phase) is `ε`-smooth. -/
theorem FormData.append_not_smooth_of_tight (d : FormData N) (θ : ZMod N) {w : ℝ}
    (hw : 0 < w) (α : ℝ) {ε ct : ℝ} (hε : 0 ≤ ε)
    (htight : (GData.ofForm d).gT 1 0 = 1 + ε) :
    ¬ gSmooth N ε ct (GData.ofForm (d.append θ hw α)) := by
  intro h
  have hge := d.gT_append_ge θ hw α one_pos 0
  have hlt := one_lt_tbPsi_zero (N := N) (NeZero.pos N) (by simpa using hw : 0 < 1 * w)
  rw [htight] at hge
  have : 1 + ε < tbPsi N (1 * w) 0 * (1 + ε) := by nlinarith
  linarith [h.1]

/-- The birth defect at scale `t`: the relation mass contributed by `ζ₀ ≠ 0`. -/
def FormData.birthDefect (d : FormData N) (θ : ZMod N) (w t : ℝ) : ℝ :=
  ∑ ζ0 ∈ univ.erase (0 : ZMod N), tbPsi N (t * w) ζ0 * (GData.ofForm d).gT t (ζ0 * θ)

/-- **Smoothness of a birth from its defect.** -/
theorem FormData.gSmooth_append_of_defect (d : FormData N) (θ : ZMod N) {w : ℝ}
    (hw : 0 < w) (α : ℝ) {ε ct : ℝ} (hct : 0 < ct ^ 2)
    (h1 : tbPsi N (1 * w) 0 * (GData.ofForm d).gT 1 0 + d.birthDefect θ w 1 ≤ 1 + ε)
    (h2 : tbPsi N (1 / 2 * w) 0 * (GData.ofForm d).gT (1 / 2) 0 +
      d.birthDefect θ w (1 / 2) ≤ 1 + ε)
    (h3 : tbPsi N (ct ^ 2 * w) 0 * (GData.ofForm d).gT (ct ^ 2) 0 +
      d.birthDefect θ w (ct ^ 2) ≤ 1 + ε) :
    gSmooth N ε ct (GData.ofForm (d.append θ hw α)) := by
  have hsplit : ∀ {t : ℝ}, 0 < t → (GData.ofForm (d.append θ hw α)).gT t 0 =
      tbPsi N (t * w) 0 * (GData.ofForm d).gT t 0 + d.birthDefect θ w t := by
    intro t ht
    rw [d.gT_append_split θ hw α ht, FormData.birthDefect]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit one_pos]; exact h1
  · rw [hsplit (by norm_num)]; exact h2
  · rw [hsplit hct]; exact h3

/-- **Long relations (dependent directions).** If every integer vector in the
coset `φ` has `π q(k) ≥ T²`, then `gT(t, φ) ≤ e^{-(t-s)T²} gT(s, φ)` for `0 < s ≤ t`. -/
theorem FormData.gT_le_of_long (d : FormData N) {s t T : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (φ : ZMod N)
    (hlong : ∀ k : Fin d.n → ℤ, ∑ i, (k i : ZMod N) * d.γ i + φ = 0 →
      T ^ 2 ≤ π * gq d.n d.c d.L k) :
    (GData.ofForm d).gT t φ ≤ Real.exp (-((t - s) * T ^ 2)) * (GData.ofForm d).gT s φ := by
  have ht : 0 < t := hs.trans_le hst
  change ∑ ζ ∈ tbCoset N d.γ φ, formP (N := N) d.n d.c d.L t ζ ≤
    Real.exp (-((t - s) * T ^ 2)) * ∑ ζ ∈ tbCoset N d.γ φ, formP (N := N) d.n d.c d.L s ζ
  rw [mul_sum]
  refine sum_le_sum fun ζ hζ => ?_
  have hζ' : ∑ i, ζ i * d.γ i + φ = 0 := (mem_filter.mp hζ).2
  unfold formP
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_formP_term (N := N) d.c_pos d.L ht ζ)
    ((summable_formP_term (N := N) d.c_pos d.L hs ζ).mul_left _)
  by_cases hk : (fun i => (k i : ZMod N)) = ζ
  · rw [if_pos hk, if_pos hk, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hq := hlong k (by rw [← hζ']; simp [← hk])
    nlinarith [sub_nonneg.mpr hst]
  · rw [if_neg hk, if_neg hk, mul_zero]

/-- **Comb / birth defect for dependent old directions.** If every relation
involving the new row with `ζ₀ ≠ 0` is long (`π q ≥ T²` on the old part), and the
old datum has `gT(s, 0) ≤ M`, then the birth defect at scale `t ≥ s` is at most
`θ(tw) · e^{-(t-s)T²} · M`. -/
theorem FormData.birthDefect_le_of_long (d : FormData N) (θ : ZMod N) {w s t T M : ℝ}
    (hw : 0 < w) (hs : 0 < s) (hst : s ≤ t)
    (hlong : ∀ ζ0 : ZMod N, ζ0 ≠ 0 → ∀ k : Fin d.n → ℤ,
      ∑ i, (k i : ZMod N) * d.γ i + ζ0 * θ = 0 → T ^ 2 ≤ π * gq d.n d.c d.L k)
    (hM : (GData.ofForm d).gT s 0 ≤ M) :
    d.birthDefect θ w t ≤ tbTheta (t * w) * Real.exp (-((t - s) * T ^ 2)) * M := by
  have ht : 0 < t := hs.trans_le hst
  have htw : 0 < t * w := mul_pos ht hw
  unfold FormData.birthDefect
  calc ∑ ζ0 ∈ univ.erase (0 : ZMod N), tbPsi N (t * w) ζ0 * (GData.ofForm d).gT t (ζ0 * θ)
      ≤ ∑ ζ0 ∈ univ.erase (0 : ZMod N),
          tbPsi N (t * w) ζ0 * (Real.exp (-((t - s) * T ^ 2)) * M) := by
        refine sum_le_sum fun ζ0 hζ0 => mul_le_mul_of_nonneg_left ?_ (tbPsi_nonneg _ _)
        have h1 := d.gT_le_of_long hs hst (ζ0 * θ) (hlong ζ0 (ne_of_mem_erase hζ0))
        have h2 := (GData.ofForm d).gT_le_zero hs (ζ0 * θ)
        exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans hM) (Real.exp_pos _).le)
    _ ≤ ∑ ζ0 : ZMod N, tbPsi N (t * w) ζ0 * (Real.exp (-((t - s) * T ^ 2)) * M) := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ζ0 _ _ => ?_
        have hM0 : 0 ≤ M := ((GData.ofForm d).gT_nonneg hs 0).trans hM
        exact mul_nonneg (tbPsi_nonneg _ _) (mul_nonneg (Real.exp_pos _).le hM0)
    _ = tbTheta (t * w) * Real.exp (-((t - s) * T ^ 2)) * M := by
        rw [← sum_mul, sum_tbPsi htw]; ring


/-! ### Births as `FormCoordQ.requot` -/

theorem sum_wt_sq_pos_of_smooth (d : GData N) {ε ct : ℝ} (hε1 : ε < 1)
    (hd : gSmooth N ε ct d) : 0 < ∑ x, d.wt x ^ 2 := by
  have hpos := d.sum_wt_pos hε1 hd
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  exact (pow_pos ((d.wt_nonneg x).lt_of_ne' hx) 2).trans_le
    (single_le_sum (fun y _ => sq_nonneg (d.wt y)) (mem_univ x))

theorem FormData.wt_birth_fun (d : FormData N) (θ s : ZMod N) :
    (GData.ofForm (d.birth θ s)).wt =
      fun x => (GData.ofForm d).wt x * tbFac N 1 (θ * x - s) := by
  funext x
  exact d.wt_birth θ s x

/-- Births form a `FormCoordQ`, given the `smooth` field. -/
def FormData.birthQ (X : Finset (ZMod N)) {ε ct : ℝ} (hε1 : ε < 1)
    (hsm : ∀ (d : FormData N) θ s, gSmooth N ε ct (GData.ofForm d) →
      gSmooth N ε ct (GData.ofForm (d.birth θ s))) :
    FormCoordQ N X ε ct birthCollK where
  requot d θ s := d.birth θ s
  smooth := hsm
  ratio d θ s _ := le_of_eq (by rw [FormData.wt_birth_fun])
  size d θ s hd := d.gColl_birth_ge θ s
    (by simpa [GData.ofForm_wt] using sum_wt_sq_pos_of_smooth _ hε1 hd)

/-- `glc_form_sized` for births: only smoothness of births is assumed. -/
theorem glc_form_sized_births (hN : 2 < N) (X : Finset (ZMod N)) {ε ct ν η ξ : ℝ}
    (hsm : ∀ (d : FormData N) θ s, gSmooth N ε ct (GData.ofForm d) →
      gSmooth N ε ct (GData.ofForm (d.birth θ s)))
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεν : ε ≤ ν / 2)
    (hc0 : 0 < ct) (hc1 : ct ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : ct ^ 2 * (2 * Real.log (2 * (1 + ε) / ((1 - ε) * η))) ≤ ν / 2)
    (d₀ : FormData N) (hd₀ : gSmooth N ε ct (GData.ofForm d₀))
    (hξ0 : 0 < ξ) (hξ : ξ ≤ relRatio X d₀.wt) :
    ∃ m : ℕ, ∃ d : FormData N,
      ReachIn (FormData.birthQ X hε1 hsm).Step m d₀ d ∧
      gSmooth N ε ct (GData.ofForm d) ∧
      ξ * (1 + glcKappa0 * η ^ 2) ^ m ≤ relRatio X d.wt ∧
      birthCollK ^ m * gColl (GData.ofForm d₀) ≤ gColl (GData.ofForm d) ∧
      (m : ℝ) ≤ 2 * Real.log (1 / ξ) / (glcKappa0 * η ^ 2) ∧
      (∀ φ, η ≤ ‖relHat X d.wt φ‖ → η / 2 ≤ ‖nrmHat d.wt φ‖) ∧
      (∀ φ, η ≤ ‖relHat X d.wt φ‖ →
        1 - ν ≤ (nrmHat ((GData.ofForm d).pfwt (ct ^ 2)) φ).re) :=
  glc_form_sized hN X (FormData.birthQ X hε1 hsm) birthCollK_pos.le hε0 hε1 hεν
    hc0 hc1 hη hη1 hc d₀ hd₀ hξ0 hξ

/-- **Smooth births from long relations.** At each of the three scales
`t ∈ {1, 1/2, ct²}` take a lower scale `s_t ≤ t` with `gT(s_t, 0) ≤ M_t`. If
every relation through the new row (`ζ₀ ≠ 0`) is long and the three budgets
`ψ_{tw}(0) gT(t,0) + θ(tw) e^{-(t-s_t)T²} M_t ≤ 1 + ε` hold, the birth is smooth. -/
theorem FormData.gSmooth_append_of_long (d : FormData N) (θ : ZMod N) {w : ℝ}
    (hw : 0 < w) (α : ℝ) {ε ct T s₁ s₂ s₃ M₁ M₂ M₃ : ℝ} (hct : 0 < ct ^ 2)
    (hlong : ∀ ζ0 : ZMod N, ζ0 ≠ 0 → ∀ k : Fin d.n → ℤ,
      ∑ i, (k i : ZMod N) * d.γ i + ζ0 * θ = 0 → T ^ 2 ≤ π * gq d.n d.c d.L k)
    (hs₁ : 0 < s₁) (hs₁t : s₁ ≤ 1) (hM₁ : (GData.ofForm d).gT s₁ 0 ≤ M₁)
    (hs₂ : 0 < s₂) (hs₂t : s₂ ≤ 1 / 2) (hM₂ : (GData.ofForm d).gT s₂ 0 ≤ M₂)
    (hs₃ : 0 < s₃) (hs₃t : s₃ ≤ ct ^ 2) (hM₃ : (GData.ofForm d).gT s₃ 0 ≤ M₃)
    (h1 : tbPsi N (1 * w) 0 * (GData.ofForm d).gT 1 0 +
      tbTheta (1 * w) * Real.exp (-((1 - s₁) * T ^ 2)) * M₁ ≤ 1 + ε)
    (h2 : tbPsi N (1 / 2 * w) 0 * (GData.ofForm d).gT (1 / 2) 0 +
      tbTheta (1 / 2 * w) * Real.exp (-((1 / 2 - s₂) * T ^ 2)) * M₂ ≤ 1 + ε)
    (h3 : tbPsi N (ct ^ 2 * w) 0 * (GData.ofForm d).gT (ct ^ 2) 0 +
      tbTheta (ct ^ 2 * w) * Real.exp (-((ct ^ 2 - s₃) * T ^ 2)) * M₃ ≤ 1 + ε) :
    gSmooth N ε ct (GData.ofForm (d.append θ hw α)) := by
  refine d.gSmooth_append_of_defect θ hw α hct ?_ ?_ ?_
  · linarith [d.birthDefect_le_of_long θ hw hs₁ hs₁t hlong hM₁]
  · linarith [d.birthDefect_le_of_long θ hw hs₂ hs₂t hlong hM₂]
  · linarith [d.birthDefect_le_of_long θ hw hs₃ hs₃t hlong hM₃]

end

end Erdos142Lean.CapSet.BigJump
