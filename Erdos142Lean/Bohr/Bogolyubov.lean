/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bohr.Basic
import Erdos142Lean.ForMathlib.Fourier.SpectralPositivity
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Bogolyubov's lemma

For a nonempty `T` in a finite abelian group `G` with `N = |G|`, the iterated difference set
`(T - T) - (T - T)` contains the Bohr set `B(Γ, 1/2)` of a set `Γ` of at most `4N²/|T|²`
characters (rank `≤ 4/τ²`, `τ = |T|/N`), namely the characters with `‖T̂(-γ)‖² ≥ τ|T|²/4`.

The proof is spectral: with `h = 1_T ∘ 1_T`, `|G| (h ∘ h)(x) = ∑_γ ‖T̂(-γ)‖⁴ γ(x)`
(`fhat_autocorr`, `card_mul_autocorr`). On `B(Γ, 1/2)` the large-spectrum terms have real part
`≥ 1/2`, the trivial character alone gives `|T|⁴`, and Parseval bounds the rest by `|T|⁴/4`.

In the Kelley–Meka argument this is the step that turns a large set of almost periods
(`Erdos142Lean.KelleyMeka.croot_sisask_nsmul`) into a Bohr set of almost periods. Kelley–Meka
use Chang's lemma to get rank `O(log(1/τ)/ε²)` instead of `4/τ²`.

## Main results

* `Erdos142Lean.Bohr.fhat_autocorr`: `(1_T ∘ 1_T)^(γ) = ‖T̂(-γ)‖²`.
* `Erdos142Lean.Bohr.bogolyubov`: Bogolyubov's lemma.

## References

* N. N. Bogolyubov, *Sur quelques propriétés arithmétiques des presque-périodes*, 1939.
* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012).
-/

namespace Erdos142Lean.Bohr

open Finset ComplexConjugate Erdos142Lean.Fourier
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- **Fourier coefficients of an autocorrelation.** `(f ∘ f)^(γ) = f̂(-γ) conj (f̂(-γ))`. -/
theorem fhat_autocorr (f : G → ℂ) (γ : AddChar G ℂ) :
    fhat (autocorr f) γ = fhat f (-γ) * conj (fhat f (-γ)) := by
  rw [fhat, fhat, map_sum, Finset.sum_mul_sum]
  simp_rw [autocorr, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Fintype.sum_equiv (Equiv.subRight y) (fun z => f y * conj (f z) * γ (z - y))
    (fun x => f y * conj (f (y + x)) * γ x) (fun z => by simp)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_mul, conj_addChar_apply, AddChar.neg_apply, AddChar.neg_apply, neg_neg,
    sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

/-- **Bogolyubov's lemma**, with the spectrum made explicit: the set `Γ` consists of
characters with `|T|³ ≤ 4N ‖T̂(-γ)‖²`. -/
theorem bogolyubov_spec (T : Finset G) (hT : T.Nonempty) {ρ : ℝ} (hρ : ρ ≤ 1 / 2) :
    ∃ Γ : Finset (AddChar G ℂ), (Γ.card : ℝ) * (T.card : ℝ) ^ 2 ≤ 4 * (Fintype.card G : ℝ) ^ 2 ∧
      bohr Γ ρ ⊆ (T - T) - (T - T) ∧
      ∀ γ ∈ Γ, (T.card : ℝ) ^ 3 ≤ 4 * Fintype.card G * ‖fhat (ind T) (-γ)‖ ^ 2 := by
  classical
  set N : ℝ := (Fintype.card G : ℝ) with hN
  set t : ℝ := (T.card : ℝ) with ht
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have ht0 : 0 < t := by rw [ht]; exact_mod_cast hT.card_pos
  have htN : t ≤ N := by rw [ht, hN]; exact_mod_cast Finset.card_le_univ T
  set F := ind T with hF
  set w : AddChar G ℂ → ℝ := fun γ => ‖fhat F (-γ)‖ ^ 2 with hw
  have hw0 : ∀ γ, 0 ≤ w γ := fun γ => by positivity
  -- Parseval for the reflected coefficients
  have hpars : ∑ γ, w γ = N * t := by
    have h := parseval_ind T
    rw [← h]
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun γ => rfl
  have hw00 : w 0 = t ^ 2 := by
    simp only [hw, neg_zero, hF, fhat, ind, AddChar.zero_apply, mul_one]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, ht]
    simp
  refine ⟨univ.filter fun γ => t ^ 3 ≤ 4 * N * w γ, ?_, ?_,
    fun γ hγ => (Finset.mem_filter.1 hγ).2⟩
  · -- rank bound
    set Γ := univ.filter fun γ : AddChar G ℂ => t ^ 3 ≤ 4 * N * w γ
    have h1 : (Γ.card : ℝ) * t ^ 3 ≤ 4 * N * (N * t) := by
      rw [← hpars, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
      calc ∑ _γ ∈ Γ, t ^ 3 ≤ ∑ γ ∈ Γ, 4 * N * w γ :=
            Finset.sum_le_sum fun γ hγ => (Finset.mem_filter.1 hγ).2
        _ ≤ ∑ γ, 4 * N * w γ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun γ _ _ => mul_nonneg (by positivity) (hw0 γ)
    have h2 : (Γ.card : ℝ) * t ^ 2 * t ≤ 4 * N ^ 2 * t := by nlinarith
    exact le_of_mul_le_mul_right h2 ht0
  · intro x hx
    rw [bohr, Finset.mem_filter] at hx
    have hxΓ := hx.2
    set H := autocorr F with hH
    -- the spectral expansion of `H ∘ H`
    have hexp : (Fintype.card G : ℂ) * autocorr H x = ∑ γ, ((w γ ^ 2 : ℝ) : ℂ) * γ x := by
      rw [card_mul_autocorr]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [hH, Complex.mul_conj', fhat_autocorr, norm_mul, Complex.norm_conj]
      simp only [hw]; push_cast; ring
    have hre : N * (autocorr H x).re = ∑ γ, w γ ^ 2 * (γ x).re := by
      have := congrArg Complex.re hexp
      rw [Complex.re_sum] at this
      simp only [Complex.re_ofReal_mul] at this
      rw [← this, hN]
      simp
    -- lower bound
    have hreγ : ∀ γ : AddChar G ℂ, -1 ≤ (γ x).re := fun γ => by
      have h1 := Complex.abs_re_le_norm (γ x)
      rw [AddChar.norm_apply] at h1
      linarith [abs_le.1 h1]
    have hreΓ : ∀ γ ∈ univ.filter (fun γ : AddChar G ℂ => t ^ 3 ≤ 4 * N * w γ),
        1 / 2 ≤ (γ x).re := fun γ hγ => by
      have h1 := hxΓ γ hγ
      have h2 := Complex.abs_re_le_norm (γ x - 1)
      rw [Complex.sub_re, Complex.one_re] at h2
      linarith [abs_le.1 h2]
    set Γ := univ.filter fun γ : AddChar G ℂ => t ^ 3 ≤ 4 * N * w γ with hΓ
    have h0Γ : (0 : AddChar G ℂ) ∈ Γ := by
      rw [hΓ, Finset.mem_filter, hw00]
      refine ⟨Finset.mem_univ _, ?_⟩
      nlinarith
    have hsplit := Finset.sum_filter_add_sum_filter_not univ
      (fun γ : AddChar G ℂ => t ^ 3 ≤ 4 * N * w γ) (fun γ => w γ ^ 2 * (γ x).re)
    have hin : t ^ 4 / 2 ≤ ∑ γ ∈ Γ, w γ ^ 2 * (γ x).re := by
      calc t ^ 4 / 2 = w 0 ^ 2 * (1 / 2) := by rw [hw00]; ring
        _ ≤ ∑ γ ∈ Γ, w γ ^ 2 * (1 / 2) :=
            Finset.single_le_sum (f := fun γ => w γ ^ 2 * (1 / 2))
              (fun γ _ => by positivity) h0Γ
        _ ≤ ∑ γ ∈ Γ, w γ ^ 2 * (γ x).re :=
            Finset.sum_le_sum fun γ hγ => mul_le_mul_of_nonneg_left (hreΓ γ hγ) (by positivity)
    have hout : -(t ^ 4 / 4) ≤ ∑ γ ∈ univ.filter (fun γ : AddChar G ℂ => ¬ t ^ 3 ≤ 4 * N * w γ),
        w γ ^ 2 * (γ x).re := by
      have hb : ∑ γ ∈ univ.filter (fun γ : AddChar G ℂ => ¬ t ^ 3 ≤ 4 * N * w γ), w γ ^ 2 ≤
          t ^ 4 / 4 := by
        calc _ ≤ ∑ γ ∈ univ.filter (fun γ : AddChar G ℂ => ¬ t ^ 3 ≤ 4 * N * w γ),
              t ^ 3 / (4 * N) * w γ := Finset.sum_le_sum fun γ hγ => by
                have h := (Finset.mem_filter.1 hγ).2
                push Not at h
                rw [sq]
                refine mul_le_mul_of_nonneg_right ?_ (hw0 γ)
                rw [le_div_iff₀ (by positivity)]; linarith
          _ ≤ ∑ γ, t ^ 3 / (4 * N) * w γ := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun γ _ _ => mul_nonneg (by positivity) (hw0 γ)
          _ = t ^ 4 / 4 := by rw [← Finset.mul_sum, hpars]; field_simp
      have : ∑ γ ∈ univ.filter (fun γ : AddChar G ℂ => ¬ t ^ 3 ≤ 4 * N * w γ),
          -(w γ ^ 2) ≤ ∑ γ ∈ univ.filter (fun γ : AddChar G ℂ => ¬ t ^ 3 ≤ 4 * N * w γ),
          w γ ^ 2 * (γ x).re :=
        Finset.sum_le_sum fun γ _ => by nlinarith [hreγ γ, sq_nonneg (w γ)]
      rw [Finset.sum_neg_distrib] at this
      linarith
    have hpos : 0 < (autocorr H x).re := by
      have : 0 < N * (autocorr H x).re := by
        rw [hre, ← hsplit]
        nlinarith [pow_pos ht0 4]
      exact pos_of_mul_pos_right this hN0.le
    -- unfold the two autocorrelations
    have hne : autocorr H x ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at hpos; exact lt_irrefl _ hpos
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hy1 : H y ≠ 0 := fun h => hy (by rw [h, zero_mul])
    have hy2 : H (y + x) ≠ 0 := fun h => hy (by rw [h, map_zero, mul_zero])
    have hmem : ∀ z, H z ≠ 0 → z ∈ T - T := by
      intro z hz
      obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      have hu1 : u ∈ T := by
        by_contra h; apply hu; simp [hF, ind, h]
      have hu2 : u + z ∈ T := by
        by_contra h; apply hu; simp [hF, ind, h]
      exact Finset.mem_sub.2 ⟨u + z, hu2, u, hu1, by abel⟩
    exact Finset.mem_sub.2 ⟨y + x, hmem _ hy2, y, hmem _ hy1, by abel⟩

/-- **Bogolyubov's lemma.** For nonempty `T` and `ρ ≤ 1/2` there is a set `Γ` of characters
with `|Γ| |T|² ≤ 4N²` and `B(Γ, ρ) ⊆ (T - T) - (T - T)`. -/
theorem bogolyubov (T : Finset G) (hT : T.Nonempty) {ρ : ℝ} (hρ : ρ ≤ 1 / 2) :
    ∃ Γ : Finset (AddChar G ℂ), (Γ.card : ℝ) * (T.card : ℝ) ^ 2 ≤ 4 * (Fintype.card G : ℝ) ^ 2 ∧
      bohr Γ ρ ⊆ (T - T) - (T - T) :=
  let ⟨Γ, h1, h2, _⟩ := bogolyubov_spec T hT hρ
  ⟨Γ, h1, h2⟩

end Erdos142Lean.Bohr
