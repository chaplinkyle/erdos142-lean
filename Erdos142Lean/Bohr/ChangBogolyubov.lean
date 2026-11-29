/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bohr.Bogolyubov
import Erdos142Lean.ForMathlib.Fourier.Chang

/-!
# Chang–Bogolyubov: Bogolyubov's lemma with logarithmic rank

Combining Bogolyubov's lemma (`Erdos142Lean.Bohr.bogolyubov_spec`) with Chang's lemma
(`Erdos142Lean.Fourier.chang`): for nonempty `T` with density `τ = |T|/N`, the set
`(T - T) - (T - T)` contains a Bohr set `B(Λ, 1/(2(|Λ|+1)))` with
`|Λ| ≤ 8 τ⁻¹ log (1/τ)`, instead of the rank `4 τ⁻²` of plain Bogolyubov.

The width shrinks because a large-spectrum character is only a `{0, ±1}`-combination of the
characters in `Λ`: `‖patt S T x - 1‖ ≤ ∑_{λ ∈ S} ‖λ x - 1‖` (`norm_patt_sub_one_le`).

## Main results

* `Erdos142Lean.Bohr.norm_patt_sub_one_le`
* `Erdos142Lean.Bohr.chang_bohr`: `B(Λ, ρ/(|Λ|+1)) ⊆ B(Spec_δ(A), ρ)` with
  `|Λ| ≤ 2 δ⁻² log (N/|A|)`.
* `Erdos142Lean.Bohr.sum_norm_sub_translate_le`: `y ∈ B(Γ, ρ)` moves `h` in `L²` by at most
  `ρ ‖h‖` plus the spectral mass of `h` off `Γ`.
* `Erdos142Lean.Bohr.chang_bogolyubov`

## References

* M.-C. Chang, *A polynomial bound in Freiman's theorem*, Duke Math. J. 113 (2002).
* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012).
-/

namespace Erdos142Lean.Bohr

open Finset Real Erdos142Lean.Fourier
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `‖ab - 1‖ ≤ ‖a - 1‖ + ‖b - 1‖` when `‖a‖ ≤ 1`. -/
lemma norm_mul_sub_one_le {a b : ℂ} (ha : ‖a‖ ≤ 1) : ‖a * b - 1‖ ≤ ‖a - 1‖ + ‖b - 1‖ := by
  have : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [this]
  calc ‖a * (b - 1) + (a - 1)‖ ≤ ‖a * (b - 1)‖ + ‖a - 1‖ := norm_add_le _ _
    _ ≤ ‖b - 1‖ + ‖a - 1‖ := by
        rw [norm_mul]; gcongr; exact mul_le_of_le_one_left (norm_nonneg _) ha
    _ = _ := add_comm _ _

/-- `‖∏ zᵢ - 1‖ ≤ ∑ ‖zᵢ - 1‖` for `‖zᵢ‖ ≤ 1`. -/
lemma norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖∏ i ∈ s, z i - 1‖ ≤ ∑ i ∈ s, ‖z i - 1‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (norm_mul_sub_one_le (hz i)).trans (by linarith)

omit [DecidableEq G] [Fintype G] in
/-- A `{0, ±1}`-combination of characters in `S` moves `x` at most `∑_{λ ∈ S} ‖λ x - 1‖`. -/
lemma norm_patt_sub_one_le [Finite G] {S T : Finset (AddChar G ℂ)} (hT : T ⊆ S) (x : G) :
    ‖patt S T x - 1‖ ≤ ∑ γ ∈ S, ‖γ x - 1‖ := by
  have hn : ‖∏ γ ∈ T, γ x‖ ≤ 1 := by simp [norm_prod, AddChar.norm_apply]
  calc ‖patt S T x - 1‖ ≤ ‖∏ γ ∈ T, γ x - 1‖ + ‖∏ γ ∈ S \ T, γ (-x) - 1‖ :=
        norm_mul_sub_one_le hn
    _ ≤ ∑ γ ∈ T, ‖γ x - 1‖ + ∑ γ ∈ S \ T, ‖γ (-x) - 1‖ := by
        gcongr
        · exact norm_prod_sub_one_le _ _ fun γ => (AddChar.norm_apply γ x).le
        · exact norm_prod_sub_one_le _ _ fun γ => (AddChar.norm_apply γ (-x)).le
    _ = ∑ γ ∈ S, ‖γ x - 1‖ := by
        simp_rw [norm_char_neg]; rw [add_comm, Finset.sum_sdiff hT]

omit [DecidableEq G] in
/-- **Chang's lemma for Bohr sets.** If every `γ ∈ Γ` has `‖∑_{x ∈ A} γ(x)‖ ≥ δ |A|`, there is
`Λ` with `δ² |Λ| ≤ 2 log (N / |A|)` and `B(Λ, ρ/(|Λ|+1)) ⊆ B(Γ, ρ)`. For constant `δ` this is
a Bohr set of rank `O(log (N / |A|))` inside the Bohr set of the whole `δ`-large spectrum. -/
theorem chang_bohr (A : Finset G) (hA : A.Nonempty) {δ : ℝ} (hδ : 0 < δ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (Γ : Finset (AddChar G ℂ)) (hΓ : ∀ γ ∈ Γ, δ * A.card ≤ ‖∑ x ∈ A, γ x‖) :
    ∃ Λ : Finset (AddChar G ℂ), δ ^ 2 * Λ.card ≤ 2 * log (Fintype.card G / A.card) ∧
      bohr Λ (ρ / (Λ.card + 1)) ⊆ bohr Γ ρ := by
  obtain ⟨Λ, -, -, hcard, hspan⟩ := chang A hA hδ Γ hΓ
  refine ⟨Λ, hcard, fun x hx => ?_⟩
  rw [mem_bohr] at hx ⊢
  intro γ hγ
  obtain ⟨S, hS, T', hT', h⟩ := hspan γ hγ
  rw [h]
  have hc : (Λ.card : ℝ) * (ρ / (Λ.card + 1)) ≤ ρ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  calc ‖patt S T' x - 1‖ ≤ ∑ γ ∈ S, ‖γ x - 1‖ := norm_patt_sub_one_le hT' _
    _ ≤ ∑ _γ ∈ S, ρ / ((Λ.card : ℝ) + 1) := Finset.sum_le_sum fun χ hχ => hx χ (hS hχ)
    _ ≤ ∑ _γ ∈ Λ, ρ / ((Λ.card : ℝ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
    _ ≤ ρ := by rw [Finset.sum_const, nsmul_eq_mul]; exact hc

/-- **Chang–Bogolyubov.** For nonempty `T` there is a set `Λ` of characters with
`|T| |Λ| ≤ 8 N log (N / |T|)` and `B(Λ, 1/(2(|Λ|+1))) ⊆ (T - T) - (T - T)`. -/
theorem chang_bogolyubov (T : Finset G) (hT : T.Nonempty) :
    ∃ Λ : Finset (AddChar G ℂ),
      (T.card : ℝ) * Λ.card ≤ 8 * Fintype.card G * log (Fintype.card G / T.card) ∧
      bohr Λ (1 / (2 * (Λ.card + 1))) ⊆ (T - T) - (T - T) := by
  classical
  obtain ⟨Γ, -, hsub, hspec⟩ := bogolyubov_spec T hT (ρ := 1 / 2) le_rfl
  have hN0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have ht0 : (0 : ℝ) < T.card := Nat.cast_pos.2 hT.card_pos
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = √((T.card : ℝ) / (4 * Fintype.card G)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact Real.sqrt_pos.2 (by positivity)
  have hδ2 : δ ^ 2 = (T.card : ℝ) / (4 * Fintype.card G) := by
    rw [hδdef]; exact Real.sq_sqrt (by positivity)
  have hfhat : ∀ γ : AddChar G ℂ, fhat (ind T) (-γ) = ∑ x ∈ T, (-γ) x := by
    intro γ
    rw [fhat]
    simp only [ind, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hΓ' : ∀ χ ∈ Γ.image Neg.neg, δ * T.card ≤ ‖∑ x ∈ T, χ x‖ := by
    intro χ hχ
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hχ
    have h := hspec γ hγ
    rw [hfhat] at h
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [mul_pow, hδ2]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨Λ, -, -, hcard, hspan⟩ := chang T hT hδ _ hΓ'
  refine ⟨Λ, ?_, fun x hx => hsub ?_⟩
  · rw [hδ2] at hcard
    have := mul_le_mul_of_nonneg_left hcard (show (0 : ℝ) ≤ 4 * Fintype.card G by positivity)
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _
      (by positivity : (4 * Fintype.card G : ℝ) ≠ 0)] at this
    linarith
  · rw [mem_bohr] at hx ⊢
    intro γ hγ
    obtain ⟨S, hS, T', hT', h⟩ := hspan (-γ) (Finset.mem_image_of_mem _ hγ)
    have hγx : γ x = patt S T' (-x) := by rw [← h, AddChar.neg_apply, neg_neg]
    rw [hγx]
    have hρ : (Λ.card : ℝ) * (1 / (2 * (Λ.card + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc ‖patt S T' (-x) - 1‖ ≤ ∑ γ ∈ S, ‖γ (-x) - 1‖ := norm_patt_sub_one_le hT' _
      _ = ∑ γ ∈ S, ‖γ x - 1‖ := by simp_rw [norm_char_neg]
      _ ≤ ∑ _γ ∈ S, 1 / (2 * ((Λ.card : ℝ) + 1)) :=
          Finset.sum_le_sum fun χ hχ => hx χ (hS hχ)
      _ ≤ ∑ _γ ∈ Λ, 1 / (2 * ((Λ.card : ℝ) + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
      _ ≤ 1 / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; exact hρ

omit [DecidableEq G] in
/-- Fourier coefficients of `h - h(· - y)`: `(1 - ψ(y)) ĥ(ψ)`. -/
lemma fhat_sub_translate (h : G → ℂ) (y : G) (ψ : AddChar G ℂ) :
    fhat (fun x => h x - h (x - y)) ψ = (1 - ψ y) * fhat h ψ := by
  have hsh : ∑ x, h (x - y) * ψ x = ψ y * fhat h ψ := by
    rw [fhat, Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.subRight y) _ (fun z => h z * ψ (z + y))
      fun x => by simp).trans (Finset.sum_congr rfl fun z _ => ?_)
    rw [AddChar.map_add_eq_mul]; ring
  simp only [fhat, sub_mul, Finset.sum_sub_distrib] at hsh ⊢
  rw [hsh]; ring

omit [DecidableEq G] in
/-- **Bohr sets almost fix functions with concentrated spectrum.** For `y ∈ B(Γ, ρ)`,
`N ∑ₓ ‖h x - h (x - y)‖² ≤ ρ² ∑_ψ ‖ĥ ψ‖² + 4 ∑_{ψ ∉ Γ} ‖ĥ ψ‖²`. -/
theorem sum_norm_sub_translate_le (h : G → ℂ) (Γ : Finset (AddChar G ℂ)) {ρ : ℝ}
    {y : G} (hy : y ∈ bohr Γ ρ) :
    Fintype.card G * ∑ x, ‖h x - h (x - y)‖ ^ 2 ≤
      ρ ^ 2 * ∑ ψ, ‖fhat h ψ‖ ^ 2 + 4 * ∑ ψ ∈ univ.filter (· ∉ Γ), ‖fhat h ψ‖ ^ 2 := by
  classical
  rw [mem_bohr] at hy
  have hpars := parseval (fun x => h x - h (x - y))
  simp_rw [fhat_sub_translate] at hpars
  rw [← hpars]
  have hsplit := Finset.sum_filter_add_sum_filter_not univ (· ∈ Γ)
    (fun ψ : AddChar G ℂ => ‖(1 - ψ y) * fhat h ψ‖ ^ 2)
  have hsplit2 := Finset.sum_filter_add_sum_filter_not univ (· ∈ Γ)
    (fun ψ : AddChar G ℂ => ‖fhat h ψ‖ ^ 2)
  have hin : ∑ ψ ∈ univ.filter (· ∈ Γ), ‖(1 - ψ y) * fhat h ψ‖ ^ 2 ≤
      ρ ^ 2 * ∑ ψ ∈ univ.filter (· ∈ Γ), ‖fhat h ψ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ψ hψ => ?_
    have h1 : ‖1 - ψ y‖ ≤ ρ := by
      rw [norm_sub_rev]; exact hy ψ (Finset.mem_filter.1 hψ).2
    rw [norm_mul, mul_pow]
    gcongr
  have hout : ∑ ψ ∈ univ.filter (· ∉ Γ), ‖(1 - ψ y) * fhat h ψ‖ ^ 2 ≤
      4 * ∑ ψ ∈ univ.filter (· ∉ Γ), ‖fhat h ψ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ψ _ => ?_
    have h1 : ‖1 - ψ y‖ ≤ 2 := by
      calc ‖1 - ψ y‖ ≤ ‖(1 : ℂ)‖ + ‖ψ y‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, AddChar.norm_apply]; norm_num
    rw [norm_mul, mul_pow]
    have h2 : ‖1 - ψ y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - ψ y)]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hle : ∑ ψ ∈ univ.filter (· ∈ Γ), ‖fhat h ψ‖ ^ 2 ≤ ∑ ψ, ‖fhat h ψ‖ ^ 2 := by
    rw [← hsplit2]; linarith [Finset.sum_nonneg fun ψ (_ : ψ ∈ univ.filter (· ∉ Γ)) =>
      sq_nonneg ‖fhat h ψ‖]
  rw [← hsplit]
  nlinarith [sq_nonneg ρ]

end Erdos142Lean.Bohr
