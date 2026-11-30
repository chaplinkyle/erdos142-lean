/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LocalizedStep

/-!
# Bloom–Sisask bootstrapping

In `relative_dense_translate_of_sift_loc` the smoothed function `(μ_T ∗)^k (μ_{A₁} ∗ 1_S)` is
compared with its Bohr translates in `L^q`, so the error is measured against `|Y| / |A₁|`, the
inverse density of the sifted set. Following Bloom and Sisask (arXiv:2309.02353, Lemma 8), we
use instead that the level set `S` sits where `g = D₀ |A|⁻² 1_A ∘ 1_A` exceeds `θ`: after the
Croot–Sisask step the correlation with `1_S` is bounded by the correlation with `g / θ`, and the
Bohr invariance is applied to `(μ_T ∗)^k (μ_{A₁} ∗ 1_A)`, whose `L²` mass is at most `|A|`.
The invariance error is then `(D₀/|A|) √((w + |Λ| r)² + 4 ε'^(2k))`, measured against the
inverse density `D₀ / |A|` of `A` itself, so `k ≈ log(1/α)` iterations and a width `≈ α`
suffice.

## Main results

* `Erdos142Lean.KelleyMeka.relative_dense_translate_of_sift_bs`
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Fourier Erdos142Lean.Bohr Real
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
/-- An upper bound on a sum of translates of `φ` is inherited by the iterated averages
`(μ_U ∗)^k φ`, which are convex combinations of translates of `φ`. -/
lemma sum_iterate_le_of_forall [Finite G] {ι : Type*} (U : Finset G) (hU : U.Nonempty) (k : ℕ)
    (φ : G → ℝ) (I : Finset ι) (e : ι → G) {m : ℝ} (hm : ∀ x, ∑ i ∈ I, φ (x + e i) ≤ m)
    (x : G) : ∑ i ∈ I, (avgTR U)^[k] φ (x + e i) ≤ m := by
  classical
  have : Fintype G := Fintype.ofFinite G
  simp_rw [avgTR_iterate_eq_sum]
  rw [Finset.sum_comm]
  calc ∑ τ, ∑ i ∈ I, wIter U k τ * φ (x + e i - τ)
      = ∑ τ, wIter U k τ * ∑ i ∈ I, φ (x - τ + e i) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [sub_add_eq_add_sub]
    _ ≤ ∑ τ, wIter U k τ * m :=
        Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hm _) (wIter_nonneg U k τ)
    _ = m := by rw [← Finset.sum_mul, sum_wIter U hU k, one_mul]

omit [Fintype G] [DecidableEq G] in
/-- The same for an average `μ_{A₁} ∗ ψ`. -/
lemma sum_avgConv_le_of_forall {ι : Type*} (A₁ : Finset G) (hA₁ : A₁.Nonempty)
    (ψ : G → ℝ) (I : Finset ι) (e : ι → G) {m : ℝ} (hm : ∀ x, ∑ i ∈ I, ψ (x + e i) ≤ m)
    (x : G) : ∑ i ∈ I, avgConv A₁ ψ (x + e i) ≤ m := by
  have hA0 : (0 : ℝ) < A₁.card := Nat.cast_pos.2 hA₁.card_pos
  unfold avgConv
  rw [← Finset.sum_div, Finset.sum_comm, div_le_iff₀ hA0]
  calc ∑ a ∈ A₁, ∑ i ∈ I, ψ (x + e i - a) = ∑ a ∈ A₁, ∑ i ∈ I, ψ (x - a + e i) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by
          rw [sub_add_eq_add_sub]
    _ ≤ ∑ _a ∈ A₁, m := Finset.sum_le_sum fun a _ => hm _
    _ = m * A₁.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- **Hölder on a subset.** For `C ⊆ Z` and `q > 1`,
`∑_{x ∈ C} d x ≤ |C|^(1 - 1/q) (∑_{z ∈ Z} |d z|^q)^(1/q)`. -/
lemma sum_le_card_rpow_mul_Lq (C Z : Finset G) (hCZ : C ⊆ Z) (d : G → ℝ) {q : ℝ}
    (hq : 1 < q) :
    ∑ x ∈ C, d x ≤ (C.card : ℝ) ^ (1 - 1 / q) * (∑ z ∈ Z, |d z| ^ q) ^ (1 / q) := by
  have hhol := Real.inner_le_Lp_mul_Lq C d (fun _ => (1 : ℝ))
    (Real.HolderConjugate.conjExponent hq)
  simp only [mul_one, abs_one, one_rpow, Finset.sum_const, nsmul_eq_mul] at hhol
  have hc : 1 / Real.conjExponent q = 1 - 1 / q := by
    unfold Real.conjExponent; field_simp
  rw [hc] at hhol
  have hle : (∑ x ∈ C, |d x| ^ q) ^ (1 / q) ≤ (∑ z ∈ Z, |d z| ^ q) ^ (1 / q) :=
    rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.sum_le_sum_of_subset_of_nonneg hCZ fun _ _ _ => by positivity)
      (one_div_pos.2 (by linarith)).le
  calc ∑ x ∈ C, d x ≤ (∑ x ∈ C, |d x| ^ q) ^ (1 / q) * (C.card : ℝ) ^ (1 - 1 / q) := hhol
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- `μ_{A₁} ∗ (1_A ∘ 1_A) (x) = ∑_{t ∈ A} (μ_{A₁} ∗ 1_A)(x + t)`. -/
lemma avgConv_autocorrR (A₁ A : Finset G) (x : G) :
    avgConv A₁ (autocorrR (indR A)) x = ∑ t ∈ A, avgConv A₁ (indR A) (x + t) := by
  classical
  unfold avgConv autocorrR
  rw [← Finset.sum_div]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ A)]
  have h0 : ∑ y ∈ univ.filter (· ∉ A), indR A y * indR A (y + (x - a)) = 0 :=
    Finset.sum_eq_zero fun y hy => by simp [indR, (Finset.mem_filter.1 hy).2]
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [indR, if_pos ht, one_mul]
  congr 2; abel

set_option maxHeartbeats 1000000 in
-- The statement carries many parameters; elaboration exceeds the default budget.
/-- **Bloom–Sisask bootstrapping step.** The hypotheses are those of
`relative_dense_translate_of_sift_loc` (the region condition is needed only for `Z` itself).
The conclusion has the same shape, but the Bohr-invariance error is
`(D₀/|A|) √((wd + |Λ| r)² + 4 ε'^(2k))` instead of an `L^q` error weighted by `|Y| / |A₁|`. -/
theorem relative_dense_translate_of_sift_bs [DecidableEq (AddChar G ℂ)]
    (A A₁ Z Y : Finset G) (hA : A.Nonempty) (hA₁ : A₁.Nonempty) (hA₁Z : A₁ ⊆ Z)
    (hY : Y.Nonempty) {θ D₀ ηs : ℝ} (hθ : 0 < θ) (hD₀ : 0 < D₀)
    (hpairs : ∑ a ∈ A₁, ∑ b ∈ A₁, (if b - a ∈ univ.filter (fun x =>
      D₀ / (A.card : ℝ) ^ 2 * autocorrR (indR A) x ≤ θ) then (1 : ℝ) else 0) <
        4 * ηs * (A₁.card : ℝ) ^ 2)
    (Γ₀ : Finset (AddChar G ℂ)) {ρ s ε q ε' wd r : ℝ} (hρ : 0 ≤ ρ)
    (n : ℕ) (hε : 0 < ε) (hq : 2 ≤ q) (hsmall : CSSampleBound n ε q)
    (hε' : 0 < ε') (M : ℕ)
    (hM : 2 * Real.log (4 * (((A₁ + bohr Γ₀ ρ).card : ℝ) / A₁.card) ^ (n + 1)) < ε' ^ 2 * M)
    (hchang : LocalChangAt Γ₀ ρ s r ε' wd M) (k : ℕ)
    (hZ : ∀ z ∈ Z, ∀ j ≤ k, ∀ v ∈ j • (bohr Γ₀ ρ - bohr Γ₀ ρ), z - v ∈ Y) :
    ∃ Λ : Finset (AddChar G ℂ), Λ.card < M ∧ ∀ B ⊆ bohr (Γ₀ ∪ Λ) (min s r), B.Nonempty →
      ∃ w : G, ∃ y ∈ A,
      (θ * (1 - 4 * ηs - k * ((3 * Y.card) ^ (1 / q) * (2 * ε)) * (A₁.card : ℝ) ^ (-(1 / q))) -
          D₀ / A.card * √((wd + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * k))) *
        ((A.card : ℝ) / D₀) * B.card ≤
      ((B.image fun b => w - b).filter fun z => y + z ∈ A).card := by
  classical
  have hq1 : (1 : ℝ) < q := by linarith
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  have hA₁0 : (0 : ℝ) < A₁.card := Nat.cast_pos.2 hA₁.card_pos
  set c : ℝ := D₀ / (A.card : ℝ) ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set T := univ.filter (fun x => c * autocorrR (indR A) x ≤ θ) with hT
  have hcorr := sum_avgConv_compl_ge A₁ T hA₁ hpairs
  have hf : ∀ y, 0 ≤ indR Tᶜ y ∧ indR Tᶜ y ≤ 1 := fun y => by
    by_cases hy : y ∈ Tᶜ <;> simp [indR, hy]
  -- `1_{Tᶜ} ≤ g / θ` with `g = c (1_A ∘ 1_A) ≥ 0`
  have hTg : ∀ x, θ * indR Tᶜ x ≤ c * autocorrR (indR A) x := fun x => by
    have hg0 : 0 ≤ autocorrR (indR A) x := Finset.sum_nonneg fun y _ => by
      unfold indR; split_ifs <;> norm_num
    by_cases hx : x ∈ Tᶜ
    · have : θ < c * autocorrR (indR A) x := by simpa [hT] using hx
      simp only [indR, if_pos hx, mul_one]; exact this.le
    · simp only [indR, if_neg hx, mul_zero]; positivity
  -- Croot–Sisask
  set S := bohr Γ₀ ρ with hSdef
  have hSne : S.Nonempty := bohr_nonempty Γ₀ hρ
  obtain ⟨X, hXS, u, hXne, hcount, hsm⟩ :=
    local_croot_sisask_smoothing A₁ S Y hA₁ hSne hY (indR Tᶜ) hf n hε hq1.le hsmall
  have hX0 : (0 : ℝ) < X.card := Nat.cast_pos.2 hXne.card_pos
  have hS0 : (0 : ℝ) < S.card := Nat.cast_pos.2 hSne.card_pos
  have hratio : 2 * (S.card : ℝ) / X.card ≤ 4 * (((A₁ + S).card : ℝ) / A₁.card) ^ (n + 1) := by
    rw [div_le_iff₀ hX0, div_pow]
    have hAp : (0 : ℝ) < (A₁.card : ℝ) ^ (n + 1) := pow_pos hA₁0 _
    rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hAp]
    nlinarith [hcount]
  have hM' : 2 * log (2 * (S.card : ℝ) / X.card) < ε' ^ 2 * M := by
    refine lt_of_le_of_lt ?_ hM
    have := Real.log_le_log (by positivity) hratio
    linarith
  -- Bohr invariance of the smoothed `μ_{A₁} ∗ 1_A`
  set φ := avgConv A₁ (indR A) with hφ
  obtain ⟨Λ, hΛM, hinv⟩ := local_bohr_invariance_of X Γ₀ hXne hXS hε' M hM' hchang u
    (fun x => (φ x : ℂ)) k
  refine ⟨Λ, hΛM, fun B hBsub hBne => ?_⟩
  set U := X.image (· + u) with hU
  have hUne : U.Nonempty := hXne.image _
  set H := (avgTR U)^[k] (avgConv A₁ (indR Tᶜ)) with hH
  set Φ := (avgTR U)^[k] φ with hΦ
  set E := (k : ℝ) * ((3 * Y.card) ^ (1 / q) * (2 * ε)) with hE
  set V := (wd + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * k) with hV
  have hV0 : 0 ≤ V := by positivity
  -- (1) the Croot–Sisask error on `A₁`
  have h1 : (1 - 4 * ηs - E * (A₁.card : ℝ) ^ (-(1 / q))) * A₁.card ≤ ∑ z ∈ A₁, H z := by
    have hhol := sum_le_card_rpow_mul_Lq A₁ Z hA₁Z
      (fun z => avgConv A₁ (indR Tᶜ) z - H z) hq1
    have hL := hsm k Z fun z hz j hj v hv => hZ z hz j hj v hv
    have hpow : (A₁.card : ℝ) ^ (1 - 1 / q) = A₁.card * (A₁.card : ℝ) ^ (-(1 / q)) := by
      rw [sub_eq_add_neg, rpow_add hA₁0, rpow_one]
    rw [Finset.sum_sub_distrib, hpow] at hhol
    have := mul_le_mul_of_nonneg_left hL (by positivity :
      (0 : ℝ) ≤ A₁.card * (A₁.card : ℝ) ^ (-(1 / q)))
    nlinarith
  -- (2) comparison with `g`
  have h2 : ∀ z, θ * H z ≤ c * ∑ t ∈ A, Φ (z + t) := fun z => by
    rw [hH, hΦ, avgTR_iterate_eq_sum, Finset.mul_sum]
    simp_rw [avgTR_iterate_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun τ _ => ?_
    have hw := wIter_nonneg U k τ
    have hle : θ * avgConv A₁ (indR Tᶜ) (z - τ) ≤ c * avgConv A₁ (autocorrR (indR A)) (z - τ) := by
      unfold avgConv
      rw [mul_div_assoc', mul_div_assoc', Finset.mul_sum, Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hTg _) hA₁0.le
    rw [avgConv_autocorrR, Finset.mul_sum] at hle
    calc θ * (wIter U k τ * avgConv A₁ (indR Tᶜ) (z - τ))
        = wIter U k τ * (θ * avgConv A₁ (indR Tᶜ) (z - τ)) := by ring
      _ ≤ wIter U k τ * ∑ t ∈ A, c * φ (z - τ + t) := mul_le_mul_of_nonneg_left hle hw
      _ = ∑ t ∈ A, c * (wIter U k τ * φ (z + t - τ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by rw [sub_add_eq_add_sub]; ring
  -- (3) Bohr invariance, paired with `1_A`
  have hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x => avgConv_mem A₁ hA₁ (indR A)
    (fun y => by by_cases hy : y ∈ A <;> simp [indR, hy]) x
  have hφ2 : ∑ x, φ x ^ 2 ≤ A.card := by
    calc ∑ x, φ x ^ 2 ≤ ∑ x, φ x :=
          Finset.sum_le_sum fun x _ => by nlinarith [hφ01 x]
      _ = ∑ x, indR A x := sum_avgConv A₁ hA₁ _
      _ = A.card := by simp [indR]
  have h3 : ∀ b ∈ B, ∀ z, ∑ t ∈ A, Φ (z + t) - ∑ t ∈ A, Φ (z + t - b) ≤ A.card * √V := by
    intro b hb z
    have hinvb := hinv b (hBsub hb)
    rw [avgT_ofReal_iterate] at hinvb
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hinvb
    have hL2 : ∑ t ∈ A, (Φ (z + t) - Φ (z + t - b)) ^ 2 ≤ V * A.card := by
      calc ∑ t ∈ A, (Φ (z + t) - Φ (z + t - b)) ^ 2
          = ∑ x ∈ A.image (z + ·), (Φ x - Φ (x - b)) ^ 2 :=
            by rw [Finset.sum_image fun _ _ _ _ h => add_left_cancel h]
        _ ≤ ∑ x, (Φ x - Φ (x - b)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
              positivity
        _ ≤ V * ∑ x, φ x ^ 2 := hinvb
        _ ≤ V * A.card := mul_le_mul_of_nonneg_left hφ2 hV0
    have hcs := sq_sum_le_card_mul_sum_sq (s := A) (f := fun t => Φ (z + t) - Φ (z + t - b))
    rw [Finset.sum_sub_distrib] at hcs
    have hsq : (∑ t ∈ A, Φ (z + t) - ∑ t ∈ A, Φ (z + t - b)) ^ 2 ≤ (A.card * √V) ^ 2 := by
      rw [mul_pow, sq_sqrt hV0]
      calc _ ≤ (A.card : ℝ) * ∑ t ∈ A, (Φ (z + t) - Φ (z + t - b)) ^ 2 := hcs
        _ ≤ A.card * (V * A.card) := mul_le_mul_of_nonneg_left hL2 hA0.le
        _ = _ := by ring
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  -- (4) the best translate
  set F : G → ℝ := fun x => ∑ p ∈ A ×ˢ B, indR A (x + (p.1 - p.2)) with hF
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image univ F univ_nonempty
  have hbound : ∀ z, ∑ p ∈ A ×ˢ B, Φ (z + (p.1 - p.2)) ≤ F x₀ :=
    sum_iterate_le_of_forall U hUne k φ (A ×ˢ B) (fun p => p.1 - p.2)
      (sum_avgConv_le_of_forall A₁ hA₁ (indR A) (A ×ˢ B) (fun p => p.1 - p.2)
        fun x => hx₀ x (Finset.mem_univ _))
  set P := θ * (1 - 4 * ηs - E * (A₁.card : ℝ) ^ (-(1 / q))) with hP
  have h4 : ∀ b ∈ B, P * A₁.card ≤
      c * (∑ z ∈ A₁, ∑ t ∈ A, Φ (z + t - b) + A₁.card * (A.card * √V)) := by
    intro b hb
    have hsum : θ * ∑ z ∈ A₁, H z ≤ c * ∑ z ∈ A₁, ∑ t ∈ A, Φ (z + t) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun z _ => h2 z
    have hdiff : ∑ z ∈ A₁, ∑ t ∈ A, Φ (z + t) ≤
        ∑ z ∈ A₁, ∑ t ∈ A, Φ (z + t - b) + A₁.card * (A.card * √V) := by
      have := Finset.sum_le_sum fun z (_ : z ∈ A₁) => h3 b hb z
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
      linarith
    have := mul_le_mul_of_nonneg_left h1 hθ.le
    calc P * A₁.card = θ * ((1 - 4 * ηs - E * (A₁.card : ℝ) ^ (-(1 / q))) * A₁.card) := by
          rw [hP]; ring
      _ ≤ θ * ∑ z ∈ A₁, H z := this
      _ ≤ _ := hsum.trans (mul_le_mul_of_nonneg_left hdiff hc0.le)
  have h5 : ∑ b ∈ B, ∑ z ∈ A₁, ∑ t ∈ A, Φ (z + t - b) ≤ A₁.card * F x₀ := by
    rw [Finset.sum_comm]
    calc ∑ z ∈ A₁, ∑ b ∈ B, ∑ t ∈ A, Φ (z + t - b)
        = ∑ z ∈ A₁, ∑ p ∈ A ×ˢ B, Φ (z + (p.1 - p.2)) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_product, Finset.sum_comm]
          simp_rw [add_sub_assoc]
      _ ≤ ∑ _z ∈ A₁, F x₀ := Finset.sum_le_sum fun z _ => hbound z
      _ = A₁.card * F x₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  set cnt : G → ℕ := fun t => ((B.image fun b => x₀ - b).filter fun z => t + z ∈ A).card
    with hcnt
  have hFcnt : F x₀ = ∑ t ∈ A, (cnt t : ℝ) := by
    rw [hF]; dsimp only
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hcnt]; dsimp only
    rw [Finset.filter_image, card_image_of_injective _ sub_right_injective]
    simp only [indR]
    rw [Finset.sum_boole]
    congr 2
    ext b; simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hb, h⟩ <;> refine ⟨hb, ?_⟩ <;> convert h using 1 <;> abel
  obtain ⟨t₀, ht₀, hmax⟩ := Finset.exists_max_image A cnt hA
  have hFle : F x₀ ≤ A.card * cnt t₀ := by
    rw [hFcnt]
    calc ∑ t ∈ A, (cnt t : ℝ) ≤ ∑ _t ∈ A, (cnt t₀ : ℝ) :=
          Finset.sum_le_sum fun t ht => by exact_mod_cast hmax t ht
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨x₀, t₀, ht₀, ?_⟩
  -- (5) assemble
  have hB0 : (0 : ℝ) < B.card := Nat.cast_pos.2 hBne.card_pos
  have hsumB := Finset.sum_le_sum h4
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul] at hsumB
  have h6 : (B.card * P) * A₁.card ≤ (c * F x₀ + c * B.card * (A.card * √V)) * A₁.card := by
    have := mul_le_mul_of_nonneg_left h5 hc0.le
    nlinarith
  have h7 := le_of_mul_le_mul_right h6 hA₁0
  set K := D₀ / A.card with hK
  have hK0 : 0 < K := by positivity
  have hcA : c * A.card = K := by rw [hc, hK]; field_simp
  have hAK : (A.card : ℝ) / D₀ = 1 / K := by rw [hK]; field_simp
  have h8 : c * F x₀ ≤ K * cnt t₀ := by
    rw [← hcA, mul_assoc]; exact mul_le_mul_of_nonneg_left hFle hc0.le
  have h9 : c * B.card * (A.card * √V) = B.card * (K * √V) := by rw [← hcA]; ring
  rw [hAK, show (P - K * √V) * (1 / K) * B.card = ((P - K * √V) * B.card) / K by ring,
    div_le_iff₀ hK0]
  nlinarith

set_option maxHeartbeats 1000000 in
-- The statement carries many parameters; elaboration exceeds the default budget.
omit [DecidableEq G] in
/-- **One localised Kelley–Meka step with Bloom–Sisask bootstrapping.** The hypotheses are those
of `localized_increment_step`; in the conclusion the Bohr-invariance error is
`√((wd + M r)² + 4ε'^(2kk)) / α`, so `ε'^kk` and the width `wd + M r` need only be small
compared with the density `α` of `A`, not with that of the sifted set. -/
theorem localized_increment_step_bs
    (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ σ' κ ε : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (hε : 0 < ε) (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ)
    (hA'A : A' ⊆ A) (hA'σ : A' ⊆ bohr Γ σ) (hA' : A'.Nonempty)
    (hreg : ((bohr Γ (ρ + 4 * (σ' + σ))).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card)
    (hκ : κ ≤ (A.card : ℝ) / (bohr Γ ρ).card / 8)
    (hdense : 4 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card)
    (hη : 2 * κ * (bohr Γ ρ).card / A.card ≤ ε / 8) (m : ℕ)
    (hεK : ε ^ (2 * m + 2) ≤ (A'.card : ℝ) / (bohr Γ (σ' + σ)).card / 2 ^ (2 * m + 2))
    {k p : ℕ} (hKk : 2 * m + 2 ≤ k) (hk : Odd k) (hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4)
    (hkp : 2 * k ≤ p) (hp : 64 * ((1 + ε / 4) ^ (2 * k) + 1) * (1 + ε / 4) ^ p ≤
      (ε / 2) ^ (2 * k) * (1 + 3 * ε / 8) ^ p)
    {ηs : ℝ} (hηs : 0 < ηs) (hpar : (1 + ε / 8) ^ p ≤ ηs * ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p))
    {ρ₀ t ε₁ q ε' wd r : ℝ} (hρ₀ : 0 ≤ ρ₀) (ht : 0 ≤ t) (hr : 0 ≤ r) (hwd : 0 ≤ wd)
    (kk : ℕ) (hkk : 1 ≤ kk)
    (hregD : ∀ ρ', (ρ' = σ' ∨ ρ' = σ' + σ) →
      ((bohr Γ (ρ' + t + kk * (ρ₀ + ρ₀))).card : ℝ) ≤ 2 * (bohr Γ ρ').card)
    (n : ℕ) (hε₁ : 0 < ε₁) (hq : 2 ≤ q)
    (hsmall : CSSampleBound n ε₁ q)
    (hε' : 0 < ε') (M : ℕ)
    (hM : 2 * log (4 * (8 / (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
      ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p))) ^ (n + 1)) < ε' ^ 2 * M)
    (hchang : ∀ Γ₀ : Finset (AddChar G ℂ), (∀ x, ((bohr Γ₀ x).card : ℝ) = (bohr Γ x).card) →
      LocalChangAt Γ₀ ρ₀ t r ε' wd M) :
    ∃ Γ' : Finset (AddChar G ℂ), Γ'.card ≤ Γ.card + M ∧
      ∀ B ⊆ bohr Γ' (min t r), B.Nonempty → ∃ A₂ ⊆ B, ThreeAPFree (A₂ : Set G) ∧
        ((1 + ε / 8) * (1 - 4 * ηs - 2 * kk * ε₁ * (24 / (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
              ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p))) ^ (1 / q)) -
          √((wd + M * r) ^ 2 + 4 * ε' ^ (2 * kk)) / ((A.card : ℝ) / (bohr Γ ρ).card)) *
          ((A.card : ℝ) / (bohr Γ ρ).card) * B.card ≤ A₂.card := by
  classical
  set Γh := halveChars hinj Γ with hΓh
  set α : ℝ := (A.card : ℝ) / (bohr Γ ρ).card with hα
  set Rp : ℝ := (1 + ε / 4) ^ p - (1 + ε / 8) ^ p with hRp
  have hcard : ∀ x, ((bohr Γh x).card : ℝ) = (bohr Γ x).card := fun x => by
    rw [hΓh, card_bohr_halve]
  obtain ⟨ρ', hρ', s, hs1, hs2⟩ := relative_sift_step hinj Γ hρ hσ hσ' hε A A' hA hAB hA'A hA'σ
    hA' hreg hκ hdense hη m hεK hKk hk hk4 hkp hp hηs hpar
  have hρ'0 : 0 ≤ ρ' := by rcases hρ' with rfl | rfl <;> linarith
  set D := bohr Γh ρ' with hD
  set A₁ := relSift A D s with hA₁
  have hA₁D : A₁ ⊆ D := relSift_subset A D s
  have hAne : A.Nonempty := hA'.mono hA'A
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hAne.card_pos
  have hB0 : (0 : ℝ) < (bohr Γ ρ).card := by
    obtain ⟨a, ha⟩ := hAne; exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, hAB ha⟩)
  have hα0 : 0 < α := div_pos hA0 hB0
  have hθp : 0 < (1 + ε / 8) ^ p := by positivity
  have hR : 0 < Rp := by
    by_contra h; push Not at h; nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hηs.le, h⟩)]
  set L := α ^ p * Rp with hL
  have hL0 : 0 < L := by positivity
  have hD0 : (0 : ℝ) < D.card := Nat.cast_pos.2 (bohr_nonempty _ hρ'0).card_pos
  have hA₁L : (D.card : ℝ) * L / 4 < A₁.card := hs1
  have hA₁ne : A₁.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast (by positivity : (0 : ℝ) < D.card * L / 4).trans hA₁L
  have hA₁0 : (0 : ℝ) < A₁.card := Nat.cast_pos.2 hA₁ne.card_pos
  set Y := bohr Γh (ρ' + t + kk * (ρ₀ + ρ₀)) with hY
  have hYD : (Y.card : ℝ) ≤ 2 * D.card := by
    rw [hY, hD, hcard, hcard]; exact hregD ρ' hρ'
  have hYne : Y.Nonempty := bohr_nonempty _ (by positivity)
  set S₀ := bohr Γh ρ₀
  have hkkR : (1 : ℝ) ≤ kk := by exact_mod_cast hkk
  have hsum : A₁ + S₀ ⊆ Y := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hx
    refine bohr_mono ?_ (add_mem_bohr (hA₁D ha) hb)
    have : ρ₀ ≤ (kk : ℝ) * (ρ₀ + ρ₀) := by
      have := mul_le_mul_of_nonneg_right hkkR (by linarith : (0 : ℝ) ≤ ρ₀ + ρ₀)
      linarith
    linarith
  have hM' : 2 * log (4 * (((A₁ + S₀).card : ℝ) / A₁.card) ^ (n + 1)) < ε' ^ 2 * M := by
    refine lt_of_le_of_lt ?_ hM
    have hpos : (0 : ℝ) < ((A₁ + S₀).card : ℝ) / A₁.card := by
      have : (A₁ + S₀).Nonempty := hA₁ne.add (bohr_nonempty _ hρ₀)
      exact div_pos (Nat.cast_pos.2 this.card_pos) hA₁0
    have hle : ((A₁ + S₀).card : ℝ) / A₁.card ≤ 8 / L := by
      rw [div_le_div_iff₀ hA₁0 hL0]
      have h1 : ((A₁ + S₀).card : ℝ) ≤ Y.card := by exact_mod_cast card_le_card hsum
      have h2 : ((A₁ + S₀).card : ℝ) * L ≤ 2 * D.card * L :=
        mul_le_mul_of_nonneg_right (h1.trans hYD) hL0.le
      have h3 : (D.card : ℝ) * L < 4 * A₁.card := by linarith
      linarith
    have := log_le_log (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hpos.le hle (n + 1)) (by norm_num : (0 : ℝ) ≤ 4))
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have hZ : ∀ z ∈ D, ∀ j ≤ kk, ∀ v ∈ j • (S₀ - S₀), z - v ∈ Y := by
    intro z hz j hj v hv
    have hv' : v ∈ bohr Γh (kk * (ρ₀ + ρ₀)) :=
      bohr_mono (by gcongr) (nsmul_sub_bohr_subset Γh ρ₀ j hv)
    exact bohr_mono (by linarith) (sub_mem_bohr hz hv')
  obtain ⟨Λ, hΛ, hBall⟩ := relative_dense_translate_of_sift_bs A A₁ D Y hAne hA₁ne hA₁D
    hYne (θ := 1 + ε / 8) (D₀ := (bohr Γ ρ).card) (by positivity) hB0 hs2
    Γh hρ₀ n hε₁ hq hsmall hε' M hM' (hchang Γh hcard) kk hZ
  refine ⟨Γh ∪ Λ, ?_, fun Bs hBsub hBne => ?_⟩
  · calc (Γh ∪ Λ).card ≤ Γh.card + Λ.card := card_union_le _ _
      _ ≤ Γ.card + M := by
        have : Γh.card ≤ Γ.card := card_halveChars_le hinj Γ
        omega
  obtain ⟨w, y, hy, h⟩ := hBall Bs hBsub hBne
  refine ⟨Bs.filter fun b => y + w - b ∈ A, Finset.filter_subset _ _,
    threeAPFree_filter_sub hA Bs (y + w), ?_⟩
  have hcnt : ((Bs.image fun b => w - b).filter fun z => y + z ∈ A).card =
      (Bs.filter fun b => y + w - b ∈ A).card := by
    rw [Finset.filter_image, card_image_of_injective _ sub_right_injective]
    congr 1; ext b; simp [add_sub_assoc]
  have hcntR : (((Bs.image fun b => w - b).filter fun z => y + z ∈ A).card : ℝ) =
      ((Bs.filter fun b => y + w - b ∈ A).card : ℝ) := congrArg _ hcnt
  refine le_trans ?_ (h.trans_eq hcntR)
  -- compare the error terms
  have hq0 : 0 < 1 / q := one_div_pos.2 (by linarith)
  have hE1 : (3 * (Y.card : ℝ)) ^ (1 / q) * (A₁.card : ℝ) ^ (-(1 / q)) ≤ (24 / L) ^ (1 / q) := by
    refine rpow_mul_rpow_neg_le (by positivity) hA₁0 hq0 ?_
    rw [div_le_div_iff₀ hA₁0 hL0]
    have : (Y.card : ℝ) * L ≤ 2 * D.card * L := mul_le_mul_of_nonneg_right hYD hL0.le
    linarith
  have hCS : (kk : ℝ) * ((3 * Y.card) ^ (1 / q) * (2 * ε₁)) * (A₁.card : ℝ) ^ (-(1 / q)) ≤
      2 * kk * ε₁ * (24 / L) ^ (1 / q) := by
    have := mul_le_mul_of_nonneg_left hE1 (by positivity : (0 : ℝ) ≤ 2 * kk * ε₁)
    calc _ = 2 * kk * ε₁ * ((3 * (Y.card : ℝ)) ^ (1 / q) * (A₁.card : ℝ) ^ (-(1 / q))) := by
          ring
      _ ≤ _ := this
  have hV : √((wd + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * kk)) ≤
      √((wd + M * r) ^ 2 + 4 * ε' ^ (2 * kk)) :=
    Real.sqrt_le_sqrt (sq_add_mul_le hΛ hwd hr)
  have hD0' : ((bohr Γ ρ).card : ℝ) / A.card = 1 / α := by rw [hα]; field_simp
  rw [hD0', ← hα]
  have hBs : (0 : ℝ) ≤ Bs.card := Nat.cast_nonneg _
  have hθ : (0 : ℝ) ≤ 1 + ε / 8 := by positivity
  have hαinv : 1 / α * √((wd + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * kk)) ≤
      √((wd + M * r) ^ 2 + 4 * ε' ^ (2 * kk)) / α := by
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hV hα0.le
  have hmain : (1 + ε / 8) * (1 - 4 * ηs - 2 * kk * ε₁ * (24 / L) ^ (1 / q)) -
        √((wd + M * r) ^ 2 + 4 * ε' ^ (2 * kk)) / α ≤
      (1 + ε / 8) * (1 - 4 * ηs - (kk : ℝ) * ((3 * Y.card) ^ (1 / q) * (2 * ε₁)) *
        (A₁.card : ℝ) ^ (-(1 / q))) -
        1 / α * √((wd + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * kk)) := by
    have := mul_le_mul_of_nonneg_left hCS hθ
    nlinarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmain hα0.le) hBs

end Erdos142Lean.KelleyMeka
