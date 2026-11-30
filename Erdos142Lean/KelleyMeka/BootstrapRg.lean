/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Bootstrap

/-!
# Bootstrapping with a relative error (Raghavan)

`relative_dense_translate_of_sift_bs` bounds the Bohr-invariance error of
`(μ_T ∗)^k (μ_{A₁} ∗ 1_A)` one translate at a time, so the error is measured against the
inverse density `D₀ / |A|`. Following Raghavan (arXiv:2603.27045, §2.2 and Lemma 3.3), we apply
Cauchy–Schwarz once to the whole pairing `∑_{z ∈ A₁, t ∈ A}`: the error becomes
`√V · ∑ₓ (μ_{A₁} ∗ 1_A)(x)²`, and `D₀/|A|² · |A₁|² ∑ₓ (μ_{A₁} ∗ 1_A)(x)²` is the average of
`g = D₀/|A|² · 1_A ∘ 1_A` over differences of `A₁`. When that average is at most `Cm θ`
(which iterated sifting arranges), the error is `Cm θ √V`, relative to the level `θ` itself,
so a bounded number of convolution factors and bounded Bohr widths suffice.

## Main results

* `Erdos142Lean.KelleyMeka.sum_sq_avgConv_indR`
* `Erdos142Lean.KelleyMeka.relative_dense_translate_of_sift_rg`
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Fourier Erdos142Lean.Bohr Real
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `∑_{z ∈ A₁} ∑_{t ∈ A} f (z + t) = |A₁| ∑ₓ (μ_{A₁} ∗ 1_A)(x) f x`. -/
lemma sum_sum_add_eq_avgConv (A₁ A : Finset G) (hA₁ : A₁.Nonempty) (f : G → ℝ) :
    ∑ z ∈ A₁, ∑ t ∈ A, f (z + t) = A₁.card * ∑ x, avgConv A₁ (indR A) x * f x := by
  have hA0 : (A₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hA₁.card_pos.ne'
  have e : (A₁.card : ℝ) * ∑ x, avgConv A₁ (indR A) x * f x =
      ∑ z ∈ A₁, ∑ x, indR A (x - z) * f x := by
    unfold avgConv
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ hA0, Finset.sum_mul]
  rw [e]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun x => x - z ∈ A)]
  have h0 : ∑ x ∈ univ.filter (fun x => x - z ∉ A), indR A (x - z) * f x = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [indR, (Finset.mem_filter.1 hx).2]
  rw [h0, add_zero]
  have : ∀ x ∈ univ.filter (fun x => x - z ∈ A), indR A (x - z) * f x = f x := fun x hx => by
    simp [indR, (Finset.mem_filter.1 hx).2]
  rw [Finset.sum_congr rfl this]
  refine Finset.sum_nbij' (fun t => z + t) (fun x => x - z) ?_ ?_ ?_ ?_ ?_
  · intro t ht; simp [ht]
  · intro x hx; simpa using hx
  · intro t _; simp
  · intro x _; simp
  · intro t _; rfl

/-- `|A₁|² ∑ₓ (μ_{A₁} ∗ 1_A)(x)² = ∑_{a, b ∈ A₁} (1_A ∘ 1_A)(b - a)`. -/
lemma sum_sq_avgConv_indR (A₁ A : Finset G) (hA₁ : A₁.Nonempty) :
    (A₁.card : ℝ) ^ 2 * ∑ x, avgConv A₁ (indR A) x ^ 2 =
      ∑ a ∈ A₁, ∑ b ∈ A₁, autocorrR (indR A) (b - a) := by
  have hA0 : (A₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hA₁.card_pos.ne'
  unfold avgConv autocorrR
  rw [Finset.mul_sum]
  simp_rw [div_pow, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero 2 hA0), sq,
    Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact Fintype.sum_equiv (Equiv.subRight b) _ _ fun x => by
    simp only [Equiv.subRight_apply]; rw [mul_comm]; congr 2; abel

set_option maxHeartbeats 1000000 in
-- The statement carries many parameters; elaboration exceeds the default budget.
/-- **Bootstrapping with a relative error.** The hypotheses are those of
`relative_dense_translate_of_sift_bs`, together with an upper bound `Cm θ` for the average of
`g = D₀/|A|² · 1_A ∘ 1_A` over the differences `b - a`, `a, b ∈ A₁`. The Bohr-invariance error
is then `Cm θ √((wd + |Λ| r)² + 4 ε'^(2k))`. -/
theorem relative_dense_translate_of_sift_rg [DecidableEq (AddChar G ℂ)]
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
    (hZ : ∀ z ∈ Z, ∀ j ≤ k, ∀ v ∈ j • (bohr Γ₀ ρ - bohr Γ₀ ρ), z - v ∈ Y)
    {Cm : ℝ}
    (hm : D₀ / (A.card : ℝ) ^ 2 * ∑ a ∈ A₁, ∑ b ∈ A₁, autocorrR (indR A) (b - a) ≤
      Cm * θ * (A₁.card : ℝ) ^ 2) :
    ∃ Λ : Finset (AddChar G ℂ), Λ.card < M ∧ ∀ B ⊆ bohr (Γ₀ ∪ Λ) (min s r), B.Nonempty →
      ∃ w : G, ∃ y ∈ A,
      (θ * (1 - 4 * ηs - k * ((3 * Y.card) ^ (1 / q) * (2 * ε)) * (A₁.card : ℝ) ^ (-(1 / q))) -
          Cm * θ * √((wd + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * k))) *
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
  have hφ2 : (A₁.card : ℝ) ^ 2 * ∑ x, φ x ^ 2 =
      ∑ a ∈ A₁, ∑ b ∈ A₁, autocorrR (indR A) (b - a) := sum_sq_avgConv_indR A₁ A hA₁
  have hcφ : c * ∑ x, φ x ^ 2 ≤ Cm * θ := by
    have hA₁2 : (0 : ℝ) < (A₁.card : ℝ) ^ 2 := by positivity
    have : c * (∑ x, φ x ^ 2) * (A₁.card : ℝ) ^ 2 ≤ Cm * θ * (A₁.card : ℝ) ^ 2 := by
      rw [mul_assoc, mul_comm (∑ x, φ x ^ 2), hφ2]; exact hm
    exact le_of_mul_le_mul_right this hA₁2
  have h3 : ∀ b ∈ B, ∑ z ∈ A₁, ∑ t ∈ A, Φ (z + t) - ∑ z ∈ A₁, ∑ t ∈ A, Φ (z + t - b) ≤
      A₁.card * (√V * ∑ x, φ x ^ 2) := by
    intro b hb
    have hinvb := hinv b (hBsub hb)
    rw [avgT_ofReal_iterate] at hinvb
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hinvb
    have e1 := sum_sum_add_eq_avgConv A₁ A hA₁ Φ
    have e2 := sum_sum_add_eq_avgConv A₁ A hA₁ (fun x => Φ (x - b))
    have e2' : ∑ z ∈ A₁, ∑ t ∈ A, Φ (z + t - b) = A₁.card * ∑ x, φ x * Φ (x - b) := e2
    rw [e1, e2', ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ φ (fun x => Φ x - Φ (x - b))
    have hs0 : 0 ≤ ∑ x, φ x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ∑ x, (φ x * Φ x - φ x * Φ (x - b)) = ∑ x, φ x * (Φ x - Φ (x - b)) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ √(∑ x, φ x ^ 2) * √(∑ x, (Φ x - Φ (x - b)) ^ 2) := hcs
      _ ≤ √(∑ x, φ x ^ 2) * √(V * ∑ x, φ x ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinvb) (Real.sqrt_nonneg _)
      _ = √V * ∑ x, φ x ^ 2 := by
          rw [Real.sqrt_mul hV0, ← mul_assoc, mul_comm (√(∑ x, φ x ^ 2)), mul_assoc,
            Real.mul_self_sqrt hs0]
  -- (4) the best translate
  set F : G → ℝ := fun x => ∑ p ∈ A ×ˢ B, indR A (x + (p.1 - p.2)) with hF
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image univ F univ_nonempty
  have hbound : ∀ z, ∑ p ∈ A ×ˢ B, Φ (z + (p.1 - p.2)) ≤ F x₀ :=
    sum_iterate_le_of_forall U hUne k φ (A ×ˢ B) (fun p => p.1 - p.2)
      (sum_avgConv_le_of_forall A₁ hA₁ (indR A) (A ×ˢ B) (fun p => p.1 - p.2)
        fun x => hx₀ x (Finset.mem_univ _))
  set P := θ * (1 - 4 * ηs - E * (A₁.card : ℝ) ^ (-(1 / q))) with hP
  have h4 : ∀ b ∈ B, P * A₁.card ≤
      c * (∑ z ∈ A₁, ∑ t ∈ A, Φ (z + t - b) + A₁.card * (√V * ∑ x, φ x ^ 2)) := by
    intro b hb
    have hsum : θ * ∑ z ∈ A₁, H z ≤ c * ∑ z ∈ A₁, ∑ t ∈ A, Φ (z + t) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun z _ => h2 z
    have hdiff : ∑ z ∈ A₁, ∑ t ∈ A, Φ (z + t) ≤
        ∑ z ∈ A₁, ∑ t ∈ A, Φ (z + t - b) + A₁.card * (√V * ∑ x, φ x ^ 2) := by
      have := h3 b hb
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
  have hW : c * (√V * ∑ x, φ x ^ 2) ≤ Cm * θ * √V := by
    have := mul_le_mul_of_nonneg_left hcφ (Real.sqrt_nonneg V)
    nlinarith
  have h6 : (B.card * P) * A₁.card ≤ (c * F x₀ + B.card * (Cm * θ * √V)) * A₁.card := by
    have := mul_le_mul_of_nonneg_left h5 hc0.le
    have hW' := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ B.card * A₁.card)
    nlinarith
  have h7 := le_of_mul_le_mul_right h6 hA₁0
  set K := D₀ / A.card with hK
  have hK0 : 0 < K := by positivity
  have hcA : c * A.card = K := by rw [hc, hK]; field_simp
  have hAK : (A.card : ℝ) / D₀ = 1 / K := by rw [hK]; field_simp
  have h8 : c * F x₀ ≤ K * cnt t₀ := by
    rw [← hcA, mul_assoc]; exact mul_le_mul_of_nonneg_left hFle hc0.le
  rw [hAK, show (P - Cm * θ * √V) * (1 / K) * B.card = ((P - Cm * θ * √V) * B.card) / K by ring,
    div_le_iff₀ hK0]
  nlinarith

end Erdos142Lean.KelleyMeka
