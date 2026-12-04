/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.EntropyDoubling

/-!
# Dense models by energy increment; centre-dependent frequencies (`BIGJUMP_GENERAL.md` §74)

**Part A: an abstract dense-model / weak-regularity lemma over an arbitrary weight `μ`.**
The Frieze–Kannan / Trevisan–Tulsiani–Vadhan energy-increment argument. Take any finite type
`X`, any weights `μ ≥ 0` (for example the scale-mixture ambient `ν`), and any class `F` of
distinguishers with `‖φ‖²_μ ≤ 1`. For every `f` and every `ε > 0` there are
`n ≤ ⌈‖f‖²_μ / ε²⌉` distinguishers `φ_i ∈ F` and coefficients `a_i` such that
`f − Σ aᵢ φᵢ` has correlation at most `ε` with every `ψ ∈ F`. The count depends on neither `X`,
`μ`, nor `|F|`, so it is dimension-free (`weak_regularity`, `weak_regularity_ceil`).

**Part B: centre-dependent frequencies suffice.** Boosting against *local* distinguishers
(a character on a window around a centre `yᵢ`) produces a different new-frequency set `Λᵢ` at
each centre. `LocalFreqPaidTranslateAt` is the averaged moved-centre step in which `Λᵢ, δᵢ, θᵢ`
may depend on the centre. It implies `PaidTranslateAt`, hence `KernelPaidTranslateAt` and the
`1/6` bound (`rothNumberNat_le_of_localFreqPaidTranslate`). Conversely,
`KernelPaidTranslateAt` implies it (constant families).
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr

section DenseModel

variable {X : Type*} [Fintype X]

/-- The `μ`-weighted inner product `⟨u, v⟩_μ = Σ μ(x) u(x) v(x)`. -/
def wip (μ : X → ℝ) (u v : X → ℝ) : ℝ := ∑ x, μ x * u x * v x

theorem wip_self_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (r : X → ℝ) : 0 ≤ wip μ r r :=
  sum_nonneg fun x _ => by rw [mul_assoc]; exact mul_nonneg (hμ x) (mul_self_nonneg _)

/-- **Energy step.** Subtracting the projection onto a distinguisher `φ` with `‖φ‖²_μ ≤ 1`
lowers the energy by at least the squared correlation. -/
theorem wip_energy_step (μ : X → ℝ) (r φ : X → ℝ) (hφ : wip μ φ φ ≤ 1) :
    wip μ (r - wip μ r φ • φ) (r - wip μ r φ • φ) ≤ wip μ r r - (wip μ r φ) ^ 2 := by
  set a := wip μ r φ with ha
  have e : wip μ (r - a • φ) (r - a • φ) = wip μ r r - 2 * a * wip μ r φ + a ^ 2 * wip μ φ φ := by
    unfold wip
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [e, ← ha]
  nlinarith [sq_nonneg a]

/-- **Dense model by energy increment (weak regularity relative to any weight `μ`).** If
`‖r‖²_μ ≤ k ε²`, then at most `k` distinguishers from `F` model `r` to within `ε` against all
of `F`. -/
theorem weak_regularity {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (F : Set (X → ℝ))
    (hF : ∀ φ ∈ F, wip μ φ φ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ (k : ℕ) (r : X → ℝ), wip μ r r ≤ k * ε ^ 2 →
      ∃ (n : ℕ) (a : Fin n → ℝ) (φ : Fin n → X → ℝ), n ≤ k ∧ (∀ i, φ i ∈ F) ∧
        ∀ ψ ∈ F, |wip μ (r - ∑ i, a i • φ i) ψ| ≤ ε := by
  intro k
  induction k with
  | zero =>
    intro r hr
    refine ⟨0, Fin.elim0, Fin.elim0, le_rfl, fun i => i.elim0, fun ψ hψ => ?_⟩
    simp only [univ_eq_empty, sum_empty, sub_zero]
    by_contra h
    push Not at h
    have hs := wip_energy_step μ r ψ (hF ψ hψ)
    have h0 := wip_self_nonneg hμ (r - wip μ r ψ • ψ)
    have : ε ^ 2 < (wip μ r ψ) ^ 2 := by
      nlinarith [abs_nonneg (wip μ r ψ), sq_abs (wip μ r ψ)]
    push_cast at hr
    nlinarith
  | succ k ih =>
    intro r hr
    by_cases h : ∀ ψ ∈ F, |wip μ r ψ| ≤ ε
    · refine ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun i => i.elim0, fun ψ hψ => ?_⟩
      simpa using h ψ hψ
    push Not at h
    obtain ⟨ψ, hψ, hlt⟩ := h
    set a := wip μ r ψ with ha
    have hs := wip_energy_step μ r ψ (hF ψ hψ)
    have hsq : ε ^ 2 < a ^ 2 := by nlinarith [abs_nonneg a, sq_abs a]
    have hr' : wip μ (r - a • ψ) (r - a • ψ) ≤ k * ε ^ 2 := by
      push_cast at hr
      rw [← ha] at hs
      nlinarith
    obtain ⟨n, b, φ, hn, hφ, hres⟩ := ih (r - a • ψ) hr'
    refine ⟨n + 1, Fin.cons a b, Fin.cons ψ φ, by omega, ?_, fun χ hχ => ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hψ
      · simpa using hφ j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [sub_add_eq_sub_sub]
      exact hres χ hχ

/-- **Dimension-free count.** Every `f` with `‖f‖²_μ ≤ 1` (for example `0 ≤ f ≤ 1` against a
probability weight) has an `ε`-model against `F` built from at most `⌈1/ε²⌉` distinguishers. -/
theorem weak_regularity_ceil {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (F : Set (X → ℝ))
    (hF : ∀ φ ∈ F, wip μ φ φ ≤ 1) {ε : ℝ} (hε : 0 < ε) (f : X → ℝ) (hf : wip μ f f ≤ 1) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (φ : Fin n → X → ℝ), n ≤ ⌈1 / ε ^ 2⌉₊ ∧ (∀ i, φ i ∈ F) ∧
      ∀ ψ ∈ F, |wip μ (f - ∑ i, a i • φ i) ψ| ≤ ε := by
  apply weak_regularity hμ F hF hε
  have hε2 : 0 < ε ^ 2 := by positivity
  have h1 : 1 / ε ^ 2 ≤ (⌈1 / ε ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : 1 ≤ (⌈1 / ε ^ 2⌉₊ : ℝ) * ε ^ 2 := by
    rw [div_le_iff₀ hε2] at h1
    linarith
  linarith

end DenseModel

section Steps

universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]

open Classical in
/-- **Averaged moved-centre step with centre-dependent frequencies.** Like
`KernelPaidTranslateAt`, but each centre `yᵢ` carries its own new frequencies `Λᵢ`, shrinks
`δᵢ` and width `θᵢ`. This is the output shape of boosting against local characters. -/
def LocalFreqPaidTranslateAt (G : Type*) [AddCommGroup G] [Fintype G]
    (α g lam₀ M δmin D T : ℝ) : Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : AddChar G ℂ → ℝ) (A : Finset G) (x : G),
    (∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 1) → A ⊆ (bohrW Γ ρ).image (x + ·) →
    ThreeAPFree (A : Set G) → α * (bohrW Γ ρ).card ≤ A.card → (Γ.card : ℝ) ≤ D →
    T ≤ (bohrW Γ ρ).card →
    ∃ (n : ℕ) (F : Fin n → G × ℝ) (Λ : Fin n → Finset (AddChar G ℂ))
      (δ : Fin n → AddChar G ℂ → ℝ) (θ : Fin n → ℝ),
      (∀ i, Disjoint Γ (Λ i) ∧ ((Λ i).card : ℝ) ≤ M ∧ (∀ χ ∈ Λ i, δmin ≤ δ i χ ∧ δ i χ ≤ 1) ∧
        lam₀ ≤ θ i ∧ 0 < θ i ∧ θ i ≤ 1 ∧ 0 ≤ (F i).2) ∧
      0 < ∑ i, (F i).2 * ((bohrW (Γ ∪ Λ i) (widthsW Γ ρ (δ i) (θ i))).card : ℝ) ∧
      (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) *
          ∑ i, (F i).2 * ((bohrW (Γ ∪ Λ i) (widthsW Γ ρ (δ i) (θ i))).card : ℝ) ≤
        ∑ i, (F i).2 *
          ((A.filter fun a => (F i).1 - a ∈ bohrW (Γ ∪ Λ i) (widthsW Γ ρ (δ i) (θ i))).card : ℝ)

open Classical in
/-- `LocalFreqPaidTranslateAt ⟹ PaidTranslateAt`: some centre pays with its own frequencies. -/
theorem paidTranslateAt_of_localFreqPaidTranslateAt {α g lam₀ M δmin D T : ℝ}
    (H : LocalFreqPaidTranslateAt G α g lam₀ M δmin D T) :
    PaidTranslateAt G α g lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨n, F, Λ, δ, θ, hi, hpos, hw⟩ := H Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨i, -, -, hbest⟩ := exists_of_weighted_sum_le univ (fun i => (F i).2)
    (fun i => ((bohrW (Γ ∪ Λ i) (widthsW Γ ρ (δ i) (θ i))).card : ℝ))
    (fun i => ((A.filter fun a => (F i).1 - a ∈
      bohrW (Γ ∪ Λ i) (widthsW Γ ρ (δ i) (θ i))).card : ℝ))
    (fun i _ => (hi i).2.2.2.2.2.2) hpos hw
  obtain ⟨h1, h2, h3, hlam, hθ0, hθ1, -⟩ := hi i
  exact ⟨Λ i, δ i, θ i, (F i).1, h1, h2, h3, hlam, hθ0, hθ1, hbest⟩

open Classical in
/-- `KernelPaidTranslateAt ⟹ LocalFreqPaidTranslateAt` (constant families). -/
theorem localFreqPaidTranslateAt_of_kernelPaidTranslateAt {α g lam₀ M δmin D T : ℝ}
    (H : KernelPaidTranslateAt G α g lam₀ M δmin D T) :
    LocalFreqPaidTranslateAt G α g lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨Λ, δ, θ, n, F, h1, h2, h3, hlam, hθ0, hθ1, hπ, hpos, hw⟩ :=
    H Γ ρ A x hρ hA hfree hd hΓ hT
  exact ⟨n, F, fun _ => Λ, fun _ => δ, fun _ => θ,
    fun i => ⟨h1, h2, h3, hlam, hθ0, hθ1, hπ i⟩, hpos, hw⟩

/-- `LocalFreqPaidTranslateAt ⟺ KernelPaidTranslateAt` (for `δ_min ≥ 0`). -/
theorem localFreqPaidTranslateAt_iff_kernelPaidTranslateAt {α g lam₀ M δmin D T : ℝ}
    (hδ : 0 ≤ δmin) :
    LocalFreqPaidTranslateAt G α g lam₀ M δmin D T ↔
      KernelPaidTranslateAt G α g lam₀ M δmin D T :=
  ⟨fun H => kernelPaidTranslateAt_of_paidTranslateAt hδ
      (paidTranslateAt_of_localFreqPaidTranslateAt H),
    localFreqPaidTranslateAt_of_kernelPaidTranslateAt⟩

end Steps

/-- **Global centre-dependent paid step**, with the parameters of `WidthKMStep`. -/
def LocalFreqPaidTranslate (g lam₀ M₀ X₀ : ℝ) : Prop :=
  ∀ N ℓ : ℕ, LocalFreqPaidTranslateAt (ZMod (2 * N + 1)) ((1 / 2 : ℝ) ^ ℓ) g lam₀
    (M₀ * ((ℓ : ℝ) + 1) ^ 4) (1 / (X₀ * ((ℓ : ℝ) + 1) ^ 4))
    (M₀ * ((ℓ : ℝ) + 1) ^ 4 * (1 + ((ℓ : ℝ) + 1) / log (1 + g))) (exp (4 * ((ℓ : ℝ) + 1)))

/-- **`LocalFreqPaidTranslate ⟹ r₃(N) ≤ 12N exp(-log 2 (log N/(K+4))^{1/6})`**. -/
theorem rothNumberNat_le_of_localFreqPaidTranslate {g C₀ lam₀ M₀ X₀ : ℝ} (hg : 0 < g)
    (hlam : 0 < lam₀) (hlam1 : lam₀ ≤ 1) (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hX₀ : 1 ≤ X₀)
    (H : LocalFreqPaidTranslate g lam₀ M₀ X₀) (N : ℕ) (hN : 1 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 12 * N *
      exp (-(log 2 * (log N / (widthK g C₀ lam₀ M₀ X₀ + 4)) ^ (1 / 6 : ℝ))) :=
  rothNumberNat_le_of_kernelPaidTranslate hg hlam hlam1 hC₀ hM₀ hX₀
    (fun N ℓ => (localFreqPaidTranslateAt_iff_kernelPaidTranslateAt
      (by have : (0 : ℝ) < X₀ := by linarith
          positivity)).mp (H N ℓ)) N hN

end Erdos142Lean.KelleyMeka
