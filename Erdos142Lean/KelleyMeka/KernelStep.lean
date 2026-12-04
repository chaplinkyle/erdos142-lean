/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.WeightedStep

/-!
# Covariant (kernel) moves and their bridge into the width ledger (`docs/BIGJUMP_GENERAL.md` §71)

A *covariant move* is a Markov kernel `K : G → G → ℝ` (rows `K z ·`) used in place of a single
translate `x ↦ x + t`. Mehler / Ornstein–Uhlenbeck moves `z ↦ √(1−c²) z + c g` are the model
case: they are reversible for the Gaussian ambient, so no lopsidedness is charged. On `ℤ/N` the
rows are *moved-centre* copies `μ_P(· − m(z))` of a narrow Bohr set `P`, i.e. group translates of
`P` whose centre `m(z)` depends on `z`.

* `sum_kernel_transpose`: `Σ_z μ(z) (Kψ)(z) = Σ_y (K^*μ)(y) ψ(y)`.
* `sum_mul_kernel_eq_of_reversible`: detailed balance `ν(x)K(x,y) = ν(y)K(y,x)` makes `K`
  self-adjoint in `L²(ν)`.
* `abs_sub_kernel_pairing_le`, `kernel_transfer`: if `ψ` is `K`-almost invariant in `L¹(μ)`
  (the covariant almost-periodicity hypothesis), an ambient gain against `ψ` transfers to the
  moved measure `K^*μ`.
* `KernelPaidTranslateAt`: an *averaged* increment over a finite family of moved centres `y_i`
  with weights `π_i ≥ 0`, all on one constant-shrink ledger Bohr set. It is **equivalent** to
  `PaidTranslateAt` (`paidTranslateAt_of_kernelPaidTranslateAt`,
  `kernelPaidTranslateAt_of_paidTranslateAt`).
* `widthStepAt_of_kernelPaidTranslateAt`, `KernelPaidTranslate`,
  `widthKMStep_of_kernelPaidTranslate`, `rothNumberNat_le_of_kernelPaidTranslate`: the bridge
  into the width ledger and the `log log`-free `1/6` bound.

So the output of any covariant almost-periodicity lemma whose kernel rows are translates of a
constant-shrink Bohr set feeds the ledger with no further loss; the open part is the lemma.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr

/-- **Adjoint identity.** `Σ_z μ(z) Σ_y K(z,y) ψ(y) = Σ_y (Σ_z μ(z) K(z,y)) ψ(y)`. -/
theorem sum_kernel_transpose {G : Type*} [Fintype G] (μ ψ : G → ℝ) (K : G → G → ℝ) :
    ∑ z, μ z * ∑ y, K z y * ψ y = ∑ y, (∑ z, μ z * K z y) * ψ y := by
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring

/-- **Reversibility.** If `ν(x)K(x,y) = ν(y)K(y,x)` for all `x, y`, then `K` is self-adjoint in
`L²(ν)`: `Σ_x ν(x) f(x) (Kg)(x) = Σ_y ν(y) (Kf)(y) g(y)`. -/
theorem sum_mul_kernel_eq_of_reversible {G : Type*} [Fintype G] (ν f g : G → ℝ)
    (K : G → G → ℝ) (hrev : ∀ x y, ν x * K x y = ν y * K y x) :
    ∑ x, ν x * f x * ∑ y, K x y * g y = ∑ y, ν y * (∑ x, K y x * f x) * g y := by
  have h1 : ∀ x, ν x * f x * ∑ y, K x y * g y = ∑ y, (ν x * K x y) * f x * g y := by
    intro x; rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  have h2 : ∀ y, ν y * (∑ x, K y x * f x) * g y = ∑ x, (ν y * K y x) * f x * g y := by
    intro y; rw [mul_sum, sum_mul]; exact sum_congr rfl fun x _ => by ring
  rw [sum_congr rfl fun x _ => h1 x, sum_congr rfl fun y _ => h2 y, sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [hrev x y]

/-- **Pairing defect.** For `μ ≥ 0`:
`|Σ μψ − Σ μ (Kψ)| ≤ Σ_z μ(z) |ψ(z) − (Kψ)(z)|`. -/
theorem abs_sub_kernel_pairing_le {G : Type*} [Fintype G] (μ ψ : G → ℝ) (K : G → G → ℝ)
    (hμ : ∀ z, 0 ≤ μ z) :
    |∑ z, μ z * ψ z - ∑ z, μ z * ∑ y, K z y * ψ y| ≤
      ∑ z, μ z * |ψ z - ∑ y, K z y * ψ y| := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun z _ => ?_))
  rw [← mul_sub, abs_mul, abs_of_nonneg (hμ z)]

/-- **Covariant transfer.** If `ψ` is `K`-almost invariant in `L¹(μ)` (error `≤ εM`) and the
ambient pairing gains `(1+2ε)M`, then the moved measure `K^*μ` gains `(1+ε)M`. -/
theorem kernel_transfer {G : Type*} [Fintype G] (μ ψ : G → ℝ) (K : G → G → ℝ)
    (hμ : ∀ z, 0 ≤ μ z) {ε M : ℝ} (hgain : (1 + 2 * ε) * M ≤ ∑ z, μ z * ψ z)
    (hinv : ∑ z, μ z * |ψ z - ∑ y, K z y * ψ y| ≤ ε * M) :
    (1 + ε) * M ≤ ∑ y, (∑ z, μ z * K z y) * ψ y := by
  rw [← sum_kernel_transpose]
  have h := (abs_le.mp ((abs_sub_kernel_pairing_le μ ψ K hμ).trans hinv)).2
  nlinarith

section Steps

universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]

open Classical in
/-- **Kernel (moved-centre) paid step.** One constant-shrink ledger Bohr set
`P = B_{Γ∪Λ}(θρ ∧ δ)` and a finite family of moved centres `y_i` with weights `π_i ≥ 0` such
that the *average* count of `A` on the rows `y_i − P` beats `(1+g) α_B |P|`. This is the output
shape of a covariant (Mehler-type) almost-periodicity step on `ℤ/N`. -/
def KernelPaidTranslateAt (G : Type*) [AddCommGroup G] [Fintype G] (α g lam₀ M δmin D T : ℝ) :
    Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : AddChar G ℂ → ℝ) (A : Finset G) (x : G),
    (∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 1) → A ⊆ (bohrW Γ ρ).image (x + ·) →
    ThreeAPFree (A : Set G) → α * (bohrW Γ ρ).card ≤ A.card → (Γ.card : ℝ) ≤ D →
    T ≤ (bohrW Γ ρ).card →
    ∃ (Λ : Finset (AddChar G ℂ)) (δ : AddChar G ℂ → ℝ) (θ : ℝ) (n : ℕ) (F : Fin n → G × ℝ),
      Disjoint Γ Λ ∧ (Λ.card : ℝ) ≤ M ∧ (∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) ∧ lam₀ ≤ θ ∧
      0 < θ ∧ θ ≤ 1 ∧ (∀ i, 0 ≤ (F i).2) ∧
      0 < ∑ i, (F i).2 * ((bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ) ∧
      (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) *
          ∑ i, (F i).2 * ((bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ) ≤
        ∑ i, (F i).2 *
          ((A.filter fun a => (F i).1 - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ)

open Classical in
/-- `KernelPaidTranslateAt ⟹ PaidTranslateAt`: one moved centre already pays. -/
theorem paidTranslateAt_of_kernelPaidTranslateAt {α g lam₀ M δmin D T : ℝ}
    (H : KernelPaidTranslateAt G α g lam₀ M δmin D T) : PaidTranslateAt G α g lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨Λ, δ, θ, n, F, h1, h2, h3, hlam, hθ0, hθ1, hπ, hpos, hw⟩ :=
    H Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨i, -, -, hi⟩ := exists_of_weighted_sum_le univ (fun i => (F i).2)
    (fun _ => ((bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ))
    (fun i => ((A.filter fun a => (F i).1 - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ))
    (fun i _ => hπ i) hpos hw
  exact ⟨Λ, δ, θ, (F i).1, h1, h2, h3, hlam, hθ0, hθ1, hi⟩

open Classical in
/-- `PaidTranslateAt ⟹ KernelPaidTranslateAt` (one centre, weight `1`), for `δ_min ≥ 0`. So the
kernel step is **equivalent** to the paid step. -/
theorem kernelPaidTranslateAt_of_paidTranslateAt {α g lam₀ M δmin D T : ℝ} (hδ : 0 ≤ δmin)
    (H : PaidTranslateAt G α g lam₀ M δmin D T) :
    KernelPaidTranslateAt G α g lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨Λ, δ, θ, y, h1, h2, h3, hlam, hθ0, hθ1, hy⟩ := H Γ ρ A x hρ hA hfree hd hΓ hT
  have hP : (0 : ℝ) < (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card := by
    exact_mod_cast (nonempty_bohrW_widthsW hρ hδ h3 hθ0 (Λ := Λ)).card_pos
  refine ⟨Λ, δ, θ, 1, fun _ => (y, 1), h1, h2, h3, hlam, hθ0, hθ1, fun _ => zero_le_one, ?_, ?_⟩
  · simpa using hP
  · simpa using hy

/-- **Bridge:** `KernelPaidTranslateAt ⟹ WidthStepAt` (paid, any `C₀ ≥ 0`). -/
theorem widthStepAt_of_kernelPaidTranslateAt {α g C₀ lam₀ M δmin D T : ℝ} (hg : 0 ≤ g)
    (hC₀ : 0 ≤ C₀) (hδ : 0 ≤ δmin) (H : KernelPaidTranslateAt G α g lam₀ M δmin D T) :
    WidthStepAt G α g C₀ lam₀ M δmin D T :=
  widthStepAt_of_thresholdPairsAt hg hC₀ hδ
    (thresholdPairsAt_iff_paidTranslateAt.mpr (paidTranslateAt_of_kernelPaidTranslateAt H))

end Steps

/-- **Global kernel paid step**, with the parameters of `WidthKMStep`. -/
def KernelPaidTranslate (g lam₀ M₀ X₀ : ℝ) : Prop :=
  ∀ N ℓ : ℕ, KernelPaidTranslateAt (ZMod (2 * N + 1)) ((1 / 2 : ℝ) ^ ℓ) g lam₀
    (M₀ * ((ℓ : ℝ) + 1) ^ 4) (1 / (X₀ * ((ℓ : ℝ) + 1) ^ 4))
    (M₀ * ((ℓ : ℝ) + 1) ^ 4 * (1 + ((ℓ : ℝ) + 1) / log (1 + g))) (exp (4 * ((ℓ : ℝ) + 1)))

/-- `KernelPaidTranslate ⟹ WidthKMStep`. -/
theorem widthKMStep_of_kernelPaidTranslate {g C₀ lam₀ M₀ X₀ : ℝ} (hg : 0 ≤ g) (hC₀ : 0 ≤ C₀)
    (hX₀ : 0 ≤ X₀) (H : KernelPaidTranslate g lam₀ M₀ X₀) : WidthKMStep g C₀ lam₀ M₀ X₀ :=
  fun N ℓ => widthStepAt_of_kernelPaidTranslateAt hg hC₀ (by positivity) (H N ℓ)

/-- **`KernelPaidTranslate ⟹ r₃(N) ≤ 12N exp(-log 2 (log N/(K+4))^{1/6})`**, no `log log`. -/
theorem rothNumberNat_le_of_kernelPaidTranslate {g C₀ lam₀ M₀ X₀ : ℝ} (hg : 0 < g)
    (hlam : 0 < lam₀) (hlam1 : lam₀ ≤ 1) (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hX₀ : 1 ≤ X₀)
    (H : KernelPaidTranslate g lam₀ M₀ X₀) (N : ℕ) (hN : 1 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 12 * N *
      exp (-(log 2 * (log N / (widthK g C₀ lam₀ M₀ X₀ + 4)) ^ (1 / 6 : ℝ))) :=
  rothNumberNat_le_of_widthKMStep hg hlam hlam1 hC₀ hM₀ hX₀
    (widthKMStep_of_kernelPaidTranslate hg.le hC₀ (by linarith) H) N hN

end Erdos142Lean.KelleyMeka
