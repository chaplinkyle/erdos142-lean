/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bohr.Invariance
import Erdos142Lean.Bohr.LocalChangPoly

/-!
# Iterated averages are almost invariant under a Bohr set of slightly larger rank

The local analogue of `Erdos142Lean.Bohr.bohr_invariance`. Let `X ⊆ S = B(Γ₀, ρ)` be nonempty,
with `|B(Γ₀, ρ + s)| ≤ (1 + κ)|S|`, and let `T = X + u` be a translate of `X`. For
`h = (μ_T ∗)^k g`, every `y ∈ B(Γ₀ ∪ Λ, min s r)` moves `h` in `L²` by at most
`((2κ/η + |Λ| r)² + 4 ε^(2k))^(1/2) ‖g‖₂`, where `|Λ| < M` and
`2 log (2|S|/|X|) < ε² M`, `η exp (ε M) ≤ 1` (`local_bohr_invariance`).

The rank grows by `|Λ| ≲ ε⁻² log (|S|/|X|)`, independent of the rank `|Γ₀|` and of `|G|`. This
is what makes the Kelley–Meka iteration inside Bohr sets possible.

## References

* T. F. Bloom, O. Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, Essent. Number Theory 2 (2023).
-/

namespace Erdos142Lean.Bohr

open Finset Real Erdos142Lean.Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
/-- Translating a set multiplies its character sums by a unit: `‖∑_{t ∈ X + u} ψ t‖ =
‖∑_{x ∈ X} ψ x‖`. -/
lemma norm_sum_image_add [Finite G] [DecidableEq G] (X : Finset G) (u : G) (ψ : AddChar G ℂ) :
    ‖∑ t ∈ X.image (· + u), ψ t‖ = ‖∑ x ∈ X, ψ x‖ := by
  rw [Finset.sum_image fun a _ b _ h => add_right_cancel h]
  simp_rw [AddChar.map_add_eq_mul]
  rw [← Finset.sum_mul, norm_mul, AddChar.norm_apply, mul_one]

/-- A **local Chang property** for `Γ₀` at scale `ρ`: every nonempty `X ⊆ B(Γ₀, ρ)` with
`2 log (2|B(Γ₀, ρ)|/|X|) < ε² M` and every set `Γ` of characters with
`‖∑_{x ∈ X} γ(x)‖ ≥ ε|X|` admit `Λ ⊆ Γ` with `|Λ| < M` and
`B(Γ₀ ∪ Λ, min s r) ⊆ B(Γ, w + |Λ| r)`. It holds with `w = 2κ/η` by `local_chang_bohr_subset`
(`localChangAt_of_regular`) and with `w = 4κ` by `local_chang_bohr_subset_poly`
(`localChangAt_poly`). -/
def LocalChangAt [DecidableEq (AddChar G ℂ)] (Γ₀ : Finset (AddChar G ℂ)) (ρ s r ε w : ℝ)
    (M : ℕ) : Prop :=
  ∀ X : Finset G, X.Nonempty → X ⊆ bohr Γ₀ ρ →
    2 * log (2 * (bohr Γ₀ ρ).card / X.card) < ε ^ 2 * M →
    ∀ Γ : Finset (AddChar G ℂ), (∀ γ ∈ Γ, ε * X.card ≤ ‖∑ x ∈ X, γ x‖) →
      ∃ Λ ⊆ Γ, Λ.card < M ∧ bohr (Γ₀ ∪ Λ) (min s r) ⊆ bohr Γ (w + Λ.card * r)

/-- The local Chang property is monotone in the slack `s`. -/
lemma LocalChangAt.mono_slack [DecidableEq (AddChar G ℂ)] {Γ₀ : Finset (AddChar G ℂ)}
    {ρ s s' r ε w : ℝ} {M : ℕ} (h : LocalChangAt Γ₀ ρ s r ε w M) (hs : s' ≤ s) :
    LocalChangAt Γ₀ ρ s' r ε w M := fun X hX hXS hM Γ hΓ => by
  obtain ⟨Λ, hΛ, hc, hsub⟩ := h X hX hXS hM Γ hΓ
  exact ⟨Λ, hΛ, hc, (bohr_mono (min_le_min_right r hs)).trans hsub⟩

/-- The local Chang property with exponentially small width `2κ/η`. -/
lemma localChangAt_of_regular [DecidableEq (AddChar G ℂ)]
    (Γ₀ : Finset (AddChar G ℂ)) {ρ s κ ε η r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hreg : ((bohr Γ₀ (ρ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ).card)
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (M : ℕ) (hηM : η * exp (ε * M) ≤ 1) :
    LocalChangAt Γ₀ ρ s r ε (2 * κ / η) M :=
  fun X hX hXS hM Γ hΓ =>
    local_chang_bohr_subset X Γ₀ hs hr hX hXS hreg hε hη0 hη1 M hM hηM Γ hΓ

/-- The local Chang property with polynomial width `4κ` (Sanders). -/
lemma localChangAt_poly [DecidableEq (AddChar G ℂ)] (Γ₀ : Finset (AddChar G ℂ))
    {ρ ρ₂ s κ ε η r : ℝ} (hρ₂ : 0 ≤ ρ₂) (hs : 0 ≤ s) (hr : 0 ≤ r) (L : ℕ)
    (hreg₁ : ((bohr Γ₀ (ρ + L * ρ₂)).card : ℝ) ≤ 5 / 4 * (bohr Γ₀ ρ).card)
    (hreg₂ : ((bohr Γ₀ (ρ₂ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ₂).card)
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hL : (1 / 2 : ℝ) ^ L ≤ η) (M : ℕ)
    (hηM : η * exp (ε * M) ≤ 1) :
    LocalChangAt Γ₀ ρ s r ε (4 * κ) M :=
  fun X hX hXS hM Γ hΓ => local_chang_bohr_subset_poly X Γ₀ hρ₂ hs hr hX hXS L hreg₁ hreg₂ hε
    hη0 hη1 hL M hM hηM Γ hΓ

/-- **Local Bohr invariance from a local Chang property.** Let `X ⊆ B(Γ₀, ρ)` be nonempty with
`2 log (2|B(Γ₀, ρ)|/|X|) < ε² M`, and assume `LocalChangAt Γ₀ ρ s r ε w M`. For `T = X + u`,
`g : G → ℂ` and `k : ℕ` there is `Λ` with `|Λ| < M` such that every `y ∈ B(Γ₀ ∪ Λ, min s r)`
satisfies `∑ₓ ‖h x - h (x - y)‖² ≤ ((w + |Λ| r)² + 4 ε^(2k)) ∑ₓ ‖g x‖²` for
`h = (μ_T ∗)^k g`. -/
theorem local_bohr_invariance_of [DecidableEq G] [DecidableEq (AddChar G ℂ)] (X : Finset G)
    (Γ₀ : Finset (AddChar G ℂ)) {ρ s ε w r : ℝ} (hX : X.Nonempty) (hXS : X ⊆ bohr Γ₀ ρ)
    (hε : 0 < ε) (M : ℕ) (hM : 2 * log (2 * (bohr Γ₀ ρ).card / X.card) < ε ^ 2 * M)
    (hchang : LocalChangAt Γ₀ ρ s r ε w M) (u : G) (g : G → ℂ) (k : ℕ) :
    ∃ Λ : Finset (AddChar G ℂ), Λ.card < M ∧ ∀ y ∈ bohr (Γ₀ ∪ Λ) (min s r),
      ∑ x, ‖(avgT (X.image (· + u)))^[k] g x - (avgT (X.image (· + u)))^[k] g (x - y)‖ ^ 2 ≤
        ((w + Λ.card * r) ^ 2 + 4 * ε ^ (2 * k)) * ∑ x, ‖g x‖ ^ 2 := by
  classical
  set T := X.image (· + u) with hTdef
  have hTX : T.card = X.card := Finset.card_image_of_injective _ (add_left_injective u)
  have hT : T.Nonempty := hX.image _
  set Γ := univ.filter fun ψ : AddChar G ℂ => ε * T.card ≤ ‖∑ x ∈ T, ψ x‖ with hΓ
  have hΓX : ∀ ψ ∈ Γ, ε * X.card ≤ ‖∑ x ∈ X, ψ x‖ := fun ψ hψ => by
    have := (Finset.mem_filter.1 hψ).2
    rwa [hTdef, norm_sum_image_add, ← hTdef, hTX] at this
  obtain ⟨Λ, -, hΛM, hsub⟩ := hchang X hX hXS hM Γ hΓX
  refine ⟨Λ, hΛM, fun y hy => ?_⟩
  set ρ' := w + Λ.card * r with hρ'
  have hN0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hT0 : (0 : ℝ) < T.card := Nat.cast_pos.2 hT.card_pos
  set h := (avgT T)^[k] g
  have key := sum_norm_sub_translate_le h Γ (hsub hy)
  have hm : ∀ ψ : AddChar G ℂ, ‖fhat h ψ‖ ^ 2 =
      (‖(∑ t ∈ T, ψ t) / T.card‖ ^ 2) ^ k * ‖fhat g ψ‖ ^ 2 := fun ψ => by
    rw [fhat_avgT_iterate, norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
  have hm1 : ∀ ψ : AddChar G ℂ, ‖(∑ t ∈ T, ψ t) / T.card‖ ≤ 1 := fun ψ => by
    rw [norm_div, Complex.norm_natCast, div_le_one hT0]
    calc ‖∑ t ∈ T, ψ t‖ ≤ ∑ t ∈ T, ‖ψ t‖ := norm_sum_le _ _
      _ = T.card := by simp [AddChar.norm_apply]
  have hall : ∑ ψ, ‖fhat h ψ‖ ^ 2 ≤ ∑ ψ, ‖fhat g ψ‖ ^ 2 :=
    Finset.sum_le_sum fun ψ _ => by
      rw [hm]
      exact mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (hm1 ψ)))
  have hoff : ∑ ψ ∈ univ.filter (· ∉ Γ), ‖fhat h ψ‖ ^ 2 ≤
      ε ^ (2 * k) * ∑ ψ, ‖fhat g ψ‖ ^ 2 := by
    calc ∑ ψ ∈ univ.filter (· ∉ Γ), ‖fhat h ψ‖ ^ 2
        ≤ ∑ ψ ∈ univ.filter (· ∉ Γ), ε ^ (2 * k) * ‖fhat g ψ‖ ^ 2 :=
          Finset.sum_le_sum fun ψ hψ => by
            rw [hm]
            have hlt : ‖(∑ t ∈ T, ψ t) / T.card‖ < ε := by
              have h1 := (Finset.mem_filter.1 hψ).2
              rw [hΓ, Finset.mem_filter, not_and_or] at h1
              rcases h1 with h1 | h1
              · exact absurd (Finset.mem_univ ψ) h1
              rw [not_le] at h1
              rw [norm_div, Complex.norm_natCast, div_lt_iff₀ hT0]; linarith
            gcongr
            rw [pow_mul]
            gcongr
      _ ≤ ∑ ψ, ε ^ (2 * k) * ‖fhat g ψ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => by positivity
      _ = _ := by rw [Finset.mul_sum]
  rw [parseval g] at hall hoff
  have h2 : Fintype.card G * ∑ x, ‖h x - h (x - y)‖ ^ 2 ≤
      Fintype.card G * ((ρ' ^ 2 + 4 * ε ^ (2 * k)) * ∑ x, ‖g x‖ ^ 2) := by
    calc _ ≤ _ := key
      _ ≤ ρ' ^ 2 * (Fintype.card G * ∑ x, ‖g x‖ ^ 2) +
          4 * (ε ^ (2 * k) * (Fintype.card G * ∑ x, ‖g x‖ ^ 2)) := by
        gcongr
        exact (Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans_le hoff
      _ = _ := by ring
  exact le_of_mul_le_mul_left h2 hN0

/-- **Local Bohr invariance.** Let `X ⊆ S = B(Γ₀, ρ)` be nonempty with
`|B(Γ₀, ρ + s)| ≤ (1 + κ)|S|` (`s, r ≥ 0`), `ε > 0`, `0 < η < 1` and `M` with
`2 log (2|S|/|X|) < ε² M`, `η exp (ε M) ≤ 1`. For `T = X + u`, `g : G → ℂ` and `k : ℕ` there is
`Λ` with `|Λ| < M` such that every `y ∈ B(Γ₀ ∪ Λ, min s r)` satisfies
`∑ₓ ‖h x - h (x - y)‖² ≤ ((2κ/η + |Λ| r)² + 4 ε^(2k)) ∑ₓ ‖g x‖²` for `h = (μ_T ∗)^k g`. -/
theorem local_bohr_invariance [DecidableEq G] [DecidableEq (AddChar G ℂ)] (X : Finset G)
    (Γ₀ : Finset (AddChar G ℂ)) {ρ s κ ε η r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hX : X.Nonempty)
    (hXS : X ⊆ bohr Γ₀ ρ) (hreg : ((bohr Γ₀ (ρ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ).card)
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (M : ℕ)
    (hM : 2 * log (2 * (bohr Γ₀ ρ).card / X.card) < ε ^ 2 * M) (hηM : η * exp (ε * M) ≤ 1)
    (u : G) (g : G → ℂ) (k : ℕ) :
    ∃ Λ : Finset (AddChar G ℂ), Λ.card < M ∧ ∀ y ∈ bohr (Γ₀ ∪ Λ) (min s r),
      ∑ x, ‖(avgT (X.image (· + u)))^[k] g x - (avgT (X.image (· + u)))^[k] g (x - y)‖ ^ 2 ≤
        ((2 * κ / η + Λ.card * r) ^ 2 + 4 * ε ^ (2 * k)) * ∑ x, ‖g x‖ ^ 2 :=
  local_bohr_invariance_of X Γ₀ hX hXS hε M hM
    (localChangAt_of_regular Γ₀ hs hr hreg hε hη0 hη1 M hηM) u g k

end Erdos142Lean.Bohr
