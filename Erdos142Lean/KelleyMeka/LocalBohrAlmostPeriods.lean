/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LocalSmoothing
import Erdos142Lean.KelleyMeka.BohrAlmostPeriods
import Erdos142Lean.Bohr.LocalInvariance

/-!
# A Bohr set of local `L^p` almost periods

The local analogue of `Erdos142Lean.KelleyMeka.bohr_almostPeriods_Lp`, combining local
Croot–Sisask smoothing (`local_croot_sisask_smoothing`) with local Bohr invariance
(`Erdos142Lean.Bohr.local_bohr_invariance`).

Let `S = B(Γ₀, ρ)` with `|B(Γ₀, ρ + s)| ≤ (1 + κ)|S|`, `0 ≤ f ≤ 1`, `A` nonempty and
`K = |A + S| / |A|`. If `2 log (4 K^(n+1)) < ε'² M` and `η exp (ε' M) ≤ 1`, there is `Λ` with
`|Λ| < M` such that every `y ∈ B(Γ₀ ∪ Λ, min s r)` is an `L^p(Z)` almost period of `μ_A ∗ f`:
`‖μ_A ∗ f - μ_A ∗ f (· - y)‖_{L^p(Z)} ≤ 4kε (3|Y|)^(1/p) + ((ρ'² + 4ε'^(2k)) ‖f‖₁)^(1/p)`,
where `ρ' = 2κ/η + |Λ| r`,
for every region `Z` whose translates by `y` and by `j • (S - S)` (`j ≤ k`) stay in `Y`
(`local_bohr_almostPeriods_Lp`).

The rank grows by `|Λ| < M ≈ 2 ε'⁻² (n + 1) log (4K)`, which depends only on the relative
doubling `K`, not on `|Γ₀|` or `|G|`.

## References

* T. F. Bloom, O. Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, Essent. Number Theory 2 (2023).
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- `∑ₓ (μ_A ∗ f)(x) = ∑ₓ f(x)`. -/
lemma sum_avgConv (A : Finset G) (hA : A.Nonempty) (f : G → ℝ) :
    ∑ x, avgConv A f x = ∑ x, f x := by
  have hA0 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hA.card_pos.ne'
  simp only [avgConv]
  rw [← Finset.sum_div, Finset.sum_comm]
  have : ∀ b ∈ A, ∑ x, f (x - b) = ∑ x, f x := fun b _ =>
    Fintype.sum_equiv (Equiv.subRight b) _ _ fun x => rfl
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- **A Bohr set of local `L^p` almost periods.** See the module docstring. -/
theorem local_bohr_almostPeriods_Lp [DecidableEq (AddChar G ℂ)] (A : Finset G)
    (hA : A.Nonempty) (f : G → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (Γ₀ : Finset (AddChar G ℂ)) {ρ s κ ε p ε' η r : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hreg : ((bohr Γ₀ (ρ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ).card)
    (Y : Finset G) (hY : Y.Nonempty) (n : ℕ) (hε : 0 < ε) (hp : 2 ≤ p)
    (hsmall : 4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ (2 * ε) ^ p)
    (hε' : 0 < ε') (hη0 : 0 < η) (hη1 : η < 1) (M : ℕ)
    (hM : 2 * log (4 * (((A + bohr Γ₀ ρ).card : ℝ) / A.card) ^ (n + 1)) < ε' ^ 2 * M)
    (hηM : η * exp (ε' * M) ≤ 1) (k : ℕ) :
    ∃ Λ : Finset (AddChar G ℂ), Λ.card < M ∧ ∀ y ∈ bohr (Γ₀ ∪ Λ) (min s r), ∀ Z : Finset G,
      (∀ z ∈ Z, ∀ j ≤ k, ∀ v ∈ j • (bohr Γ₀ ρ - bohr Γ₀ ρ), z - v ∈ Y ∧ z - y - v ∈ Y) →
        (∑ z ∈ Z, |avgConv A f z - avgConv A f (z - y)| ^ p) ^ (1 / p) ≤
          2 * (k * ((3 * Y.card) ^ (1 / p) * (2 * ε))) +
            (((2 * κ / η + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * k)) * ∑ x, f x) ^ (1 / p) := by
  classical
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  set S := bohr Γ₀ ρ with hSdef
  have hSne : S.Nonempty := bohr_nonempty Γ₀ hρ
  obtain ⟨X, hXS, u, hXne, hcount, hsm⟩ :=
    local_croot_sisask_smoothing A S Y hA hSne hY f hf n hε hp1 (Or.inl hsmall)
  have hX0 : (0 : ℝ) < X.card := Nat.cast_pos.2 hXne.card_pos
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  have hS0 : (0 : ℝ) < S.card := Nat.cast_pos.2 hSne.card_pos
  have hratio : 2 * (S.card : ℝ) / X.card ≤ 4 * (((A + S).card : ℝ) / A.card) ^ (n + 1) := by
    rw [div_le_iff₀ hX0, div_pow]
    have hAp : (0 : ℝ) < (A.card : ℝ) ^ (n + 1) := pow_pos hA0 _
    rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hAp]
    nlinarith [hcount]
  have hM' : 2 * log (2 * (S.card : ℝ) / X.card) < ε' ^ 2 * M := by
    refine lt_of_le_of_lt ?_ hM
    have := Real.log_le_log (by positivity) hratio
    linarith
  set g := avgConv A f with hg
  obtain ⟨Λ, hΛM, hinv⟩ := local_bohr_invariance X Γ₀ hs hr hXne hXS hreg hε' hη0 hη1 M hM' hηM
    u (fun x => (g x : ℂ)) k
  refine ⟨Λ, hΛM, fun y hy Z hZ => ?_⟩
  set T := X.image (· + u) with hT
  have hTne : T.Nonempty := hXne.image _
  set H := (avgTR T)^[k] g with hH
  have h2 := hinv y hy
  rw [avgT_ofReal_iterate] at h2
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => avgConv_mem A hA f hf x
  have hg2 : ∑ x, g x ^ 2 ≤ ∑ x, f x := by
    rw [← sum_avgConv A hA f]
    exact Finset.sum_le_sum fun x _ => by nlinarith [(hg01 x).1, (hg01 x).2]
  have hH01 := avgTR_iterate_mem T hTne g hg01 k
  set ρ' := 2 * κ / η + Λ.card * r with hρ'
  have hD2 : (∑ z ∈ Z, |H z - H (z - y)| ^ p) ^ (1 / p) ≤
      ((ρ' ^ 2 + 4 * ε' ^ (2 * k)) * ∑ x, f x) ^ (1 / p) := by
    refine rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) ?_ (by positivity)
    calc ∑ z ∈ Z, |H z - H (z - y)| ^ p ≤ ∑ x, |H x - H (x - y)| ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
            positivity
      _ ≤ ∑ x, |H x - H (x - y)| ^ (2 : ℝ) :=
          Finset.sum_le_sum fun x _ => by
            have h1 := hH01 x
            have h3 := hH01 (x - y)
            exact rpow_le_rpow_of_exponent_ge' (abs_nonneg _)
              (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num) hp
      _ = ∑ x, (H x - H (x - y)) ^ 2 := by simp only [rpow_two, sq_abs]
      _ ≤ (ρ' ^ 2 + 4 * ε' ^ (2 * k)) * ∑ x, g x ^ 2 := h2
      _ ≤ _ := by gcongr
  have hD1 := hsm k Z fun z hz j hj v hv => (hZ z hz j hj v hv).1
  have hD3 : (∑ z ∈ Z, |H (z - y) - g (z - y)| ^ p) ^ (1 / p) ≤
      k * ((3 * Y.card) ^ (1 / p) * (2 * ε)) := by
    have h := hsm k (Z.image (· - y)) fun w hw j hj v hv => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      exact (hZ z hz j hj v hv).2
    rw [Finset.sum_image fun a _ b _ h => sub_left_injective h] at h
    refine le_of_eq_of_le ?_ h
    congr 1
    exact Finset.sum_congr rfl fun z _ => by rw [abs_sub_comm]
  have hm1 := Real.Lp_add_le Z (fun x => g x - H x) (fun x => H x - H (x - y)) hp1
  have hm2 := Real.Lp_add_le Z (fun x => g x - H x + (H x - H (x - y)))
    (fun x => H (x - y) - g (x - y)) hp1
  have heq : ∀ x, g x - g (x - y) = g x - H x + (H x - H (x - y)) + (H (x - y) - g (x - y)) :=
    fun x => by ring
  simp_rw [heq]
  linarith

end Erdos142Lean.KelleyMeka
