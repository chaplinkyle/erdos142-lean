/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LocalBohrAlmostPeriods

/-!
# Localised `L^p` almost periods

`Erdos142Lean.KelleyMeka.local_bohr_almostPeriods_Lp` measures the Bohr-invariance error
against `∑ₓ f(x)`, the whole mass of `f`. Since the smoothed function `(μ_T ∗)^k (μ_A ∗ f)` on a
region `Z` only sees `μ_A ∗ f` on `Z - k•T`, the function can be cut off to a translate of the
region `Y` before applying local Bohr invariance. The error then involves `|Y|` instead of
`∑ₓ f(x)` (`local_bohr_almostPeriods_Lp_loc`). For `Z` a Bohr set and `Y` a slightly larger
Bohr set, `|Y|` is comparable to `|Z|` by regularity, so the rank of the ambient Bohr set no
longer enters the error.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
/-- An element of `k • (X + u)` is `v + k • u` for some `v ∈ k • X`. -/
lemma exists_mem_nsmul_of_mem_nsmul_image_add (X : Finset G) (u : G) (k : ℕ) {w : G}
    (hw : w ∈ k • X.image (· + u)) : ∃ v ∈ k • X, w = v + k • u := by
  induction k generalizing w with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero] at hw
    exact ⟨0, by rw [zero_nsmul]; exact Finset.mem_zero.2 rfl, by simp [hw]⟩
  | succ k ih =>
    rw [succ_nsmul, Finset.mem_add] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := hw
    obtain ⟨v, hv, rfl⟩ := ih ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    refine ⟨v + x, ?_, by rw [succ_nsmul]; abel⟩
    rw [succ_nsmul]; exact Finset.add_mem_add hv hx

omit [Fintype G] in
/-- `k • X ⊆ k • U` when `X ⊆ U`. -/
lemma nsmul_mono {X U : Finset G} (h : X ⊆ U) (k : ℕ) : k • X ⊆ k • U := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih => rw [succ_nsmul, succ_nsmul]; exact Finset.add_subset_add ih h

omit [Fintype G] in
/-- `(μ_T ∗)^k g` at `x` only depends on `g` on `x - k • T`. -/
lemma avgTR_iterate_congr (T : Finset G) (g g' : G → ℝ) (k : ℕ) (x : G)
    (h : ∀ w ∈ k • T, g (x - w) = g' (x - w)) :
    (avgTR T)^[k] g x = (avgTR T)^[k] g' x := by
  induction k generalizing x with
  | zero =>
    have := h 0 (by rw [zero_nsmul]; exact Finset.mem_zero.2 rfl)
    simpa using this
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [avgTR]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ih (x - t) fun w hw => ?_
    have := h (w + t) (by rw [succ_nsmul]; exact Finset.add_mem_add hw ht)
    rwa [sub_sub, add_comm t w]

/-- **Localised `L^p` almost periods.** As `local_bohr_almostPeriods_Lp`, with the invariance
error measured against `|Y|` instead of `∑ₓ f(x)`:
`‖μ_A ∗ f - μ_A ∗ f (· - y)‖_{L^p(Z)} ≤ 4kε (3|Y|)^(1/p) + ((ρ'² + 4ε'^(2k)) |Y|)^(1/p)`. -/
theorem local_bohr_almostPeriods_Lp_loc [DecidableEq (AddChar G ℂ)] (A : Finset G)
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
            (((2 * κ / η + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * k)) * Y.card) ^ (1 / p) := by
  classical
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  set S := bohr Γ₀ ρ with hSdef
  have hSne : S.Nonempty := bohr_nonempty Γ₀ hρ
  obtain ⟨X, hXS, u, hXne, hcount, hsm⟩ :=
    local_croot_sisask_smoothing A S Y hA hSne hY f hf n hε hp1 hsmall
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
  set R := Y.image (· - k • u) with hR
  set g' : G → ℝ := fun x => if x ∈ R then g x else 0 with hg'
  obtain ⟨Λ, hΛM, hinv⟩ := local_bohr_invariance X Γ₀ hs hr hXne hXS hreg hε' hη0 hη1 M hM' hηM
    u (fun x => (g' x : ℂ)) k
  refine ⟨Λ, hΛM, fun y hy Z hZ => ?_⟩
  set T := X.image (· + u) with hT
  have hTne : T.Nonempty := hXne.image _
  set H := (avgTR T)^[k] g with hH
  set H' := (avgTR T)^[k] g' with hH'
  have h2 := hinv y hy
  rw [avgT_ofReal_iterate] at h2
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => avgConv_mem A hA f hf x
  have hg'01 : ∀ x, 0 ≤ g' x ∧ g' x ≤ 1 := fun x => by
    simp only [hg']; split_ifs
    · exact hg01 x
    · exact ⟨le_rfl, zero_le_one⟩
  have hg'2 : ∑ x, g' x ^ 2 ≤ Y.card := by
    calc ∑ x, g' x ^ 2 ≤ ∑ x, (if x ∈ R then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun x _ => by
            simp only [hg']; split_ifs
            · nlinarith [hg01 x]
            · simp
      _ = R.card := by rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ Y.card := by exact_mod_cast Finset.card_image_le
  have hH'01 := avgTR_iterate_mem T hTne g' hg'01 k
  -- on `Z` and `Z - y`, the cut-off does not change the smoothed function
  have hloc : ∀ z, (∀ v ∈ k • (S - S), z - v ∈ Y) → H z = H' z := by
    intro z hzY
    refine avgTR_iterate_congr T g g' k z fun w hw => ?_
    obtain ⟨v, hv, rfl⟩ := exists_mem_nsmul_of_mem_nsmul_image_add X u k hw
    have hvS : v ∈ k • (S - S) := nsmul_mono (fun x hx => Finset.mem_sub.2
      ⟨x, hXS hx, 0, zero_mem_bohr Γ₀ hρ, sub_zero x⟩) k hv
    have hmem : z - (v + k • u) ∈ R :=
      Finset.mem_image.2 ⟨z - v, hzY v hvS, by abel⟩
    simp [hg', hmem]
  set ρ' := 2 * κ / η + Λ.card * r with hρ'
  have hD2 : (∑ z ∈ Z, |H z - H (z - y)| ^ p) ^ (1 / p) ≤
      ((ρ' ^ 2 + 4 * ε' ^ (2 * k)) * Y.card) ^ (1 / p) := by
    refine rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) ?_ (by positivity)
    calc ∑ z ∈ Z, |H z - H (z - y)| ^ p = ∑ z ∈ Z, |H' z - H' (z - y)| ^ p :=
          Finset.sum_congr rfl fun z hz => by
            rw [hloc z fun v hv => (hZ z hz k le_rfl v hv).1,
              hloc (z - y) fun v hv => by
                have := (hZ z hz k le_rfl v hv).2; rwa [sub_sub] at this ⊢]
      _ ≤ ∑ x, |H' x - H' (x - y)| ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
            positivity
      _ ≤ ∑ x, |H' x - H' (x - y)| ^ (2 : ℝ) :=
          Finset.sum_le_sum fun x _ => by
            have h1 := hH'01 x
            have h3 := hH'01 (x - y)
            exact rpow_le_rpow_of_exponent_ge' (abs_nonneg _)
              (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num) hp
      _ = ∑ x, (H' x - H' (x - y)) ^ 2 := by simp only [rpow_two, sq_abs]
      _ ≤ (ρ' ^ 2 + 4 * ε' ^ (2 * k)) * ∑ x, g' x ^ 2 := h2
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
