/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.WeightedLedger
import Erdos142Lean.KelleyMeka.ConvCertificate
import Erdos142Lean.Bohr.Basic

/-!
# The degree budget and box-to-window transfer (`BIGJUMP_GENERAL.md` §86)

* `height_le_of_mgf`, `threshold_height_le`: the threshold-height budget. If `KL(w ‖ P) ≤ K` and
  `g` is `s`-sub-Gaussian under `P`, then `E_w g ≤ √(2Ks)`. For `w = μ_A` (`K = log(1/α)`) this is
  `λ ≤ √(2ℒ)`, the height at which any sub-Gaussian statistic of `A` can sit.
* `spread_var_coeff`, `spread_cov_coeff`: the Hermite-addition coefficients for spread degree-`k`
  structure. Conditional on the difference variable, `T_k(x)` and `T_k(y)` have variance
  `1 - 2^{-k}` and covariance `-(-1)^k 2^{-k}`, so only the mean `2^{-k/2} U_k` carries the tilt.
* `mehler_rate_le`: the Mehler kernel at parameter `b` acts on degree-`k` structure with effective
  parameter `1 - (1-b)^k ≤ kb`.
* `degree_budget`: if `8ℒ ≤ η² 2^k` then the tilt coupling `2·2^{-k/2}·√(2ℒ)` is at most `η`.
* `convW_eq_of_interior`, `convW_eq_zero_of_exterior`, `dens_close_of_agree`,
  `bohr_conv_dens_close`: a density on a Bohr box `μ_{B(Γ,ρ)}` transfers to the convolution window
  `μ_{B(Γ,ρ)} ∗ κ` (`κ` a probability on `B(Γ,δ)`) at additive cost
  `(|B(Γ,ρ+δ)| - |B(Γ,ρ-δ)|)/|B(Γ,ρ)|`, which regularity makes small.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

theorem height_le_of_mgf (m K s : ℝ) (hs : 0 < s) (h : ∀ t > 0, t * m ≤ K + t ^ 2 * s / 2) :
    m ≤ Real.sqrt (2 * K * s) := by
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (Real.sqrt_nonneg _)
  · have h1 := h (m / s) (div_pos hm hs)
    have h2 : m ^ 2 ≤ 2 * K * s := by
      have e : m / s * m = 2 * (m ^ 2 / (2 * s)) := by field_simp
      have e2 : (m / s) ^ 2 * s / 2 = m ^ 2 / (2 * s) := by field_simp
      rw [e, e2] at h1
      have : m ^ 2 / (2 * s) ≤ K := by linarith
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    exact (le_abs_self m).trans (Real.abs_le_sqrt h2)

section Entropy

variable {X : Type*} [Fintype X]

theorem threshold_height_le (w P g : X → ℝ) (K s : ℝ) (hs : 0 < s) (hw : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x, w x = 1) (hP : ∀ x, 0 < P x) [Nonempty X]
    (hKL : ∑ x, w x * Real.log (w x / P x) ≤ K)
    (hmgf : ∀ t > 0, ∑ x, P x * Real.exp (t * g x) ≤ Real.exp (t ^ 2 * s / 2)) :
    ∑ x, w x * g x ≤ Real.sqrt (2 * K * s) := by
  refine height_le_of_mgf _ K s hs fun t ht => ?_
  have hdv := donsker_varadhan w P g t hw hw1 hP
  have hpos : 0 < ∑ x, P x * Real.exp (t * g x) :=
    Finset.sum_pos (fun x _ => mul_pos (hP x) (Real.exp_pos _)) Finset.univ_nonempty
  have hlog : Real.log (∑ x, P x * Real.exp (t * g x)) ≤ t ^ 2 * s / 2 := by
    rw [← Real.log_exp (t ^ 2 * s / 2)]
    exact Real.log_le_log hpos (hmgf t ht)
  linarith

end Entropy

theorem spread_var_coeff (k : ℕ) :
    (2 : ℝ)⁻¹ ^ k * ∑ m ∈ range k, (k.choose (m + 1) : ℝ) = 1 - (2 : ℝ)⁻¹ ^ k := by
  have h := Finset.sum_range_succ' (fun m => (k.choose m : ℝ)) k
  have h2 : ∑ m ∈ range (k + 1), (k.choose m : ℝ) = 2 ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  simp only [Nat.choose_zero_right, Nat.cast_one] at h
  have h3 : ∑ m ∈ range k, (k.choose (m + 1) : ℝ) = 2 ^ k - 1 := by linarith
  rw [h3, mul_sub, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]

theorem spread_cov_coeff (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℝ)⁻¹ ^ k * ∑ m ∈ range k, ((-1 : ℝ) ^ (k - (m + 1)) * k.choose (m + 1)) =
      -((-1 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) := by
  have hbin := (add_pow (1 : ℝ) (-1) k).symm
  simp only [one_pow, one_mul, add_neg_cancel] at hbin
  have h := Finset.sum_range_succ' (fun m => (-1 : ℝ) ^ (k - m) * k.choose m) k
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, mul_one] at h
  have h0 : (0 : ℝ) ^ k = 0 := zero_pow (by omega)
  have h3 : ∑ m ∈ range k, ((-1 : ℝ) ^ (k - (m + 1)) * k.choose (m + 1)) = -(-1 : ℝ) ^ k := by
    linarith
  rw [h3]
  ring

theorem mehler_rate_le (b : ℝ) (hb1 : b ≤ 1) (k : ℕ) :
    1 - (1 - b) ^ k ≤ k * b := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -b by linarith) k
  rw [← sub_eq_add_neg] at this
  linarith

theorem degree_budget (L η : ℝ) (k : ℕ) (hη : 0 ≤ η) (hL : 0 ≤ L)
    (hk : 8 * L ≤ η ^ 2 * 2 ^ k) :
    2 * Real.sqrt (2 * L) ≤ η * Real.sqrt (2 ^ k) := by
  have e1 : 2 * Real.sqrt (2 * L) = Real.sqrt (8 * L) := by
    rw [show (8 : ℝ) * L = 2 ^ 2 * (2 * L) by ring,
      Real.sqrt_mul' _ (by positivity : (0 : ℝ) ≤ 2 * L), Real.sqrt_sq (by norm_num)]
  have e2 : η * Real.sqrt (2 ^ k) = Real.sqrt (η ^ 2 * 2 ^ k) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hη]
  rw [e1, e2]
  exact Real.sqrt_le_sqrt hk

section Transfer

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem convW_eq_of_interior (B : Set G) [DecidablePred (· ∈ B)] (c : ℝ) (κ : G → ℝ)
    (hκ1 : ∑ y, κ y = 1) (z : G) (hz : ∀ y, κ y ≠ 0 → z - y ∈ B) :
    convW (fun x => if x ∈ B then c else 0) κ z = c := by
  unfold convW
  have : ∀ X, (if X ∈ B then c else 0) * κ (z - X) = c * κ (z - X) := fun X => by
    by_cases h : κ (z - X) = 0
    · simp [h]
    · have := hz _ h
      rw [sub_sub_cancel] at this
      rw [if_pos this]
  simp_rw [this, ← Finset.mul_sum]
  rw [Fintype.sum_equiv (Equiv.subLeft z) (fun X => κ (z - X)) κ (fun _ => rfl), hκ1, mul_one]

theorem convW_eq_zero_of_exterior (B : Set G) [DecidablePred (· ∈ B)] (c : ℝ) (κ : G → ℝ)
    (z : G) (hz : ∀ y, κ y ≠ 0 → z - y ∉ B) :
    convW (fun x => if x ∈ B then c else 0) κ z = 0 := by
  unfold convW
  refine Finset.sum_eq_zero fun X _ => ?_
  by_cases h : κ (z - X) = 0
  · simp [h]
  · have := hz _ h
    rw [sub_sub_cancel] at this
    dsimp only
    rw [if_neg this, zero_mul]

omit [AddCommGroup G] [Fintype G] in
theorem dens_close_of_agree (u v : G → ℝ) (c : ℝ) (A Bad : Finset G)
    (hagree : ∀ z ∉ Bad, u z = v z) (hc : ∀ z, |u z - v z| ≤ c) (hc0 : 0 ≤ c) :
    |∑ a ∈ A, u a - ∑ a ∈ A, v a| ≤ c * Bad.card := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc |∑ a ∈ A, (u a - v a)| = |∑ a ∈ A ∩ Bad, (u a - v a)| := by
        rw [← Finset.sum_inter_add_sum_sdiff A Bad]
        rw [Finset.sum_eq_zero (s := A \ Bad) fun z hz => by
          rw [hagree z (Finset.mem_sdiff.1 hz).2, sub_self], add_zero]
    _ ≤ ∑ a ∈ A ∩ Bad, |u a - v a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ A ∩ Bad, c := Finset.sum_le_sum fun z _ => hc z
    _ = c * (A ∩ Bad).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ c * Bad.card := mul_le_mul_of_nonneg_left
        (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) hc0

open Erdos142Lean.Bohr in
theorem bohr_conv_dens_close [DecidableEq G] (Γ : Finset (AddChar G ℂ)) (ρ δ : ℝ) (hδ : 0 ≤ δ)
    (κ : G → ℝ) (hκ : ∀ y, 0 ≤ κ y) (hκ1 : ∑ y, κ y = 1)
    (hsupp : ∀ y, κ y ≠ 0 → y ∈ bohr Γ δ) (A : Finset G) :
    |∑ a ∈ A, convW (fun x => if x ∈ (bohr Γ ρ : Set G) then ((bohr Γ ρ).card : ℝ)⁻¹ else 0) κ a
      - ∑ a ∈ A, (if a ∈ (bohr Γ ρ : Set G) then ((bohr Γ ρ).card : ℝ)⁻¹ else 0)| ≤
      (((bohr Γ (ρ + δ)).card : ℝ) - (bohr Γ (ρ - δ)).card) / (bohr Γ ρ).card := by
  classical
  set c : ℝ := ((bohr Γ ρ).card : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 (Nat.cast_nonneg _)
  set σ : G → ℝ := fun x => if x ∈ (bohr Γ ρ : Set G) then c else 0 with hσ
  have hσ0 : ∀ x, 0 ≤ σ x := fun x => by simp only [hσ]; split_ifs <;> simp [hc0]
  have hσc : ∀ x, σ x ≤ c := fun x => by simp only [hσ]; split_ifs <;> simp [hc0]
  have hconv0 : ∀ z, 0 ≤ convW σ κ z := fun z => convW_nonneg σ κ hσ0 hκ z
  have hconvc : ∀ z, convW σ κ z ≤ c := fun z => by
    unfold convW
    calc ∑ X, σ X * κ (z - X) ≤ ∑ X, c * κ (z - X) :=
          Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_right (hσc X) (hκ _)
      _ = c := by
          rw [← Finset.mul_sum,
            Fintype.sum_equiv (Equiv.subLeft z) (fun X => κ (z - X)) κ (fun _ => rfl), hκ1,
            mul_one]
  have hsub : bohr Γ (ρ - δ) ⊆ bohr Γ (ρ + δ) := bohr_mono (by linarith)
  have key := dens_close_of_agree (convW σ κ) σ c A (bohr Γ (ρ + δ) \ bohr Γ (ρ - δ))
    (fun z hz => by
      rw [Finset.mem_sdiff, not_and_or, not_not] at hz
      rcases hz with hz | hz
      · have h1 : convW σ κ z = 0 := convW_eq_zero_of_exterior _ c κ z fun y hy hzy => hz (by
          have := add_mem_bohr (Finset.mem_coe.1 hzy) (hsupp y hy)
          rwa [sub_add_cancel] at this)
        have h2 : σ z = 0 := by
          simp only [hσ]
          rw [if_neg (show z ∉ (bohr Γ ρ : Set G) from fun h => hz
            (bohr_mono (by linarith) (Finset.mem_coe.1 h)))]
        rw [h1, h2]
      · have h1 : convW σ κ z = c := convW_eq_of_interior _ c κ hκ1 z fun y hy => by
          have := sub_mem_bohr hz (hsupp y hy)
          rw [sub_add_cancel] at this
          exact Finset.mem_coe.2 this
        have h2 : σ z = c := by
          simp only [hσ]
          rw [if_pos (show z ∈ (bohr Γ ρ : Set G) from
            Finset.mem_coe.2 (bohr_mono (by linarith) hz))]
        rw [h1, h2])
    (fun z => by
      rw [abs_le]; constructor <;> linarith [hconv0 z, hconvc z, hσ0 z, hσc z]) hc0
  refine key.trans (le_of_eq ?_)
  rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), hc,
    div_eq_inv_mul, mul_comm]

end Transfer

end Erdos142Lean.KelleyMeka
