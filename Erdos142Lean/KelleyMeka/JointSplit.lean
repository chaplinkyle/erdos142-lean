/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Intermediate

/-!
# Joint splits, cubic bounds and sifting prices for intermediate frequencies

Round 49 (BJ §109). Elementary pieces:

* `norm_add_sq_of_orth`: Pythagoras for two orthogonal vectors, in squared form;
* `norm_sq_sum_orth`: Pythagoras for a pairwise-orthogonal finite family;
* `norm_sq_le_of_orth`: a vector dominates its orthogonal projection in norm;
* `joint_energy_ge`: if the single-direction energy increments are pairwise orthogonal (and
  orthogonal to the base), the joint refinement gains at least their sum;
* `joint_margin`: with the ledger slack `c = log (1/λ₀)` (paid iff `C g ≥ log K - c`), the
  margin of a joint split equals the sum of the single margins minus `(L - 1) c / C`, provided
  the gains add: a joint step uses the per-step slack once instead of `L` times;
* `cube_le_max_mul_sq` and `exists_large_of_cubic`: `ℓ³ ≤ ℓ^∞ ℓ²`, so a cubic mass `η` on a class
  of energy at most `E` forces a coefficient of size `η / E`;
* `amgm_cubic`: `a² b ≤ (2 a³ + b³) / 3`, which bounds a 3AP Fourier term by cubes;
* `moment_mono`: the power-mean inequality used to compare `L^2` and `L^{2k}` moments;
* `sift_paid_needs`: a sifting step that shrinks the frame by `α^m` and raises the density by
  `1 + e` is paid only if `C log (1 + e) ≥ m log (1/α) - log (1/λ)`;
* `quotient_paid_sharp`: the sharp form of round 48's `quotient_paid`; a split of index `q` with
  gain `1 + δ` is paid (`q λ ≤ (1 + δ)^C`) once `C δ / 2 ≥ log (q λ)` (round 48 required the
  stronger `log (q / λ)`, erratum X31);
* `roth_below_frame`: a Roth increment `1 + κ` below the frame maximum `M` has negative gain.
-/

namespace Erdos142Lean.KelleyMeka.JointSplit

open Finset

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem norm_add_sq_of_orth {x y : F} (h : inner ℝ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real h

theorem norm_sq_sum_orth {ι : Type*} (s : Finset ι) (u : ι → F)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ (u i) (u j) = 0) :
    ‖∑ i ∈ s, u i‖ ^ 2 = ∑ i ∈ s, ‖u i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have hin : inner ℝ (u a) (∑ i ∈ s, u i) = 0 := by
      rw [inner_sum]
      refine sum_eq_zero fun j hj => h a (mem_insert_self a s) j (mem_insert_of_mem hj) ?_
      rintro rfl; exact ha hj
    rw [norm_add_sq_of_orth hin,
      ih fun i hi j hj hij => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij]

theorem norm_sq_le_of_orth (v w : F) (h : inner ℝ (v - w) w = 0) : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hv : v = (v - w) + w := by abel
  have := norm_add_sq_eq_norm_sq_add_norm_sq_real h
  rw [← hv] at this
  nlinarith [sq_nonneg ‖v - w‖]

theorem joint_energy_ge {ι : Type*} (s : Finset ι) (p0 v : F) (u : ι → F)
    (h0 : ∀ i ∈ s, inner ℝ p0 (u i) = 0)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ (u i) (u j) = 0)
    (hv : inner ℝ (v - (p0 + ∑ i ∈ s, u i)) (p0 + ∑ i ∈ s, u i) = 0) :
    ‖p0‖ ^ 2 + ∑ i ∈ s, ‖u i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hp : inner ℝ p0 (∑ i ∈ s, u i) = 0 := by
    rw [inner_sum]; exact sum_eq_zero h0
  have := norm_sq_le_of_orth v _ hv
  rwa [norm_add_sq_of_orth hp, norm_sq_sum_orth s u h] at this

theorem joint_margin {ι : Type*} (s : Finset ι) (g k : ι → ℝ) (c C : ℝ) :
    ∑ i ∈ s, (g i - (k i - c) / C) - ((s.card : ℝ) - 1) * c / C
      = ∑ i ∈ s, g i - (∑ i ∈ s, k i - c) / C := by
  rw [sum_sub_distrib, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

theorem cube_le_max_mul_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) (M : ℝ)
    (hM : ∀ i ∈ s, |a i| ≤ M) : ∑ i ∈ s, |a i| ^ 3 ≤ M * ∑ i ∈ s, a i ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h2 : a i ^ 2 = |a i| ^ 2 := (sq_abs _).symm
  rw [h2, pow_succ]
  exact mul_le_mul_of_nonneg_left (hM i hi) (by positivity) |>.trans_eq (mul_comm _ _)

theorem exists_large_of_cubic {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a : ι → ℝ)
    {η E : ℝ} (hE : 0 < E) (hη : η ≤ ∑ i ∈ s, |a i| ^ 3) (hsq : ∑ i ∈ s, a i ^ 2 ≤ E) :
    ∃ i ∈ s, η / E ≤ |a i| := by
  obtain ⟨i, hi, hmax⟩ := exists_max_image s (fun i => |a i|) hs
  refine ⟨i, hi, ?_⟩
  rw [div_le_iff₀ hE]
  calc η ≤ |a i| * ∑ j ∈ s, a j ^ 2 := hη.trans (cube_le_max_mul_sq s a _ hmax)
    _ ≤ |a i| * E := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)

theorem amgm_cubic {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ≤ (2 * a ^ 3 + b ^ 3) / 3 := by
  nlinarith [mul_nonneg (sq_nonneg (a - b)) (by positivity : (0 : ℝ) ≤ 2 * a + b)]

theorem moment_mono {ι : Type*} (s : Finset ι) (w c : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (k : ℕ) :
    (∑ i ∈ s, w i * c i ^ 2) ^ k ≤ ∑ i ∈ s, w i * c i ^ (2 * k) := by
  have := Real.pow_arith_mean_le_arith_mean_pow s w (fun i => c i ^ 2) hw hw1
    (fun i _ => sq_nonneg _) k
  simpa [← pow_mul] using this

theorem sift_paid_needs {α lam e C : ℝ} (m : ℕ) (hlam : 0 < lam) (he : 0 < e)
    (hpaid : lam * (1 + e) ^ (-C) ≤ α ^ m) :
    m * Real.log (1 / α) - Real.log (1 / lam) ≤ C * Real.log (1 + e) := by
  have h1 : 0 < 1 + e := by linarith
  have hl := Real.log_le_log (by positivity) hpaid
  rw [Real.log_mul hlam.ne' (Real.rpow_pos_of_pos h1 _).ne', Real.log_rpow h1,
    Real.log_pow] at hl
  rw [one_div, Real.log_inv, one_div, Real.log_inv]
  rw [mul_neg]
  rw [neg_mul] at hl
  linarith

theorem quotient_paid_sharp {q lam δ C : ℝ} (hq : 0 < q) (hlam : 0 < lam) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hC : 0 ≤ C) (h : Real.log (q * lam) ≤ C * δ / 2) :
    q * lam ≤ (1 + δ) ^ C := by
  have h1 : δ / 2 ≤ Real.log (1 + δ) := CompoundSteps.log_one_add_ge_half hδ0 hδ1
  have h2 : Real.log (q * lam) ≤ Real.log ((1 + δ) ^ C) := by
    rw [Real.log_rpow (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hC]
  exact (Real.log_le_log_iff (mul_pos hq hlam) (Real.rpow_pos_of_pos (by linarith) C)).mp h2

theorem roth_below_frame {κ M : ℝ} (hκ : 0 < 1 + κ) (hM : 1 + κ < M) :
    Real.log ((1 + κ) / M) < 0 :=
  Real.log_neg (div_pos hκ (hκ.trans hM)) ((div_lt_one (hκ.trans hM)).2 hM)

end Erdos142Lean.KelleyMeka.JointSplit
