/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Polylog12

/-!
# The Kelley–Meka bound with Bloom–Sisask bootstrapping: exponent `10`

With the bootstrapping of Bloom and Sisask (`localized_increment_step_bs`), the number of
smoothing iterations is `kk = ℓ + 10 = O(u)` instead of `O(u²)`. The Croot–Sisask sample count
becomes `n = Q ε₁⁻² = O(u⁴)` (`kmN_le_u4`) and the rank growth per step `M = O(n Q) = O(u⁶)`
(`kmM_le_u6`). With `log (1/λ) = O(u²)` (`kmLamP_ge_exp`), `D = O(u M)` and `K = O(u)`:
`log |G| ≲ D · K · log (1/λ) ≲ u · u⁶ · u · u² = u¹⁰`, giving `km_card_lt_exp_10`.
-/

namespace Erdos142Lean.KelleyMeka

open Real

/-- `n ≤ 4·10¹¹ u⁴`. -/
lemma kmN_le_u4 (ℓ : ℕ) : (kmN ℓ : ℝ) ≤ 4 * 10 ^ 11 * ((ℓ : ℝ) + 1) ^ 4 := by
  have hk : (kmKK ℓ : ℝ) ≤ 10 * ((ℓ : ℝ) + 1) := by exact_mod_cast kmKK_le_lin ℓ
  have hq := kmQ_le_u ℓ
  have hu := one_le_u ℓ
  have hk0 : (0 : ℝ) ≤ kmKK ℓ := Nat.cast_nonneg _
  have h1 : (1600 * (kmKK ℓ : ℝ)) ^ 2 ≤ (16000 * ((ℓ : ℝ) + 1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 := mul_le_mul h1 hq (Nat.cast_nonneg _) (by positivity)
  unfold kmN; push_cast
  nlinarith [pow_pos (show (0 : ℝ) < (ℓ : ℝ) + 1 by linarith) 4]

/-- `M ≤ 4·10¹⁵ u⁶`. -/
lemma kmM_le_u6 (ℓ : ℕ) : (kmM ℓ : ℝ) ≤ 4 * 10 ^ 15 * ((ℓ : ℝ) + 1) ^ 6 := by
  have hn := kmN_le_u4 ℓ
  have hq := kmQ_le_u ℓ
  have hu := one_le_u ℓ
  have h := mul_le_mul hn hq (Nat.cast_nonneg _) (by positivity)
  have e : (4 * 10 ^ 11 * ((ℓ : ℝ) + 1) ^ 4) * (1180 * ((ℓ : ℝ) + 1) ^ 2) =
      4720 * 10 ^ 11 * ((ℓ : ℝ) + 1) ^ 6 := by ring
  have h6 : (1 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ 6 := one_le_pow₀ hu
  rw [kmM_cast]; nlinarith

/-- **Kelley–Meka, quasipolynomial form, exponent `10`.** If `G` has odd order and contains a
3-AP-free set of density at least `2^(-ℓ)`, then `|G| < exp((4096(ℓ + 1))^12)`. -/
theorem km_card_lt_exp_10 {G : Type*} [AddCommGroup G] [Fintype G] (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < exp ((4096 * ((ℓ : ℝ) + 1)) ^ 10) := by
  classical
  have hG := km_group_bound_poly ℓ hinj A hA hdens
  have hlam := kmLamP_ge_exp ℓ
  have hJ := kmJ_le_exp' ℓ
  have hD := kmD_le_u ℓ
  have hM6 := kmM_le_u6 ℓ
  have hu := one_le_u ℓ
  have hJ0 : (0 : ℝ) < kmJ ℓ := by exact_mod_cast (show 0 < kmJ ℓ by unfold kmJ; omega)
  set lam := kmLam ℓ (kmJ ℓ) (kmJ0P ℓ)
  set J : ℝ := (kmJ ℓ : ℝ)
  set M : ℝ := (kmM ℓ : ℝ)
  set u : ℝ := (ℓ : ℝ) + 1 with hudef
  have hK : ((kmIt ℓ : ℕ) : ℝ) = 2000 * u := by unfold kmIt; push_cast; ring
  set K := kmIt ℓ
  have hnum : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ exp (4 * u) := by
    have e : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 = 2 ^ (2 * ℓ + 4) := by
      rw [div_eq_iff (by positivity), ← pow_mul, pow_add, show 2 * ℓ = ℓ * 2 by ring,
        mul_right_comm, ← mul_pow]
      norm_num
    rw [e]
    refine (two_pow_le_exp _).trans (exp_le_exp.2 ?_)
    push_cast; linarith
  have hbase : exp (-(36 * 10 ^ 6 * u ^ 3)) ≤ lam ^ K / (4 * J) / 11 := by
    have h44 : (44 : ℝ) ≤ exp 6 := le_exp_of_le_two_pow 6 (by norm_num)
    have hlK : exp (-(17600 * u ^ 2)) ^ K ≤ lam ^ K := pow_le_pow_left₀ (by positivity) hlam K
    rw [← exp_nat_mul] at hlK
    rw [div_div, le_div_iff₀ (by positivity)]
    have hJ44 : 4 * J * 11 ≤ exp 6 * exp (110 + 11 * u) := by
      have := mul_le_mul h44 hJ (by positivity) (by positivity); linarith
    calc exp (-(36 * 10 ^ 6 * u ^ 3)) * (4 * J * 11) ≤
        exp (-(36 * 10 ^ 6 * u ^ 3)) * (exp 6 * exp (110 + 11 * u)) :=
          mul_le_mul_of_nonneg_left hJ44 (by positivity)
      _ = exp (-(36 * 10 ^ 6 * u ^ 3) + 6 + (110 + 11 * u)) := by simp only [exp_add]; ring
      _ ≤ exp (K * -(17600 * u ^ 2)) := by
          refine exp_le_exp.2 ?_
          rw [hK]
          have hu3 : u ≤ u ^ 3 := le_self_pow₀ hu (by norm_num)
          have hu23 : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ hu (by norm_num)
          nlinarith
      _ ≤ lam ^ K := hlK
  have hpow : exp (-(36 * 10 ^ 6 * u ^ 3)) ^ (2 * kmD ℓ) ≤
      (lam ^ K / (4 * J) / 11) ^ (2 * kmD ℓ) := pow_le_pow_left₀ (by positivity) hbase _
  rw [← exp_nat_mul] at hpow
  calc (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
        (lam ^ K / (4 * J) / 11) ^ (2 * kmD ℓ) := hG
    _ ≤ exp (4 * u) / exp (((2 * kmD ℓ : ℕ) : ℝ) * -(36 * 10 ^ 6 * u ^ 3)) := by gcongr
    _ = exp (4 * u + 72 * 10 ^ 6 * (kmD ℓ : ℝ) * u ^ 3) := by
        rw [← exp_sub]; congr 1; push_cast; ring
    _ ≤ exp ((4096 * u) ^ 10) := by
        refine exp_le_exp.2 ?_
        have hM0 : 0 ≤ M := Nat.cast_nonneg _
        have hDu : (kmD ℓ : ℝ) ≤ 2001 * u * (4 * 10 ^ 15 * u ^ 6) :=
          hD.trans (mul_le_mul_of_nonneg_left hM6 (by positivity))
        have hu10 : u ≤ u ^ 10 := le_self_pow₀ hu (by norm_num)
        have e : (4096 * u) ^ 10 = 4096 ^ 10 * u ^ 10 := by ring
        have h3 : (kmD ℓ : ℝ) * u ^ 3 ≤ 2001 * u * (4 * 10 ^ 15 * u ^ 6) * u ^ 3 :=
          mul_le_mul_of_nonneg_right hDu (by positivity)
        have e3 : 2001 * u * (4 * 10 ^ 15 * u ^ 6) * u ^ 3 = 8004 * 10 ^ 15 * u ^ 10 := by ring
        nlinarith

end Erdos142Lean.KelleyMeka
