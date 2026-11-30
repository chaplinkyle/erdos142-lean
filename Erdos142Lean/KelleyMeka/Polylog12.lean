/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.PolylogPoly

/-!
# The Kelley–Meka bound with `L^p` Croot–Sisask by moments: exponent `12`

With the moment form of the local Croot–Sisask lemma (`croot_sisask_rel_moment`), the sample
count is `n = Q ε₁⁻² = O(u⁶)` (`kmN_le_u6`) with no `log (1/ε₁)` factor, so the rank growth per
step is `M = O(n Q) = O(u⁸)` (`kmM_le_u8`), where `u = ℓ + 1`. With the polynomial-width local
Chang lemma (`log (1/λ) = O(u²)`, `kmLamP_ge_exp`), `D = O(u M)` and `K = O(u)`:
`log |G| ≲ D · K · log (1/λ) ≲ u · u⁸ · u · u² = u¹²`,
giving `km_card_lt_exp_12`: an odd-order group with a 3-AP-free set of density `≥ 2^(-ℓ)` has
`|G| < exp ((4096 (ℓ + 1))^12)`. This matches the exponent of Kelley–Meka.
-/

namespace Erdos142Lean.KelleyMeka

open Real

/-- `M ≤ 10²² u⁸`. -/
lemma kmM_le_u8 (ℓ : ℕ) : (kmM ℓ : ℝ) ≤ 10 ^ 22 * ((ℓ : ℝ) + 1) ^ 8 := by
  have hn := kmN_le_u6 ℓ
  have hq := kmQ_le_u ℓ
  have hu := one_le_u ℓ
  have h := mul_le_mul hn hq (Nat.cast_nonneg _) (by positivity)
  have e : (2 * 10 ^ 17 * ((ℓ : ℝ) + 1) ^ 6) * (1180 * ((ℓ : ℝ) + 1) ^ 2) =
      2360 * 10 ^ 17 * ((ℓ : ℝ) + 1) ^ 8 := by ring
  have h8 : (1 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ 8 := one_le_pow₀ hu
  rw [kmM_cast]; nlinarith

/-- **Kelley–Meka, quasipolynomial form, exponent `12`.** If `G` has odd order and contains a
3-AP-free set of density at least `2^(-ℓ)`, then `|G| < exp((4096(ℓ + 1))^12)`. -/
theorem km_card_lt_exp_12 {G : Type*} [AddCommGroup G] [Fintype G] (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < exp ((4096 * ((ℓ : ℝ) + 1)) ^ 12) := by
  classical
  have hG := km_group_bound_poly ℓ hinj A hA hdens
  have hlam := kmLamP_ge_exp ℓ
  have hJ := kmJ_le_exp' ℓ
  have hD := kmD_le_u ℓ
  have hM8 := kmM_le_u8 ℓ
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
    _ ≤ exp ((4096 * u) ^ 12) := by
        refine exp_le_exp.2 ?_
        have hM0 : 0 ≤ M := Nat.cast_nonneg _
        have hDu : (kmD ℓ : ℝ) ≤ 2001 * u * (10 ^ 22 * u ^ 8) :=
          hD.trans (mul_le_mul_of_nonneg_left hM8 (by positivity))
        have hu12 : u ≤ u ^ 12 := le_self_pow₀ hu (by norm_num)
        have e : (4096 * u) ^ 12 = 4096 ^ 12 * u ^ 12 := by ring
        have h3 : (kmD ℓ : ℝ) * u ^ 3 ≤ 2001 * u * (10 ^ 22 * u ^ 8) * u ^ 3 :=
          mul_le_mul_of_nonneg_right hDu (by positivity)
        have e3 : 2001 * u * (10 ^ 22 * u ^ 8) * u ^ 3 = 2001 * 10 ^ 22 * u ^ 12 := by ring
        nlinarith

end Erdos142Lean.KelleyMeka
