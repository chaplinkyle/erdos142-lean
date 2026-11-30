/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Polylog

/-!
# The Kelley–Meka bound with polynomial-width local Chang: exponent `13`

`km_group_bound_poly` uses the local Chang lemma of `Erdos142Lean.Bohr.LocalChangPoly`, whose
Bohr-set width is polynomial in the rank increment `M` (times `400^(-Q)`), instead of
`exp (-M/2)`. The radius ratio of one step then satisfies `log (1/λ) = O(Q + log D) = O(u²)`
(`kmLamP_ge_exp`) instead of `O(M)`, with `u = ℓ + 1`. Since `D = O(u M)`, `K = O(u)` and
`M = O(u⁸ b) = O(u⁹)` (`b = O(log u)`, bounded crudely by `25u`):

`log |G| ≲ D · K · log (1/λ) ≲ u · M · u · u² ≲ u¹³`,

giving `km_card_lt_exp_13`: an odd-order group with a 3-AP-free set of density `≥ 2^(-ℓ)` has
`|G| < exp ((4096 (ℓ + 1))^13)`. Earlier exponents (`19`, `22`, `32`, `48`) are kept.
-/

namespace Erdos142Lean.KelleyMeka

open Real

/-- `u^k ≤ e^(k u)`. -/
lemma pow_le_exp_mul {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : u ^ k ≤ exp (k * u) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ hu le_exp_self k

/-- `b ≤ 25 u`. -/
lemma kmB_le_u (ℓ : ℕ) : (kmB ℓ : ℝ) ≤ 25 * ((ℓ : ℝ) + 1) := by
  have h := kmB_sq_le ℓ
  have hu := one_le_u ℓ
  have h' : ((kmB ℓ : ℕ) : ℝ) ^ 2 ≤ 625 * ((ℓ : ℝ) + 1) := by exact_mod_cast h
  nlinarith [Nat.cast_nonneg (α := ℝ) (kmB ℓ)]

/-- `M ≤ 10²⁴ u⁹`. -/
lemma kmM_le_u9 (ℓ : ℕ) : (kmM ℓ : ℝ) ≤ 10 ^ 24 * ((ℓ : ℝ) + 1) ^ 9 := by
  have h := kmM_le_u ℓ
  have hb := kmB_le_u ℓ
  have hu := one_le_u ℓ
  have h8 : (0 : ℝ) ≤ 10 ^ 22 * ((ℓ : ℝ) + 1) ^ 8 := by positivity
  calc (kmM ℓ : ℝ) ≤ 10 ^ 22 * ((ℓ : ℝ) + 1) ^ 8 * (25 * ((ℓ : ℝ) + 1)) :=
        h.trans (mul_le_mul_of_nonneg_left hb h8)
    _ = 25 * 10 ^ 22 * ((ℓ : ℝ) + 1) ^ 9 := by ring
    _ ≤ _ := by gcongr; norm_num

/-- `M ≤ e^(80 + 9u)`. -/
lemma kmM_le_exp' (ℓ : ℕ) : (kmM ℓ : ℝ) ≤ exp (80 + 9 * ((ℓ : ℝ) + 1)) := by
  have hc : (10 : ℝ) ^ 24 ≤ exp 80 := le_exp_of_le_two_pow 80 (by norm_num)
  have hp := pow_le_exp_mul (by linarith [one_le_u ℓ] : (0 : ℝ) ≤ (ℓ : ℝ) + 1) 9
  rw [exp_add]
  refine (kmM_le_u9 ℓ).trans (mul_le_mul hc (by exact_mod_cast hp) (by positivity)
    (by positivity))

/-- `D ≤ e^(94 + 10u)`. -/
lemma kmD_le_exp' (ℓ : ℕ) : (kmD ℓ : ℝ) ≤ exp (94 + 10 * ((ℓ : ℝ) + 1)) := by
  have hD := kmD_le_u ℓ
  have hM := kmM_le_exp' ℓ
  have hu := one_le_u ℓ
  have hu' : (ℓ : ℝ) + 1 ≤ exp ((ℓ : ℝ) + 1) := le_exp_self
  have hc : (2001 : ℝ) ≤ exp 14 := le_exp_of_le_two_pow 14 (by norm_num)
  calc (kmD ℓ : ℝ) ≤ 2001 * ((ℓ : ℝ) + 1) * kmM ℓ := hD
    _ ≤ exp 14 * exp ((ℓ : ℝ) + 1) * exp (80 + 9 * ((ℓ : ℝ) + 1)) := by gcongr
    _ = exp (94 + 10 * ((ℓ : ℝ) + 1)) := by simp only [← exp_add]; ring_nf

/-- `J ≤ e^(110 + 11u)`. -/
lemma kmJ_le_exp' (ℓ : ℕ) : (kmJ ℓ : ℝ) ≤ exp (110 + 11 * ((ℓ : ℝ) + 1)) := by
  have hD := kmD_le_exp' ℓ
  have hD1 : (1 : ℝ) ≤ kmD ℓ := by exact_mod_cast kmD_pos ℓ
  have h2 : (2 : ℝ) ^ ℓ ≤ exp ℓ := two_pow_le_exp ℓ
  have hc : (36001 : ℝ) ≤ exp 16 := le_exp_of_le_two_pow 16 (by norm_num)
  have hJ : (kmJ ℓ : ℝ) ≤ 36001 * kmD ℓ * 2 ^ ℓ := by
    unfold kmJ; push_cast; nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := ℓ)]
  calc (kmJ ℓ : ℝ) ≤ 36001 * kmD ℓ * 2 ^ ℓ := hJ
    _ ≤ exp 16 * exp (94 + 10 * ((ℓ : ℝ) + 1)) * exp ℓ := by gcongr
    _ = exp (110 + 10 * ((ℓ : ℝ) + 1) + ℓ) := by simp only [← exp_add]; ring_nf
    _ ≤ _ := exp_le_exp.2 (by linarith)

/-- `J₀ = 4 J₁ M J₂ ≤ e^(300 + 29u + 7Q)`. -/
lemma kmJ0P_le_exp (ℓ : ℕ) :
    (kmJ0P ℓ : ℝ) ≤ exp (300 + 29 * ((ℓ : ℝ) + 1) + 7 * kmQ ℓ) := by
  have hD := kmD_le_exp' ℓ
  have hM := kmM_le_exp' ℓ
  have hD1 : (1 : ℝ) ≤ kmD ℓ := by exact_mod_cast kmD_pos ℓ
  have hQ := four_hundred_pow_le (kmQ ℓ)
  have hk := kmKappa2_pos ℓ
  have hJ1 : (kmJ1 ℓ : ℝ) ≤ 37 * kmD ℓ := by unfold kmJ1; push_cast; linarith
  have hJ2 : (kmJ2 ℓ : ℝ) ≤ 146 * kmD ℓ * 400 ^ kmQ ℓ := by
    have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 9 * (kmD ℓ : ℝ) / kmKappa2 ℓ)
    have he : 9 * (kmD ℓ : ℝ) / kmKappa2 ℓ = 144 * kmD ℓ * 400 ^ kmQ ℓ := by
      unfold kmKappa2; field_simp; rw [div_pow, one_pow]; field_simp; ring
    have h1 : (1 : ℝ) ≤ 400 ^ kmQ ℓ := one_le_pow₀ (by norm_num)
    unfold kmJ2; push_cast; rw [he] at hc ⊢; nlinarith
  have h4 : (4 * 37 * 146 : ℝ) ≤ exp 15 := le_exp_of_le_two_pow 15 (by norm_num)
  have hJ0 : (kmJ0P ℓ : ℝ) ≤ (4 * 37 * 146) * kmD ℓ * kmM ℓ * kmD ℓ * 400 ^ kmQ ℓ := by
    unfold kmJ0P; push_cast
    have hM0 : (0 : ℝ) ≤ kmM ℓ := Nat.cast_nonneg _
    calc 4 * (kmJ1 ℓ : ℝ) * kmM ℓ * kmJ2 ℓ ≤
        4 * (37 * kmD ℓ) * kmM ℓ * (146 * kmD ℓ * 400 ^ kmQ ℓ) := by gcongr
      _ = _ := by ring
  calc (kmJ0P ℓ : ℝ) ≤ (4 * 37 * 146) * kmD ℓ * kmM ℓ * kmD ℓ * 400 ^ kmQ ℓ := hJ0
    _ ≤ exp 15 * exp (94 + 10 * ((ℓ : ℝ) + 1)) * exp (80 + 9 * ((ℓ : ℝ) + 1)) *
        exp (94 + 10 * ((ℓ : ℝ) + 1)) * exp (7 * kmQ ℓ) := by gcongr
    _ = exp (283 + 29 * ((ℓ : ℝ) + 1) + 7 * kmQ ℓ) := by simp only [← exp_add]; ring_nf
    _ ≤ _ := exp_le_exp.2 (by linarith)

/-- `r = 400^(-Q)/(4M) ≥ e^(-(7Q + 82 + 9u))`. -/
lemma kmR_ge_exp' (ℓ : ℕ) : exp (-(7 * (kmQ ℓ : ℝ) + 82 + 9 * ((ℓ : ℝ) + 1))) ≤ kmR ℓ := by
  have hM := kmM_le_exp' ℓ
  have hM0 : (0 : ℝ) < kmM ℓ := by exact_mod_cast kmM_pos ℓ
  have hQ := four_hundred_pow_le (kmQ ℓ)
  have h4 : (4 : ℝ) ≤ exp 2 := le_exp_of_le_two_pow 2 (by norm_num)
  unfold kmR
  rw [div_pow, one_pow, div_div, le_div_iff₀ (by positivity)]
  calc exp (-(7 * (kmQ ℓ : ℝ) + 82 + 9 * ((ℓ : ℝ) + 1))) * (400 ^ kmQ ℓ * (4 * kmM ℓ)) ≤
      exp (-(7 * (kmQ ℓ : ℝ) + 82 + 9 * ((ℓ : ℝ) + 1))) *
        (exp (7 * kmQ ℓ) * (exp 2 * exp (80 + 9 * ((ℓ : ℝ) + 1)))) := by gcongr
    _ = 1 := by simp only [← exp_add]; rw [exp_eq_one_iff]; ring

/-- The radius ratio of one step with polynomial-width local Chang: `λ ≥ e^(-17600 u²)`. -/
lemma kmLamP_ge_exp (ℓ : ℕ) :
    exp (-(17600 * ((ℓ : ℝ) + 1) ^ 2)) ≤ kmLam ℓ (kmJ ℓ) (kmJ0P ℓ) := by
  have hJ := kmJ_le_exp' ℓ
  have hJ0 := kmJ0P_le_exp ℓ
  have hkk : (kmKK ℓ : ℝ) ≤ exp (80 + 9 * ((ℓ : ℝ) + 1)) := (kmKK_le_M ℓ).trans (kmM_le_exp' ℓ)
  have h16 : (65536 : ℝ) ≤ exp 16 := le_exp_of_le_two_pow 16 (by norm_num)
  have hJ4 : (kmJ ℓ : ℝ) ^ 4 ≤ exp (110 + 11 * ((ℓ : ℝ) + 1)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hJ 4
  have hR := kmR_ge_exp' ℓ
  have hQ := kmQ_le_u ℓ
  have hu := one_le_u ℓ
  have hden0 : (0 : ℝ) < 65536 * (kmJ ℓ : ℝ) ^ 4 * kmKK ℓ * kmJ0P ℓ := by
    have h1 : (0 : ℝ) < kmJ ℓ := by exact_mod_cast (show 0 < kmJ ℓ by unfold kmJ; omega)
    have h2 : (0 : ℝ) < kmKK ℓ := by exact_mod_cast kmKK_pos ℓ
    have h3 : (0 : ℝ) < kmJ0P ℓ := by exact_mod_cast kmJ0P_pos ℓ
    positivity
  have hden : 65536 * (kmJ ℓ : ℝ) ^ 4 * kmKK ℓ * kmJ0P ℓ ≤
      exp 16 * exp (110 + 11 * ((ℓ : ℝ) + 1)) ^ 4 * exp (80 + 9 * ((ℓ : ℝ) + 1)) *
        exp (300 + 29 * ((ℓ : ℝ) + 1) + 7 * kmQ ℓ) := by gcongr
  unfold kmLam kmLamW
  rw [le_div_iff₀ hden0]
  refine le_trans (mul_le_mul_of_nonneg_left hden (by positivity)) (le_trans ?_ hR)
  rw [← exp_nat_mul]
  simp only [← exp_add]
  refine exp_le_exp.2 ?_
  push_cast
  nlinarith

/-- **Kelley–Meka, quasipolynomial form, exponent `13`.** If `G` has odd order and contains a
3-AP-free set of density at least `2^(-ℓ)`, then `|G| < exp((4096(ℓ + 1))^13)`. -/
theorem km_card_lt_exp_13 {G : Type*} [AddCommGroup G] [Fintype G] (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < exp ((4096 * ((ℓ : ℝ) + 1)) ^ 13) := by
  classical
  have hG := km_group_bound_poly ℓ hinj A hA hdens
  have hlam := kmLamP_ge_exp ℓ
  have hJ := kmJ_le_exp' ℓ
  have hD := kmD_le_u ℓ
  have hM9 := kmM_le_u9 ℓ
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
    _ ≤ exp ((4096 * u) ^ 13) := by
        refine exp_le_exp.2 ?_
        have hM0 : 0 ≤ M := Nat.cast_nonneg _
        have hDu : (kmD ℓ : ℝ) ≤ 2001 * u * (10 ^ 24 * u ^ 9) :=
          hD.trans (mul_le_mul_of_nonneg_left hM9 (by positivity))
        have hu13 : u ≤ u ^ 13 := le_self_pow₀ hu (by norm_num)
        have e : (4096 * u) ^ 13 = 4096 ^ 13 * u ^ 13 := by ring
        have h3 : (kmD ℓ : ℝ) * u ^ 3 ≤ 2001 * u * (10 ^ 24 * u ^ 9) * u ^ 3 :=
          mul_le_mul_of_nonneg_right hDu (by positivity)
        have e3 : 2001 * u * (10 ^ 24 * u ^ 9) * u ^ 3 = 2001 * 10 ^ 24 * u ^ 13 := by ring
        nlinarith

end Erdos142Lean.KelleyMeka
