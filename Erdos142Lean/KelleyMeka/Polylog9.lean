/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Polylog10

/-!
# The Kelley–Meka bound with Bloom–Sisask bootstrapping: exponent `9`

With bootstrapping (`localized_increment_step_bs`) the Bohr widths of one step only need to be
small compared with the density `2^(-(ℓ+1))` (`km_core_step_gen`), not with the sifted density
`400^(-Q)`. Taking the small-scale regularity constant `κ₂ = 2^(-(ℓ+1))/6400` (`kmKappa9`) and
the Chang radius `r = 2^(-(ℓ+1))/(1600 M)` (`kmR9`) gives `log (1/λ) = O(u)` (`kmLam9_ge_exp`)
instead of `O(u²)`. With `D = O(u M)`, `M = O(u⁶)` and `K = O(u)`:
`log |G| ≲ D · K · log (1/λ) ≲ u · u⁶ · u · u = u⁹`, giving `km_card_lt_exp_9`.
-/

namespace Erdos142Lean.KelleyMeka

open Real

/-- `κ₂ = 2^(-(ℓ+1))/6400`, the regularity constant at the small scale of the polynomial-width
local Chang lemma, relative to the density. -/
noncomputable def kmKappa9 (ℓ : ℕ) : ℝ := (1 / 2 : ℝ) ^ (ℓ + 1) / 6400

/-- `r = 2^(-(ℓ+1))/(1600 M)`, the Chang radius relative to the density. -/
noncomputable def kmR9 (ℓ : ℕ) : ℝ := (1 / 2 : ℝ) ^ (ℓ + 1) / (1600 * kmM ℓ)

lemma kmKappa9_pos (ℓ : ℕ) : 0 < kmKappa9 ℓ := by unfold kmKappa9; positivity

lemma kmKappa9_le (ℓ : ℕ) : kmKappa9 ℓ ≤ 1 := by
  have : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold kmKappa9; linarith

lemma kmR9_pos (ℓ : ℕ) : 0 < kmR9 ℓ := by
  have : (0 : ℝ) < kmM ℓ := by exact_mod_cast kmM_pos ℓ
  unfold kmR9; positivity

lemma kmR9_le (ℓ : ℕ) : kmR9 ℓ ≤ 1 := by
  have hM : (1 : ℝ) ≤ kmM ℓ := by exact_mod_cast kmM_pos ℓ
  have : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold kmR9; rw [div_le_one (by positivity)]; linarith

/-- The relative widths are small: `4κ₂ + M r = 2^(-(ℓ+1))/800 ≤ 2^(-(ℓ+1))/400`. -/
lemma km_width9_le (ℓ : ℕ) :
    4 * kmKappa9 ℓ + kmM ℓ * kmR9 ℓ ≤ (1 / 2 : ℝ) ^ (ℓ + 1) / 400 := by
  have hM : (0 : ℝ) < kmM ℓ := by exact_mod_cast kmM_pos ℓ
  have hr : (kmM ℓ : ℝ) * kmR9 ℓ = (1 / 2 : ℝ) ^ (ℓ + 1) / 1600 := by
    unfold kmR9; field_simp
  have : (0 : ℝ) ≤ (1 / 2) ^ (ℓ + 1) := by positivity
  rw [hr]; unfold kmKappa9; linarith

/-- `J₂ = ⌈9D/κ₂⌉ + 1` with the relative constant `κ₂ = kmKappa9 ℓ`. -/
noncomputable def kmJ29 (ℓ : ℕ) : ℕ := ⌈9 * (kmD ℓ : ℝ) / kmKappa9 ℓ⌉₊ + 1

/-- `J₀ = 4 J₁ M J₂` for the polynomial-width local Chang lemma with relative widths. -/
noncomputable def kmJ0P9 (ℓ : ℕ) : ℕ := 4 * kmJ1 ℓ * kmM ℓ * kmJ29 ℓ

lemma kmJ29_spec (ℓ : ℕ) : 9 * (kmD ℓ : ℝ) ≤ kmKappa9 ℓ * kmJ29 ℓ := by
  have hk := kmKappa9_pos ℓ
  have h1 := Nat.le_ceil (9 * (kmD ℓ : ℝ) / kmKappa9 ℓ)
  rw [div_le_iff₀ hk] at h1
  unfold kmJ29; push_cast; nlinarith

lemma kmJ0P9_pos (ℓ : ℕ) : 0 < kmJ0P9 ℓ := by
  unfold kmJ0P9 kmJ1 kmJ29; have := kmM_pos ℓ; positivity

/-- **The Kelley–Meka group bound with relative widths.** As `km_group_bound_poly`, with
`λ = kmLamW (kmR9 ℓ) ℓ J (kmJ0P9 ℓ)`, where `log (1/λ) = O(u)`. -/
theorem km_group_bound_9 {G : Type*} [AddCommGroup G] [Fintype G] (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
      ((kmLamW (kmR9 ℓ) ℓ (kmJ ℓ) (kmJ0P9 ℓ) ^ kmIt ℓ / (4 * kmJ ℓ)) / 11) ^ (2 * kmD ℓ) := by
  classical
  exact km_group_bound_of ℓ hinj (kmJ0P9_pos ℓ) (changSupply_poly ℓ (kmKappa9_le ℓ)
    (kmR9_pos ℓ).le (Nat.succ_pos _) (kmJ1_spec ℓ) (Nat.succ_pos _) (kmJ29_spec ℓ) le_rfl)
    (kmR9_pos ℓ) (kmR9_le ℓ) (by have := kmKappa9_pos ℓ; positivity) (km_width9_le ℓ) A hA hdens

/-- `2^u ≤ e^u`. -/
lemma two_pow_succ_le_exp (ℓ : ℕ) : (2 : ℝ) ^ (ℓ + 1) ≤ exp ((ℓ : ℝ) + 1) := by
  have := two_pow_le_exp (ℓ + 1); push_cast at this; exact this

/-- `J₂ ≤ 70400 D 2^u`. -/
lemma kmJ29_le (ℓ : ℕ) : (kmJ29 ℓ : ℝ) ≤ 70400 * kmD ℓ * 2 ^ (ℓ + 1) := by
  have hD1 : (1 : ℝ) ≤ kmD ℓ := by exact_mod_cast kmD_pos ℓ
  have hk := kmKappa9_pos ℓ
  have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 9 * (kmD ℓ : ℝ) / kmKappa9 ℓ)
  have he : 9 * (kmD ℓ : ℝ) / kmKappa9 ℓ = 57600 * kmD ℓ * 2 ^ (ℓ + 1) := by
    unfold kmKappa9; rw [div_pow, one_pow]; field_simp; ring
  have h1 : (1 : ℝ) ≤ 2 ^ (ℓ + 1) := one_le_pow₀ (by norm_num)
  have h2 := one_le_mul_of_one_le_of_one_le hD1 h1
  unfold kmJ29; push_cast; rw [he] at hc ⊢; nlinarith

/-- `J₀ = 4 J₁ M J₂ ≤ e^(300 + 30u)`. -/
lemma kmJ0P9_le_exp (ℓ : ℕ) : (kmJ0P9 ℓ : ℝ) ≤ exp (300 + 30 * ((ℓ : ℝ) + 1)) := by
  have hD := kmD_le_exp' ℓ
  have hM := kmM_le_exp' ℓ
  have hD1 : (1 : ℝ) ≤ kmD ℓ := by exact_mod_cast kmD_pos ℓ
  have h2 := two_pow_succ_le_exp ℓ
  have hJ1 : (kmJ1 ℓ : ℝ) ≤ 37 * kmD ℓ := by unfold kmJ1; push_cast; linarith
  have hJ2 := kmJ29_le ℓ
  have h24 : (4 * 37 * 70400 : ℝ) ≤ exp 24 := le_exp_of_le_two_pow 24 (by norm_num)
  have hJ0 : (kmJ0P9 ℓ : ℝ) ≤ (4 * 37 * 70400) * kmD ℓ * kmM ℓ * kmD ℓ * 2 ^ (ℓ + 1) := by
    unfold kmJ0P9; push_cast
    have hM0 : (0 : ℝ) ≤ kmM ℓ := Nat.cast_nonneg _
    calc 4 * (kmJ1 ℓ : ℝ) * kmM ℓ * kmJ29 ℓ ≤
        4 * (37 * kmD ℓ) * kmM ℓ * (70400 * kmD ℓ * 2 ^ (ℓ + 1)) := by gcongr
      _ = _ := by ring
  calc (kmJ0P9 ℓ : ℝ) ≤ (4 * 37 * 70400) * kmD ℓ * kmM ℓ * kmD ℓ * 2 ^ (ℓ + 1) := hJ0
    _ ≤ exp 24 * exp (94 + 10 * ((ℓ : ℝ) + 1)) * exp (80 + 9 * ((ℓ : ℝ) + 1)) *
        exp (94 + 10 * ((ℓ : ℝ) + 1)) * exp ((ℓ : ℝ) + 1) := by gcongr
    _ = exp (292 + 30 * ((ℓ : ℝ) + 1)) := by simp only [← exp_add]; ring_nf
    _ ≤ _ := exp_le_exp.2 (by linarith)

/-- `r = 2^(-(ℓ+1))/(1600 M) ≥ e^(-(91 + 10u))`. -/
lemma kmR9_ge_exp (ℓ : ℕ) : exp (-(91 + 10 * ((ℓ : ℝ) + 1))) ≤ kmR9 ℓ := by
  have hM := kmM_le_exp' ℓ
  have hM0 : (0 : ℝ) < kmM ℓ := by exact_mod_cast kmM_pos ℓ
  have h2 := two_pow_succ_le_exp ℓ
  have h11 : (1600 : ℝ) ≤ exp 11 := le_exp_of_le_two_pow 11 (by norm_num)
  unfold kmR9
  rw [div_pow, one_pow, div_div, le_div_iff₀ (by positivity)]
  calc exp (-(91 + 10 * ((ℓ : ℝ) + 1))) * (2 ^ (ℓ + 1) * (1600 * kmM ℓ)) ≤
      exp (-(91 + 10 * ((ℓ : ℝ) + 1))) *
        (exp ((ℓ : ℝ) + 1) * (exp 11 * exp (80 + 9 * ((ℓ : ℝ) + 1)))) := by gcongr
    _ = 1 := by simp only [← exp_add]; rw [exp_eq_one_iff]; ring

/-- The radius ratio of one step with relative widths: `λ ≥ e^(-1100 u)`. -/
lemma kmLam9_ge_exp (ℓ : ℕ) :
    exp (-(1100 * ((ℓ : ℝ) + 1))) ≤ kmLamW (kmR9 ℓ) ℓ (kmJ ℓ) (kmJ0P9 ℓ) := by
  have hJ := kmJ_le_exp' ℓ
  have hJ0 := kmJ0P9_le_exp ℓ
  have hkk : (kmKK ℓ : ℝ) ≤ exp (80 + 9 * ((ℓ : ℝ) + 1)) := (kmKK_le_M ℓ).trans (kmM_le_exp' ℓ)
  have h16 : (65536 : ℝ) ≤ exp 16 := le_exp_of_le_two_pow 16 (by norm_num)
  have hJ4 : (kmJ ℓ : ℝ) ^ 4 ≤ exp (110 + 11 * ((ℓ : ℝ) + 1)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hJ 4
  have hR := kmR9_ge_exp ℓ
  have hu := one_le_u ℓ
  have hden0 : (0 : ℝ) < 65536 * (kmJ ℓ : ℝ) ^ 4 * kmKK ℓ * kmJ0P9 ℓ := by
    have h1 : (0 : ℝ) < kmJ ℓ := by exact_mod_cast (show 0 < kmJ ℓ by unfold kmJ; omega)
    have h2 : (0 : ℝ) < kmKK ℓ := by exact_mod_cast kmKK_pos ℓ
    have h3 : (0 : ℝ) < kmJ0P9 ℓ := by exact_mod_cast kmJ0P9_pos ℓ
    positivity
  have hden : 65536 * (kmJ ℓ : ℝ) ^ 4 * kmKK ℓ * kmJ0P9 ℓ ≤
      exp 16 * exp (110 + 11 * ((ℓ : ℝ) + 1)) ^ 4 * exp (80 + 9 * ((ℓ : ℝ) + 1)) *
        exp (300 + 30 * ((ℓ : ℝ) + 1)) := by gcongr
  unfold kmLamW
  rw [le_div_iff₀ hden0]
  refine le_trans (mul_le_mul_of_nonneg_left hden (by positivity)) (le_trans ?_ hR)
  rw [← exp_nat_mul]
  simp only [← exp_add]
  refine exp_le_exp.2 ?_
  push_cast
  nlinarith

/-- **Kelley–Meka, quasipolynomial form, exponent `9`** (Bloom–Sisask). If `G` has odd order
and contains a 3-AP-free set of density at least `2^(-ℓ)`, then `|G| < exp((4096(ℓ + 1))^9)`. -/
theorem km_card_lt_exp_9 {G : Type*} [AddCommGroup G] [Fintype G] (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < exp ((4096 * ((ℓ : ℝ) + 1)) ^ 9) := by
  classical
  have hG := km_group_bound_9 ℓ hinj A hA hdens
  have hlam := kmLam9_ge_exp ℓ
  have hJ := kmJ_le_exp' ℓ
  have hD := kmD_le_u ℓ
  have hM6 := kmM_le_u6 ℓ
  have hu := one_le_u ℓ
  have hJ0 : (0 : ℝ) < kmJ ℓ := by exact_mod_cast (show 0 < kmJ ℓ by unfold kmJ; omega)
  set lam := kmLamW (kmR9 ℓ) ℓ (kmJ ℓ) (kmJ0P9 ℓ)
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
  have hbase : exp (-(23 * 10 ^ 5 * u ^ 2)) ≤ lam ^ K / (4 * J) / 11 := by
    have h44 : (44 : ℝ) ≤ exp 6 := le_exp_of_le_two_pow 6 (by norm_num)
    have hlK : exp (-(1100 * u)) ^ K ≤ lam ^ K := pow_le_pow_left₀ (by positivity) hlam K
    rw [← exp_nat_mul] at hlK
    rw [div_div, le_div_iff₀ (by positivity)]
    have hJ44 : 4 * J * 11 ≤ exp 6 * exp (110 + 11 * u) := by
      have := mul_le_mul h44 hJ (by positivity) (by positivity); linarith
    calc exp (-(23 * 10 ^ 5 * u ^ 2)) * (4 * J * 11) ≤
        exp (-(23 * 10 ^ 5 * u ^ 2)) * (exp 6 * exp (110 + 11 * u)) :=
          mul_le_mul_of_nonneg_left hJ44 (by positivity)
      _ = exp (-(23 * 10 ^ 5 * u ^ 2) + 6 + (110 + 11 * u)) := by simp only [exp_add]; ring
      _ ≤ exp (K * -(1100 * u)) := by
          refine exp_le_exp.2 ?_
          rw [hK]
          have hu2 : u ≤ u ^ 2 := le_self_pow₀ hu (by norm_num)
          nlinarith
      _ ≤ lam ^ K := hlK
  have hpow : exp (-(23 * 10 ^ 5 * u ^ 2)) ^ (2 * kmD ℓ) ≤
      (lam ^ K / (4 * J) / 11) ^ (2 * kmD ℓ) := pow_le_pow_left₀ (by positivity) hbase _
  rw [← exp_nat_mul] at hpow
  calc (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
        (lam ^ K / (4 * J) / 11) ^ (2 * kmD ℓ) := hG
    _ ≤ exp (4 * u) / exp (((2 * kmD ℓ : ℕ) : ℝ) * -(23 * 10 ^ 5 * u ^ 2)) := by gcongr
    _ = exp (4 * u + 46 * 10 ^ 5 * (kmD ℓ : ℝ) * u ^ 2) := by
        rw [← exp_sub]; congr 1; push_cast; ring
    _ ≤ exp ((4096 * u) ^ 9) := by
        refine exp_le_exp.2 ?_
        have hM0 : 0 ≤ M := Nat.cast_nonneg _
        have hDu : (kmD ℓ : ℝ) ≤ 2001 * u * (4 * 10 ^ 15 * u ^ 6) :=
          hD.trans (mul_le_mul_of_nonneg_left hM6 (by positivity))
        have hu9 : u ≤ u ^ 9 := le_self_pow₀ hu (by norm_num)
        have e : (4096 * u) ^ 9 = 4096 ^ 9 * u ^ 9 := by ring
        have h3 : (kmD ℓ : ℝ) * u ^ 2 ≤ 2001 * u * (4 * 10 ^ 15 * u ^ 6) * u ^ 2 :=
          mul_le_mul_of_nonneg_right hDu (by positivity)
        have e3 : 2001 * u * (4 * 10 ^ 15 * u ^ 6) * u ^ 2 = 8004 * 10 ^ 15 * u ^ 9 := by ring
        nlinarith

end Erdos142Lean.KelleyMeka
