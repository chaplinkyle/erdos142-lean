/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.GroupBound

/-!
# The Kelley–Meka bound in quasipolynomial form

Every parameter of `km_group_bound` is bounded by a power of `T = 4096(ℓ + 1)` (`kmQ ≤ T³`,
`kmM ≤ T²²`, `kmD ≤ T²⁴`, `J ≤ e^(27T)`, `λ ≥ e^(-5T²²)`), giving `km_card_lt_exp`:
an odd-order group with a 3-AP-free set of density `≥ 2^(-ℓ)` has `|G| < exp((4096(ℓ + 1))^48)`.
-/

namespace Erdos142Lean.KelleyMeka
open Real

/-- The base `T = 4096(ℓ + 1)` of the polynomial bounds. -/
def kmT (ℓ : ℕ) : ℕ := 4096 * (ℓ + 1)

/-- `T ≥ 4096`. -/
lemma kmT_ge (ℓ : ℕ) : 4096 ≤ kmT ℓ := by unfold kmT; omega

lemma kmK_le_T (ℓ : ℕ) : kmK ℓ ≤ kmT ℓ := by unfold kmK kmT; omega

lemma kmIt_le_T (ℓ : ℕ) : kmIt ℓ ≤ kmT ℓ := by unfold kmIt kmT; omega

lemma kmP_le_T (ℓ : ℕ) : kmP ℓ ≤ kmT ℓ ^ 2 := by
  unfold kmP kmK kmT
  have h1 : (ℓ + 4) * (2 * ℓ + 5) ≤ 20 * ((ℓ + 1) * (ℓ + 1)) := by
    calc (ℓ + 4) * (2 * ℓ + 5) ≤ (4 * (ℓ + 1)) * (5 * (ℓ + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 20 * ((ℓ + 1) * (ℓ + 1)) := by ring
  have h2 : 1 ≤ (ℓ + 1) * (ℓ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [show (4096 * (ℓ + 1)) ^ 2 = 16777216 * ((ℓ + 1) * (ℓ + 1)) by ring]
  generalize (ℓ + 1) * (ℓ + 1) = u at *
  generalize (ℓ + 4) * (2 * ℓ + 5) = v at *
  omega

lemma kmT_pow_ge (ℓ n : ℕ) (hn : 1 ≤ n) : 4096 ≤ kmT ℓ ^ n :=
  le_trans (kmT_ge ℓ) (Nat.le_self_pow (by omega) _)

lemma kmQ_le_T (ℓ : ℕ) : kmQ ℓ ≤ kmT ℓ ^ 3 := by
  have hTP : kmT ℓ * kmP ℓ ≤ kmT ℓ ^ 3 := by
    calc kmT ℓ * kmP ℓ ≤ kmT ℓ * kmT ℓ ^ 2 := Nat.mul_le_mul_left _ (kmP_le_T ℓ)
      _ = kmT ℓ ^ 3 := by ring
  have e : kmT ℓ * kmP ℓ = 4096 * ((ℓ + 1) * kmP ℓ) := by unfold kmT; ring
  have h3 := kmT_pow_ge ℓ 3 (by norm_num)
  unfold kmQ
  rw [e] at hTP
  generalize (ℓ + 1) * kmP ℓ = x at *
  generalize kmT ℓ ^ 3 = y at *
  omega

lemma kmKK_le_T (ℓ : ℕ) : kmKK ℓ ≤ kmT ℓ ^ 4 := by
  have h := kmQ_le_T ℓ
  have e : kmT ℓ ^ 4 = kmT ℓ * kmT ℓ ^ 3 := by ring
  have h1 : 4096 * kmT ℓ ^ 3 ≤ kmT ℓ * kmT ℓ ^ 3 := Nat.mul_le_mul_right _ (kmT_ge ℓ)
  have h3 := kmT_pow_ge ℓ 3 (by norm_num)
  unfold kmKK
  rw [e]
  generalize kmT ℓ * kmT ℓ ^ 3 = z at *
  generalize kmT ℓ ^ 3 = y at *
  omega

lemma kmN_le_T (ℓ : ℕ) : kmN ℓ ≤ kmT ℓ ^ 18 := by
  have hk := kmKK_le_T ℓ
  have hq := kmQ_le_T ℓ
  set T := kmT ℓ
  have h1 : (1600 * kmKK ℓ) ^ 2 ≤ 2560000 * T ^ 8 := by
    calc (1600 * kmKK ℓ) ^ 2 ≤ (1600 * T ^ 4) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = 2560000 * T ^ 8 := by ring
  have h2 : 2 + 800 * kmKK ℓ * kmQ ℓ ≤ 802 * T ^ 7 := by
    have : kmKK ℓ * kmQ ℓ ≤ T ^ 4 * T ^ 3 := Nat.mul_le_mul hk hq
    have e : T ^ 4 * T ^ 3 = T ^ 7 := by ring
    have h7 := kmT_pow_ge ℓ 7 (by norm_num)
    rw [e] at this
    rw [mul_assoc]
    generalize kmKK ℓ * kmQ ℓ = x at *
    generalize T ^ 7 = y at *
    omega
  have h3 := kmT_pow_ge ℓ 3 (by norm_num)
  have h3' : 4106240000 ≤ T ^ 3 := by
    calc 4106240000 ≤ 4096 ^ 3 := by norm_num
      _ ≤ T ^ 3 := Nat.pow_le_pow_left (kmT_ge ℓ) _
  unfold kmN
  calc 2 * (1600 * kmKK ℓ) ^ 2 * (2 + 800 * kmKK ℓ * kmQ ℓ)
      ≤ 2 * (2560000 * T ^ 8) * (802 * T ^ 7) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = 4106240000 * T ^ 15 := by ring
    _ ≤ T ^ 3 * T ^ 15 := Nat.mul_le_mul_right _ h3'
    _ = T ^ 18 := by ring

lemma kmM_le_T (ℓ : ℕ) : kmM ℓ ≤ kmT ℓ ^ 22 := by
  have hn := kmN_le_T ℓ
  have hq := kmQ_le_T ℓ
  set T := kmT ℓ
  have h1 : kmN ℓ * kmQ ℓ ≤ T ^ 21 := by
    calc kmN ℓ * kmQ ℓ ≤ T ^ 18 * T ^ 3 := Nat.mul_le_mul hn hq
      _ = T ^ 21 := by ring
  have h2 : 4096 * T ^ 21 ≤ T ^ 22 := by
    calc 4096 * T ^ 21 ≤ T * T ^ 21 := Nat.mul_le_mul_right _ (kmT_ge ℓ)
      _ = T ^ 22 := by ring
  have h3 := kmT_pow_ge ℓ 21 (by norm_num)
  unfold kmM
  generalize kmN ℓ * kmQ ℓ = x at *
  generalize T ^ 21 = y at *
  omega

lemma kmD_le_T (ℓ : ℕ) : kmD ℓ ≤ kmT ℓ ^ 24 := by
  have hm := kmM_le_T ℓ
  have hi := kmIt_le_T ℓ
  set T := kmT ℓ
  have hT := kmT_ge ℓ
  unfold kmD
  calc (kmIt ℓ + 1) * kmM ℓ ≤ (T * T) * T ^ 22 := Nat.mul_le_mul (by nlinarith) hm
    _ = T ^ 24 := by ring

lemma pow_le_exp_mul {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : t ^ n ≤ exp (n * t) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ ht (by linarith [add_one_le_exp t]) n

lemma natCast_le_exp_of_le_pow {x : ℕ} {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (h : (x : ℝ) ≤ t ^ n) :
    (x : ℝ) ≤ exp (n * t) := h.trans (pow_le_exp_mul ht n)

/-- `400^Q ≤ e^(7Q)`. -/
lemma four_hundred_pow_le (Q : ℕ) : (400 : ℝ) ^ Q ≤ exp (7 * Q) := by
  have : (400 : ℝ) ≤ exp 7 := by
    have h1 := exp_one_gt_d9
    have h2 : exp 7 = exp 1 ^ 7 := by rw [← exp_nat_mul]; norm_num
    rw [h2]
    calc (400 : ℝ) ≤ 2.7 ^ 7 := by norm_num
      _ ≤ exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) 7
  calc (400 : ℝ) ^ Q ≤ exp 7 ^ Q := pow_le_pow_left₀ (by norm_num) this Q
    _ = exp (7 * Q) := by rw [← exp_nat_mul]; ring_nf

lemma kmD_pos (ℓ : ℕ) : 1 ≤ kmD ℓ := by
  unfold kmD; exact Nat.mul_pos (Nat.succ_pos _) (kmM_pos ℓ)

lemma kmJ_le_nat (ℓ : ℕ) : kmJ ℓ ≤ kmT ℓ ^ 26 * 2 ^ ℓ := by
  have hD := kmD_le_T ℓ
  have hD1 := kmD_pos ℓ
  have hT2 : 36001 ≤ kmT ℓ ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (kmT_ge ℓ) 2)
  have hx : 1 ≤ kmD ℓ * 2 ^ ℓ := by
    calc 1 = 1 * 1 := rfl
      _ ≤ kmD ℓ * 2 ^ ℓ := Nat.mul_le_mul hD1 Nat.one_le_two_pow
  have hxy : kmD ℓ * 2 ^ ℓ ≤ kmT ℓ ^ 24 * 2 ^ ℓ := Nat.mul_le_mul_right _ hD
  unfold kmJ
  calc 36000 * kmD ℓ * 2 ^ ℓ + 1 ≤ 36001 * (kmD ℓ * 2 ^ ℓ) := by
        rw [mul_assoc]; omega
    _ ≤ kmT ℓ ^ 2 * (kmT ℓ ^ 24 * 2 ^ ℓ) := Nat.mul_le_mul hT2 hxy
    _ = kmT ℓ ^ 26 * 2 ^ ℓ := by ring

lemma kmT_real_ge (ℓ : ℕ) : (4096 : ℝ) ≤ kmT ℓ := by exact_mod_cast kmT_ge ℓ

lemma ell_le_T (ℓ : ℕ) : (ℓ : ℝ) ≤ kmT ℓ := by
  have : ℓ ≤ kmT ℓ := by unfold kmT; omega
  exact_mod_cast this

lemma two_pow_le_exp (ℓ : ℕ) : (2 : ℝ) ^ ℓ ≤ exp ℓ := by
  rw [← exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) ℓ

lemma kmJ_le_exp (ℓ : ℕ) : (kmJ ℓ : ℝ) ≤ exp (27 * kmT ℓ) := by
  have ht : (0 : ℝ) ≤ kmT ℓ := by positivity
  have h : (kmJ ℓ : ℝ) ≤ (kmT ℓ : ℝ) ^ 26 * 2 ^ ℓ := by exact_mod_cast kmJ_le_nat ℓ
  have h1 := pow_le_exp_mul ht 26
  have h2 : (2 : ℝ) ^ ℓ ≤ exp (kmT ℓ) :=
    (two_pow_le_exp ℓ).trans (exp_le_exp.2 (ell_le_T ℓ))
  calc (kmJ ℓ : ℝ) ≤ (kmT ℓ : ℝ) ^ 26 * 2 ^ ℓ := h
    _ ≤ exp (26 * kmT ℓ) * exp (kmT ℓ) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = exp (27 * kmT ℓ) := by rw [← exp_add]; ring_nf

lemma le_exp_of_le_two_pow {c : ℝ} (n : ℕ) (hc : c ≤ 2 ^ n) : c ≤ exp n :=
  hc.trans (two_pow_le_exp n)

lemma J0_aux {D M A : ℝ} (Q : ℕ) (hD1 : 1 ≤ D) (hM : 0 ≤ M) (hDT : D ≤ exp A) :
    ((⌈9 * D / (exp (-(M / 2)) * (1 / 400 : ℝ) ^ Q / 8)⌉₊ + 1 : ℕ) : ℝ) ≤
      exp (7 + A + M / 2 + 7 * Q) := by
  have hk : 0 < exp (-(M / 2)) * (1 / 400 : ℝ) ^ Q / 8 := by positivity
  have hX : 9 * D / (exp (-(M / 2)) * (1 / 400 : ℝ) ^ Q / 8) =
      72 * (D * exp (M / 2) * 400 ^ Q) := by
    rw [div_eq_iff hk.ne']
    have h1 : exp (M / 2) * exp (-(M / 2)) = 1 := by rw [← exp_add]; simp
    have h3 : (400 : ℝ) ^ Q * (1 / 400) ^ Q = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-9 * D * ((400 : ℝ) ^ Q * (1 / 400) ^ Q)) * h1 + (-9 * D) * h3
  have hceil := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 9 * D /
    (exp (-(M / 2)) * (1 / 400 : ℝ) ^ Q / 8))
  rw [hX] at hceil
  have hE : (1 : ℝ) ≤ exp (M / 2) := one_le_exp (by positivity)
  have h4 : (1 : ℝ) ≤ 400 ^ Q := one_le_pow₀ (by norm_num)
  have hP : 1 ≤ D * exp (M / 2) * 400 ^ Q :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD1 hE) h4
  have h74 : (74 : ℝ) ≤ exp 7 := le_exp_of_le_two_pow 7 (by norm_num)
  have hQ := four_hundred_pow_le Q
  rw [hX]
  push_cast
  calc (⌈72 * (D * exp (M / 2) * 400 ^ Q)⌉₊ : ℝ) + 1 ≤ 74 * (D * exp (M / 2) * 400 ^ Q) := by
        linarith
    _ ≤ exp 7 * (exp A * exp (M / 2) * exp (7 * Q)) := by gcongr
    _ = exp (7 + A + M / 2 + 7 * Q) := by simp only [← exp_add]; ring_nf

lemma kmJ0_le_exp (ℓ : ℕ) : (kmJ0 ℓ : ℝ) ≤
    exp (7 + 24 * kmT ℓ + (kmM ℓ : ℝ) / 2 + 7 * kmQ ℓ) := by
  have ht : (0 : ℝ) ≤ kmT ℓ := by positivity
  have hDT : (kmD ℓ : ℝ) ≤ exp (24 * kmT ℓ) := by
    have : (kmD ℓ : ℝ) ≤ (kmT ℓ : ℝ) ^ 24 := by exact_mod_cast kmD_le_T ℓ
    exact this.trans (pow_le_exp_mul ht 24)
  have hD1 : (1 : ℝ) ≤ kmD ℓ := by exact_mod_cast kmD_pos ℓ
  have := J0_aux (kmQ ℓ) hD1 (Nat.cast_nonneg (kmM ℓ)) hDT
  unfold kmJ0 kmKappa0 kmEta
  exact this

lemma kmR_ge_exp (ℓ : ℕ) : exp (-(7 * (kmQ ℓ : ℝ) + 4 * kmM ℓ)) ≤ kmR ℓ := by
  have hM : (0 : ℝ) < kmM ℓ := by exact_mod_cast kmM_pos ℓ
  have hQ := four_hundred_pow_le (kmQ ℓ)
  have h4M : 4 * (kmM ℓ : ℝ) ≤ exp (4 * kmM ℓ) := by linarith [add_one_le_exp (4 * (kmM ℓ : ℝ))]
  unfold kmR
  rw [le_div_iff₀ (by positivity), one_div_pow, neg_add, exp_add]
  have e1 : exp (-(7 * (kmQ ℓ : ℝ))) * (400 : ℝ) ^ kmQ ℓ ≤ 1 := by
    calc exp (-(7 * (kmQ ℓ : ℝ))) * (400 : ℝ) ^ kmQ ℓ ≤
        exp (-(7 * (kmQ ℓ : ℝ))) * exp (7 * kmQ ℓ) := by gcongr
      _ = 1 := by rw [← exp_add]; simp
  have e2 : exp (-(4 * (kmM ℓ : ℝ))) * (4 * kmM ℓ) ≤ 1 := by
    calc exp (-(4 * (kmM ℓ : ℝ))) * (4 * kmM ℓ) ≤
        exp (-(4 * (kmM ℓ : ℝ))) * exp (4 * kmM ℓ) := by gcongr
      _ = 1 := by rw [← exp_add]; simp
  rw [le_div_iff₀ (by positivity)]
  calc exp (-(7 * (kmQ ℓ : ℝ))) * exp (-(4 * (kmM ℓ : ℝ))) * (4 * kmM ℓ) * 400 ^ kmQ ℓ =
      (exp (-(7 * (kmQ ℓ : ℝ))) * 400 ^ kmQ ℓ) *
        (exp (-(4 * (kmM ℓ : ℝ))) * (4 * kmM ℓ)) := by ring
    _ ≤ 1 * 1 := mul_le_mul e1 e2 (by positivity) (by norm_num)
    _ = 1 := by norm_num

lemma kmLam_ge_exp (ℓ : ℕ) : exp (-(23 + 136 * (kmT ℓ : ℝ) + 9 / 2 * kmM ℓ + 14 * kmQ ℓ)) ≤
    kmLam ℓ (kmJ ℓ) (kmJ0 ℓ) := by
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = kmT ℓ := ⟨_, rfl⟩
  have ht : 0 ≤ T := by rw [hTdef]; positivity
  have hJ := kmJ_le_exp ℓ
  have hJ0 := kmJ0_le_exp ℓ
  rw [← hTdef] at hJ hJ0 ⊢
  have hkk : (kmKK ℓ : ℝ) ≤ exp (4 * T) := by
    have : (kmKK ℓ : ℝ) ≤ T ^ 4 := by rw [hTdef]; exact_mod_cast kmKK_le_T ℓ
    exact this.trans (pow_le_exp_mul ht 4)
  have h16 : (65536 : ℝ) ≤ exp 16 := le_exp_of_le_two_pow 16 (by norm_num)
  have hJ4 : (kmJ ℓ : ℝ) ^ 4 ≤ exp (27 * T) ^ 4 := pow_le_pow_left₀ (by positivity) hJ 4
  have hR := kmR_ge_exp ℓ
  have hden : 65536 * (kmJ ℓ : ℝ) ^ 4 * kmKK ℓ * kmJ0 ℓ ≤
      exp 16 * exp (27 * T) ^ 4 * exp (4 * T) *
        exp (7 + 24 * T + (kmM ℓ : ℝ) / 2 + 7 * kmQ ℓ) := by gcongr
  have hden0 : (0 : ℝ) < 65536 * (kmJ ℓ : ℝ) ^ 4 * kmKK ℓ * kmJ0 ℓ := by
    have h1 : (0 : ℝ) < kmJ ℓ := by exact_mod_cast (show 0 < kmJ ℓ by unfold kmJ; omega)
    have h2 : (0 : ℝ) < kmKK ℓ := by exact_mod_cast kmKK_pos ℓ
    have h3 : (0 : ℝ) < kmJ0 ℓ := by exact_mod_cast (show 0 < kmJ0 ℓ by unfold kmJ0; omega)
    positivity
  unfold kmLam
  rw [le_div_iff₀ hden0]
  refine le_trans (mul_le_mul_of_nonneg_left hden (by positivity)) (le_trans (le_of_eq ?_) hR)
  rw [← exp_nat_mul]
  simp only [← exp_add]
  congr 1
  push_cast
  ring

lemma kmLam_ge_T (ℓ : ℕ) : exp (-(5 * (kmT ℓ : ℝ) ^ 22)) ≤ kmLam ℓ (kmJ ℓ) (kmJ0 ℓ) := by
  refine le_trans (exp_le_exp.2 ?_) (kmLam_ge_exp ℓ)
  have hM : (kmM ℓ : ℝ) ≤ (kmT ℓ : ℝ) ^ 22 := by exact_mod_cast kmM_le_T ℓ
  have hQ : (kmQ ℓ : ℝ) ≤ (kmT ℓ : ℝ) ^ 3 := by exact_mod_cast kmQ_le_T ℓ
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = kmT ℓ := ⟨_, rfl⟩
  rw [← hTdef] at hM hQ ⊢
  have hT : 4096 ≤ T := by rw [hTdef]; exact kmT_real_ge ℓ
  have h1 : T ≤ T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h2 : T ^ 3 ≤ T ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h3 : 4096 * T ^ 21 ≤ T ^ 22 := by
    rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < T) 21]
  linarith

/-- **Kelley–Meka, quasipolynomial form.** If `G` has odd order and contains a 3-AP-free set of
density at least `2^(-ℓ)`, then `|G| < exp((4096(ℓ + 1))^48)`. -/
theorem km_card_lt_exp {G : Type*} [AddCommGroup G] [Fintype G] (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < exp (((4096 * (ℓ + 1) : ℕ) : ℝ) ^ 48) := by
  have hG := km_group_bound ℓ hinj A hA hdens
  have hlam := kmLam_ge_T ℓ
  have hJ := kmJ_le_exp ℓ
  have hD : (kmD ℓ : ℝ) ≤ (kmT ℓ : ℝ) ^ 24 := by exact_mod_cast kmD_le_T ℓ
  have hK : (kmIt ℓ : ℝ) ≤ kmT ℓ := by exact_mod_cast kmIt_le_T ℓ
  have hl := ell_le_T ℓ
  have hJ0 : (0 : ℝ) < kmJ ℓ := by exact_mod_cast (show 0 < kmJ ℓ by unfold kmJ; omega)
  have hlam0 : 0 < kmLam ℓ (kmJ ℓ) (kmJ0 ℓ) := lt_of_lt_of_le (exp_pos _) hlam
  change (Fintype.card G : ℝ) < exp ((kmT ℓ : ℝ) ^ 48)
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = kmT ℓ := ⟨_, rfl⟩
  rw [← hTdef] at hlam hJ hD hK hl ⊢
  have hT : 4096 ≤ T := by rw [hTdef]; exact kmT_real_ge ℓ
  set lam := kmLam ℓ (kmJ ℓ) (kmJ0 ℓ)
  set J : ℝ := (kmJ ℓ : ℝ)
  set D := kmD ℓ
  set K := kmIt ℓ
  -- the numerator
  have hnum : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ exp (3 * T) := by
    have e : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 = 2 ^ (2 * ℓ + 4) := by
      rw [div_eq_iff (by positivity), ← pow_mul, pow_add, show 2 * ℓ = ℓ * 2 by ring,
        mul_right_comm, ← mul_pow]
      norm_num
    rw [e]
    refine (two_pow_le_exp _).trans (exp_le_exp.2 ?_)
    push_cast; linarith
  -- the base
  have hbase : exp (-(6 * T ^ 23)) ≤ lam ^ K / (4 * J) / 11 := by
    have h44 : (44 : ℝ) ≤ exp 6 := le_exp_of_le_two_pow 6 (by norm_num)
    have hlK : exp (-(5 * T ^ 22)) ^ K ≤ lam ^ K := pow_le_pow_left₀ (by positivity) hlam K
    rw [← exp_nat_mul] at hlK
    rw [div_div, le_div_iff₀ (by positivity)]
    have hJ44 : 4 * J * 11 ≤ exp 6 * exp (27 * T) := by
      have := mul_le_mul h44 hJ (by positivity) (by positivity); linarith
    calc exp (-(6 * T ^ 23)) * (4 * J * 11) ≤ exp (-(6 * T ^ 23)) * (exp 6 * exp (27 * T)) :=
          mul_le_mul_of_nonneg_left hJ44 (by positivity)
      _ = exp (-(6 * T ^ 23) + 6 + 27 * T) := by simp only [exp_add]; ring
      _ ≤ exp (K * -(5 * T ^ 22)) := by
          refine exp_le_exp.2 ?_
          have h1 : T ≤ T ^ 22 := le_self_pow₀ (by linarith) (by norm_num)
          have h2 : T ^ 22 * 4096 ≤ T ^ 23 := by
            rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < T) 22]
          have h3 : (K : ℝ) * T ^ 22 ≤ T * T ^ 22 :=
            mul_le_mul_of_nonneg_right hK (by positivity)
          have h4 : T * T ^ 22 = T ^ 23 := by ring
          nlinarith
      _ ≤ lam ^ K := hlK
  have hb0 : 0 < lam ^ K / (4 * J) / 11 := by positivity
  have hpow : exp (-(6 * T ^ 23)) ^ (2 * D) ≤ (lam ^ K / (4 * J) / 11) ^ (2 * D) :=
    pow_le_pow_left₀ (by positivity) hbase _
  rw [← exp_nat_mul] at hpow
  calc (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 / (lam ^ K / (4 * J) / 11) ^ (2 * D) :=
        hG
    _ ≤ exp (3 * T) / exp (((2 * D : ℕ) : ℝ) * -(6 * T ^ 23)) := by
        gcongr
    _ = exp (3 * T + 12 * (D : ℝ) * T ^ 23) := by
        rw [← exp_sub]; congr 1; push_cast; ring
    _ ≤ exp (T ^ 48) := by
        refine exp_le_exp.2 ?_
        have h1 : (D : ℝ) * T ^ 23 ≤ T ^ 24 * T ^ 23 :=
          mul_le_mul_of_nonneg_right hD (by positivity)
        have h2 : T ^ 24 * T ^ 23 = T ^ 47 := by ring
        have h3 : T ≤ T ^ 47 := le_self_pow₀ (by linarith) (by norm_num)
        have h4 : T ^ 47 * 4096 ≤ T ^ 48 := by
          rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < T) 47]
        nlinarith

end Erdos142Lean.KelleyMeka
