/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.FullStep
import Erdos142Lean.KelleyMeka.Iteration

/-!
# The Kelley–Meka group bound

Iterating `km_full_step` (`density_iteration`): in a group of odd order, a 3-AP-free set of
density at least `2^(-ℓ)` forces `|G| < 16 · 4^ℓ / ((λ^K/(4J))/11)^(2D)`, where the number of
steps `K = 2000(ℓ + 1)`, the rank budget `D`, `log J` and `log(1/λ)` are polynomial in `ℓ`.
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Bohr Erdos142Lean.Bourgain Real

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The number of steps, `K = 2000(ℓ + 1)`. -/
def kmIt (ℓ : ℕ) : ℕ := 2000 * (ℓ + 1)

/-- The rank budget `D = (K + 1)M`. -/
def kmD (ℓ : ℕ) : ℕ := (kmIt ℓ + 1) * kmM ℓ

/-- The regularity parameter `J = 36000 D 2^ℓ + 1` for the ambient Bohr sets. -/
def kmJ (ℓ : ℕ) : ℕ := 36000 * kmD ℓ * 2 ^ ℓ + 1

/-- The regularity parameter `J₀ = ⌈9D/κ₀⌉ + 1` for the smoothing Bohr sets. -/
noncomputable def kmJ0 (ℓ : ℕ) : ℕ := ⌈9 * (kmD ℓ : ℝ) / kmKappa0 ℓ⌉₊ + 1

lemma kmJ_spec (ℓ : ℕ) : 9 * (kmD ℓ : ℝ) ≤ kmKap ℓ * kmJ ℓ := by
  unfold kmKap kmJ
  push_cast
  have h : (1 / 2 : ℝ) ^ ℓ * 2 ^ ℓ = 1 := by rw [← mul_pow]; norm_num
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ℓ := by positivity
  nlinarith

lemma kmJ0_spec (ℓ : ℕ) : 9 * (kmD ℓ : ℝ) ≤ kmKappa0 ℓ * kmJ0 ℓ := by
  have hk := kmKappa0_pos ℓ
  have h1 := Nat.le_ceil (9 * (kmD ℓ : ℝ) / kmKappa0 ℓ)
  rw [div_le_iff₀ hk] at h1
  unfold kmJ0; push_cast; nlinarith

omit [DecidableEq G] in
lemma bohr_empty (ρ : ℝ) : bohr (∅ : Finset (AddChar G ℂ)) ρ = univ := by
  ext x; simp [mem_bohr]

lemma kmLamW_pos {r : ℝ} (hr : 0 < r) (ℓ J J₀ : ℕ) (hJ : 0 < J) (hJ₀ : 0 < J₀) :
    0 < kmLamW r ℓ J J₀ := by
  have h1 : (0 : ℝ) < kmKK ℓ := by exact_mod_cast (kmKK_pos ℓ)
  have h2 : (0 : ℝ) < J := by exact_mod_cast hJ
  have h3 : (0 : ℝ) < J₀ := by exact_mod_cast hJ₀
  unfold kmLamW; exact div_pos hr (by positivity)

lemma kmLamW_le {r : ℝ} (hr : r ≤ 1) (ℓ J J₀ : ℕ) (hJ : 0 < J) (hJ₀ : 0 < J₀) :
    kmLamW r ℓ J J₀ ≤ 1 := by
  have h1 : (1 : ℝ) ≤ kmKK ℓ := by exact_mod_cast (kmKK_pos ℓ)
  have h2 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have h3 : (1 : ℝ) ≤ J₀ := by exact_mod_cast hJ₀
  have e1 : (1 : ℝ) ≤ (J : ℝ) ^ 4 := one_le_pow₀ h2
  have e2 := one_le_mul_of_one_le_of_one_le e1 h1
  have e3 := one_le_mul_of_one_le_of_one_le e2 h3
  have hP : (0 : ℝ) < 65536 * (J : ℝ) ^ 4 * kmKK ℓ * J₀ := by nlinarith
  unfold kmLamW; rw [div_le_one hP]; nlinarith

lemma kmLam_pos (ℓ J J₀ : ℕ) (hJ : 0 < J) (hJ₀ : 0 < J₀) : 0 < kmLam ℓ J J₀ :=
  kmLamW_pos (kmR_pos ℓ) ℓ J J₀ hJ hJ₀

lemma kmLam_le (ℓ J J₀ : ℕ) (hJ : 0 < J) (hJ₀ : 0 < J₀) : kmLam ℓ J J₀ ≤ 1 :=
  kmLamW_le (kmR_le ℓ) ℓ J J₀ hJ hJ₀

/-- `(1 + 1/2000)^(2000(ℓ+1)) ≥ 2^(ℓ+1)`. -/
lemma km_growth (ℓ : ℕ) : (2 : ℝ) ^ (ℓ + 1) ≤ (1 + 1 / 2000) ^ kmIt ℓ := by
  unfold kmIt
  rw [pow_mul]
  refine pow_le_pow_left₀ (by norm_num) ?_ _
  have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2000) 2000
  calc (2 : ℝ) = 1 + ((2000 : ℕ) : ℝ) * (1 / 2000) := by norm_num
    _ ≤ _ := this

omit [DecidableEq G] in
/-- **The Kelley–Meka group bound** for any supply of local Chang radii
(`ChangSupply ℓ D J₀ r w`, with `w + M r ≤ 2^(-(ℓ+1))/400`). If `G` has odd order and
contains a 3-AP-free set of
density at least `2^(-ℓ)`, then
`|G| < 16 · 4^ℓ / ((λ^K/(4J))/11)^(2D)` with `K = kmIt ℓ`, `D = kmD ℓ`, `J = kmJ ℓ` and
`λ = kmLamW r ℓ J J₀`; all of `K`, `D`, `log J`, `log(1/λ)` are polynomial in `ℓ`. -/
theorem km_group_bound_of (ℓ : ℕ) (hinj : Function.Injective fun x : G => x + x)
    {J₀ : ℕ} (hJ₀ : 0 < J₀) {r w : ℝ} (hsup : ChangSupply (G := G) ℓ (kmD ℓ) J₀ r w)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hw0 : 0 ≤ w) (hw : w + kmM ℓ * r ≤ (1 / 2 : ℝ) ^ (ℓ + 1) / 400)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
      ((kmLamW r ℓ (kmJ ℓ) J₀ ^ kmIt ℓ / (4 * kmJ ℓ)) / 11) ^ (2 * kmD ℓ) := by
  classical
  set a : ℝ := (1 / 2 : ℝ) ^ ℓ with ha
  have ha0 : 0 < a := by positivity
  set J := kmJ ℓ with hJdef
  set D := kmD ℓ with hDdef
  set M := kmM ℓ with hMdef
  set K := kmIt ℓ with hKdef
  have hJ : 0 < J := by rw [hJdef]; unfold kmJ; omega
  set lam := kmLamW r ℓ J J₀ with hlam
  have hlam0 : 0 < lam := kmLamW_pos hr0 ℓ J J₀ hJ hJ₀
  have hlam1 : lam ≤ 1 := kmLamW_le hr1 ℓ J J₀ hJ hJ₀
  let S := Finset (AddChar G ℂ) × ℝ × Finset G
  let dens : S → ℝ := fun x => (x.2.2.card : ℝ) / (bohr x.1 x.2.1).card
  let Inv : ℕ → S → Prop := fun k x => x.1.card ≤ k * M ∧ lam ^ k ≤ x.2.1 ∧ x.2.1 ≤ 1 ∧
    IsRegularRadius x.1 x.2.1 (x.2.1 / (2 * J)) (kmKap ℓ) ∧ x.2.2 ⊆ bohr x.1 x.2.1 ∧
    ThreeAPFree (x.2.2 : Set G) ∧ a ≤ dens x
  let Good : S → Prop := fun x => x.1.card + M ≤ D ∧
    16 / a ^ 2 ≤ (bohr x.1 (x.2.1 / (4 * J))).card
  have hle : ∀ k x, Inv k x → dens x ≤ 1 := by
    rintro k ⟨Γ, ρ, B⟩ ⟨-, hρ, -, -, hB, -, -⟩
    have hρ0 : 0 < ρ := (pow_pos hlam0 k).trans_le hρ
    change (B.card : ℝ) / (bohr Γ ρ).card ≤ 1
    rw [div_le_one (by exact_mod_cast (bohr_nonempty Γ hρ0.le).card_pos)]
    exact_mod_cast Finset.card_le_card hB
  have hG0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h0 : Inv 0 (∅, 1, A) := by
    refine ⟨by simp, by simp, le_rfl, ?_, by simp [bohr_empty], hA, ?_⟩
    · unfold IsRegularRadius; rw [bohr_empty, bohr_empty]
      have : (0 : ℝ) ≤ (univ : Finset G).card := Nat.cast_nonneg _
      exact le_mul_of_one_le_left this (by linarith [kmKap_pos ℓ])
    · change a ≤ (A.card : ℝ) / (bohr ∅ 1).card
      rw [bohr_empty, card_univ, le_div_iff₀ hG0]; exact hdens
  have hstep : ∀ k x, Inv k x → Good x → ∃ y, Inv (k + 1) y ∧
      (1 + 1 / 2000) * dens x ≤ dens y := by
    rintro k ⟨Γ, ρ, B⟩ ⟨hΓ, hρ, hρ1, hreg, hB, hBf, hd⟩ ⟨hΓD, hsize⟩
    have hρ0 : 0 < ρ := (pow_pos hlam0 k).trans_le hρ
    obtain ⟨Γ', ρ', A', hΓ', hρ', hρ'ρ, hreg', hA'B, hA', hd'⟩ := km_full_step_of ℓ hinj Γ hJ
      (kmJ_spec ℓ) hJ₀ hsup hr0 hr1 hw0 hw hΓD hρ0 hρ1 hreg B hBf hB hd hsize
    refine ⟨(Γ', ρ', A'), ⟨?_, ?_, hρ'ρ.trans hρ1, hreg', hA'B, hA', ?_⟩, hd'⟩
    · change Γ'.card ≤ (k + 1) * M
      have hΓ0 : Γ.card ≤ k * M := hΓ
      rw [Nat.succ_mul]; omega
    · change lam ^ (k + 1) ≤ ρ'
      rw [pow_succ]
      calc lam ^ k * lam ≤ ρ * lam := mul_le_mul_of_nonneg_right hρ hlam0.le
        _ = lam * ρ := mul_comm _ _
        _ ≤ ρ' := hρ'
    · have : a ≤ dens (Γ, ρ, B) := hd
      have h2 : dens (Γ, ρ, B) ≤ (1 + 1 / 2000) * dens (Γ, ρ, B) := by
        have : 0 ≤ dens (Γ, ρ, B) := by positivity
        linarith
      linarith
  obtain ⟨k, ⟨Γ, ρ, B⟩, hInv, hGood, hk⟩ := density_iteration Inv dens Good
    (by norm_num : (0 : ℝ) < 1 / 2000) ha0 hle (∅, 1, A) h0 h0.2.2.2.2.2.2 hstep
  have hd1 := hle k _ hInv
  obtain ⟨hΓ, hρ, hρ1, -, -, -, -⟩ := hInv
  change (Γ.card ≤ k * M) at hΓ
  change lam ^ k ≤ ρ at hρ
  change ρ ≤ 1 at hρ1
  have hρ0 : 0 < ρ := (pow_pos hlam0 k).trans_le hρ
  have hkK : k < K := by
    by_contra hcon
    push Not at hcon
    have e1 : (1 + 1 / 2000 : ℝ) ^ K ≤ (1 + 1 / 2000) ^ k := pow_le_pow_right₀ (by norm_num) hcon
    have e2 := km_growth ℓ
    have e3 : a * 2 ^ (ℓ + 1) = 2 := by
      rw [ha, pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    have e4 : a * 2 ^ (ℓ + 1) ≤ a * (1 + 1 / 2000) ^ k :=
      mul_le_mul_of_nonneg_left (e2.trans e1) ha0.le
    have : (1 + 1 / 2000 : ℝ) ^ k * a ≤ 1 := hk.trans hd1
    linarith
  have hΓD : Γ.card + M ≤ D := by
    have : k * M ≤ K * M := Nat.mul_le_mul_right _ hkK.le
    rw [hDdef]; unfold kmD; rw [← hKdef, ← hMdef, Nat.succ_mul]; omega
  have hsmall : ((bohr Γ (ρ / (4 * J))).card : ℝ) < 16 / a ^ 2 := by
    by_contra hcon
    exact hGood ⟨hΓD, not_lt.1 hcon⟩
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hs0 : 0 < ρ / (4 * J) := by positivity
  have hs1 : ρ / (4 * J) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hcb := card_bohr_ge Γ hs0 hs1
  have hb0 : 0 < lam ^ K / (4 * J) / 11 := by positivity
  have hbs : lam ^ K / (4 * J) / 11 ≤ ρ / (4 * J) / 11 := by
    have : lam ^ K ≤ lam ^ k := pow_le_pow_of_le_one hlam0.le hlam1 hkK.le
    gcongr; linarith
  have hb1 : lam ^ K / (4 * J) / 11 ≤ 1 := by
    have : ρ / (4 * J) / 11 ≤ 1 := by
      rw [div_le_one (by norm_num)]; linarith
    linarith
  have hpow : (lam ^ K / (4 * J) / 11) ^ (2 * D) ≤ (ρ / (4 * J) / 11) ^ (2 * Γ.card) :=
    (pow_le_pow_of_le_one hb0.le hb1 (by omega)).trans (pow_le_pow_left₀ hb0.le hbs _)
  rw [lt_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hpow hG0.le
  rw [mul_comm] at hcb
  linarith only [this, hcb, hsmall]

omit [DecidableEq G] in
/-- **The Kelley–Meka group bound.** If `G` has odd order and contains a 3-AP-free set of
density at least `2^(-ℓ)`, then
`|G| < 16 · 4^ℓ / ((λ^K/(4J))/11)^(2D)` with `K = kmIt ℓ`, `D = kmD ℓ`, `J = kmJ ℓ` and
`λ = kmLam ℓ J (kmJ0 ℓ)`; all of `K`, `D`, `log J`, `log(1/λ)` are polynomial in `ℓ`. -/
theorem km_group_bound (ℓ : ℕ) (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
      ((kmLam ℓ (kmJ ℓ) (kmJ0 ℓ) ^ kmIt ℓ / (4 * kmJ ℓ)) / 11) ^ (2 * kmD ℓ) :=
  km_group_bound_of ℓ hinj (Nat.succ_pos _) (changSupply_of_regular ℓ (Nat.succ_pos _)
    (kmJ0_spec ℓ)) (kmR_pos ℓ) (kmR_le ℓ) (kmWidth0_nonneg ℓ) (km_width_le ℓ) A hA hdens

/-- `J₁ = 36D + 1`: regularity at the large scale `ρ₀` with constant `1/4`. -/
def kmJ1 (ℓ : ℕ) : ℕ := 36 * kmD ℓ + 1

/-- `J₂ = ⌈9D/κ₂⌉ + 1`: regularity at the small scale `ρ₂` with constant `κ₂ = 400^(-Q)/16`. -/
noncomputable def kmJ2 (ℓ : ℕ) : ℕ := ⌈9 * (kmD ℓ : ℝ) / kmKappa2 ℓ⌉₊ + 1

/-- `J₀ = 4 J₁ M J₂` for the polynomial-width local Chang lemma. -/
noncomputable def kmJ0P (ℓ : ℕ) : ℕ := 4 * kmJ1 ℓ * kmM ℓ * kmJ2 ℓ

lemma kmJ1_spec (ℓ : ℕ) : 9 * (kmD ℓ : ℝ) ≤ 1 / 4 * kmJ1 ℓ := by
  unfold kmJ1; push_cast; linarith

lemma kmKappa2_pos (ℓ : ℕ) : 0 < kmKappa2 ℓ := by unfold kmKappa2; positivity

lemma kmJ2_spec (ℓ : ℕ) : 9 * (kmD ℓ : ℝ) ≤ kmKappa2 ℓ * kmJ2 ℓ := by
  have hk := kmKappa2_pos ℓ
  have h1 := Nat.le_ceil (9 * (kmD ℓ : ℝ) / kmKappa2 ℓ)
  rw [div_le_iff₀ hk] at h1
  unfold kmJ2; push_cast; nlinarith

lemma kmJ0P_pos (ℓ : ℕ) : 0 < kmJ0P ℓ := by
  unfold kmJ0P kmJ1 kmJ2; have := kmM_pos ℓ; positivity

omit [DecidableEq G] in
/-- **The Kelley–Meka group bound with polynomial-width local Chang.** As `km_group_bound`,
with `λ = kmLam ℓ J (kmJ0P ℓ)`, where `log (kmJ0P ℓ) = O(Q + log D)` instead of `O(M)`. -/
theorem km_group_bound_poly (ℓ : ℕ) (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
      ((kmLam ℓ (kmJ ℓ) (kmJ0P ℓ) ^ kmIt ℓ / (4 * kmJ ℓ)) / 11) ^ (2 * kmD ℓ) :=
  km_group_bound_of ℓ hinj (kmJ0P_pos ℓ) (changSupply_poly ℓ (kmKappa2_le ℓ) (kmR_pos ℓ).le
    (Nat.succ_pos _) (kmJ1_spec ℓ) (Nat.succ_pos _) (kmJ2_spec ℓ) le_rfl) (kmR_pos ℓ) (kmR_le ℓ)
    (by have := kmKappa2_pos ℓ; positivity) (four_kmKappa2 ℓ ▸ km_width_le ℓ) A hA hdens

end Erdos142Lean.KelleyMeka
