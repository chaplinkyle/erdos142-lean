/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Exp3

/-!
# Kelley–Meka in groups of odd exponent `m` (e.g. `𝔽_pⁿ`, `p` an odd prime)

This file generalizes `Erdos142Lean.KelleyMeka.Exp3` from exponent `3` to any odd exponent `m`.
If `m • x = 0` for all `x ∈ G` then every character takes values in the `m`-th roots of unity, so
a Bohr set of rank `d` contains the subgroup `⋂ ker γ`, of index at most `m^d`, whatever its
radius, and doubling is injective because `m` is odd. The iteration of `km_group_bound_of6` then
gives `|G| < 16 · 4^ℓ · m^D` with `D = kmD7 ℓ ≲ (ℓ+1)⁵`, i.e. `log |G| ≲ (ℓ+1)⁵ log m`.

For `G = 𝔽_pⁿ` this reads: a 3AP-free set of density `2^(-ℓ)` forces `n < 5·10¹⁹ (ℓ+1)⁵`, i.e.
density `≤ exp(-c n^(1/5))`. This is the shape of R. Raghavan, *Improved Bounds for
3-Progressions*, arXiv:2603.27045, Theorem 1.5 (stated there with `N = qⁿ` and an absolute
constant; the bound here carries an explicit factor `log p`, so in terms of `N` it reads
`exp(-c (log N / log p)^(1/5))`). Much stronger bounds over `𝔽_pⁿ` are known from the
polynomial method (Ellenberg–Gijswijt); this is the Kelley–Meka iteration without radius loss,
not a new bound.

## Main results

* `Erdos142Lean.KelleyMeka.double_injective_of_odd_exponent`
* `Erdos142Lean.KelleyMeka.card_le_pow_mul_card_bohr`
* `Erdos142Lean.KelleyMeka.km_group_bound_of_bohr_pow`: the iteration with an abstract
  "Bohr sets have index at most `m^rank`" hypothesis.
* `Erdos142Lean.KelleyMeka.km_card_lt_exp_5_oddExp`: `|G| < exp(5·10¹⁹ (ℓ+1)⁵ log m)`.
* `Erdos142Lean.KelleyMeka.km_card_lt_exp_5_exp3'`: the exponent-`3` theorem recovered as a
  special case.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Bohr Erdos142Lean.Bourgain Real

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **The Kelley–Meka group bound, abstract Bohr-index form.** If doubling is injective and every
Bohr set of rank `d` (any radius) has size at least `|G| / m^d`, then a 3AP-free set of density
`2^(-ℓ)` forces `|G| < 16 · 4^ℓ · m^D` with `D = kmD7 ℓ`. -/
theorem km_group_bound_of_bohr_pow (ℓ : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hinj : Function.Injective fun x : G => x + x)
    (hbohr : ∀ (Γ : Finset (AddChar G ℂ)) (s : ℝ), 0 ≤ s →
      (Fintype.card G : ℝ) ≤ (m : ℝ) ^ Γ.card * (bohr Γ s).card)
    {J₀ : ℕ} (hJ₀ : 0 < J₀) {r w : ℝ} (hsup : ChangSupply7 (G := G) ℓ (kmD7 ℓ) J₀ r w)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hw0 : 0 ≤ w) (hw : w + kmM7 ℓ * r ≤ 1 / 800)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 * (m : ℝ) ^ kmD7 ℓ := by
  classical
  set a : ℝ := (1 / 2 : ℝ) ^ ℓ with ha
  have ha0 : 0 < a := by positivity
  set J := kmJ6 ℓ with hJdef
  set D := kmD7 ℓ with hDdef
  set M := kmM7 ℓ with hMdef
  set K := kmIt ℓ with hKdef
  have hJ : 0 < J := by rw [hJdef]; unfold kmJ6 kmJh6; omega
  set lam := kmLamW7 r ℓ J J₀ with hlam
  have hlam0 : 0 < lam := kmLamW7_pos hr0 ℓ J J₀ hJ hJ₀
  have hlam1 : lam ≤ 1 := kmLamW7_le hr1 ℓ J J₀ hJ hJ₀
  let S := Finset (AddChar G ℂ) × ℝ × Finset G
  let dens : S → ℝ := fun x => (x.2.2.card : ℝ) / (bohr x.1 x.2.1).card
  let Inv : ℕ → S → Prop := fun k x => x.1.card ≤ k * M ∧ lam ^ k ≤ x.2.1 ∧ x.2.1 ≤ 1 ∧
    IsRegularRadius x.1 x.2.1 (x.2.1 / (2 * J)) kmKap6 ∧ x.2.2 ⊆ bohr x.1 x.2.1 ∧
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
      exact le_mul_of_one_le_left this (by unfold kmKap6; norm_num)
    · change a ≤ (A.card : ℝ) / (bohr ∅ 1).card
      rw [bohr_empty, card_univ, le_div_iff₀ hG0]; exact hdens
  have hstep : ∀ k x, Inv k x → Good x → ∃ y, Inv (k + 1) y ∧
      (1 + 1 / 2000) * dens x ≤ dens y := by
    rintro k ⟨Γ, ρ, B⟩ ⟨hΓ, hρ, hρ1, hreg, hB, hBf, hd⟩ ⟨hΓD, hsize⟩
    have hρ0 : 0 < ρ := (pow_pos hlam0 k).trans_le hρ
    obtain ⟨Γ', ρ', A', hΓ', hρ', hρ'ρ, hreg', hA'B, hA', hd'⟩ := km_full_step_of6 ℓ hinj Γ
      (kmJh6_pos ℓ) rfl (kmJh6_spec ℓ) hJ₀ hsup hr0 hr1 hw0 hw hΓD hρ0 hρ1 hreg B hBf hB hd hsize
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
    rw [hDdef]; unfold kmD7; rw [← hKdef, ← hMdef, Nat.succ_mul]; omega
  have hsmall : ((bohr Γ (ρ / (4 * J))).card : ℝ) < 16 / a ^ 2 := by
    by_contra hcon
    exact hGood ⟨hΓD, not_lt.1 hcon⟩
  have hcb := hbohr Γ (ρ / (4 * J)) (by positivity)
  have h3D : (m : ℝ) ^ Γ.card ≤ (m : ℝ) ^ D := pow_le_pow_right₀ (by exact_mod_cast hm) (by omega)
  have hb0 : (0 : ℝ) ≤ (bohr Γ (ρ / (4 * J))).card := Nat.cast_nonneg _
  calc (Fintype.card G : ℝ) ≤ (m : ℝ) ^ Γ.card * (bohr Γ (ρ / (4 * J))).card := hcb
    _ ≤ (m : ℝ) ^ D * (bohr Γ (ρ / (4 * J))).card := mul_le_mul_of_nonneg_right h3D hb0
    _ < (m : ℝ) ^ D * (16 / a ^ 2) := mul_lt_mul_of_pos_left hsmall (by positivity)
    _ = 16 / a ^ 2 * (m : ℝ) ^ D := mul_comm _ _

omit [Fintype G] in
/-- In a group of odd exponent, doubling is injective. -/
lemma double_injective_of_odd_exponent {m : ℕ} (hm : Odd m) (hG : ∀ x : G, m • x = 0) :
    Function.Injective fun x : G => x + x := by
  obtain ⟨k, rfl⟩ := hm
  have key : ∀ z : G, z = -(k • (z + z)) := by
    intro z
    rw [eq_neg_iff_add_eq_zero, ← two_nsmul, smul_smul, ← succ_nsmul', mul_comm, ← hG z]
  intro x y h
  rw [key x, key y]
  exact congrArg _ (congrArg _ h)

/-- **Bohr sets in exponent `m` contain a subgroup of index at most `m^rank`.** -/
lemma card_le_pow_mul_card_bohr {m : ℕ} (hm : 0 < m) (hG : ∀ x : G, m • x = 0)
    (Γ : Finset (AddChar G ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    (Fintype.card G : ℝ) ≤ (m : ℝ) ^ Γ.card * (bohr Γ s).card := by
  classical
  set R : Finset ℂ := Polynomial.nthRootsFinset m (1 : ℂ)
  have hR : R.card ≤ m := by
    simp only [R]; rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots m 1)
  let f : G → (Γ → ℂ) := fun x γ => γ.1 x
  let t : Finset (Γ → ℂ) := Fintype.piFinset fun _ => R
  have hf : ∀ x ∈ (univ : Finset G), f x ∈ t := by
    intro x _
    rw [Fintype.mem_piFinset]
    intro γ
    rw [Polynomial.mem_nthRootsFinset hm]
    have : γ.1 (m • x) = 1 := by rw [hG]; exact AddChar.map_zero_eq_one _
    rw [AddChar.map_nsmul_eq_pow] at this
    exact this
  have hfib : ∀ b ∈ t, #{a ∈ (univ : Finset G) | f a = b} ≤ (bohr Γ s).card := by
    intro b _
    by_cases hne : (({a ∈ (univ : Finset G) | f a = b}) : Finset G).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      rw [mem_filter] at hx0
      refine card_le_card_of_injOn (fun y => y - x0) ?_ ?_
      · intro y hy
        rw [mem_coe, mem_filter] at hy
        rw [mem_coe, mem_bohr]
        intro γ hγ
        have hy' := congrFun (hy.2.trans hx0.2.symm) ⟨γ, hγ⟩
        simp only [f] at hy'
        have : γ (y - x0) = 1 := by
          rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, hy',
            mul_inv_cancel₀]
          intro h0
          have h1 : γ x0 * γ (-x0) = 1 := by
            rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
          rw [h0, zero_mul] at h1; exact zero_ne_one h1
        rw [this, sub_self, norm_zero]; exact hs
      · intro y _ z _ h; simpa using h
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  have key := card_le_mul_card_image_of_maps_to hf _ hfib
  have ht : t.card ≤ m ^ Γ.card := by
    simp only [t, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe]
    exact Nat.pow_le_pow_left hR _
  have : Fintype.card G ≤ m ^ Γ.card * (bohr Γ s).card := by
    rw [← card_univ]; calc _ ≤ _ := key
      _ ≤ (bohr Γ s).card * m ^ Γ.card := Nat.mul_le_mul_left _ ht
      _ = _ := Nat.mul_comm _ _
  exact_mod_cast this

/-- **The Kelley–Meka group bound in odd exponent `m`**: `|G| < 16 · 4^ℓ · m^D`. -/
theorem km_group_bound_oddExp (ℓ : ℕ) {m : ℕ} (hm : Odd m) (hG : ∀ x : G, m • x = 0)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 * (m : ℝ) ^ kmD7 ℓ := by
  classical
  exact km_group_bound_of_bohr_pow ℓ hm.pos (double_injective_of_odd_exponent hm hG)
    (fun Γ _ hs => card_le_pow_mul_card_bohr hm.pos hG Γ hs) (kmJ0P6_pos ℓ)
    (changSupply_poly7 ℓ (by norm_num)
    (kmR6_pos ℓ).le (Nat.succ_pos _) (kmJ17_spec ℓ) (Nat.succ_pos _) (kmJ26_spec ℓ) le_rfl)
    (kmR6_pos ℓ) (kmR6_le ℓ) (by norm_num) (km_width6_le ℓ) A hA hdens

/-- The exponent bookkeeping: `2(ℓ+2) + kmD7 ℓ ≤ 5·10¹⁹ (ℓ+1)⁵`. -/
lemma two_mul_add_kmD7_le (ℓ : ℕ) : 2 * (ℓ + 2) + kmD7 ℓ ≤ 5 * 10 ^ 19 * (ℓ + 1) ^ 5 := by
  have hD := kmD7_le_u5 ℓ
  have hu := one_le_u ℓ
  have hu1 : ((ℓ : ℝ) + 1) ≤ ((ℓ : ℝ) + 1) ^ 5 := by
    calc ((ℓ : ℝ) + 1) = ((ℓ : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hu (by norm_num)
  have : ((2 * (ℓ + 2) + kmD7 ℓ : ℕ) : ℝ) ≤ ((5 * 10 ^ 19 * (ℓ + 1) ^ 5 : ℕ) : ℝ) := by
    push_cast; nlinarith
  exact_mod_cast this

/-- **Kelley–Meka in odd exponent `m ≥ 3`, exponent `5`, power form.** If `m • x = 0` in `G` and
`A ⊆ G` is 3AP-free with `2^(-ℓ) |G| ≤ |A|`, then `|G| < m ^ (5·10¹⁹ (ℓ+1)⁵)`. -/
theorem km_card_lt_pow_5_oddExp (ℓ : ℕ) {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m)
    (hG : ∀ x : G, m • x = 0) (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    Fintype.card G < m ^ (5 * 10 ^ 19 * (ℓ + 1) ^ 5) := by
  have hG' := km_group_bound_oddExp ℓ hm hG A hA hdens
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have e : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 = 4 ^ (ℓ + 2) := by
    rw [← pow_mul, one_div_pow, div_div_eq_mul_div, div_one, pow_add, pow_mul]; norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 ℓ]; ring
  have h4 : (4 : ℝ) ^ (ℓ + 2) ≤ (m : ℝ) ^ (2 * (ℓ + 2)) := by
    rw [pow_mul]
    have : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      nlinarith
    exact pow_le_pow_left₀ (by norm_num) this _
  have hlt : (Fintype.card G : ℝ) < (m : ℝ) ^ (5 * 10 ^ 19 * (ℓ + 1) ^ 5) := by
    calc (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 * (m : ℝ) ^ kmD7 ℓ := hG'
      _ ≤ (m : ℝ) ^ (2 * (ℓ + 2)) * (m : ℝ) ^ kmD7 ℓ := by
        rw [e]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (m : ℝ) ^ (2 * (ℓ + 2) + kmD7 ℓ) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hm1 (two_mul_add_kmD7_le ℓ)
  exact_mod_cast hlt

/-- **Kelley–Meka in odd exponent `m ≥ 3`, exponent `5`, exponential form**:
`|G| < exp(5·10¹⁹ (ℓ+1)⁵ log m)`. -/
theorem km_card_lt_exp_5_oddExp (ℓ : ℕ) {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m)
    (hG : ∀ x : G, m • x = 0) (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < exp (5 * 10 ^ 19 * ((ℓ : ℝ) + 1) ^ 5 * log m) := by
  have h := km_card_lt_pow_5_oddExp ℓ hm hm3 hG A hA hdens
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have : (Fintype.card G : ℝ) < (m : ℝ) ^ (5 * 10 ^ 19 * (ℓ + 1) ^ 5) := by exact_mod_cast h
  rw [← exp_log hm0, ← exp_nat_mul] at this
  convert this using 2
  push_cast; ring

/-- The exponent-`3` group bound `km_group_bound_exp3` as the case `m = 3`. -/
theorem km_group_bound_exp3' (ℓ : ℕ) (h3 : ∀ x : G, x + x + x = 0)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 * (3 : ℝ) ^ kmD7 ℓ := by
  have := km_group_bound_oddExp ℓ (m := 3) (by decide)
    (fun x => by rw [succ_nsmul, two_nsmul]; exact h3 x) A hA hdens
  exact_mod_cast this

end Erdos142Lean.KelleyMeka
