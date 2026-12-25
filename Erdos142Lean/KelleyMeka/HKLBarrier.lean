/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Hosseini–Kelley–Lovett 2-fold almost-periodicity codimension barrier

Formalizes the `k = 2` case of Hosseini–Kelley–Lovett (`arXiv:2612.03344v1`, Theorem 4,
`thm:obstruction`): an unconditional `Ω_ε((log₂(1/α))²)` codimension lower bound for
black-box 2-fold almost-periodicity in `𝔽₂ⁿ`.

## Construction and proof outline
For odd `m = 2r + 1`, let `B = {x ∈ 𝔽₂ᵐ : |x| ≤ r}` (`halfCube r`) and
`A = Bᵗ ⊆ 𝔽₂^(t × m)` (`blockSet t r`), which has density `α = 2⁻ᵗ`.
1. Complementation `x ↦ x + 1` shows `|B| = 2^(2r)` and `𝔼_{x ∈ B}[(-1)^(xᵢ + xⱼ)] = 0`
   for `i ≠ j`.
2. Single-coordinate flip shows `𝔼_{x ∈ B}[(-1)^(xᵢ)] = 2^(-2r) * C(2r, r) =: b(r)`
   (`coordBias r`). Elementary Wallis monotonicity (no Stirling) gives
   `1 / (2m) ≤ b(r)² ≤ 1 / m`.
3. Under `φ_A^{*2}`, `S(z) = ∑_u (-1)^(z_u) = n - 2|z|` satisfies `𝔼[S] = n b²` and
   `Var(S) ≤ n`, so the Boolean test `f(z) = 1_{S(z) ≥ n b² / 2}` (`hklTest t r`) satisfies
   `⟨f, φ_A^{*2}⟩ ≥ 1 - 4 / (n b⁴)` by Chebyshev.
4. Under `φ_A^{*2} * φ_{a + V}` for any affine subspace `a + V`, the character sum over `V`
   picks out pairs `u ≠ v` with `e_u + e_v ∈ V⊥`. For each fixed `u`, the functionals
   `{e_u + e_v : v ≠ u}` are linearly independent over `𝔽₂`, so at most `codim V` of them
   lie in `V⊥`. Hence `𝔼[S²] ≤ n + n b⁴ codim V`, and Markov yields
   `⟨f, φ_A^{*2} * φ_{a + V}⟩ ≤ 4 / (n b⁴) + 4 codim V / n`.
5. Choosing `t = ⌈8 / (ε m b⁴)⌉` (`n = m t`) gives `⟨f, φ_A^{*2}⟩ ≥ 1 - ε/2`,
   `⟨f, φ_A^{*2} * φ_{a + V}⟩ ≤ ε` whenever `codim V ≤ ε n / 8`, and the explicit
   quadratic barrier `ε n / 8 ≥ (ε² / 264) t² = Ω_ε((log₂(1/α))²)` with `t ≥ 8 m / ε`.
-/

noncomputable section

namespace Erdos142Lean.KelleyMeka.HKLBarrier

open Finset

/-! ### 1. Sign character and Hamming weight on `𝔽₂^ι` -/

/-- The additive sign character `b ↦ (-1)^b` on `ZMod 2`. -/
def signBit (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

@[simp] lemma signBit_zero : signBit 0 = 1 := rfl

@[simp] lemma signBit_one : signBit 1 = -1 := by
  simp [signBit]

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma signBit_add (a b : ZMod 2) : signBit (a + b) = signBit a * signBit b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · norm_num [signBit]
  · norm_num [signBit]
  · norm_num [signBit]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11]; norm_num [signBit]

lemma signBit_sq (a : ZMod 2) : (signBit a) ^ 2 = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num [signBit]

lemma abs_signBit (a : ZMod 2) : |signBit a| = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num [signBit]

lemma signBit_add_one (a : ZMod 2) : signBit (a + 1) = -signBit a := by
  rw [signBit_add, signBit_one]; ring

/-- Hamming weight of a binary vector `x : ι → ZMod 2`. -/
def hammingWeight {ι : Type*} [Fintype ι] (x : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

/-- Signed coordinate sum `S(x) = ∑_i (-1)^(x_i)`. -/
def signedSum {ι : Type*} [Fintype ι] (x : ι → ZMod 2) : ℝ :=
  ∑ i : ι, signBit (x i)

/-- Exact identity `S(x) = |ι| - 2 |x|`. -/
theorem signedSum_eq_card_sub_two_mul_hammingWeight {ι : Type*} [Fintype ι]
    (x : ι → ZMod 2) :
    signedSum x = (Fintype.card ι : ℝ) - 2 * (hammingWeight x : ℝ) := by
  unfold signedSum hammingWeight
  have hpoint : ∀ i : ι, signBit (x i) = (1 : ℝ) - 2 * (if x i ≠ 0 then (1 : ℝ) else 0) := by
    intro i
    by_cases hi : x i = 0
    · simp [signBit, hi]
    · simp [signBit, hi]; ring
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, Finset.sum_boole]

/-! ### 2. Half-cube block `B` and complementation / flip involutions -/

/-- The Hamming half-cube `B = {x ∈ 𝔽₂^(2r+1) : |x| ≤ r}`. -/
def halfCube (r : ℕ) : Finset (Fin (2 * r + 1) → ZMod 2) :=
  Finset.univ.filter fun x => hammingWeight x ≤ r

/-- Bitwise complement `x ↦ x + 1` in `𝔽₂^ι`. -/
def complVec {ι : Type*} (x : ι → ZMod 2) : ι → ZMod 2 :=
  fun i => x i + 1

lemma complVec_involutive {ι : Type*} : Function.Involutive (complVec (ι := ι)) := by
  intro x
  funext i
  simp only [complVec, add_assoc]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h2, add_zero]

lemma hammingWeight_complVec_add {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    hammingWeight (complVec x) + hammingWeight x = Fintype.card ι := by
  classical
  unfold hammingWeight complVec
  have hdisj : Disjoint (Finset.univ.filter fun i : ι => x i + 1 ≠ 0)
      (Finset.univ.filter fun i : ι => x i ≠ 0) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rcases zmod2_eq_zero_or_one (x i) with h | h
    · exact h2 h
    · rw [h] at h1; exact h1 (by decide)
  have hunion : (Finset.univ.filter fun i : ι => x i + 1 ≠ 0) ∪
      (Finset.univ.filter fun i : ι => x i ≠ 0) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases zmod2_eq_zero_or_one (x i) with h | h
    · left; rw [h]; decide
    · right; rw [h]; decide
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

lemma complVec_mem_halfCube_iff {r : ℕ} (x : Fin (2 * r + 1) → ZMod 2) :
    complVec x ∈ halfCube r ↔ x ∉ halfCube r := by
  simp only [halfCube, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have h := hammingWeight_complVec_add x
  rw [Fintype.card_fin] at h
  omega

/-- The half-cube `B ⊆ 𝔽₂^(2r+1)` has exact cardinality `2^(2r)`. -/
theorem card_halfCube (r : ℕ) : (halfCube r).card = 2 ^ (2 * r) := by
  have hbij : (halfCube r).card = (halfCube r)ᶜ.card := by
    refine Finset.card_bij (fun x _ => complVec x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_compl, ← complVec_mem_halfCube_iff, complVec_involutive]
      exact hx
    · intro x _ y _ hxy
      exact complVec_involutive.injective hxy
    · intro y hy
      refine ⟨complVec y, ?_, complVec_involutive y⟩
      rw [complVec_mem_halfCube_iff]
      exact Finset.mem_compl.mp hy
  have htot : (halfCube r).card + (halfCube r)ᶜ.card = 2 ^ (2 * r + 1) := by
    rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have h2 : 2 * (halfCube r).card = 2 * 2 ^ (2 * r) := by
    rw [two_mul, hbij] at *
    have hp : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by ring
    omega
  omega

lemma halfCube_nonempty (r : ℕ) : (halfCube r).Nonempty := by
  rw [← Finset.card_pos, card_halfCube]
  positivity

/-- Flipping coordinate `i` in `𝔽₂^ι`. -/
def flipCoord {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → ZMod 2) : ι → ZMod 2 :=
  Function.update x i (x i + 1)

lemma flipCoord_involutive {ι : Type*} [DecidableEq ι] (i : ι) :
    Function.Involutive (flipCoord i) := by
  intro x
  funext j
  by_cases hij : j = i
  · subst hij
    simp only [flipCoord, Function.update_self, add_assoc]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2, add_zero]
  · simp [flipCoord, hij]

/-- Pairwise correlation vanishes on `halfCube r`: for `i ≠ j`, `∑_{x ∈ B} (-1)^(x_i + x_j) = 0`. -/
theorem sum_halfCube_signBit_add_eq_zero {r : ℕ} {i j : Fin (2 * r + 1)} (hij : i ≠ j) :
    ∑ x ∈ halfCube r, signBit (x i + x j) = 0 := by
  have hcompl : ∑ x ∈ halfCube r, signBit (x i + x j) =
      ∑ x ∈ (halfCube r)ᶜ, signBit (x i + x j) := by
    refine Finset.sum_bij (fun x _ => complVec x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_compl, ← complVec_mem_halfCube_iff, complVec_involutive]
      exact hx
    · intro x _ y _ hxy
      exact complVec_involutive.injective hxy
    · intro y hy
      refine ⟨complVec y, ?_, complVec_involutive y⟩
      rw [complVec_mem_halfCube_iff]
      exact Finset.mem_compl.mp hy
    · intro x _
      simp only [complVec, signBit_add, signBit_one]
      ring
  have hall : ∑ x : Fin (2 * r + 1) → ZMod 2, signBit (x i + x j) = 0 := by
    have hneg : ∑ x : Fin (2 * r + 1) → ZMod 2, signBit (x i + x j) =
        ∑ x : Fin (2 * r + 1) → ZMod 2, (-signBit (x i + x j)) := by
      refine Fintype.sum_equiv (flipCoord_involutive i).toPerm _ _ fun x => ?_
      change signBit (x i + x j) = -signBit (flipCoord i x i + flipCoord i x j)
      simp only [flipCoord, Function.update_self, Function.update_of_ne hij.symm,
        signBit_add, signBit_one]
      ring
    rw [Finset.sum_neg_distrib] at hneg
    linarith
  have hsplit : ∑ x ∈ halfCube r, signBit (x i + x j) +
      ∑ x ∈ (halfCube r)ᶜ, signBit (x i + x j) =
      ∑ x : Fin (2 * r + 1) → ZMod 2, signBit (x i + x j) :=
    Finset.sum_add_sum_compl (halfCube r) _
  linarith

/-! ### 3. Single-coordinate bias `b(r)` and elementary Wallis bounds -/

/-- Single-coordinate bias `b(r) = 2^(-2r) * C(2r, r)` of `halfCube r`. -/
def coordBias (r : ℕ) : ℝ :=
  (Nat.choose (2 * r) r : ℝ) / (2 : ℝ) ^ (2 * r)

lemma hammingWeight_flipCoord_of_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (x : ι → ZMod 2) (hxi : x i = 0) :
    hammingWeight (flipCoord i x) = hammingWeight x + 1 := by
  unfold hammingWeight
  have hset : (Finset.univ.filter fun j => flipCoord i x j ≠ 0) =
      insert i (Finset.univ.filter fun j => x j ≠ 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hij : j = i
    · subst hij
      simp only [flipCoord, Function.update_self, hxi, zero_add, true_or, iff_true]
      decide
    · simp [flipCoord, hij]
  rw [hset, Finset.card_insert_of_notMem]
  simp [hxi]

lemma hammingWeight_flipCoord_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (x : ι → ZMod 2) (hxi : x i ≠ 0) :
    hammingWeight (flipCoord i x) + 1 = hammingWeight x := by
  have h1 : flipCoord i x i = 0 := by
    simp only [flipCoord, Function.update_self]
    rcases zmod2_eq_zero_or_one (x i) with h | h
    · exact absurd h hxi
    · rw [h]; decide
  have h2 := hammingWeight_flipCoord_of_zero i (flipCoord i x) h1
  rw [flipCoord_involutive i x] at h2
  omega

/-- Exact single-coordinate sum on `halfCube r`: `∑_{x ∈ B} (-1)^(x_i) = C(2r, r)`. -/
theorem sum_halfCube_signBit_eq_choose (r : ℕ) (i : Fin (2 * r + 1)) :
    ∑ x ∈ halfCube r, signBit (x i) = (Nat.choose (2 * r) r : ℝ) := by
  set S_flip := (halfCube r).filter fun x => flipCoord i x ∈ halfCube r
  set S_bdry := (halfCube r).filter fun x => flipCoord i x ∉ halfCube r
  have hpart : ∑ x ∈ halfCube r, signBit (x i) =
      ∑ x ∈ S_flip, signBit (x i) + ∑ x ∈ S_bdry, signBit (x i) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not (halfCube r) (fun x => flipCoord i x ∈ halfCube r) _
  have hflip_zero : ∑ x ∈ S_flip, signBit (x i) = 0 := by
    have hneg : ∑ x ∈ S_flip, signBit (x i) = ∑ x ∈ S_flip, (-signBit (x i)) := by
      refine Finset.sum_bij (fun x _ => flipCoord i x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [S_flip, Finset.mem_filter] at hx ⊢
        exact ⟨hx.2, by rw [flipCoord_involutive]; exact hx.1⟩
      · intro x _ y _ hxy
        exact (flipCoord_involutive i).injective hxy
      · intro y hy
        refine ⟨flipCoord i y, ?_, flipCoord_involutive i y⟩
        simp only [S_flip, Finset.mem_filter] at hy ⊢
        exact ⟨hy.2, by rw [flipCoord_involutive]; exact hy.1⟩
      · intro x _
        simp only [flipCoord, Function.update_self, signBit_add_one]
        ring
    rw [Finset.sum_neg_distrib] at hneg
    linarith
  have hbdry_iff : ∀ x, x ∈ S_bdry ↔ x i = 0 ∧ hammingWeight x = r := by
    intro x
    simp only [S_bdry, halfCube, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    constructor
    · rintro ⟨hle, hgt⟩
      by_cases hxi : x i = 0
      · have hw := hammingWeight_flipCoord_of_zero i x hxi
        exact ⟨hxi, by omega⟩
      · have hw := hammingWeight_flipCoord_of_ne_zero i x hxi
        omega
    · rintro ⟨hxi, hw⟩
      have hw' := hammingWeight_flipCoord_of_zero i x hxi
      omega
  have hbdry_sum : ∑ x ∈ S_bdry, signBit (x i) = (S_bdry.card : ℝ) := by
    calc ∑ x ∈ S_bdry, signBit (x i)
        = ∑ _x ∈ S_bdry, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [(hbdry_iff x).mp hx |>.1, signBit_zero]
      _ = (S_bdry.card : ℝ) := by simp
  have hbdry_card : S_bdry.card = Nat.choose (2 * r) r := by
    have hbij : S_bdry.card = (Finset.powersetCard r (Finset.univ.erase i)).card := by
      refine Finset.card_bij (fun x _ => Finset.univ.filter fun j => x j ≠ 0) ?_ ?_ ?_
      · intro x hx
        rcases (hbdry_iff x).mp hx with ⟨hxi, hw⟩
        rw [Finset.mem_powersetCard]
        refine ⟨?_, hw⟩
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ j⟩
        rintro rfl
        exact hj hxi
      · intro x _ y _ hxy
        funext j
        have hj : (x j ≠ 0) ↔ (y j ≠ 0) := by
          have := Finset.ext_iff.mp hxy j
          simpa using this
        rcases zmod2_eq_zero_or_one (x j) with hx | hx <;>
        rcases zmod2_eq_zero_or_one (y j) with hy | hy <;> simp_all
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        refine ⟨fun j => if j ∈ s then 1 else 0, ?_, ?_⟩
        · rw [hbdry_iff]
          have hi : i ∉ s := fun hi => (Finset.mem_erase.mp (hs.1 hi)).1 rfl
          refine ⟨by simp [hi], ?_⟩
          unfold hammingWeight
          convert hs.2 using 2
          ext j
          simp
        · ext j
          simp
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    simp
  rw [hpart, hflip_zero, zero_add, hbdry_sum, hbdry_card]

/-- Single-coordinate average on `halfCube r` equals `coordBias r`. -/
theorem avg_halfCube_signBit_eq_coordBias (r : ℕ) (i : Fin (2 * r + 1)) :
    ((halfCube r).card : ℝ)⁻¹ * ∑ x ∈ halfCube r, signBit (x i) = coordBias r := by
  rw [sum_halfCube_signBit_eq_choose, card_halfCube, coordBias, div_eq_inv_mul]
  push_cast
  rfl

/-- Central binomial recurrence `C(2(r+1), r+1) * (r+1) = 2 * (2r+1) * C(2r, r)`. -/
theorem choose_two_mul_succ (r : ℕ) :
    Nat.choose (2 * (r + 1)) (r + 1) * (r + 1) = 2 * (2 * r + 1) * Nat.choose (2 * r) r := by
  have h1 : Nat.choose (2 * (r + 1)) (r + 1) =
      Nat.choose (2 * r + 1) r + Nat.choose (2 * r + 1) (r + 1) := by
    have : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [this, Nat.choose_succ_succ]
  have hsymm : Nat.choose (2 * r + 1) r = Nat.choose (2 * r + 1) (r + 1) := by
    have h := Nat.choose_symm (show r ≤ 2 * r + 1 by omega)
    have hsub : 2 * r + 1 - r = r + 1 := by omega
    rw [hsub] at h
    exact h.symm
  have h2 : Nat.choose (2 * r + 1) (r + 1) * (r + 1) = (2 * r + 1) * Nat.choose (2 * r) r := by
    have h := Nat.add_one_mul_choose_eq (2 * r) r
    linarith
  rw [h1, hsymm, ← two_mul, mul_assoc, h2]
  ring

/-- Recurrence `b(r+1) = ((2r+1)/(2r+2)) * b(r)`. -/
theorem coordBias_succ (r : ℕ) :
    coordBias (r + 1) = ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) * coordBias r := by
  unfold coordBias
  have hrec : (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) * ((r : ℝ) + 1) =
      2 * (2 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ) := by
    exact_mod_cast choose_two_mul_succ r
  have hpow : (2 : ℝ) ^ (2 * (r + 1)) = 4 * (2 : ℝ) ^ (2 * r) := by
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]; ring
  rw [hpow]
  have h2r : (2 : ℝ) ^ (2 * r) ≠ 0 := by positivity
  have h22 : 2 * (r : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h2r, h22]
  nlinarith

lemma coordBias_pos (r : ℕ) : 0 < coordBias r := by
  unfold coordBias
  have hpos : 0 < Nat.choose (2 * r) r := Nat.choose_pos (by omega)
  positivity

/-- Elementary Wallis lower monotonicity: `(4r + 1) * b(r)² ≥ 1` for all `r ≥ 0`. -/
theorem one_le_mul_coordBias_sq (r : ℕ) :
    1 ≤ (4 * (r : ℝ) + 1) * (coordBias r) ^ 2 := by
  induction r with
  | zero =>
    norm_num [coordBias]
  | succ r ih =>
    rw [coordBias_succ, Nat.cast_succ]
    have hb2 : 0 ≤ (coordBias r) ^ 2 := sq_nonneg _
    have hden : 0 < (2 * (r : ℝ) + 2) ^ 2 := by positivity
    have hstep : (4 * (r : ℝ) + 1) ≤
        (4 * ((r : ℝ) + 1) + 1) * ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) ^ 2 := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ hden]
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith [sq_nonneg (r : ℝ)]
    calc (1 : ℝ) ≤ (4 * (r : ℝ) + 1) * (coordBias r) ^ 2 := ih
      _ ≤ (4 * ((r : ℝ) + 1) + 1) * ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) ^ 2 *
            (coordBias r) ^ 2 := mul_le_mul_of_nonneg_right hstep hb2
      _ = (4 * ((r : ℝ) + 1) + 1) *
            (((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) * coordBias r) ^ 2 := by
            ring

/-- Elementary lower bound `b(r)² ≥ 1 / (2 * (2r + 1))`. -/
theorem coordBias_sq_ge (r : ℕ) :
    (1 : ℝ) / (2 * (2 * (r : ℝ) + 1)) ≤ (coordBias r) ^ 2 := by
  have h1 := one_le_mul_coordBias_sq r
  have hpos : 0 < 2 * (2 * (r : ℝ) + 1) := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg (coordBias r)]

/-- Elementary Wallis upper monotonicity: `(2r + 1) * b(r)² ≤ 1` for all `r ≥ 0`. -/
theorem mul_coordBias_sq_le_one (r : ℕ) :
    (2 * (r : ℝ) + 1) * (coordBias r) ^ 2 ≤ 1 := by
  induction r with
  | zero =>
    norm_num [coordBias]
  | succ r ih =>
    rw [coordBias_succ, Nat.cast_succ]
    have hb2 : 0 ≤ (coordBias r) ^ 2 := sq_nonneg _
    have hden : 0 < (2 * (r : ℝ) + 2) ^ 2 := by positivity
    have hstep : (2 * ((r : ℝ) + 1) + 1) * ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) ^ 2 ≤
        (2 * (r : ℝ) + 1) := by
      rw [div_pow, mul_div_assoc', div_le_iff₀ hden]
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith [sq_nonneg (r : ℝ)]
    calc (2 * ((r : ℝ) + 1) + 1) * (((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) * coordBias r) ^ 2
        = (2 * ((r : ℝ) + 1) + 1) * ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) ^ 2 *
            (coordBias r) ^ 2 := by ring
      _ ≤ (2 * (r : ℝ) + 1) * (coordBias r) ^ 2 := mul_le_mul_of_nonneg_right hstep hb2
      _ ≤ 1 := ih

/-- Elementary upper bound `b(r)² ≤ 1 / (2r + 1)`. -/
theorem coordBias_sq_le (r : ℕ) :
    (coordBias r) ^ 2 ≤ 1 / (2 * (r : ℝ) + 1) := by
  have h1 := mul_coordBias_sq_le_one r
  have hpos : 0 < 2 * (r : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hpos]
  linarith

/-! ### 4. Product set `A = Bᵗ ⊆ 𝔽₂^(t × (2r+1))` -/

/-- Coordinate index type `Fin t × Fin (2r + 1)` of cardinality `n = t * (2r + 1)`. -/
abbrev Idx (t r : ℕ) := Fin t × Fin (2 * r + 1)

/-- The product set `A = Bᵗ ⊆ 𝔽₂^(t × (2r+1))`. -/
def blockSet (t r : ℕ) : Finset (Idx t r → ZMod 2) :=
  Finset.univ.filter fun x => ∀ j : Fin t, (fun i => x (j, i)) ∈ halfCube r

/-- Product factorization of sums over `blockSet t r`. -/
theorem sum_blockSet_prod (t r : ℕ) (g : Fin t → (Fin (2 * r + 1) → ZMod 2) → ℝ) :
    ∑ x ∈ blockSet t r, ∏ j : Fin t, g j (fun i => x (j, i)) =
      ∏ j : Fin t, ∑ y ∈ halfCube r, g j y := by
  have hbij : ∑ x ∈ blockSet t r, ∏ j : Fin t, g j (fun i => x (j, i)) =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin t => halfCube r), ∏ j : Fin t, g j (y j) := by
    refine Finset.sum_bij (fun x _ j i => x (j, i)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Fintype.mem_piFinset]
      exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ hxy
      funext ⟨j, i⟩
      exact congr_fun (congr_fun hxy j) i
    · intro y hy
      refine ⟨fun p => y p.1 p.2, ?_, rfl⟩
      rw [blockSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Fintype.mem_piFinset.mp hy⟩
    · intro _ _; rfl
  rw [hbij]
  symm
  calc ∏ j : Fin t, ∑ y ∈ halfCube r, g j y
      = ∏ j : Fin t, ∑ y : {z // z ∈ halfCube r}, g j y.1 := by
        refine Finset.prod_congr rfl fun j _ => ?_
        exact (Finset.sum_coe_sort (halfCube r) (g j)).symm
    _ = ∑ y : (j : Fin t) → {z // z ∈ halfCube r}, ∏ j : Fin t, g j (y j).1 :=
        Fintype.prod_sum (fun j (y : {z // z ∈ halfCube r}) => g j y.1)
    _ = ∑ y ∈ Fintype.piFinset (fun _ : Fin t => halfCube r), ∏ j : Fin t, g j (y j) := by
        refine Finset.sum_bij (fun y _ j => (y j).1) ?_ ?_ ?_ ?_
        · intro y _
          rw [Fintype.mem_piFinset]
          intro j
          exact (y j).2
        · intro y₁ _ y₂ _ h
          funext j
          exact Subtype.ext (congr_fun h j)
        · intro y hy
          rw [Fintype.mem_piFinset] at hy
          exact ⟨fun j => ⟨y j, hy j⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl

/-- Cardinality `|A| = 2^(2rt)`. -/
theorem card_blockSet (t r : ℕ) : (blockSet t r).card = (2 ^ (2 * r)) ^ t := by
  have h := sum_blockSet_prod t r (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_halfCube] at h
  exact_mod_cast h

/-- Exact density `|A| / |𝔽₂ⁿ| = 2⁻ᵗ`. -/
theorem blockSet_density (t r : ℕ) :
    ((blockSet t r).card : ℝ) / (Fintype.card (Idx t r → ZMod 2) : ℝ) = ((2 : ℝ) ^ t)⁻¹ := by
  rw [card_blockSet, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ZMod.card]
  push_cast
  have hpow : (2 : ℝ) ^ (t * (2 * r + 1)) = ((2 : ℝ) ^ (2 * r)) ^ t * (2 : ℝ) ^ t := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hpow]
  have hne1 : ((2 : ℝ) ^ (2 * r)) ^ t ≠ 0 := by positivity
  have hne2 : (2 : ℝ) ^ t ≠ 0 := by positivity
  field_simp [hne1, hne2]

/-- Single-coordinate average on `blockSet t r` equals `coordBias r`. -/
theorem avg_blockSet_signBit (t r : ℕ) (u : Idx t r) :
    ((blockSet t r).card : ℝ)⁻¹ * ∑ x ∈ blockSet t r, signBit (x u) = coordBias r := by
  rcases u with ⟨j₀, i₀⟩
  let g : Fin t → (Fin (2 * r + 1) → ZMod 2) → ℝ :=
    fun j y => if j = j₀ then signBit (y i₀) else 1
  have hprod : ∑ x ∈ blockSet t r, signBit (x (j₀, i₀)) =
      ∑ x ∈ blockSet t r, ∏ j : Fin t, g j (fun i => x (j, i)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [g]
  rw [hprod, sum_blockSet_prod t r g]
  have heval : ∏ j : Fin t, ∑ y ∈ halfCube r, g j y =
      (∑ y ∈ halfCube r, signBit (y i₀)) * ((halfCube r).card : ℝ) ^ (t - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [g, ↓reduceIte]
    congr 1
    have herase : ∀ j ∈ Finset.univ.erase j₀,
        ∑ y ∈ halfCube r, (if j = j₀ then signBit (y i₀) else (1 : ℝ)) =
          ((halfCube r).card : ℝ) := by
      intro j hj
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      simp [hne]
    rw [Finset.prod_congr rfl herase, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  rw [heval, card_blockSet, ← card_halfCube r]
  have ht : 1 ≤ t := by have := j₀.isLt; omega
  have hpow : ((halfCube r).card : ℝ) ^ t =
      ((halfCube r).card : ℝ) * ((halfCube r).card : ℝ) ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
    ring
  have hne : ((halfCube r).card : ℝ) ^ (t - 1) ≠ 0 := by
    rw [card_halfCube]; positivity
  push_cast
  rw [hpow, mul_inv, mul_assoc, ← mul_assoc _ (∑ y ∈ halfCube r, signBit (y i₀)),
    mul_comm (((halfCube r).card : ℝ) ^ (t - 1))⁻¹, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  exact avg_halfCube_signBit_eq_coordBias r i₀

/-- Pairwise correlation on `blockSet t r` within the same block vanishes. -/
theorem avg_blockSet_signBit_add_same_block (t r : ℕ) (j₀ : Fin t)
    {i₁ i₂ : Fin (2 * r + 1)} (hi : i₁ ≠ i₂) :
    ((blockSet t r).card : ℝ)⁻¹ * ∑ x ∈ blockSet t r, signBit (x (j₀, i₁) + x (j₀, i₂)) = 0 := by
  let g : Fin t → (Fin (2 * r + 1) → ZMod 2) → ℝ :=
    fun j y => if j = j₀ then signBit (y i₁ + y i₂) else 1
  have hprod : ∑ x ∈ blockSet t r, signBit (x (j₀, i₁) + x (j₀, i₂)) =
      ∑ x ∈ blockSet t r, ∏ j : Fin t, g j (fun i => x (j, i)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [g]
  rw [hprod, sum_blockSet_prod t r g]
  have hzero : ∏ j : Fin t, ∑ y ∈ halfCube r, g j y = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp [g, sum_halfCube_signBit_add_eq_zero hi]
  rw [hzero, mul_zero]

/-- Pairwise correlation on `blockSet t r` across distinct blocks equals `b(r)²`. -/
theorem avg_blockSet_signBit_add_diff_block (t r : ℕ)
    {j₁ j₂ : Fin t} (hj : j₁ ≠ j₂) (i₁ i₂ : Fin (2 * r + 1)) :
    ((blockSet t r).card : ℝ)⁻¹ * ∑ x ∈ blockSet t r, signBit (x (j₁, i₁) + x (j₂, i₂)) =
      (coordBias r) ^ 2 := by
  let g : Fin t → (Fin (2 * r + 1) → ZMod 2) → ℝ :=
    fun j y => if j = j₁ then signBit (y i₁) else if j = j₂ then signBit (y i₂) else 1
  have hprod : ∑ x ∈ blockSet t r, signBit (x (j₁, i₁) + x (j₂, i₂)) =
      ∑ x ∈ blockSet t r, ∏ j : Fin t, g j (fun i => x (j, i)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
    have hj2_mem : j₂ ∈ Finset.univ.erase j₁ :=
      Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j₂⟩
    rw [← Finset.mul_prod_erase _ _ hj2_mem]
    have hrest : ∏ j ∈ (Finset.univ.erase j₁).erase j₂, g j (fun i => x (j, i)) = 1 := by
      refine Finset.prod_eq_one fun j hj' => ?_
      have hne2 : j ≠ j₂ := (Finset.mem_erase.mp hj').1
      have hne1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj').2).1
      simp [g, hne1, hne2]
    rw [hrest, mul_one]
    simp [g, hj.symm, signBit_add]
  rw [hprod, sum_blockSet_prod t r g]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
  have hj2_mem : j₂ ∈ Finset.univ.erase j₁ :=
    Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j₂⟩
  rw [← Finset.mul_prod_erase _ _ hj2_mem]
  have hrest : ∏ j ∈ (Finset.univ.erase j₁).erase j₂, ∑ y ∈ halfCube r, g j y =
      ((halfCube r).card : ℝ) ^ (t - 2) := by
    have hcongr : ∀ j ∈ (Finset.univ.erase j₁).erase j₂,
        ∑ y ∈ halfCube r, g j y = ((halfCube r).card : ℝ) := by
      intro j hj'
      have hne2 : j ≠ j₂ := (Finset.mem_erase.mp hj').1
      have hne1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj').2).1
      simp [g, hne1, hne2]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
      Finset.card_erase_of_mem hj2_mem, Finset.card_erase_of_mem (Finset.mem_univ j₁),
      Finset.card_univ, Fintype.card_fin]
    simp [Nat.sub_sub]
  rw [hrest]
  simp only [g, ↓reduceIte, hj.symm]
  have ht2 : 2 ≤ t := by
    have hcard : 2 ≤ (Finset.univ : Finset (Fin t)).card := by
      have hsub : ({j₁, j₂} : Finset (Fin t)) ⊆ Finset.univ := Finset.subset_univ _
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hj] at h2
      exact h2
    simpa using hcard
  rw [card_blockSet, ← card_halfCube r]
  push_cast
  have hpow : ((halfCube r).card : ℝ) ^ t =
      ((halfCube r).card : ℝ) * ((halfCube r).card : ℝ) * ((halfCube r).card : ℝ) ^ (t - 2) := by
    conv_lhs => rw [show t = (t - 2) + 2 by omega, pow_add]
    ring
  have hne : ((halfCube r).card : ℝ) ^ (t - 2) ≠ 0 := by
    rw [card_halfCube]; positivity
  have hB : ((halfCube r).card : ℝ) ≠ 0 := by
    rw [card_halfCube]; positivity
  rw [hpow]
  have h1 := avg_halfCube_signBit_eq_coordBias r i₁
  have h2 := avg_halfCube_signBit_eq_coordBias r i₂
  calc (((halfCube r).card : ℝ) * ((halfCube r).card : ℝ) * ((halfCube r).card : ℝ) ^ (t - 2))⁻¹ *
        ((∑ y ∈ halfCube r, signBit (y i₁)) *
         ((∑ y ∈ halfCube r, signBit (y i₂)) * ((halfCube r).card : ℝ) ^ (t - 2)))
      = (((halfCube r).card : ℝ)⁻¹ * ∑ y ∈ halfCube r, signBit (y i₁)) *
        (((halfCube r).card : ℝ)⁻¹ * ∑ y ∈ halfCube r, signBit (y i₂)) := by
          field_simp [hne, hB]
    _ = (coordBias r) ^ 2 := by rw [h1, h2]; ring

/-- Unified pairwise correlation bound on `blockSet t r`: for `u ≠ v`,
    `0 ≤ avg_A ((-1)^(x_u + x_v)) ≤ b(r)²`. -/
theorem avg_blockSet_signBit_add_bounds (t r : ℕ) {u v : Idx t r} (huv : u ≠ v) :
    0 ≤ ((blockSet t r).card : ℝ)⁻¹ * ∑ x ∈ blockSet t r, signBit (x u + x v) ∧
    ((blockSet t r).card : ℝ)⁻¹ * ∑ x ∈ blockSet t r, signBit (x u + x v) ≤ (coordBias r) ^ 2 := by
  rcases u with ⟨j₁, i₁⟩
  rcases v with ⟨j₂, i₂⟩
  by_cases hj : j₁ = j₂
  · subst hj
    have hi : i₁ ≠ i₂ := fun h => huv (by rw [h])
    rw [avg_blockSet_signBit_add_same_block t r j₁ hi]
    exact ⟨le_rfl, sq_nonneg _⟩
  · rw [avg_blockSet_signBit_add_diff_block t r hj i₁ i₂]
    exact ⟨sq_nonneg _, le_rfl⟩

/-! ### 5. 2-fold convolution averages, test function, and Chebyshev bound -/

/-- Exact 2-fold convolution inner product `⟨f, φ_A^{*2}⟩ = |A|⁻² ∑_{x,y ∈ A} f(x + y)`. -/
def conv2Avg {G : Type*} [Add G] (A : Finset G) (f : G → ℝ) : ℝ :=
  ((A.card : ℝ) ^ 2)⁻¹ * ∑ x ∈ A, ∑ y ∈ A, f (x + y)

open Classical in
/-- Exact affine-smoothed 2-fold convolution inner product
    `⟨f, φ_A^{*2} * φ_{a + V}⟩ = |A|⁻² |V|⁻¹ ∑_{x,y ∈ A} ∑_{w ∈ V} f(x + y + a + w)`. -/
def conv2AffineAvg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset (ι → ZMod 2))
    (a : ι → ZMod 2) (V : Submodule (ZMod 2) (ι → ZMod 2)) (f : (ι → ZMod 2) → ℝ) : ℝ :=
  ((A.card : ℝ) ^ 2 * (Fintype.card V : ℝ))⁻¹ *
    ∑ x ∈ A, ∑ y ∈ A, ∑ w : V, f (x + y + a + w.1)

/-- The Boolean Hamming-ball test `f(z) = 1_{S(z) ≥ n b² / 2}`
    (equivalently `1_{|z| ≤ n/2 - n b²/4}`). -/
def hklTest (t r : ℕ) (z : Idx t r → ZMod 2) : ℝ :=
  if (Fintype.card (Idx t r) : ℝ) * (coordBias r) ^ 2 / 2 ≤ signedSum z then 1 else 0

/-- Codimension of a linear subspace `V ≤ 𝔽₂^ι`. -/
def codim {ι : Type*} [Fintype ι] (V : Submodule (ZMod 2) (ι → ZMod 2)) : ℕ :=
  Fintype.card ι - Module.finrank (ZMod 2) V

lemma conv2Avg_signBit_factor {ι : Type*} (A : Finset (ι → ZMod 2)) (u : ι) :
    conv2Avg A (fun z => signBit (z u)) =
      (((A.card : ℝ)⁻¹ * ∑ x ∈ A, signBit (x u))) ^ 2 := by
  unfold conv2Avg
  have hsum : ∑ x ∈ A, ∑ y ∈ A, signBit ((x + y) u) =
      (∑ x ∈ A, signBit (x u)) ^ 2 := by
    simp_rw [Pi.add_apply, signBit_add, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hsum, mul_pow, inv_pow]

lemma conv2Avg_signBit_add_factor {ι : Type*} (A : Finset (ι → ZMod 2)) (u v : ι) :
    conv2Avg A (fun z => signBit (z u + z v)) =
      (((A.card : ℝ)⁻¹ * ∑ x ∈ A, signBit (x u + x v))) ^ 2 := by
  unfold conv2Avg
  have hsum : ∑ x ∈ A, ∑ y ∈ A, signBit ((x + y) u + (x + y) v) =
      (∑ x ∈ A, signBit (x u + x v)) ^ 2 := by
    have hpt : ∀ x y : ι → ZMod 2,
        signBit ((x + y) u + (x + y) v) = signBit (x u + x v) * signBit (y u + y v) := by
      intro x y
      simp only [Pi.add_apply, signBit_add]
      ring
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hsum, mul_pow, inv_pow]

lemma conv2Avg_sum {G κ : Type*} [Add G] (A : Finset G) (s : Finset κ) (f : κ → G → ℝ) :
    conv2Avg A (fun z => ∑ k ∈ s, f k z) = ∑ k ∈ s, conv2Avg A (f k) := by
  unfold conv2Avg
  calc (((A.card : ℝ) ^ 2)⁻¹ * ∑ x ∈ A, ∑ y ∈ A, ∑ k ∈ s, f k (x + y))
      = (((A.card : ℝ) ^ 2)⁻¹ * ∑ x ∈ A, ∑ k ∈ s, ∑ y ∈ A, f k (x + y)) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = (((A.card : ℝ) ^ 2)⁻¹ * ∑ k ∈ s, ∑ x ∈ A, ∑ y ∈ A, f k (x + y)) := by
          rw [Finset.sum_comm]
    _ = ∑ k ∈ s, (((A.card : ℝ) ^ 2)⁻¹ * ∑ x ∈ A, ∑ y ∈ A, f k (x + y)) := by
          rw [Finset.mul_sum]

lemma conv2Avg_mono {G : Type*} [Add G] (A : Finset G) {f g : G → ℝ}
    (hfg : ∀ z, f z ≤ g z) : conv2Avg A f ≤ conv2Avg A g := by
  unfold conv2Avg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hfg (x + y)

/-- Mean of `S(z)` under `φ_A^{*2}` is `n b(r)²`. -/
theorem conv2Avg_signedSum (t r : ℕ) :
    conv2Avg (blockSet t r) signedSum =
      (Fintype.card (Idx t r) : ℝ) * (coordBias r) ^ 2 := by
  have h := conv2Avg_sum (blockSet t r) (Finset.univ : Finset (Idx t r))
    (fun u z => signBit (z u))
  change conv2Avg (blockSet t r) (fun z => ∑ u : Idx t r, signBit (z u)) = _
  rw [h]
  simp_rw [conv2Avg_signBit_factor, avg_blockSet_signBit]
  simp

/-- Variance of `S(z)` under `φ_A^{*2}` is at most `n`. -/
theorem conv2Avg_signedSum_var_le (t r : ℕ) :
    conv2Avg (blockSet t r)
      (fun z => (signedSum z - (Fintype.card (Idx t r) : ℝ) * (coordBias r) ^ 2) ^ 2) ≤
      (Fintype.card (Idx t r) : ℝ) := by
  set n : ℝ := (Fintype.card (Idx t r) : ℝ)
  set μ : ℝ := n * (coordBias r) ^ 2
  set A := blockSet t r
  have hApos : (A.card : ℝ) ≠ 0 := by
    simp only [A, card_blockSet]; positivity
  have hexp : conv2Avg A (fun z => (signedSum z - μ) ^ 2) =
      conv2Avg A (fun z => (signedSum z) ^ 2) - μ ^ 2 := by
    have hmean := conv2Avg_signedSum t r
    have hconst : conv2Avg A (fun _ => μ ^ 2) = μ ^ 2 := by
      unfold conv2Avg
      simp only [Finset.sum_const, nsmul_eq_mul]
      field_simp [hApos]
    have hlin : conv2Avg A (fun z => (signedSum z - μ) ^ 2) =
        conv2Avg A (fun z => (signedSum z) ^ 2) - 2 * μ * conv2Avg A signedSum +
          conv2Avg A (fun _ => μ ^ 2) := by
      unfold conv2Avg
      have hpt : ∀ z : Idx t r → ZMod 2,
          (signedSum z - μ) ^ 2 = (signedSum z) ^ 2 - 2 * μ * signedSum z + μ ^ 2 := by
        intro z; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hlin, hmean, hconst]
    change conv2Avg A (fun z => (signedSum z) ^ 2) - 2 * μ * μ + μ ^ 2 =
      conv2Avg A (fun z => (signedSum z) ^ 2) - μ ^ 2
    ring
  rw [hexp]
  have hsq : conv2Avg A (fun z => (signedSum z) ^ 2) =
      ∑ u : Idx t r, ∑ v : Idx t r, conv2Avg A (fun z => signBit (z u + z v)) := by
    have hpt : (fun z : Idx t r → ZMod 2 => (signedSum z) ^ 2) =
        (fun z => ∑ u : Idx t r, ∑ v : Idx t r, signBit (z u + z v)) := by
      funext z
      unfold signedSum
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [signBit_add]
    rw [hpt, conv2Avg_sum]
    refine Finset.sum_congr rfl fun u _ =>
      conv2Avg_sum A Finset.univ (fun v z => signBit (z u + z v))
  rw [hsq]
  have hterm : ∀ u v : Idx t r,
      conv2Avg A (fun z => signBit (z u + z v)) ≤
        if u = v then 1 else (coordBias r) ^ 4 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have hdiag : ∀ z : Idx t r → ZMod 2, signBit (z u + z u) = 1 := by
        intro z
        rw [signBit_add, ← sq, signBit_sq]
      unfold conv2Avg
      simp only [hdiag, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (((A.card : ℝ) ^ 2)⁻¹ * ((A.card : ℝ) * (A.card : ℝ))) = 1 := by
        field_simp [hApos]
      linarith
    · simp only [huv, ↓reduceIte]
      rw [conv2Avg_signBit_add_factor]
      have hb := avg_blockSet_signBit_add_bounds t r huv
      have hsq_le : (((A.card : ℝ)⁻¹ * ∑ x ∈ A, signBit (x u + x v))) ^ 2 ≤
          ((coordBias r) ^ 2) ^ 2 := by
        nlinarith [hb.1, hb.2]
      linarith [show ((coordBias r) ^ 2) ^ 2 = (coordBias r) ^ 4 by ring]
  have hsum_le : ∑ u : Idx t r, ∑ v : Idx t r, conv2Avg A (fun z => signBit (z u + z v)) ≤
      ∑ u : Idx t r, ∑ v : Idx t r, (if u = v then (1 : ℝ) else (coordBias r) ^ 4) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v
  have hsplit : ∑ u : Idx t r, ∑ v : Idx t r, (if u = v then (1 : ℝ) else (coordBias r) ^ 4) ≤
      n + n ^ 2 * (coordBias r) ^ 4 := by
    have hpt : ∀ u v : Idx t r,
        (if u = v then (1 : ℝ) else (coordBias r) ^ 4) ≤
          (if u = v then (1 : ℝ) else 0) + (coordBias r) ^ 4 := by
      intro u v
      by_cases h : u = v <;> simp [h, pow_nonneg (coordBias_pos r).le]
    calc ∑ u : Idx t r, ∑ v : Idx t r, (if u = v then (1 : ℝ) else (coordBias r) ^ 4)
        ≤ ∑ u : Idx t r, ∑ v : Idx t r, ((if u = v then (1 : ℝ) else 0) + (coordBias r) ^ 4) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
      _ = n + n ^ 2 * (coordBias r) ^ 4 := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, n]
          ring
  have hmu2 : μ ^ 2 = n ^ 2 * (coordBias r) ^ 4 := by
    simp only [μ]; ring
  linarith

/-- Chebyshev lower bound on the unsmoothed test:
    `⟨f, φ_A^{*2}⟩ ≥ 1 - 4 / (n b(r)⁴)`. -/
theorem conv2Avg_hklTest_ge {t r : ℕ} (ht : 1 ≤ t) :
    1 - 4 / ((Fintype.card (Idx t r) : ℝ) * (coordBias r) ^ 4) ≤
      conv2Avg (blockSet t r) (hklTest t r) := by
  set n : ℝ := (Fintype.card (Idx t r) : ℝ)
  set b : ℝ := coordBias r
  set A := blockSet t r
  have hn_pos : 0 < n := by
    have : 0 < Fintype.card (Idx t r) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      positivity
    exact Nat.cast_pos.mpr this
  have hb_pos : 0 < b := coordBias_pos r
  have hApos : (A.card : ℝ) ≠ 0 := by
    simp only [A, card_blockSet]; positivity
  have hpt : ∀ z : Idx t r → ZMod 2,
      1 - hklTest t r z ≤ (4 / (n ^ 2 * b ^ 4)) * (signedSum z - n * b ^ 2) ^ 2 := by
    intro z
    dsimp only [hklTest]
    change 1 - (if n * b ^ 2 / 2 ≤ signedSum z then (1 : ℝ) else 0) ≤ _
    by_cases hz : n * b ^ 2 / 2 ≤ signedSum z
    · simp only [hz, ↓reduceIte, sub_self]
      positivity
    · simp only [hz, ↓reduceIte, sub_zero]
      push Not at hz
      have hdiff : n * b ^ 2 / 2 ≤ n * b ^ 2 - signedSum z := by linarith
      have hsq : (n * b ^ 2 / 2) ^ 2 ≤ (signedSum z - n * b ^ 2) ^ 2 := by
        have hnn : 0 ≤ n * b ^ 2 / 2 := by positivity
        nlinarith
      have hmul : (4 / (n ^ 2 * b ^ 4)) * (n * b ^ 2 / 2) ^ 2 = 1 := by
        field_simp [hn_pos.ne', hb_pos.ne']; ring
      calc (1 : ℝ) = (4 / (n ^ 2 * b ^ 4)) * (n * b ^ 2 / 2) ^ 2 := hmul.symm
        _ ≤ (4 / (n ^ 2 * b ^ 4)) * (signedSum z - n * b ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
  have havg := conv2Avg_mono A hpt
  have hlhs : conv2Avg A (fun z => 1 - hklTest t r z) = 1 - conv2Avg A (hklTest t r) := by
    unfold conv2Avg
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : (((A.card : ℝ) ^ 2)⁻¹ * ((A.card : ℝ) * (A.card : ℝ))) = 1 := by
      field_simp [hApos]
    linarith [mul_sub (((A.card : ℝ) ^ 2)⁻¹) ((A.card : ℝ) * (A.card : ℝ))
      (∑ x ∈ A, ∑ y ∈ A, hklTest t r (x + y))]
  have hrhs : conv2Avg A (fun z => (4 / (n ^ 2 * b ^ 4)) * (signedSum z - n * b ^ 2) ^ 2) =
      (4 / (n ^ 2 * b ^ 4)) * conv2Avg A (fun z => (signedSum z - n * b ^ 2) ^ 2) := by
    unfold conv2Avg
    simp_rw [← Finset.mul_sum]
    ring
  rw [hlhs, hrhs] at havg
  have hvar := conv2Avg_signedSum_var_le t r
  have hbound : (4 / (n ^ 2 * b ^ 4)) * conv2Avg A (fun z => (signedSum z - n * b ^ 2) ^ 2) ≤
      4 / (n * b ^ 4) := by
    calc (4 / (n ^ 2 * b ^ 4)) * conv2Avg A (fun z => (signedSum z - n * b ^ 2) ^ 2)
        ≤ (4 / (n ^ 2 * b ^ 4)) * n := mul_le_mul_of_nonneg_left hvar (by positivity)
      _ = 4 / (n * b ^ 4) := by field_simp [hn_pos.ne', hb_pos.ne']
  linarith

/-! ### 6. Affine smoothing, linear independence, and Markov bound -/

open Classical in
/-- Character average over a linear subspace `V ≤ 𝔽₂^ι`:
    `|V|⁻¹ ∑_{w ∈ V} (-1)^(w_u + w_v) = 1` if `e_u + e_v ∈ V⊥`, else `0`. -/
theorem avg_submodule_signBit_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Submodule (ZMod 2) (ι → ZMod 2)) (u v : ι) :
    ((Fintype.card V : ℝ)⁻¹ * ∑ w : V, signBit (w.1 u + w.1 v)) =
      if (LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) u +
          LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) v :
          Module.Dual (ZMod 2) (ι → ZMod 2)) ∈
          Submodule.dualAnnihilator V
      then 1 else 0 := by
  have hVpos : (Fintype.card V : ℝ) ≠ 0 := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨⟨0, V.zero_mem⟩⟩
    exact Nat.cast_ne_zero.mpr this.ne'
  by_cases hmem : (LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) u +
          LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) v :
          Module.Dual (ZMod 2) (ι → ZMod 2)) ∈
      Submodule.dualAnnihilator V
  · simp only [hmem, ↓reduceIte]
    have hzero : ∀ w : V, w.1 u + w.1 v = 0 := fun w => by
      have h := (Submodule.mem_dualAnnihilator _).mp hmem w.1 w.2
      simpa using h
    simp only [hzero, signBit_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hVpos
  · simp only [hmem, ↓reduceIte]
    rw [Submodule.mem_dualAnnihilator] at hmem
    push Not at hmem
    rcases hmem with ⟨w₀, hw₀V, hw₀ne⟩
    have hw₀ : w₀ u + w₀ v = 1 := by
      rcases zmod2_eq_zero_or_one (w₀ u + w₀ v) with h | h
      · exact absurd (by simpa using h) hw₀ne
      · exact h
    have hsum0 : ∑ w : V, signBit (w.1 u + w.1 v) = 0 := by
      let shift : V ≃ V := Equiv.addRight ⟨w₀, hw₀V⟩
      have hneg : ∑ w : V, signBit (w.1 u + w.1 v) = ∑ w : V, (-signBit (w.1 u + w.1 v)) := by
        refine Fintype.sum_equiv shift _ _ fun w => ?_
        change signBit (w.1 u + w.1 v) = -signBit ((w.1 + w₀) u + (w.1 + w₀) v)
        have hadd : (w.1 + w₀) u + (w.1 + w₀) v = (w.1 u + w.1 v) + (w₀ u + w₀ v) := by
          simp only [Pi.add_apply]; ring
        rw [hadd, hw₀, signBit_add_one]
        ring
      rw [Finset.sum_neg_distrib] at hneg
      linarith
    rw [hsum0, mul_zero]

open Classical in
/-- Linear independence of `{e_u + e_v : v ≠ u}` implies at most `codim V` of them lie in `V⊥`. -/
theorem card_pair_mem_dualAnnihilator_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Submodule (ZMod 2) (ι → ZMod 2)) (u : ι) :
    ((Finset.univ.erase u).filter fun v : ι =>
      (LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) u +
          LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) v :
          Module.Dual (ZMod 2) (ι → ZMod 2)) ∈
        Submodule.dualAnnihilator V).card ≤ codim V := by
  set S := (Finset.univ.erase u).filter fun v : ι =>
    (LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) u +
          LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) v :
          Module.Dual (ZMod 2) (ι → ZMod 2)) ∈
      Submodule.dualAnnihilator V
  let b : S → Submodule.dualAnnihilator V := fun v =>
    ⟨LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) u +
      LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) v.1,
      (Finset.mem_filter.mp v.2).2⟩
  have hli : LinearIndependent (ZMod 2) b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc v₀
    have hv₀_ne : v₀.1 ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp v₀.2).1).1
    have hval := congr_arg
      (fun f : Submodule.dualAnnihilator V =>
        f.1 (Pi.single (M := fun _ : ι => ZMod 2) v₀.1 (1 : ZMod 2))) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, b,
      LinearMap.add_apply, LinearMap.proj_apply] at hval
    have hterm : ∀ v : S,
        c v * (Pi.single (M := fun _ : ι => ZMod 2) v₀.1 (1 : ZMod 2) u +
          Pi.single (M := fun _ : ι => ZMod 2) v₀.1 (1 : ZMod 2) v.1) =
          if v = v₀ then c v₀ else 0 := by
      intro v
      have hu0 : Pi.single (M := fun _ : ι => ZMod 2) v₀.1 (1 : ZMod 2) u = 0 :=
        Pi.single_eq_of_ne hv₀_ne.symm 1
      rw [hu0, zero_add]
      by_cases hvv : v = v₀
      · subst hvv; simp
      · have hne : v.1 ≠ v₀.1 := fun h => hvv (Subtype.ext h)
        simp [hvv]
    simp_rw [hterm] at hval
    simpa using hval
  have hcard : Fintype.card S ≤ Module.finrank (ZMod 2) (Submodule.dualAnnihilator V) :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at hcard
  have hdim : Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) (Submodule.dualAnnihilator V) =
      Fintype.card ι := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq V
    rw [Module.finrank_pi] at h
    exact h
  unfold codim
  omega

open Classical in
lemma conv2AffineAvg_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι → ZMod 2)) (a : ι → ZMod 2) (V : Submodule (ZMod 2) (ι → ZMod 2))
    (s : Finset κ) (f : κ → (ι → ZMod 2) → ℝ) :
    conv2AffineAvg A a V (fun z => ∑ k ∈ s, f k z) = ∑ k ∈ s, conv2AffineAvg A a V (f k) := by
  unfold conv2AffineAvg
  have hswap : ∑ x ∈ A, ∑ y ∈ A, ∑ w : V, ∑ k ∈ s, f k (x + y + a + w.1) =
      ∑ k ∈ s, ∑ x ∈ A, ∑ y ∈ A, ∑ w : V, f k (x + y + a + w.1) := by
    calc ∑ x ∈ A, ∑ y ∈ A, ∑ w : V, ∑ k ∈ s, f k (x + y + a + w.1)
        = ∑ x ∈ A, ∑ y ∈ A, ∑ k ∈ s, ∑ w : V, f k (x + y + a + w.1) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ x ∈ A, ∑ k ∈ s, ∑ y ∈ A, ∑ w : V, f k (x + y + a + w.1) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ k ∈ s, ∑ x ∈ A, ∑ y ∈ A, ∑ w : V, f k (x + y + a + w.1) := Finset.sum_comm
  rw [hswap, Finset.mul_sum]

open Classical in
lemma conv2AffineAvg_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι → ZMod 2)) (a : ι → ZMod 2) (V : Submodule (ZMod 2) (ι → ZMod 2))
    {f g : (ι → ZMod 2) → ℝ} (hfg : ∀ z, f z ≤ g z) :
    conv2AffineAvg A a V f ≤ conv2AffineAvg A a V g := by
  unfold conv2AffineAvg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    Finset.sum_le_sum fun w _ => hfg (x + y + a + w.1)

open Classical in
/-- Second moment of `S(z)` under `φ_A^{*2} * φ_{a + V}`:
    `𝔼[S²] ≤ n + n b(r)⁴ codim(V)`. -/
theorem conv2AffineAvg_signedSum_sq_le (t r : ℕ)
    (a : Idx t r → ZMod 2) (V : Submodule (ZMod 2) (Idx t r → ZMod 2)) :
    conv2AffineAvg (blockSet t r) a V (fun z => (signedSum z) ^ 2) ≤
      (Fintype.card (Idx t r) : ℝ) +
        (Fintype.card (Idx t r) : ℝ) * (coordBias r) ^ 4 * (codim V : ℝ) := by
  set A := blockSet t r
  have hApos : (A.card : ℝ) ≠ 0 := by
    simp only [A, card_blockSet]; positivity
  have hVpos : (Fintype.card V : ℝ) ≠ 0 := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨⟨0, V.zero_mem⟩⟩
    exact Nat.cast_ne_zero.mpr this.ne'
  have hsq : conv2AffineAvg A a V (fun z => (signedSum z) ^ 2) =
      ∑ u : Idx t r, ∑ v : Idx t r, conv2AffineAvg A a V (fun z => signBit (z u + z v)) := by
    have hpt : (fun z : Idx t r → ZMod 2 => (signedSum z) ^ 2) =
        (fun z => ∑ u : Idx t r, ∑ v : Idx t r, signBit (z u + z v)) := by
      funext z
      unfold signedSum
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [signBit_add]
    rw [hpt, conv2AffineAvg_sum]
    refine Finset.sum_congr rfl fun u _ =>
      conv2AffineAvg_sum A a V Finset.univ (fun v z => signBit (z u + z v))
  rw [hsq]
  -- Factor each (u, v) term into the A-part and the V-part
  have hfactor : ∀ u v : Idx t r,
      conv2AffineAvg A a V (fun z => signBit (z u + z v)) =
        signBit (a u + a v) *
          conv2Avg A (fun z => signBit (z u + z v)) *
          ((Fintype.card V : ℝ)⁻¹ * ∑ w : V, signBit (w.1 u + w.1 v)) := by
    intro u v
    unfold conv2AffineAvg conv2Avg
    have hpt : ∀ x y : Idx t r → ZMod 2, ∀ w : V,
        signBit ((x + y + a + w.1) u + (x + y + a + w.1) v) =
          signBit (a u + a v) * signBit ((x + y) u + (x + y) v) * signBit (w.1 u + w.1 v) := by
      intro x y w
      simp only [Pi.add_apply, signBit_add]
      ring
    have hsum : ∑ x ∈ A, ∑ y ∈ A, ∑ w : V, signBit ((x + y + a + w.1) u + (x + y + a + w.1) v) =
        signBit (a u + a v) *
          (∑ x ∈ A, ∑ y ∈ A, signBit ((x + y) u + (x + y) v)) *
          (∑ w : V, signBit (w.1 u + w.1 v)) := by
      calc ∑ x ∈ A, ∑ y ∈ A, ∑ w : V, signBit ((x + y + a + w.1) u + (x + y + a + w.1) v)
          = ∑ x ∈ A, ∑ y ∈ A, ∑ w : V,
              (signBit (a u + a v) * signBit ((x + y) u + (x + y) v)) *
                signBit (w.1 u + w.1 v) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun w _ => hpt x y w
        _ = ∑ x ∈ A, ∑ y ∈ A,
              (signBit (a u + a v) * signBit ((x + y) u + (x + y) v)) *
                (∑ w : V, signBit (w.1 u + w.1 v)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              (Finset.mul_sum _ _ _).symm
        _ = (∑ x ∈ A, ∑ y ∈ A, signBit (a u + a v) * signBit ((x + y) u + (x + y) v)) *
              (∑ w : V, signBit (w.1 u + w.1 v)) := by
            simp_rw [← Finset.sum_mul]
        _ = signBit (a u + a v) *
              (∑ x ∈ A, ∑ y ∈ A, signBit ((x + y) u + (x + y) v)) *
              (∑ w : V, signBit (w.1 u + w.1 v)) := by
            simp_rw [← Finset.mul_sum]
    dsimp only
    rw [hsum, mul_inv]
    ring
  -- Bound each inner sum over v for a fixed u
  have hinner : ∀ u : Idx t r,
      ∑ v : Idx t r, conv2AffineAvg A a V (fun z => signBit (z u + z v)) ≤
        1 + (coordBias r) ^ 4 * (codim V : ℝ) := by
    intro u
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    have hdiag : conv2AffineAvg A a V (fun z => signBit (z u + z u)) = 1 := by
      unfold conv2AffineAvg
      have h1 : ∀ z : Idx t r → ZMod 2, signBit (z u + z u) = 1 := fun z => by
        rw [signBit_add, ← sq, signBit_sq]
      simp_rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [hApos, hVpos]
    rw [hdiag]
    set S_u := (Finset.univ.erase u).filter fun v : Idx t r =>
      (LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) u +
          LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) v :
          Module.Dual (ZMod 2) (Idx t r → ZMod 2)) ∈
        Submodule.dualAnnihilator V
    have hoff : ∑ v ∈ Finset.univ.erase u, conv2AffineAvg A a V (fun z => signBit (z u + z v)) ≤
        (S_u.card : ℝ) * (coordBias r) ^ 4 := by
      calc ∑ v ∈ Finset.univ.erase u, conv2AffineAvg A a V (fun z => signBit (z u + z v))
          ≤ ∑ v ∈ Finset.univ.erase u,
              if (LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) u +
          LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) v :
          Module.Dual (ZMod 2) (Idx t r → ZMod 2)) ∈
                  Submodule.dualAnnihilator V
              then (coordBias r) ^ 4 else 0 := by
            refine Finset.sum_le_sum fun v hv => ?_
            have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
            rw [hfactor u v, avg_submodule_signBit_add V u v]
            by_cases hmem : (LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) u +
                LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) v :
                Module.Dual (ZMod 2) (Idx t r → ZMod 2)) ∈ Submodule.dualAnnihilator V
            · simp only [hmem, ↓reduceIte, mul_one]
              have hle1 : signBit (a u + a v) ≤ 1 := by
                have := abs_signBit (a u + a v); exact (abs_le.mp this.le).2
              rw [conv2Avg_signBit_add_factor]
              have hnn : 0 ≤ (((A.card : ℝ)⁻¹ * ∑ x ∈ A, signBit (x u + x v))) ^ 2 := sq_nonneg _
              have hb := avg_blockSet_signBit_add_bounds t r huv
              have hsq_le : (((A.card : ℝ)⁻¹ * ∑ x ∈ A, signBit (x u + x v))) ^ 2 ≤
                  (coordBias r) ^ 4 := by
                have : (((A.card : ℝ)⁻¹ * ∑ x ∈ A, signBit (x u + x v))) ^ 2 ≤
                    ((coordBias r) ^ 2) ^ 2 := by nlinarith [hb.1, hb.2]
                linarith [show ((coordBias r) ^ 2) ^ 2 = (coordBias r) ^ 4 by ring]
              calc signBit (a u + a v) *
                    (((A.card : ℝ)⁻¹ * ∑ x ∈ A, signBit (x u + x v))) ^ 2
                  ≤ 1 * (((A.card : ℝ)⁻¹ * ∑ x ∈ A, signBit (x u + x v))) ^ 2 :=
                    mul_le_mul_of_nonneg_right hle1 hnn
                _ = (((A.card : ℝ)⁻¹ * ∑ x ∈ A, signBit (x u + x v))) ^ 2 := one_mul _
                _ ≤ (coordBias r) ^ 4 := hsq_le
            · simp only [hmem, ↓reduceIte, mul_zero, le_rfl]
        _ = (S_u.card : ℝ) * (coordBias r) ^ 4 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (S_u.card : ℝ) ≤ (codim V : ℝ) := by
      exact_mod_cast (by convert card_pair_mem_dualAnnihilator_le V u : S_u.card ≤ codim V)
    have hb4 : 0 ≤ (coordBias r) ^ 4 := pow_nonneg (coordBias_pos r).le 4
    nlinarith
  calc ∑ u : Idx t r, ∑ v : Idx t r, conv2AffineAvg A a V (fun z => signBit (z u + z v))
      ≤ ∑ _u : Idx t r, (1 + (coordBias r) ^ 4 * (codim V : ℝ)) :=
        Finset.sum_le_sum fun u _ => hinner u
    _ = (Fintype.card (Idx t r) : ℝ) +
          (Fintype.card (Idx t r) : ℝ) * (coordBias r) ^ 4 * (codim V : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

open Classical in
/-- Markov upper bound on the affine-smoothed test:
    `⟨f, φ_A^{*2} * φ_{a + V}⟩ ≤ 4 / (n b(r)⁴) + 4 codim(V) / n`. -/
theorem conv2AffineAvg_hklTest_le {t r : ℕ} (ht : 1 ≤ t)
    (a : Idx t r → ZMod 2) (V : Submodule (ZMod 2) (Idx t r → ZMod 2)) :
    conv2AffineAvg (blockSet t r) a V (hklTest t r) ≤
      4 / ((Fintype.card (Idx t r) : ℝ) * (coordBias r) ^ 4) +
        4 * (codim V : ℝ) / (Fintype.card (Idx t r) : ℝ) := by
  set n : ℝ := (Fintype.card (Idx t r) : ℝ)
  set b : ℝ := coordBias r
  set A := blockSet t r
  have hn_pos : 0 < n := by
    have : 0 < Fintype.card (Idx t r) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      positivity
    exact Nat.cast_pos.mpr this
  have hb_pos : 0 < b := coordBias_pos r
  have hpt : ∀ z : Idx t r → ZMod 2,
      hklTest t r z ≤ (4 / (n ^ 2 * b ^ 4)) * (signedSum z) ^ 2 := by
    intro z
    dsimp only [hklTest]
    change (if n * b ^ 2 / 2 ≤ signedSum z then (1 : ℝ) else 0) ≤ _
    by_cases hz : n * b ^ 2 / 2 ≤ signedSum z
    · simp only [hz, ↓reduceIte]
      have hsq : (n * b ^ 2 / 2) ^ 2 ≤ (signedSum z) ^ 2 := by
        have hnn : 0 ≤ n * b ^ 2 / 2 := by positivity
        nlinarith
      have hmul : (4 / (n ^ 2 * b ^ 4)) * (n * b ^ 2 / 2) ^ 2 = 1 := by
        field_simp [hn_pos.ne', hb_pos.ne']; ring
      calc (1 : ℝ) = (4 / (n ^ 2 * b ^ 4)) * (n * b ^ 2 / 2) ^ 2 := hmul.symm
        _ ≤ (4 / (n ^ 2 * b ^ 4)) * (signedSum z) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    · simp only [hz, ↓reduceIte]
      positivity
  have havg := conv2AffineAvg_mono A a V hpt
  have hrhs : conv2AffineAvg A a V (fun z => (4 / (n ^ 2 * b ^ 4)) * (signedSum z) ^ 2) =
      (4 / (n ^ 2 * b ^ 4)) * conv2AffineAvg A a V (fun z => (signedSum z) ^ 2) := by
    unfold conv2AffineAvg
    simp_rw [← Finset.mul_sum]
    ring
  rw [hrhs] at havg
  have hmom := conv2AffineAvg_signedSum_sq_le t r a V
  calc conv2AffineAvg A a V (hklTest t r)
      ≤ (4 / (n ^ 2 * b ^ 4)) * conv2AffineAvg A a V (fun z => (signedSum z) ^ 2) := havg
    _ ≤ (4 / (n ^ 2 * b ^ 4)) * (n + n * b ^ 4 * (codim V : ℝ)) :=
        mul_le_mul_of_nonneg_left hmom (by positivity)
    _ = 4 / (n * b ^ 4) + 4 * (codim V : ℝ) / n := by
        field_simp [hn_pos.ne', hb_pos.ne']

/-! ### 7. Main Theorem: HKL Theorem 4 (`k = 2`) codimension barrier -/

open Classical in
/-- **Hosseini–Kelley–Lovett (`arXiv:2612.03344v1`, Theorem 4, `k = 2`) 2-fold AP barrier.**
    For every `0 < ε < 1/2` and every `r : ℕ` (block length `m = 2r + 1`), setting
    `t = ⌈8 / (ε m b(r)⁴)⌉` and `n = t * m`, the product set `A = Bᵗ ⊆ 𝔽₂ⁿ` and Boolean
    Hamming-ball test `f = hklTest t r` satisfy:
    1. `|A| / |𝔽₂ⁿ| = 2⁻ᵗ` (so `log₂(1/α) = t`), with `8 m / ε ≤ t` (arbitrarily small density);
    2. `⟨f, φ_A^{*2}⟩ ≥ 1 - ε / 2`;
    3. For every affine subspace `a + V` of codimension `codim V ≤ ε n / 8`,
       `⟨f, φ_A^{*2} * φ_{a + V}⟩ ≤ ε`;
    4. The codimension threshold satisfies the explicit quadratic lower bound
       `(ε² / 264) * t² ≤ ε n / 8`, i.e., `Ω_ε((log₂(1/α))²)`. -/
theorem hkl_twofold_ap_codim_barrier {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (r : ℕ) :
    let t := Nat.ceil (8 / (ε * (2 * (r : ℝ) + 1) * (coordBias r) ^ 4))
    let n := Fintype.card (Idx t r)
    1 ≤ t ∧
    8 * (2 * (r : ℝ) + 1) / ε ≤ (t : ℝ) ∧
    ((blockSet t r).card : ℝ) / (Fintype.card (Idx t r → ZMod 2) : ℝ) = ((2 : ℝ) ^ t)⁻¹ ∧
    1 - ε / 2 ≤ conv2Avg (blockSet t r) (hklTest t r) ∧
    (∀ (a : Idx t r → ZMod 2) (V : Submodule (ZMod 2) (Idx t r → ZMod 2)),
      (codim V : ℝ) ≤ ε * (n : ℝ) / 8 →
      conv2AffineAvg (blockSet t r) a V (hklTest t r) ≤ ε) ∧
    (ε ^ 2 / 264) * (t : ℝ) ^ 2 ≤ ε * (n : ℝ) / 8 := by
  intro t n
  set m : ℝ := 2 * (r : ℝ) + 1
  set b : ℝ := coordBias r
  have hm_pos : 0 < m := by positivity
  have hm_ge1 : 1 ≤ m := by simp only [m]; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hb_pos : 0 < b := coordBias_pos r
  have hval_pos : 0 < 8 / (ε * m * b ^ 4) := by positivity
  have ht_ge_val : 8 / (ε * m * b ^ 4) ≤ (t : ℝ) := Nat.le_ceil _
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : (t : ℝ) = 0 := by exact_mod_cast h0
    linarith)
  have hn_eq : (n : ℝ) = (t : ℝ) * m := by
    simp only [n, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_one, m]
  have hn_pos : 0 < (n : ℝ) := by
    rw [hn_eq]
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    positivity
  have hnb4 : 8 / ε ≤ (n : ℝ) * b ^ 4 := by
    rw [hn_eq]
    have h1 := mul_le_mul_of_nonneg_right ht_ge_val (show 0 ≤ m * b ^ 4 by positivity)
    have h2 : 8 / (ε * m * b ^ 4) * (m * b ^ 4) = 8 / ε := by
      field_simp [hε0.ne', hm_pos.ne', hb_pos.ne']
    linarith
  have h4nb4 : 4 / ((n : ℝ) * b ^ 4) ≤ ε / 2 := by
    have hnb4_pos : 0 < (n : ℝ) * b ^ 4 := by positivity
    rw [div_le_iff₀ hnb4_pos]
    have hmul : 8 ≤ ε * ((n : ℝ) * b ^ 4) := by
      rwa [div_le_iff₀ hε0, mul_comm] at hnb4
    linarith
  -- Upper bound on t via b^2 ≥ 1 / (2m)
  have hb2_ge : 1 / (2 * m) ≤ b ^ 2 := coordBias_sq_ge r
  have hb4_ge : 1 / (4 * m ^ 2) ≤ b ^ 4 := by
    have hsq : (1 / (2 * m)) ^ 2 ≤ (b ^ 2) ^ 2 := by
      nlinarith [show 0 ≤ 1 / (2 * m) by positivity]
    have h1 : (1 / (2 * m)) ^ 2 = 1 / (4 * m ^ 2) := by field_simp [hm_pos.ne']; ring
    have h2 : (b ^ 2) ^ 2 = b ^ 4 := by ring
    linarith
  have hval_le : 8 / (ε * m * b ^ 4) ≤ 32 * m / ε := by
    have hden_ge : ε / (4 * m) ≤ ε * m * b ^ 4 := by
      calc ε / (4 * m) = ε * m * (1 / (4 * m ^ 2)) := by field_simp [hm_pos.ne']
        _ ≤ ε * m * b ^ 4 := mul_le_mul_of_nonneg_left hb4_ge (by positivity)
    rw [div_le_iff₀ (show 0 < ε * m * b ^ 4 by positivity)]
    calc (8 : ℝ) = (32 * m / ε) * (ε / (4 * m)) := by field_simp [hε0.ne', hm_pos.ne']; ring
      _ ≤ (32 * m / ε) * (ε * m * b ^ 4) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have ht_lt : (t : ℝ) < 8 / (ε * m * b ^ 4) + 1 := Nat.ceil_lt_add_one hval_pos.le
  have ht_le : (t : ℝ) ≤ 33 * m / ε := by
    have h1 : (1 : ℝ) ≤ m / ε := by
      rw [le_div_iff₀ hε0]
      linarith
    have hsum : 32 * m / ε + m / ε = 33 * m / ε := by ring
    linarith
  -- Lower bound on t via b^2 ≤ 1 / m
  have hb2_le : b ^ 2 ≤ 1 / m := coordBias_sq_le r
  have hb4_le : b ^ 4 ≤ 1 / m ^ 2 := by
    have hsq : (b ^ 2) ^ 2 ≤ (1 / m) ^ 2 := by
      nlinarith [sq_nonneg b]
    have h1 : (1 / m) ^ 2 = 1 / m ^ 2 := by field_simp [hm_pos.ne']
    have h2 : (b ^ 2) ^ 2 = b ^ 4 := by ring
    linarith
  have ht_ge_m : 8 * m / ε ≤ (t : ℝ) := by
    have hden_le : ε * m * b ^ 4 ≤ ε / m := by
      calc ε * m * b ^ 4 ≤ ε * m * (1 / m ^ 2) :=
            mul_le_mul_of_nonneg_left hb4_le (by positivity)
        _ = ε / m := by field_simp [hm_pos.ne']
    have hval_ge : 8 * m / ε ≤ 8 / (ε * m * b ^ 4) := by
      rw [le_div_iff₀ (show 0 < ε * m * b ^ 4 by positivity)]
      calc (8 * m / ε) * (ε * m * b ^ 4)
          ≤ (8 * m / ε) * (ε / m) := mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = 8 := by field_simp [hε0.ne', hm_pos.ne']
    linarith
  refine ⟨ht1, ht_ge_m, blockSet_density t r, ?_, ?_, ?_⟩
  · -- Unsmoothed Chebyshev bound
    have hcheb := conv2Avg_hklTest_ge (t := t) (r := r) ht1
    linarith
  · -- Affine-smoothed Markov bound
    intro a V hcod
    have hmark := conv2AffineAvg_hklTest_le (t := t) (r := r) ht1 a V
    have hcod_bound : 4 * (codim V : ℝ) / (n : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hn_pos]
      linarith
    linarith
  · -- Quantitative quadratic lower bound (ε^2 / 264) * t^2 ≤ ε * n / 8
    have hm_ge_t : ε * (t : ℝ) / 33 ≤ m := by
      have hmul : ε * (t : ℝ) ≤ 33 * m := by
        rwa [le_div_iff₀ hε0, mul_comm] at ht_le
      linarith
    rw [hn_eq]
    have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    calc (ε ^ 2 / 264) * (t : ℝ) ^ 2
        = (ε * (t : ℝ) / 8) * (ε * (t : ℝ) / 33) := by ring
      _ ≤ (ε * (t : ℝ) / 8) * m := mul_le_mul_of_nonneg_left hm_ge_t (by positivity)
      _ = ε * ((t : ℝ) * m) / 8 := by ring

end Erdos142Lean.KelleyMeka.HKLBarrier
