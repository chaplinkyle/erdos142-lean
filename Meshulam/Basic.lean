/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Meshulam's theorem for cap sets in `𝔽₃`-vector spaces

Fully proved, no placeholders. Proof: a character-free "Fourier" identity over the dual space
`Module.Dual (ZMod 3) V`. For a functional `f` with fibre counts `a_j = |A ∩ {f = j}|`,
* `3·#{(x,y,z) ∈ A³ : f x + f y + f z = 0} = |A|³ + ∏_j (3a_j - |A|)`  (`triple_fiber`),
* `∑_f ∏_j (3a_j - |A|) = 2|V|·#{x+y+z=0}`  (`sum_dual_triple`), `= 2|V||A|` for caps,
* `∑_f ∑_j (3a_j - |A|)² = 6|V||A|`  (Parseval, `sum_dual_pair`).
These give a hyperplane coset with `3a_j·|V| ≥ |A|·|V| + |A|² - |V|` (`exists_increment`),
i.e. density `α' ≥ α + α² - 1/|V|`, and induction on dimension gives
`|A|·(n+1) ≤ 3^(n+1)` (`meshulam`).
-/

set_option linter.unusedSectionVars false

namespace Meshulam

open Finset

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

local notation "𝔻" => Module.Dual (ZMod 3) V

lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ i : ZMod 3, f i = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

lemma three_smul_eq_zero (y : V) : (3 : ℕ) • y = 0 := by
  have : ((3 : ℕ) : ZMod 3) • y = 0 := by simp; exact Or.inl rfl
  rwa [Nat.cast_smul_eq_nsmul] at this

/-- In characteristic 3, `x + y + z = 0 ↔ x + z = y + y`. -/
lemma add_add_eq_zero_iff (x y z : V) : x + y + z = 0 ↔ x + z = y + y := by
  have h3 := three_smul_eq_zero y
  have : (3:ℕ) • y = y + y + y := by simp [succ_nsmul, add_assoc]
  constructor
  · intro h
    have : x + z = -y := by rw [← sub_eq_zero]; rw [← h]; abel
    rw [this]; rw [neg_eq_iff_add_eq_zero]; rw [← ‹(3:ℕ) • y = _›.symm.trans h3] ; abel
  · intro h
    calc x + y + z = (x + z) + y := by abel
      _ = (3:ℕ) • y := by rw [h, ‹(3:ℕ) • y = _›]
      _ = 0 := h3


section Count

variable [DecidableEq V] [Fintype (Module.Dual (ZMod 3) V)]

omit [DecidableEq V] in
lemma card_fiber_eq (w : V) (g : Module.Dual (ZMod 3) V) (hg : g w = 1) (j : ZMod 3) :
    #{f : Module.Dual (ZMod 3) V | f w = j} = #{f : Module.Dual (ZMod 3) V | f w = 0} := by
  classical
  refine Finset.card_bij (fun f _ => f - j • g) ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    simp [hf, hg]
  · intro a _ b _ h
    simpa using h
  · intro f hf
    refine ⟨f + j • g, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    simp [hf, hg]

/-- Counting linear functionals vanishing at `w`. -/
lemma three_mul_card_ker (w : V) :
    (3 * #{f : Module.Dual (ZMod 3) V | f w = 0} : ℤ) =
      Fintype.card (Module.Dual (ZMod 3) V) +
        if w = 0 then 2 * Fintype.card (Module.Dual (ZMod 3) V) else 0 := by
  classical
  by_cases hw : w = 0
  · subst hw
    simp [Finset.filter_true_of_mem]
    ring
  · rw [if_neg hw, Nat.cast_zero, add_zero]
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one (ZMod 3) hw
    have h := Finset.card_eq_sum_card_fiberwise (f := fun f : Module.Dual (ZMod 3) V => f w)
      (s := univ) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
    rw [sum_zmod3, card_fiber_eq w g hg 1, card_fiber_eq w g hg 2, card_univ] at h
    rw [h]; push_cast; ring

end Count

/-- The addition facts in `ZMod 3` needed below, proved by `rfl` (kernel reduction). -/
lemma zmod3_facts :
    ((0 : ZMod 3) + 0 + 0 = 0) ∧ ((0 : ZMod 3) + 1 + 2 = 0) ∧ ((0 : ZMod 3) + 2 + 1 = 0) ∧
    ((1 : ZMod 3) + 0 + 2 = 0) ∧ ((1 : ZMod 3) + 1 + 1 = 0) ∧ ((1 : ZMod 3) + 2 + 0 = 0) ∧
    ((2 : ZMod 3) + 0 + 1 = 0) ∧ ((2 : ZMod 3) + 1 + 0 = 0) ∧ ((2 : ZMod 3) + 2 + 2 = 0) ∧
    ((0 : ZMod 3) + 0 + 1 ≠ 0) ∧ ((0 : ZMod 3) + 0 + 2 ≠ 0) ∧ ((0 : ZMod 3) + 1 + 0 ≠ 0) ∧
    ((0 : ZMod 3) + 1 + 1 ≠ 0) ∧ ((0 : ZMod 3) + 2 + 0 ≠ 0) ∧ ((0 : ZMod 3) + 2 + 2 ≠ 0) ∧
    ((1 : ZMod 3) + 0 + 0 ≠ 0) ∧ ((1 : ZMod 3) + 0 + 1 ≠ 0) ∧ ((1 : ZMod 3) + 1 + 0 ≠ 0) ∧
    ((1 : ZMod 3) + 1 + 2 ≠ 0) ∧ ((1 : ZMod 3) + 2 + 1 ≠ 0) ∧ ((1 : ZMod 3) + 2 + 2 ≠ 0) ∧
    ((2 : ZMod 3) + 0 + 0 ≠ 0) ∧ ((2 : ZMod 3) + 0 + 2 ≠ 0) ∧ ((2 : ZMod 3) + 1 + 1 ≠ 0) ∧
    ((2 : ZMod 3) + 1 + 2 ≠ 0) ∧ ((2 : ZMod 3) + 2 + 0 ≠ 0) ∧ ((2 : ZMod 3) + 2 + 1 ≠ 0) ∧
    ((0 : ZMod 3) ≠ 1) ∧ ((0 : ZMod 3) ≠ 2) ∧ ((1 : ZMod 3) ≠ 0) ∧ ((1 : ZMod 3) ≠ 2) ∧
    ((2 : ZMod 3) ≠ 0) ∧ ((2 : ZMod 3) ≠ 1) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

section Fiber

variable [DecidableEq V]

/-- Fibre counts of a map `g : V → ZMod 3` restricted to `A`. -/
def cnt (g : V → ZMod 3) (A : Finset V) (j : ZMod 3) : ℕ := #{x ∈ A | g x = j}

omit [DecidableEq V] in
lemma fiber_sum (g : V → ZMod 3) (A : Finset V) (φ : ZMod 3 → ℤ) :
    ∑ x ∈ A, φ (g x) = ∑ j, (cnt g A j : ℤ) * φ j := by
  rw [← Finset.sum_fiberwise A g (fun x => φ (g x))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => φ j) (fun x hx => by rw [(mem_filter.1 hx).2]),
    sum_const, nsmul_eq_mul, cnt]

omit [DecidableEq V] in
lemma sum_cnt (g : V → ZMod 3) (A : Finset V) :
    (cnt g A 0 : ℤ) + cnt g A 1 + cnt g A 2 = #A := by
  have := fiber_sum g A (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, sum_zmod3] at this
  exact_mod_cast this.symm

omit [DecidableEq V] in
/-- The key per-functional identity: `3 N_g = |A|^3 + ∏_j (3 a_j - |A|)`. -/
lemma triple_fiber (g : V → ZMod 3) (A : Finset V) :
    3 * (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, if g x + g y + g z = 0 then (1 : ℤ) else 0) =
      (#A : ℤ) ^ 3 + (3 * cnt g A 0 - #A) * (3 * cnt g A 1 - #A) * (3 * cnt g A 2 - #A) := by
  have hz : ∀ i j : ZMod 3, ∑ z ∈ A, (if i + j + g z = 0 then (1 : ℤ) else 0) =
      ∑ k, (cnt g A k : ℤ) * (if i + j + k = 0 then 1 else 0) :=
    fun i j => fiber_sum g A (fun k => if i + j + k = 0 then 1 else 0)
  simp_rw [hz]
  have hy : ∀ i : ZMod 3, ∑ y ∈ A, ∑ k, (cnt g A k : ℤ) * (if i + g y + k = 0 then 1 else 0) =
      ∑ j, (cnt g A j : ℤ) * ∑ k, (cnt g A k : ℤ) * (if i + j + k = 0 then 1 else 0) :=
    fun i => fiber_sum g A (fun j => ∑ k, (cnt g A k : ℤ) * (if i + j + k = 0 then 1 else 0))
  simp_rw [hy]
  rw [fiber_sum g A (fun i => ∑ j, (cnt g A j : ℤ) *
      ∑ k, (cnt g A k : ℤ) * (if i + j + k = 0 then 1 else 0))]
  rw [← sum_cnt g A]
  simp only [sum_zmod3]
  simp only [zmod3_facts, ↓reduceIte, mul_one, mul_zero]
  ring

omit [DecidableEq V] in
lemma pair_fiber (g : V → ZMod 3) (A : Finset V) :
    (∑ x ∈ A, ∑ y ∈ A, if g x = g y then (1 : ℤ) else 0) =
      (cnt g A 0 : ℤ) ^ 2 + (cnt g A 1 : ℤ) ^ 2 + (cnt g A 2 : ℤ) ^ 2 := by
  have hy : ∀ i : ZMod 3, ∑ y ∈ A, (if i = g y then (1 : ℤ) else 0) =
      ∑ k, (cnt g A k : ℤ) * (if i = k then 1 else 0) :=
    fun i => fiber_sum g A (fun k => if i = k then 1 else 0)
  simp_rw [hy]
  rw [fiber_sum g A (fun i => ∑ k, (cnt g A k : ℤ) * (if i = k then 1 else 0))]
  simp only [sum_zmod3]
  simp only [zmod3_facts, ↓reduceIte, mul_one, mul_zero]
  ring

end Fiber

lemma alg_pos (x y t : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxt : x ≤ t) (hyt : y ≤ t) :
    3 * (x * y * (x + y)) ≤ t * (x ^ 2 + y ^ 2 + (x + y) ^ 2) := by
  nlinarith [mul_nonneg (mul_nonneg hx hy) (by linarith : (0:ℤ) ≤ 2 * t - x - y),
    mul_nonneg (by linarith : (0:ℤ) ≤ t) (sq_nonneg (x - y))]

lemma alg (b0 b1 b2 t : ℤ) (hs : b0 + b1 + b2 = 0) (h0 : b0 ≤ t) (h1 : b1 ≤ t) (h2 : b2 ≤ t) :
    -3 * (b0 * b1 * b2) ≤ t * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
  have ht : 0 ≤ t := by linarith
  have hQ : 0 ≤ t * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by positivity
  rcases le_total 0 b0 with ha | ha <;> rcases le_total 0 b1 with hb | hb <;>
    rcases le_total 0 b2 with hc | hc
  · nlinarith [mul_nonneg (mul_nonneg ha hb) hc]
  · have := alg_pos b0 b1 t ha hb h0 h1
    have e : b2 = -(b0 + b1) := by linarith
    subst e; nlinarith
  · have := alg_pos b0 b2 t ha hc h0 h2
    have e : b1 = -(b0 + b2) := by linarith
    subst e; nlinarith
  · nlinarith [mul_nonneg (mul_nonneg ha (neg_nonneg.2 hb)) (neg_nonneg.2 hc)]
  · have := alg_pos b1 b2 t hb hc h1 h2
    have e : b0 = -(b1 + b2) := by linarith
    subst e; nlinarith
  · nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 ha) hb) (neg_nonneg.2 hc)]
  · nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 ha) (neg_nonneg.2 hb)) hc]
  · have e0 : b0 = 0 := by linarith
    have e1 : b1 = 0 := by linarith
    subst e0 e1; simp at hQ ⊢; nlinarith

/-- In a cap set, the only solutions of `x + y + z = 0` are the trivial ones. -/
lemma cap_triple [DecidableEq V] (A : Finset V) (hA : ThreeAPFree (A : Set V)) :
    (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, if x + y + z = 0 then (1 : ℤ) else 0) = #A := by
  have key : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, (x + y + z = 0 ↔ (y = x ∧ z = x)) := by
    intro x hx y hy z hz
    constructor
    · intro h
      have h' := (add_add_eq_zero_iff x y z).1 h
      have hxy : x = y := hA hx hy hz h'
      subst hxy
      refine ⟨rfl, ?_⟩
      exact (add_left_cancel h').symm ▸ rfl
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      exact (add_add_eq_zero_iff x x x).2 rfl
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_congr rfl (g := fun y => ∑ z ∈ A, if y = x ∧ z = x then (1 : ℤ) else 0)
    (fun y hy => Finset.sum_congr rfl fun z hz => if_congr (key x hx y hy z hz) rfl rfl)]
  simp_rw [ite_and]
  simp [Finset.sum_ite_eq', hx]

section Global

variable [DecidableEq V] [Fintype (Module.Dual (ZMod 3) V)]

local notation "D" => (Fintype.card (Module.Dual (ZMod 3) V) : ℤ)

/-- Triple-sum identity summed over all functionals. -/
lemma sum_dual_triple (A : Finset V) :
    ∑ f : Module.Dual (ZMod 3) V,
        3 * (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, if f x + f y + f z = 0 then (1 : ℤ) else 0) =
      D * (#A : ℤ) ^ 3 + 2 * D * ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, if x + y + z = 0 then (1 : ℤ) else 0 := by
  have key : ∀ x y z : V, (∑ f : Module.Dual (ZMod 3) V,
      3 * (if f x + f y + f z = 0 then (1 : ℤ) else 0)) =
      D + 2 * D * (if x + y + z = 0 then 1 else 0) := by
    intro x y z
    rw [← Finset.mul_sum]
    simp_rw [← map_add]
    rw [Finset.sum_boole, three_mul_card_ker]
    split_ifs <;> simp
  calc _ = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ∑ f : Module.Dual (ZMod 3) V,
        3 * (if f x + f y + f z = 0 then (1 : ℤ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        simp_rw [key, Finset.sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
        ring

/-- Parseval-type identity summed over all functionals. -/
lemma sum_dual_pair (A : Finset V) :
    ∑ f : Module.Dual (ZMod 3) V,
        3 * (∑ x ∈ A, ∑ y ∈ A, if f x = f y then (1 : ℤ) else 0) =
      D * (#A : ℤ) ^ 2 + 2 * D * #A := by
  have key : ∀ x y : V, (∑ f : Module.Dual (ZMod 3) V,
      3 * (if f x = f y then (1 : ℤ) else 0)) =
      D + 2 * D * (if x - y = 0 then 1 else 0) := by
    intro x y
    rw [← Finset.mul_sum]
    have : ∀ f : Module.Dual (ZMod 3) V, (f x = f y) ↔ f (x - y) = 0 := by
      intro f; rw [map_sub, sub_eq_zero]
    simp_rw [this]
    rw [Finset.sum_boole, three_mul_card_ker]
    split_ifs <;> simp
  calc _ = ∑ x ∈ A, ∑ y ∈ A, ∑ f : Module.Dual (ZMod 3) V,
        3 * (if f x = f y then (1 : ℤ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        simp_rw [key, sub_eq_zero, Finset.sum_add_distrib, ← Finset.mul_sum, sum_const,
          nsmul_eq_mul]
        simp [Finset.sum_ite_eq]
        ring

/-- **Meshulam density-increment step** (integer form). If `A` is a cap set, some nonzero
functional `f` and level `j` satisfy `|A|^2 - D ≤ (3·|A ∩ {f = j}| - |A|)·D`, where `D` is the
number of functionals (`= |V|`). -/
theorem exists_increment (A : Finset V) (hA : ThreeAPFree (A : Set V))
    (hne : ∃ f : Module.Dual (ZMod 3) V, f ≠ 0) :
    ∃ f : Module.Dual (ZMod 3) V, f ≠ 0 ∧ ∃ j : ZMod 3,
      (#A : ℤ) ^ 2 - D ≤ (3 * cnt f A j - #A) * D := by
  classical
  set s : ℤ := (#A : ℤ) with hs_def
  let P : Module.Dual (ZMod 3) V → ℤ := fun f =>
    (3 * cnt f A 0 - s) * (3 * cnt f A 1 - s) * (3 * cnt f A 2 - s)
  let Q : Module.Dual (ZMod 3) V → ℤ := fun f =>
    (3 * cnt f A 0 - s) ^ 2 + (3 * cnt f A 1 - s) ^ 2 + (3 * cnt f A 2 - s) ^ 2
  have hP : ∑ f, P f = 2 * D * s := by
    have h := sum_dual_triple A
    simp_rw [triple_fiber, cap_triple A hA] at h
    rw [Finset.sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
    simp only [P]
    linarith
  have hQ : ∑ f, Q f = 6 * D * s := by
    have h := sum_dual_pair A
    simp_rw [pair_fiber] at h
    have hQf : ∀ f : Module.Dual (ZMod 3) V, Q f =
        3 * (3 * ((cnt f A 0 : ℤ) ^ 2 + (cnt f A 1 : ℤ) ^ 2 + (cnt f A 2 : ℤ) ^ 2)) - 3 * s ^ 2 := by
      intro f
      have := sum_cnt (⇑f) A
      rw [← hs_def] at this
      simp only [Q]
      linear_combination (-6 * s) * this
    simp_rw [hQf]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h, sum_const, card_univ, nsmul_eq_mul]
    ring
  obtain ⟨f₁, hf₁⟩ := hne
  have hSne : ((univ.filter (fun f : Module.Dual (ZMod 3) V => f ≠ 0)) ×ˢ
      (univ : Finset (ZMod 3))).Nonempty := ⟨(f₁, 0), by simp [hf₁]⟩
  obtain ⟨⟨f₀, j₀⟩, hmem, hmax⟩ := Finset.exists_max_image _
    (fun p : Module.Dual (ZMod 3) V × ZMod 3 => 3 * (cnt p.1 A p.2 : ℤ) - s) hSne
  simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hmem
  set M : ℤ := 3 * (cnt f₀ A j₀ : ℤ) - s with hM
  have hbound : ∀ f : Module.Dual (ZMod 3) V, f ≠ 0 → ∀ j, 3 * (cnt f A j : ℤ) - s ≤ M := by
    intro f hf j
    exact hmax (f, j) (by simp [hf])
  have hM0 : 0 ≤ M := by
    have h0 := hbound f₀ hmem 0
    have h1 := hbound f₀ hmem 1
    have h2 := hbound f₀ hmem 2
    have := sum_cnt (⇑f₀) A
    linarith
  have hs0 : 0 ≤ s := by positivity
  have hD0 : 0 ≤ D := by positivity
  have hnn : ∀ f ∈ (univ : Finset (Module.Dual (ZMod 3) V)), 0 ≤ M * Q f + 3 * P f := by
    intro f _
    by_cases hf : f = 0
    · subst hf
      have c0 : (cnt (⇑(0 : Module.Dual (ZMod 3) V)) A 0 : ℤ) = s := by
        simp [cnt, hs_def]
      have c1 : (cnt (⇑(0 : Module.Dual (ZMod 3) V)) A 1 : ℤ) = 0 := by
        simp [cnt]
      have c2 : (cnt (⇑(0 : Module.Dual (ZMod 3) V)) A 2 : ℤ) = 0 := by
        simp [cnt, zmod3_facts]
      simp only [P, Q, c0, c1, c2]
      nlinarith [mul_nonneg hM0 (sq_nonneg s), pow_nonneg hs0 3]
    · have := alg _ _ _ M (by have := sum_cnt (⇑f) A; linarith)
        (hbound f hf 0) (hbound f hf 1) (hbound f hf 2)
      simp only [P, Q]
      linarith
  have hsingle := Finset.single_le_sum hnn (mem_univ (0 : Module.Dual (ZMod 3) V))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP, hQ] at hsingle
  have c0 : (cnt (⇑(0 : Module.Dual (ZMod 3) V)) A 0 : ℤ) = s := by
    simp [cnt, hs_def]
  have c1 : (cnt (⇑(0 : Module.Dual (ZMod 3) V)) A 1 : ℤ) = 0 := by
    simp [cnt]
  have c2 : (cnt (⇑(0 : Module.Dual (ZMod 3) V)) A 2 : ℤ) = 0 := by
    simp [cnt, zmod3_facts]
  simp only [P, Q, c0, c1, c2] at hsingle
  refine ⟨f₀, hmem, j₀, ?_⟩
  rw [← hM]
  rcases hs0.eq_or_lt with h | h
  · rw [← h]; nlinarith
  · have : M * s + s ^ 2 ≤ D * (M + 1) := by
      by_contra hc
      push Not at hc
      nlinarith
    nlinarith

end Global

section Hyperplane

/-- A level set `{f = j}` of a cap set embeds as a cap set in `ker f`. -/
lemma exists_cap_in_ker [Fintype V] [DecidableEq V] (A : Finset V) (hA : ThreeAPFree (A : Set V))
    (f : Module.Dual (ZMod 3) V) (hf : f ≠ 0) (j : ZMod 3) :
    ∃ B : Finset (LinearMap.ker f), ThreeAPFree (B : Set (LinearMap.ker f)) ∧ #B = cnt f A j := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h; push Not at h; exact hf (LinearMap.ext h)
  set x₀ : V := (j * (f v)⁻¹) • v with hx₀
  have hfx₀ : f x₀ = j := by
    rw [hx₀, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]
  refine ⟨univ.filter (fun y : LinearMap.ker f => (y : V) + x₀ ∈ A), ?_, ?_⟩
  · intro a ha b hb c hc habc
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb hc
    have h := hA ha hb hc (by
      have := congrArg Subtype.val habc
      simp only [Submodule.coe_add] at this
      rw [show (a : V) + x₀ + ((c : V) + x₀) = (a + c : V) + (x₀ + x₀) by abel, this]
      abel)
    exact Subtype.ext (add_right_cancel h)
  · unfold cnt
    refine Finset.card_bij (fun y _ => (y : V) + x₀) ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      refine ⟨hy, ?_⟩
      rw [map_add, LinearMap.mem_ker.1 y.2, zero_add, hfx₀]
    · intro a _ b _ h
      exact Subtype.ext (add_right_cancel h)
    · intro x hx
      simp only [mem_filter] at hx
      refine ⟨⟨x - x₀, by rw [LinearMap.mem_ker, map_sub, hx.2, hfx₀, sub_self]⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]; simpa using hx.1
      · simp

lemma finrank_ker (f : Module.Dual (ZMod 3) V) (hf : f ≠ 0) [Module.Finite (ZMod 3) V] :
    Module.finrank (ZMod 3) (LinearMap.ker f) + 1 = Module.finrank (ZMod 3) V := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  have hr : LinearMap.range f = ⊤ := by
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra h; push Not at h; exact hf (LinearMap.ext h)
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨(c * (f v)⁻¹) • v, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]⟩
  rw [hr, finrank_top, Module.finrank_self] at h
  omega

end Hyperplane

lemma three_pow_ge (d : ℕ) (hd : 3 ≤ d) : d * (d + 1) ≤ 3 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

/-- Arithmetic heart of the iteration. -/
lemma iter_arith (d s c N : ℤ) (hd : 3 ≤ d) (hN : d * (d + 1) ≤ N) (hs0 : 0 ≤ s)
    (hs : 3 * N < s * (d + 1)) (hcd : c * d ≤ N)
    (hinc : s ^ 2 - N ≤ (3 * c - s) * N) : False := by
  have hNpos : 0 < N := by nlinarith
  have h1 : d * (s * N + s ^ 2 - N) ≤ 3 * N ^ 2 := by
    have := mul_le_mul_of_nonneg_left hinc (by linarith : (0:ℤ) ≤ d)
    nlinarith
  set m := d + 1 with hm
  set u := s * m with hu
  have h2 : d * (u * N * m + u ^ 2 - N * m ^ 2) ≤ 3 * N ^ 2 * m ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg m)
    have e : m ^ 2 * (d * (s * N + s ^ 2 - N)) = d * (u * N * m + u ^ 2 - N * m ^ 2) := by
      rw [hu]; ring
    nlinarith
  have hm0 : 0 < m := by linarith
  have h3 : 3 * N ^ 2 * m + 9 * N ^ 2 < u * N * m + u ^ 2 := by
    have hu3 : 3 * N < u := hs
    nlinarith [mul_lt_mul_of_pos_right hu3 (mul_pos hNpos hm0)]
  have h4 : d * (3 * N ^ 2 * m + 9 * N ^ 2 - N * m ^ 2) < 3 * N ^ 2 * m ^ 2 := by
    have : d * (3 * N ^ 2 * m + 9 * N ^ 2 - N * m ^ 2) < d * (u * N * m + u ^ 2 - N * m ^ 2) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  have h5 : N * (3 * N * (2 * d - 1) - d * (d + 1) ^ 2) < 0 := by
    rw [hm] at h4; nlinarith
  have h6 : 3 * N * (2 * d - 1) - d * (d + 1) ^ 2 < 0 := by
    by_contra h; push Not at h; nlinarith
  nlinarith

/-- **Meshulam's theorem** (dimension-free form): a cap set in an `𝔽₃`-vector space of
dimension `d` has at most `3^(d+1)/(d+1)` elements. -/
theorem meshulam_finrank (d : ℕ) :
    ∀ (W : Type*) [AddCommGroup W] [Module (ZMod 3) W] [Finite W],
      Module.finrank (ZMod 3) W = d → ∀ A : Finset W, ThreeAPFree (A : Set W) →
        #A * (d + 1) ≤ 3 ^ (d + 1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro W _ _ _ hdim A hA
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hcard : Fintype.card W = 3 ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := W), ZMod.card, hdim]
  have hAle : #A ≤ 3 ^ d := hcard ▸ Finset.card_le_univ A
  by_cases hd : d ≤ 2
  · calc #A * (d + 1) ≤ 3 ^ d * 3 := Nat.mul_le_mul hAle (by omega)
      _ = 3 ^ (d + 1) := (pow_succ 3 d).symm
  push Not at hd
  by_contra hcon
  push Not at hcon
  have : Finite (Module.Dual (ZMod 3) W) := Module.finite_of_finite (ZMod 3)
  let _ : Fintype (Module.Dual (ZMod 3) W) := Fintype.ofFinite _
  have hDcard : Fintype.card (Module.Dual (ZMod 3) W) = 3 ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := Module.Dual (ZMod 3) W), ZMod.card,
      Subspace.dual_finrank_eq, hdim]
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ZMod 3) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one (ZMod 3) hv
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  obtain ⟨f, hf, j, hinc⟩ := exists_increment A hA ⟨g, hg0⟩
  obtain ⟨B, hB, hBcard⟩ := exists_cap_in_ker A hA f hf j
  have hker := finrank_ker f hf
  have hIH := ih (d - 1) (by omega) (LinearMap.ker f) (by omega) B hB
  rw [show d - 1 + 1 = d by omega, hBcard] at hIH
  rw [hDcard] at hinc
  exact iter_arith d #A (cnt f A j) (3 ^ d) (by exact_mod_cast hd)
    (by exact_mod_cast three_pow_ge d hd) (by positivity)
    (by rw [pow_succ] at hcon; linarith)
    (by exact_mod_cast hIH) (by push_cast at hinc ⊢; linarith)

/-- **Meshulam's theorem** for `(ZMod 3)^n`: `|A| · (n + 1) ≤ 3^(n+1)`, i.e.
`|A| ≤ 3 · 3^n / (n + 1)`. -/
theorem meshulam (n : ℕ) (A : Finset (Fin n → ZMod 3)) (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    #A * (n + 1) ≤ 3 ^ (n + 1) :=
  meshulam_finrank n (Fin n → ZMod 3) (by simp) A hA

/-- Natural-division form: `|A| ≤ 3^(n+1) / (n+1)`. -/
theorem meshulam_nat_div (n : ℕ) (A : Finset (Fin n → ZMod 3))
    (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) : #A ≤ 3 ^ (n + 1) / (n + 1) :=
  (Nat.le_div_iff_mul_le (Nat.succ_pos n)).2 (meshulam n A hA)

/-- Real form: `|A| ≤ 3 · 3^n / n` for `n ≥ 1`. -/
theorem meshulam_real (n : ℕ) (hn : 1 ≤ n) (A : Finset (Fin n → ZMod 3))
    (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    (#A : ℝ) ≤ 3 * 3 ^ n / n := by
  have h := meshulam n A hA
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn']
  have : (#A : ℝ) * (n + 1) ≤ 3 ^ (n + 1) := by exact_mod_cast h
  have hA0 : (0 : ℝ) ≤ #A := by positivity
  nlinarith [pow_succ (3 : ℝ) n]

end Meshulam
