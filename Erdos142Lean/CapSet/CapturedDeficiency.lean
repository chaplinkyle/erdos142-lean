/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Deficiency captured by a subspace gives a coset increment of size `√D_K`

For a finite abelian group `G` and `0 ≤ g ≤ c` with `S = ∑ g`, `N = |G|`:

`c · S · (2S - cN) ≤ ∑_{x,y} g(x) g(y) g(-(x+y))`   (`le_tripleSum`).

Proof: write `g = c - h` with `0 ≤ h ≤ c` and expand; the only term not computable from `∑ h` is
`∑ h(x) h(y) h(-(x+y))`, which is at most `c (∑ h)²`. This is an elementary expansion.

Applied to the coset counts `g(x) = #(A ∩ (x + K))` of a subspace `K ≤ W` (a `ZMod 3`-space),
`∑_{x,y} g g g = |K|² · #{(a,b,c) ∈ A³ : a + b + c ∈ K}` (`tripleSum_cosetCount`). Writing
`#{a + b + c ∈ K} = (1 - D_K) |A|³ |K| / |W|` (by Fourier, `D_K = -∑_{ξ ∈ K^⊥, ξ ≠ 0} μ̂(ξ)³` is
the part of the 3AP deficiency seen by the frequencies in `K^⊥`), this gives

**some coset of `K` has density at least `α (1 + √D_K)`** (`exists_coset_increment_of_captured`).

So an E‴-type step follows from a subspace `K` of codimension `r` that captures deficiency
`D_K ≳ (r D / L)²`. No Fourier analysis is used in the proofs.
-/

namespace Erdos142Lean.Captured

open Finset

section Group

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `∑_{x,y} f(-(x+y)) = |G| ∑ f`. -/
lemma sum_sum_neg_add (f : G → ℝ) :
    ∑ x, ∑ y, f (-(x + y)) = Fintype.card G * ∑ z, f z := by
  have h : ∀ x : G, ∑ y, f (-(x + y)) = ∑ z, f z := fun x =>
    Fintype.sum_equiv ((Equiv.addLeft x).trans (Equiv.neg G)) _ _ (fun y => rfl)
  rw [Finset.sum_congr rfl (fun x _ => h x)]
  simp

/-- `∑_{x,y} a(x) f(-(x+y)) = (∑ a)(∑ f)`. -/
lemma sum_sum_mul_neg_add (a f : G → ℝ) :
    ∑ x, ∑ y, a x * f (-(x + y)) = (∑ x, a x) * ∑ z, f z := by
  have h : ∀ x : G, ∑ y, a x * f (-(x + y)) = a x * ∑ z, f z := fun x => by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv ((Equiv.addLeft x).trans (Equiv.neg G)) _ _ (fun y => rfl)
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_mul]

/-- `∑_{x,y} a(y) f(-(x+y)) = (∑ a)(∑ f)`. -/
lemma sum_sum_mul_neg_add' (a f : G → ℝ) :
    ∑ x, ∑ y, a y * f (-(x + y)) = (∑ x, a x) * ∑ z, f z := by
  rw [Finset.sum_comm]
  simpa [add_comm] using sum_sum_mul_neg_add a f

/-- **Large-value bound for the 3AP count of a bounded function.** If `0 ≤ g ≤ c` then
`c S (2S - cN) ≤ ∑_{x,y} g(x) g(y) g(-(x+y))` with `S = ∑ g`, `N = |G|`. -/
theorem le_tripleSum (g : G → ℝ) (c : ℝ) (h0 : ∀ x, 0 ≤ g x) (hc : ∀ x, g x ≤ c) :
    c * (∑ x, g x) * (2 * ∑ x, g x - c * Fintype.card G) ≤
      ∑ x, ∑ y, g x * g y * g (-(x + y)) := by
  set h : G → ℝ := fun x => c - g x with hh
  have hg : ∀ x, g x = c - h x := fun x => by simp [hh]
  have hh0 : ∀ x, 0 ≤ h x := fun x => by simp [hh, hc x]
  have hhc : ∀ x, h x ≤ c := fun x => by simp [hh, h0 x]
  set N : ℝ := (Fintype.card G : ℝ)
  set H : ℝ := ∑ x, h x
  have hS : ∑ x, g x = c * N - H := by
    simp only [hg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N, H]
    ring
  -- the cubic term
  have hcub : ∑ x, ∑ y, h x * h y * h (-(x + y)) ≤ c * H ^ 2 := by
    calc ∑ x, ∑ y, h x * h y * h (-(x + y)) ≤ ∑ x, ∑ y, h x * h y * c := by
          gcongr with x _ y _
          · exact mul_nonneg (hh0 x) (hh0 y)
          · exact hhc _
      _ = c * H ^ 2 := by
          simp only [H, sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          ring
  -- the quadratic and linear terms
  have e1 : ∑ x, ∑ y, h x * h y = H ^ 2 := by
    simp only [H, sq, Finset.sum_mul_sum]
  have e2 := sum_sum_mul_neg_add h h
  have e3 := sum_sum_mul_neg_add' h h
  have e4 := sum_sum_neg_add h
  have e5 : ∑ x : G, ∑ y : G, h x = N * H := by
    simp [Finset.sum_const, Finset.card_univ, N, H, Finset.mul_sum]
  have e6 : ∑ x : G, ∑ y : G, h y = N * H := by
    simp [Finset.sum_const, Finset.card_univ, N, H]
  have e7 : ∑ x : G, ∑ y : G, (1 : ℝ) = N ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ, N, sq]
  have expand : ∑ x, ∑ y, g x * g y * g (-(x + y)) =
      c ^ 3 * (∑ x : G, ∑ y : G, (1 : ℝ))
        - c ^ 2 * ((∑ x : G, ∑ y : G, h x) + (∑ x : G, ∑ y : G, h y)
            + ∑ x, ∑ y, h (-(x + y)))
        + c * ((∑ x, ∑ y, h x * h y) + (∑ x, ∑ y, h x * h (-(x + y)))
            + ∑ x, ∑ y, h y * h (-(x + y)))
        - ∑ x, ∑ y, h x * h y * h (-(x + y)) := by
    simp only [hg, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [expand, e1, e2, e3, e4, e5, e6, e7, hS]
  nlinarith [hcub]

end Group

section Coset

variable {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [Fintype W]

open Classical in
/-- The number of points of `A` in the coset `x + K`. -/
noncomputable def cosetCount (K : Submodule (ZMod 3) W) (A : Finset W) (x : W) : ℕ :=
  #(A.filter fun a => a - x ∈ K)

open Classical in
lemma card_filter_sub_mem_K (K : Submodule (ZMod 3) W) (a : W) :
    #(univ.filter fun x : W => a - x ∈ K) = Nat.card K := by
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := K)]
  refine Finset.card_bij' (fun x hx => (⟨a - x, (mem_filter.1 hx).2⟩ : K))
    (fun k _ => a - (k : W)) (fun _ _ => mem_univ _) (fun k _ => ?_) (fun x _ => ?_)
    (fun k _ => ?_)
  · simp
  · simp
  · ext; simp

open Classical in
/-- `∑_x #(A ∩ (x + K)) = |A| |K|`. -/
lemma sum_cosetCount (K : Submodule (ZMod 3) W) (A : Finset W) :
    ∑ x, (cosetCount K A x : ℝ) = #A * Nat.card K := by
  simp only [cosetCount, Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]
  have : ∀ a ∈ A, ∑ x : W, ((if a - x ∈ K then 1 else 0 : ℕ) : ℝ) = Nat.card K := by
    intro a _
    have := card_filter_sub_mem_K K a
    rw [Finset.card_filter] at this
    exact_mod_cast this
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]

open Classical in
/-- `∑_{x,y} g(x) g(y) g(-(x+y)) = |K|² #{(a, b, c) ∈ A³ : a + b + c ∈ K}` for the coset counts. -/
lemma tripleSum_cosetCount (K : Submodule (ZMod 3) W) (A : Finset W) :
    ∑ x, ∑ y, (cosetCount K A x : ℝ) * cosetCount K A y * cosetCount K A (-(x + y)) =
      (Nat.card K : ℝ) ^ 2 *
        ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a + b + c ∈ K then (1 : ℝ) else 0 := by
  set u : W → W → ℝ := fun a x => if a - x ∈ K then 1 else 0 with hu
  have hcount : ∀ x, (cosetCount K A x : ℝ) = ∑ a ∈ A, u a x := fun x => by
    unfold cosetCount; rw [Finset.card_filter]; push_cast; rfl
  have hK : ∀ a, ∑ x, u a x = Nat.card K := fun a => by
    have := card_filter_sub_mem_K K a
    rw [Finset.card_filter] at this
    simp only [hu]; exact_mod_cast this
  have key : ∀ a b c x y : W, u a x * u b y * u c (-(x + y)) =
      u a x * u b y * (if a + b + c ∈ K then 1 else 0) := by
    intro a b c x y
    simp only [hu]
    by_cases h1 : a - x ∈ K
    · by_cases h2 : b - y ∈ K
      · have e : a + b + c = (c - -(x + y)) + (a - x) + (b - y) := by abel
        have hiff : c - -(x + y) ∈ K ↔ a + b + c ∈ K := by
          rw [e, K.add_mem_iff_left h2, K.add_mem_iff_left h1]
        by_cases h3 : a + b + c ∈ K
        · rw [if_pos (hiff.2 h3), if_pos h3]
        · rw [if_neg ((not_congr hiff).2 h3), if_neg h3]
      · simp [h2]
    · simp [h1]
  have prod3 : ∀ x y : W, (∑ a ∈ A, u a x) * (∑ b ∈ A, u b y) * (∑ c ∈ A, u c (-(x + y))) =
      ∑ t ∈ A ×ˢ A ×ˢ A, u t.1 x * u t.2.1 y * u t.2.2 (-(x + y)) := by
    intro x y
    simp only [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]; arg 2; ext b; rw [Finset.sum_comm]
    exact Finset.sum_comm
  simp only [hcount, prod3, key]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
  have inner : ∀ t : W × W × W, ∑ x, ∑ y, u t.1 x * u t.2.1 y *
      (if t.1 + t.2.1 + t.2.2 ∈ K then (1 : ℝ) else 0) =
      (Nat.card K : ℝ) ^ 2 * (if t.1 + t.2.1 + t.2.2 ∈ K then 1 else 0) := by
    intro t
    have : ∑ x, ∑ y, u t.1 x * u t.2.1 y * (if t.1 + t.2.1 + t.2.2 ∈ K then (1 : ℝ) else 0) =
        (∑ x, u t.1 x) * (∑ y, u t.2.1 y) * (if t.1 + t.2.1 + t.2.2 ∈ K then 1 else 0) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
    rw [this, hK, hK]; ring
  rw [Finset.sum_congr rfl (fun t _ => inner t), ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_product]

open Classical in
/-- **Captured deficiency gives a coset increment.** If
`|W| · #{(a,b,c) ∈ A³ : a + b + c ∈ K} < (1 - δ²) |A|³ |K|`, i.e. the deficiency `D_K` seen by
`K^⊥` exceeds `δ²`, then some coset `x + K` meets `A` in more than `(1 + δ) |A| |K| / |W|`
points. -/
theorem exists_coset_increment_of_captured (K : Submodule (ZMod 3) W) (A : Finset W) (δ : ℝ)
    (h : (Fintype.card W : ℝ) *
        (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a + b + c ∈ K then (1 : ℝ) else 0) <
      (1 - δ ^ 2) * (#A : ℝ) ^ 3 * Nat.card K) :
    ∃ x, (1 + δ) * #A * Nat.card K < (cosetCount K A x : ℝ) * Fintype.card W := by
  by_contra hno
  push Not at hno
  have hN : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hKpos : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
  set c : ℝ := (1 + δ) * #A * Nat.card K / Fintype.card W
  have hc : ∀ x, (cosetCount K A x : ℝ) ≤ c := fun x => by
    rw [le_div_iff₀ hN]; exact hno x
  have hle := le_tripleSum (fun x => (cosetCount K A x : ℝ)) c (fun _ => Nat.cast_nonneg _) hc
  rw [sum_cosetCount, tripleSum_cosetCount] at hle
  set T := ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a + b + c ∈ K then (1 : ℝ) else 0
  set k : ℝ := (Nat.card K : ℝ)
  set N : ℝ := (Fintype.card W : ℝ)
  set s : ℝ := (#A : ℝ)
  -- `c s k (2 s k - c N) = (1 - δ²) s³ k³ / N`
  have hcalc : c * (s * k) * (2 * (s * k) - c * N) = (1 - δ ^ 2) * s ^ 3 * k ^ 3 / N := by
    simp only [c]; field_simp; ring
  rw [hcalc] at hle
  have h2 : (1 - δ ^ 2) * s ^ 3 * k ^ 3 ≤ N * (k ^ 2 * T) := by
    rwa [div_le_iff₀ hN, mul_comm _ N] at hle
  have h3 : k ^ 2 * (N * T) < k ^ 2 * ((1 - δ ^ 2) * s ^ 3 * k) :=
    mul_lt_mul_of_pos_left h (by positivity)
  nlinarith [h2, h3]

end Coset

end Erdos142Lean.Captured
