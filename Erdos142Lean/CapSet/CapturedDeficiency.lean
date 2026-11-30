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

/-- **Asymmetric large-value bound.** For `0 ≤ gᵢ ≤ cᵢ` with sums `Sᵢ`, writing `Hᵢ = cᵢ N - Sᵢ`,
`c₁c₂c₃N² - N(c₂c₃H₁ + c₁c₃H₂ + c₁c₂H₃) + c₂H₁H₃ + c₁H₂H₃ ≤ ∑_{x,y} g₁(x) g₂(y) g₃(-(x+y))`. -/
theorem le_tripleSum₃ (g₁ g₂ g₃ : G → ℝ) (c₁ c₂ c₃ : ℝ)
    (h₁ : ∀ x, 0 ≤ g₁ x ∧ g₁ x ≤ c₁) (h₂ : ∀ x, 0 ≤ g₂ x ∧ g₂ x ≤ c₂)
    (h₃ : ∀ x, 0 ≤ g₃ x ∧ g₃ x ≤ c₃) :
    let N : ℝ := Fintype.card G
    let H₁ := c₁ * N - ∑ x, g₁ x
    let H₂ := c₂ * N - ∑ x, g₂ x
    let H₃ := c₃ * N - ∑ x, g₃ x
    c₁ * c₂ * c₃ * N ^ 2 - N * (c₂ * c₃ * H₁ + c₁ * c₃ * H₂ + c₁ * c₂ * H₃)
        + c₂ * H₁ * H₃ + c₁ * H₂ * H₃ ≤
      ∑ x, ∑ y, g₁ x * g₂ y * g₃ (-(x + y)) := by
  intro N H₁ H₂ H₃
  set k₁ : G → ℝ := fun x => c₁ - g₁ x
  set k₂ : G → ℝ := fun x => c₂ - g₂ x
  set k₃ : G → ℝ := fun x => c₃ - g₃ x
  have e₁ : H₁ = ∑ x, k₁ x := by
    simp only [H₁, k₁, N, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]; ring
  have e₂ : H₂ = ∑ x, k₂ x := by
    simp only [H₂, k₂, N, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]; ring
  have e₃ : H₃ = ∑ x, k₃ x := by
    simp only [H₃, k₃, N, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]; ring
  have hcub : ∑ x, ∑ y, k₁ x * k₂ y * k₃ (-(x + y)) ≤ c₃ * (H₁ * H₂) := by
    calc ∑ x, ∑ y, k₁ x * k₂ y * k₃ (-(x + y)) ≤ ∑ x, ∑ y, k₁ x * k₂ y * c₃ := by
          gcongr with x _ y _
          · exact mul_nonneg (by simp [k₁, (h₁ x).2]) (by simp [k₂, (h₂ y).2])
          · simp [k₃, (h₃ _).1]
      _ = c₃ * (H₁ * H₂) := by
          rw [e₁, e₂, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
  have f1 : ∑ x : G, ∑ y : G, (1 : ℝ) = N ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ, N, sq]
  have f2 : ∑ x : G, ∑ y : G, k₁ x = N * H₁ := by
    rw [e₁]; simp [Finset.sum_const, Finset.card_univ, N, Finset.mul_sum]
  have f3 : ∑ x : G, ∑ y : G, k₂ y = N * H₂ := by
    rw [e₂]; simp [Finset.sum_const, Finset.card_univ, N]
  have f4 : ∑ x, ∑ y, k₃ (-(x + y)) = N * H₃ := by rw [e₃]; exact sum_sum_neg_add k₃
  have f5 : ∑ x, ∑ y, k₁ x * k₂ y = H₁ * H₂ := by rw [e₁, e₂, Finset.sum_mul_sum]
  have f6 : ∑ x, ∑ y, k₁ x * k₃ (-(x + y)) = H₁ * H₃ := by
    rw [e₁, e₃]; exact sum_sum_mul_neg_add k₁ k₃
  have f7 : ∑ x, ∑ y, k₂ y * k₃ (-(x + y)) = H₂ * H₃ := by
    rw [e₂, e₃]; exact sum_sum_mul_neg_add' k₂ k₃
  have expand : ∑ x, ∑ y, g₁ x * g₂ y * g₃ (-(x + y)) =
      c₁ * c₂ * c₃ * (∑ x : G, ∑ y : G, (1 : ℝ))
        - c₂ * c₃ * (∑ x : G, ∑ y : G, k₁ x) - c₁ * c₃ * (∑ x : G, ∑ y : G, k₂ y)
        - c₁ * c₂ * (∑ x, ∑ y, k₃ (-(x + y)))
        + c₃ * (∑ x, ∑ y, k₁ x * k₂ y) + c₂ * (∑ x, ∑ y, k₁ x * k₃ (-(x + y)))
        + c₁ * (∑ x, ∑ y, k₂ y * k₃ (-(x + y)))
        - ∑ x, ∑ y, k₁ x * k₂ y * k₃ (-(x + y)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [k₁, k₂, k₃]; ring
  rw [expand, f1, f2, f3, f4, f5, f6, f7]
  nlinarith [hcub]

/-- **Asymmetric increment.** If `0 ≤ gᵢ` with means `mᵢ = Sᵢ/N` and
`∑_{x,y} g₁(x) g₂(y) g₃(-(x+y)) < (1 - δ²) N² m₁ m₂ m₃`, then some `gᵢ` exceeds
`(1 + δ) mᵢ` somewhere. This is the form an iteration over coset triples needs. -/
theorem exists_large_of_tripleSum₃_lt (g₁ g₂ g₃ : G → ℝ) (h0 : ∀ x, 0 ≤ g₁ x ∧ 0 ≤ g₂ x ∧ 0 ≤ g₃ x)
    (δ : ℝ)
    (h : ∑ x, ∑ y, g₁ x * g₂ y * g₃ (-(x + y)) <
      (1 - δ ^ 2) * (Fintype.card G : ℝ) ^ 2 *
        ((∑ x, g₁ x) / Fintype.card G) * ((∑ x, g₂ x) / Fintype.card G) *
          ((∑ x, g₃ x) / Fintype.card G)) :
    ∃ x, (1 + δ) * ((∑ x, g₁ x) / Fintype.card G) < g₁ x ∨
      (1 + δ) * ((∑ x, g₂ x) / Fintype.card G) < g₂ x ∨
      (1 + δ) * ((∑ x, g₃ x) / Fintype.card G) < g₃ x := by
  by_contra hno
  push Not at hno
  set N : ℝ := (Fintype.card G : ℝ)
  have hN : 0 < N := by simp only [N]; exact_mod_cast Fintype.card_pos
  set m₁ := (∑ x, g₁ x) / N
  set m₂ := (∑ x, g₂ x) / N
  set m₃ := (∑ x, g₃ x) / N
  have hle := le_tripleSum₃ g₁ g₂ g₃ ((1 + δ) * m₁) ((1 + δ) * m₂) ((1 + δ) * m₃)
    (fun x => ⟨(h0 x).1, (hno x).1⟩) (fun x => ⟨(h0 x).2.1, (hno x).2.1⟩)
    (fun x => ⟨(h0 x).2.2, (hno x).2.2⟩)
  simp only at hle
  have s₁ : ∑ x, g₁ x = m₁ * N := by simp only [m₁]; field_simp
  have s₂ : ∑ x, g₂ x = m₂ * N := by simp only [m₂]; field_simp
  have s₃ : ∑ x, g₃ x = m₃ * N := by simp only [m₃]; field_simp
  rw [s₁, s₂, s₃] at hle
  have : (1 - δ ^ 2) * N ^ 2 * m₁ * m₂ * m₃ ≤ ∑ x, ∑ y, g₁ x * g₂ y * g₃ (-(x + y)) := by
    convert hle using 1; ring
  linarith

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

open Classical in
/-- The number of solutions of `a + b + c = 0` in the coset triple `(x + K, y + K, -(x+y) + K)`. -/
noncomputable def cosetTriple (K : Submodule (ZMod 3) W) (A : Finset W) (x y : W) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A,
    (if a - x ∈ K then (1 : ℝ) else 0) * (if b - y ∈ K then 1 else 0) *
      (if c - -(x + y) ∈ K then 1 else 0) * (if a + b + c = 0 then 1 else 0)

omit [Fintype W] in
open Classical in
lemma cosetTriple_le (K : Submodule (ZMod 3) W) (A : Finset W) (x y : W) :
    cosetTriple K A x y ≤
      (cosetCount K A x : ℝ) * cosetCount K A y * cosetCount K A (-(x + y)) := by
  have hc : ∀ (z : W), (cosetCount K A z : ℝ) = ∑ a ∈ A, if a - z ∈ K then (1 : ℝ) else 0 :=
    fun z => by unfold cosetCount; rw [Finset.card_filter]; push_cast; rfl
  rw [hc, hc, hc, Finset.sum_mul_sum, Finset.sum_mul]
  unfold cosetTriple
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  split_ifs <;> norm_num

open Classical in
/-- `∑_{x,y} (solutions in the coset triple) = |K|² · #{(a,b,c) ∈ A³ : a + b + c = 0}`. -/
lemma sum_cosetTriple (K : Submodule (ZMod 3) W) (A : Finset W) :
    ∑ x, ∑ y, cosetTriple K A x y =
      (Nat.card K : ℝ) ^ 2 * ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a + b + c = 0 then (1 : ℝ) else 0 := by
  set u : W → W → ℝ := fun a x => if a - x ∈ K then 1 else 0 with hu
  have hK : ∀ a, ∑ x, u a x = Nat.card K := fun a => by
    have := card_filter_sub_mem_K K a
    rw [Finset.card_filter] at this
    simp only [hu]; exact_mod_cast this
  have key : ∀ a b c x y : W, u a x * u b y * u c (-(x + y)) *
      (if a + b + c = 0 then (1 : ℝ) else 0) =
      u a x * u b y * (if a + b + c = 0 then 1 else 0) := by
    intro a b c x y
    simp only [hu]
    by_cases h0 : a + b + c = 0
    · by_cases h1 : a - x ∈ K
      · by_cases h2 : b - y ∈ K
        · have e : c - -(x + y) = -((a - x) + (b - y)) + (a + b + c) := by abel
          have : c - -(x + y) ∈ K := by
            rw [e, h0, add_zero]; exact K.neg_mem (K.add_mem h1 h2)
          rw [if_pos this]; ring
        · simp [h2]
      · simp [h1]
    · simp [h0]
  have hsum : ∀ x y : W, cosetTriple K A x y =
      ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, u a x * u b y * (if a + b + c = 0 then (1 : ℝ) else 0) := by
    intro x y; simp only [cosetTriple]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => key a b c x y
  simp only [hsum]
  -- move the sums over `x, y` inside
  have swap : ∀ (F : W → W → W → W → W → ℝ),
      ∑ x, ∑ y, ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, F x y a b c =
        ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ x, ∑ y, F x y a b c := by
    intro F
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
  rw [swap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
  have : ∑ x, ∑ y, u a x * u b y * (if a + b + c = 0 then (1 : ℝ) else 0) =
      (∑ x, u a x) * (∑ y, u b y) * (if a + b + c = 0 then 1 else 0) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
  rw [this, hK, hK]; ring

omit [Fintype W] in
open Classical in
/-- **Persistence of deficiency in a coset triple.** With `S₀ = #{a + b + c = 0}` and
`T_K = #{a + b + c ∈ K}` (both over `A³`), if `T_K > 0` there is a coset triple
`(x + K, y + K, -(x+y) + K)`, all three meeting `A`, whose solution count `t` satisfies
`T_K · t ≤ S₀ · g(x) g(y) g(-(x+y))`. In normalised form: its relative 3AP density is at most
`(1 - D)/(1 - D_K)`, so if `K` captures little deficiency (`D_K` small) the deficiency `≈ D`
survives inside one coset triple. Together with `exists_coset_increment_of_captured` this is a
dichotomy: a coset increment `√D_K`, or a deficient (asymmetric) triple at codimension `codim K`. -/
theorem exists_cosetTriple_deficient [Finite W] (K : Submodule (ZMod 3) W) (A : Finset W)
    (hT : 0 < ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a + b + c ∈ K then (1 : ℝ) else 0) :
    ∃ x y, 0 < (cosetCount K A x : ℝ) * cosetCount K A y * cosetCount K A (-(x + y)) ∧
      (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a + b + c ∈ K then (1 : ℝ) else 0) * cosetTriple K A x y ≤
        (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a + b + c = 0 then (1 : ℝ) else 0) *
          ((cosetCount K A x : ℝ) * cosetCount K A y * cosetCount K A (-(x + y))) := by
  let := Fintype.ofFinite W
  set T := ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a + b + c ∈ K then (1 : ℝ) else 0
  set S := ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a + b + c = 0 then (1 : ℝ) else 0
  set g : W → W → ℝ := fun x y =>
    (cosetCount K A x : ℝ) * cosetCount K A y * cosetCount K A (-(x + y))
  by_contra hno
  push Not at hno
  have hS0 : 0 ≤ S := by positivity
  -- every term `S g - T t` is `≤ 0`, and some is `< 0`
  have hle : ∀ x y, S * g x y - T * cosetTriple K A x y ≤ 0 := by
    intro x y
    rcases (show (0 : ℝ) ≤ g x y by positivity).lt_or_eq with hp | hz
    · linarith [hno x y hp]
    · have h1 := cosetTriple_le K A x y
      have h2 : 0 ≤ cosetTriple K A x y := by unfold cosetTriple; positivity
      have : cosetTriple K A x y = 0 := le_antisymm (h1.trans_eq hz.symm) h2
      rw [this, ← hz]; simp
  -- a coset triple meeting `A` in all three cosets
  obtain ⟨a, ha, b, hb, c, hc, habc⟩ : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c ∈ K := by
    by_contra hn; push Not at hn
    have : T = 0 := by
      simp only [T]
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
        Finset.sum_eq_zero fun c hc => ?_
      simp [hn a ha b hb c hc]
    linarith
  have hpos : 0 < g a b := by
    have p1 : 0 < cosetCount K A a := Finset.card_pos.2 ⟨a, by simp [ha]⟩
    have p2 : 0 < cosetCount K A b := Finset.card_pos.2 ⟨b, by simp [hb]⟩
    have p3 : 0 < cosetCount K A (-(a + b)) := Finset.card_pos.2 ⟨c, by
      simp only [Finset.mem_filter]; refine ⟨hc, ?_⟩
      have : c - -(a + b) = a + b + c := by abel
      rw [this]; exact habc⟩
    simp only [g]; positivity
  have hlt : ∑ x, ∑ y, (S * g x y - T * cosetTriple K A x y) < 0 := by
    have inner : ∀ x, ∑ y, (S * g x y - T * cosetTriple K A x y) ≤ 0 := fun x =>
      Finset.sum_nonpos fun y _ => hle x y
    calc ∑ x, ∑ y, (S * g x y - T * cosetTriple K A x y)
        < ∑ x : W, (0 : ℝ) := by
          refine Finset.sum_lt_sum (fun x _ => inner x) ⟨a, Finset.mem_univ _, ?_⟩
          calc ∑ y, (S * g a y - T * cosetTriple K A a y)
              < ∑ y : W, (0 : ℝ) :=
                Finset.sum_lt_sum (fun y _ => hle a y) ⟨b, Finset.mem_univ _, by
                  linarith [hno a b hpos]⟩
            _ = 0 := by simp
      _ = 0 := by simp
  have hzero : ∑ x, ∑ y, (S * g x y - T * cosetTriple K A x y) = 0 := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, g]
    rw [tripleSum_cosetCount, sum_cosetTriple]; ring
  linarith

end Coset

end Erdos142Lean.Captured
