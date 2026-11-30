/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.Meshulam

/-!
# Graphs of anisotropic quadratic maps: cap sets with a flat spectrum

Let `N : W → Y` be a map between `ZMod 3`-vector spaces such that
* (`hpoly`) `N x + N (x + 2d) = 2 N (x + d) + 2 N d` (second differences are `2 N d`);
* (`hanis`) `N d = 0 → d = 0`;
* (`hflat`) for every non-zero functional `β` on `Y` and every `h ≠ 0`, the difference
  `x ↦ β (N (x + h)) - β (N x) - β (N h)` is a non-zero linear functional of `x`.

Then the graph `A = {(x, N x)}` is a cap set in `W × Y` with `|A| = |W|`, and every non-zero
functional `f` on `W × Y` has fibre counts `a_j = |A ∩ {f = j}|` with `(3 a_j - |A|)² ≤ 6 |A|`.
In Fourier language: every non-trivial coefficient of `1_A / |A|` has modulus at most
`|A|^{-1/2}`, and every affine hyperplane carries relative density at most
`α (1 + √6 / √|A|)`, where `α = |A| / |W × Y|`.

## Main results

* `Erdos142Lean.NormGraph.graph_threeAPFree`, `Erdos142Lean.NormGraph.card_graph`,
  `Erdos142Lean.NormGraph.graph_fiber_sq`: the abstract statements above.

The instance used later is the norm map `x ↦ x ^ (q + 1)` from `GF(q²)` to `GF(q)`, `q = 3^k`,
which gives `|A| = q²`, `|V| = q³`, so the hyperplane bias is at most `√6 · α`. This is the
classical example of Lev (described on Gowers's blog, "More on the cap-set problem", 2011) of a
cap set whose Fourier coefficients are no larger than Meshulam's argument forces.
-/

namespace Erdos142Lean.NormGraph

open Finset Erdos142Lean Erdos142Lean.Meshulam

variable {W Y : Type*} [AddCommGroup W] [Module (ZMod 3) W] [AddCommGroup Y] [Module (ZMod 3) Y]

/-- In a `ZMod 3`-module, `y + y = 0` forces `y = 0`. -/
lemma eq_zero_of_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 3) M] (y : M)
    (h : y + y = 0) : y = 0 := by
  have h3 := three_nsmul_eq_zero y
  rw [succ_nsmul, two_nsmul, h, zero_add] at h3
  exact h3

/-- A non-zero functional on a finite `ZMod 3`-space has three fibres of equal size. -/
lemma three_mul_card_fiber [Fintype W] (ℓ : W →ₗ[ZMod 3] ZMod 3) (hℓ : ℓ ≠ 0) (c : ZMod 3) :
    3 * #{x | ℓ x = c} = Fintype.card W := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra h; push Not at h; exact hℓ (LinearMap.ext h)
  set w : W := (ℓ v)⁻¹ • v with hw
  have hw1 : ℓ w = 1 := by rw [hw, map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  have heq : ∀ j : ZMod 3, #{x | ℓ x = j} = #{x | ℓ x = 0} := by
    intro j
    refine Finset.card_bij (fun x _ => x - j • w) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      simp [hx, hw1]
    · intro a _ b _ h
      simpa using h
    · intro x hx
      refine ⟨x + j • w, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      simp [hx, hw1]
  have h := Finset.card_eq_sum_card_fiberwise (f := fun x : W => ℓ x)
    (s := univ) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
  rw [sum_zmod_three, heq 1, heq 2, card_univ] at h
  rw [heq c, h]; ring

variable [Fintype W]

/-- The graph `{(x, N x) | x ∈ W}` as a finset of `W × Y`. -/
def graph (N : W → Y) : Finset (W × Y) :=
  univ.map ⟨fun x => (x, N x), fun _ _ h => (Prod.ext_iff.1 h).1⟩

omit [AddCommGroup W] [Module (ZMod 3) W] [AddCommGroup Y] [Module (ZMod 3) Y] in
lemma card_graph (N : W → Y) : #(graph N) = Fintype.card W := by
  simp [graph]

omit [Module (ZMod 3) W] in
/-- The graph of an anisotropic quadratic map is a cap set. -/
theorem graph_threeAPFree (N : W → Y)
    (hpoly : ∀ x d, N x + N (x + d + d) = N (x + d) + N (x + d) + (N d + N d))
    (hanis : ∀ d, N d = 0 → d = 0) :
    ThreeAPFree (graph N : Set (W × Y)) := by
  intro a ha b hb c hc habc
  simp only [graph, coe_map, coe_univ, Set.image_univ,
    Set.mem_range] at ha hb hc
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨x', rfl⟩ := hb
  obtain ⟨x'', rfl⟩ := hc
  have h1 : x + x'' = x' + x' := (Prod.ext_iff.1 habc).1
  have h2 : N x + N x'' = N x' + N x' := (Prod.ext_iff.1 habc).2
  set d := x' - x with hd
  have hx' : x' = x + d := by rw [hd]; abel
  have hx'' : x'' = x + d + d := by
    have : x'' = x' + x' - x := by rw [← h1]; abel
    rw [this, hx']; abel
  rw [hx'', hpoly, hx'] at h2
  have h3 : N d + N d = 0 := add_eq_left.mp h2
  have := hanis d (eq_zero_of_add_self _ h3)
  rw [hx', this, add_zero]

omit [AddCommGroup W] [Module (ZMod 3) W] [AddCommGroup Y] [Module (ZMod 3) Y] in
lemma sum_graph (N : W → Y) (F : W × Y → ℤ) : ∑ p ∈ graph N, F p = ∑ x, F (x, N x) := by
  simp [graph]
  rfl

/-- The fibre count of `f` on the graph, as a count over `W`. -/
lemma fiberCard_graph (N : W → Y) (f : Module.Dual (ZMod 3) (W × Y)) (j : ZMod 3) :
    fiberCard f (graph N) j = #{x | f (x, N x) = j} := by
  simp [fiberCard, graph, filter_map]
  rfl

/-- **Flat spectrum, summed form.** Every non-zero functional has
`∑_j (3 a_j - |A|)² ≤ 6 |A|` on the graph (i.e. `|μ̂| ≤ |A|^{-1/2}`). -/
theorem graph_sum_sq (N : W → Y)
    (hflat : ∀ β : Y →ₗ[ZMod 3] ZMod 3, β ≠ 0 → ∀ h : W, h ≠ 0 →
      ∃ ℓ : W →ₗ[ZMod 3] ZMod 3, ℓ ≠ 0 ∧ ∀ x, β (N (x + h)) = β (N x) + ℓ x + β (N h))
    (f : Module.Dual (ZMod 3) (W × Y)) (hf : f ≠ 0) :
    (3 * (fiberCard f (graph N) 0 : ℤ) - #(graph N)) ^ 2 +
      (3 * (fiberCard f (graph N) 1 : ℤ) - #(graph N)) ^ 2 +
      (3 * (fiberCard f (graph N) 2 : ℤ) - #(graph N)) ^ 2 ≤ 6 * #(graph N) := by
  classical
  set s : ℤ := (#(graph N) : ℤ) with hs
  have hsW : s = Fintype.card W := by rw [hs, card_graph]
  set lam : W →ₗ[ZMod 3] ZMod 3 := f.comp (LinearMap.inl (ZMod 3) W Y) with hlam
  set bet : Y →ₗ[ZMod 3] ZMod 3 := f.comp (LinearMap.inr (ZMod 3) W Y) with hbet
  have hsplit : ∀ x y, f (x, y) = lam x + bet y := by
    intro x y
    have : ((x, y) : W × Y) = (x, 0) + (0, y) := by simp
    rw [this, map_add]; rfl
  by_cases hb : bet = 0
  · -- only the `W`-part: fibres are exact thirds
    have hl : lam ≠ 0 := by
      intro hl; apply hf
      apply LinearMap.ext
      rintro ⟨x, y⟩
      rw [hsplit, hl, hb]; simp
    have hfib : ∀ j, 3 * (fiberCard f (graph N) j : ℤ) = s := by
      intro j
      rw [fiberCard_graph, hsW]
      have := three_mul_card_fiber lam hl j
      have e : #{x | f (x, N x) = j} = #{x | lam x = j} := by
        congr 1; ext x; simp [hsplit, hb]
      rw [e]; exact_mod_cast this
    rw [hfib 0, hfib 1, hfib 2]; simp only [sub_self]; positivity
  · -- the sum of the squared fibres
    set g : W → ZMod 3 := fun x => f (x, N x) with hg
    have hpair : (∑ i : ZMod 3, (fiberCard f (graph N) i : ℤ) ^ 2) * 3 = s ^ 2 + 2 * s := by
      have hp := pair_fiber (⇑f) (graph N)
      rw [sum_zmod_three, ← hp, sum_graph]
      simp_rw [sum_graph]
      -- reindex the inner sum by `x' = x + h`
      have hre : ∀ x : W, (∑ x' : W, if f (x, N x) = f (x', N x') then (1 : ℤ) else 0) =
          ∑ h : W, if g x = g (x + h) then (1 : ℤ) else 0 := by
        intro x
        exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h => rfl)).symm
      simp_rw [hre]
      rw [Finset.sum_comm]
      have hcount : ∀ h : W, h ≠ 0 →
          3 * (∑ x : W, if g x = g (x + h) then (1 : ℤ) else 0) = s := by
        intro h hh
        obtain ⟨ℓ, hℓ, hid⟩ := hflat bet hb h hh
        have hiff : ∀ x, g x = g (x + h) ↔ ℓ x = -(lam h + bet (N h)) := by
          intro x
          simp only [hg, hsplit, map_add, hid]
          constructor <;> intro e <;> linear_combination -e
        simp_rw [hiff]
        rw [Finset.sum_boole, hsW]
        exact_mod_cast three_mul_card_fiber ℓ hℓ _
      have hsplit0 := Finset.add_sum_erase (univ : Finset W)
        (fun h => ∑ x : W, if g x = g (x + h) then (1 : ℤ) else 0) (mem_univ 0)
      have hzero : (∑ x : W, if g x = g (x + 0) then (1 : ℤ) else 0) = s := by
        simp [hsW]
      have hrest : 3 * ∑ h ∈ (univ : Finset W).erase 0,
          (∑ x : W, if g x = g (x + h) then (1 : ℤ) else 0) = (s - 1) * s := by
        rw [Finset.mul_sum, Finset.sum_congr rfl (fun h hh => hcount h (mem_erase.1 hh).1),
          sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, hsW]
        push_cast [Nat.cast_sub Fintype.card_pos]
        ring
      rw [← hsplit0, hzero]
      linarith
    have hsum := sum_fiberCard (⇑f) (graph N)
    rw [← hs] at hsum
    rw [sum_zmod_three] at hpair
    nlinarith [hpair, hsum]

/-- **Flat spectrum.** Every non-zero functional has `(3 a_j - |A|)² ≤ 6 |A|` on the graph. -/
theorem graph_fiber_sq (N : W → Y)
    (hflat : ∀ β : Y →ₗ[ZMod 3] ZMod 3, β ≠ 0 → ∀ h : W, h ≠ 0 →
      ∃ ℓ : W →ₗ[ZMod 3] ZMod 3, ℓ ≠ 0 ∧ ∀ x, β (N (x + h)) = β (N x) + ℓ x + β (N h))
    (f : Module.Dual (ZMod 3) (W × Y)) (hf : f ≠ 0) (j : ZMod 3) :
    (3 * (fiberCard f (graph N) j : ℤ) - #(graph N)) ^ 2 ≤ 6 * #(graph N) := by
  have h := graph_sum_sq N hflat f hf
  have h0 := sq_nonneg (3 * (fiberCard f (graph N) 0 : ℤ) - #(graph N))
  have h1 := sq_nonneg (3 * (fiberCard f (graph N) 1 : ℤ) - #(graph N))
  have h2 := sq_nonneg (3 * (fiberCard f (graph N) 2 : ℤ) - #(graph N))
  rcases (by revert j; decide : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2) j with
    rfl | rfl | rfl <;> linarith

end Erdos142Lean.NormGraph
