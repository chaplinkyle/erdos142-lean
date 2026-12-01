/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.PrimeField.FiniteField

/-!
# Labels and the affordable case (`docs/BIGJUMP_GENERAL.md` §9, round 16)

* `threeAPFree_of_fibres`: if the image of `A` under an additive map is 3AP-free and every
  fibre of `A` is 3AP-free, then `A` is 3AP-free. Fibres may be completely unrelated, so this
  is the "label" mechanism by which cross-coset 3APs can be avoided without coherence.
* `threeAPFree_graph`: the graph of a map with nonvanishing second differences is 3AP-free.
* `sq_sum_le_four_mul_card_heavy`: Cauchy–Schwarz count of heavy indices.
* `dim_lt_of_heavy_threeAPFree`: the affordable case of the dichotomy, quasi-polynomial
  form, from the repository's Kelley–Meka bound over `𝔽_pⁿ`: if the heavy cosets of a
  weight function on `(ZMod p)^m` with energy `≤ 2^ℓ/4` form a 3AP-free set, then
  `m < 5·10¹⁹ (ℓ+1)⁵`.
-/

open Finset

namespace Erdos142Lean.CapSet.BigJump

/-- **Label mechanism.** A set whose label image is 3AP-free and whose label fibres are
3AP-free is 3AP-free; the fibres need not be related to each other. -/
theorem threeAPFree_of_fibres {G H : Type*} [AddCommGroup G] [AddCommGroup H] (π : G →+ H)
    (A : Set G) (himg : ThreeAPFree (π '' A))
    (hfib : ∀ h, ThreeAPFree {x | x ∈ A ∧ π x = h}) : ThreeAPFree A := by
  intro a ha b hb c hc habc
  have h1 : π a + π c = π b + π b := by rw [← map_add, ← map_add, habc]
  have hab : π a = π b := himg ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ h1
  have hcb : π c = π b := by
    have : π a + π c = π a + π a := by rw [h1, hab]
    exact (add_left_cancel this).trans hab
  exact hfib (π b) ⟨ha, hab⟩ ⟨hb, rfl⟩ ⟨hc, hcb⟩ habc

/-- The graph of `q` is 3AP-free when every second difference with nonzero step is nonzero. -/
theorem threeAPFree_graph {U R : Type*} [AddCommGroup U] [AddCommGroup R] (q : U → R)
    (hq : ∀ u e, e ≠ 0 → q u + q (u + e + e) ≠ q (u + e) + q (u + e)) :
    ThreeAPFree {x : U × R | x.2 = q x.1} := by
  intro a ha b hb c hc habc
  change a.2 = q a.1 at ha
  change b.2 = q b.1 at hb
  change c.2 = q c.1 at hc
  have h1 : a.1 + c.1 = b.1 + b.1 := congrArg Prod.fst habc
  have h2 : a.2 + c.2 = b.2 + b.2 := congrArg Prod.snd habc
  obtain ⟨e, he⟩ : ∃ e, e = b.1 - a.1 := ⟨_, rfl⟩
  have hb1 : b.1 = a.1 + e := by rw [he]; abel
  have hc1 : c.1 = a.1 + e + e := by
    have : c.1 = b.1 + b.1 - a.1 := by rw [← h1]; abel
    rw [this, hb1]; abel
  by_cases he0 : e = 0
  · have hab : a.1 = b.1 := by rw [hb1, he0, add_zero]
    have hab2 : a.2 = b.2 := by rw [ha, hb, hab]
    exact Prod.ext hab hab2
  · exfalso
    refine hq a.1 e he0 ?_
    rw [← hc1, ← hb1, ← ha, ← hb, ← hc]
    exact h2

/-- Cauchy–Schwarz count of heavy indices: if `t·|s| ≤ (Σ f)/2`, the indices with `f ≥ t`
carry at least half the mass, so `(Σ f)² ≤ 4 · #heavy · Σ f²`. -/
theorem sq_sum_le_four_mul_card_heavy {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (t : ℝ) (ht0 : 0 ≤ t) (ht : t * s.card ≤ (∑ i ∈ s, f i) / 2) :
    (∑ i ∈ s, f i) ^ 2 ≤ 4 * (s.filter (fun i => t ≤ f i)).card * ∑ i ∈ s, f i ^ 2 := by
  set H := s.filter (fun i => t ≤ f i) with hH
  have hsplit := sum_filter_add_sum_filter_not s (fun i => t ≤ f i) f
  have hlight : ∑ i ∈ s.filter (fun i => ¬ t ≤ f i), f i ≤ t * s.card := by
    calc ∑ i ∈ s.filter (fun i => ¬ t ≤ f i), f i
        ≤ ∑ _i ∈ s.filter (fun i => ¬ t ≤ f i), t :=
          sum_le_sum fun i hi => le_of_lt (not_le.mp (mem_filter.mp hi).2)
      _ = t * (s.filter (fun i => ¬ t ≤ f i)).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ t * s.card := by
          gcongr
          exact filter_subset _ _
  have hS0 : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hf
  have hheavy : (∑ i ∈ s, f i) / 2 ≤ ∑ i ∈ H, f i := by linarith
  have hcs : (∑ i ∈ H, f i) ^ 2 ≤ H.card * ∑ i ∈ H, f i ^ 2 := sq_sum_le_card_mul_sum_sq
  have hsub : ∑ i ∈ H, f i ^ 2 ≤ ∑ i ∈ s, f i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => sq_nonneg _
  have hHc : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
  have h3 : ((∑ i ∈ s, f i) / 2) ^ 2 ≤ (∑ i ∈ H, f i) ^ 2 := by
    gcongr
  nlinarith [mul_le_mul_of_nonneg_left hsub hHc]

/-- **Affordable case (quasi-polynomial form).** Let `f ≥ 0` be a weight on `(ZMod p)^m`
(think: coset counts of `A` over `V`, with `(ZMod p)^m ≅ G/V`), with energy
`p^m Σ f² / (Σ f)² ≤ 2^ℓ / 4`. If its heavy set `{f ≥ (Σ f)/(2 p^m)}` is 3AP-free, then
`m < 5·10¹⁹ (ℓ+1)⁵`. -/
theorem dim_lt_of_heavy_threeAPFree (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (m ℓ : ℕ)
    (f : (Fin m → ZMod p) → ℝ) (hf : ∀ x, 0 ≤ f x) (hpos : 0 < ∑ x, f x)
    (hE : 4 * (p : ℝ) ^ m * ∑ x, f x ^ 2 ≤ 2 ^ ℓ * (∑ x, f x) ^ 2)
    (hfree : ThreeAPFree ((univ.filter (fun x => (∑ y, f y) / (2 * (p : ℝ) ^ m) ≤ f x) :
      Finset (Fin m → ZMod p)) : Set (Fin m → ZMod p))) :
    m < 5 * 10 ^ 19 * (ℓ + 1) ^ 5 := by
  set S := ∑ x, f x with hS
  set H := univ.filter (fun x => S / (2 * (p : ℝ) ^ m) ≤ f x) with hH
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hcard : ((univ : Finset (Fin m → ZMod p)).card : ℝ) = (p : ℝ) ^ m := by
    simp [Finset.card_univ, ZMod.card]
  have hcs := sq_sum_le_four_mul_card_heavy univ f (fun x _ => hf x) (S / (2 * (p : ℝ) ^ m))
    (by positivity) (by rw [hcard]; field_simp; linarith)
  rw [← hS, ← hH] at hcs
  have hQ : 0 < ∑ x, f x ^ 2 := by
    by_contra hQ
    have h0 : ∑ x, f x ^ 2 = 0 := le_antisymm (not_lt.mp hQ) (sum_nonneg fun x _ => sq_nonneg _)
    rw [h0] at hcs
    nlinarith
  have hdens : (1 / 2 : ℝ) ^ ℓ * (p : ℝ) ^ m ≤ H.card := by
    have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
    have key : (p : ℝ) ^ m * ∑ x, f x ^ 2 ≤ 2 ^ ℓ * H.card * ∑ x, f x ^ 2 := by nlinarith
    have key2 : (p : ℝ) ^ m ≤ 2 ^ ℓ * H.card := le_of_mul_le_mul_right key hQ
    rw [one_div, inv_pow]
    rw [inv_mul_le_iff₀ h2]
    linarith
  exact PrimeField.dim_lt_of_threeAPFree_zmod p hp m ℓ H hfree hdens

end Erdos142Lean.CapSet.BigJump
