/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.BigJumpMixture

/-!
# Round 15: coherence across cosets

See `docs/BIGJUMP_GENERAL.md` §8.

* `card_add_card_le_of_noMidpoint`, `card_add_card_le_of_threeAPFree` (**midpoint avoidance**):
  if `A` is 3AP-free (doubling injective) and `c, c + e, c + 2e` are distinct `V`-cosets
  (`e ∉ V`), then `|A_c + A_{c+2e}| + |A_{c+e}| ≤ |V|`. The three local pieces of `A` on a coset
  3AP are coupled: the sumset of the outer two is small whenever the middle one is dense.
* `selfOverlap_image_add`: self-overlap is translation invariant.
* `relative_step_of_translates` (**sheared products**): if every heavy `V`-coset of `A` is a
  translate of one `Q` and `Q` has local gain `1 + ε` at `V'`, then `E_{V'} ≥ (1 + ε/2) E_V`,
  at the codimension of `Q`'s own step, whatever the number of heavy cosets.
-/

open Finset
open scoped Pointwise

namespace Erdos142Lean.CapSet.BigJump

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable (V V' : AddSubgroup G) [DecidablePred (· ∈ V)] [DecidablePred (· ∈ V')]

omit [DecidableEq G] in
lemma card_filter_mem_sub (a : G) :
    (univ.filter (fun g => g - a ∈ V)).card = (carrierFinset V).card := by
  rw [← card_filter_sub_mem V a]
  congr 1
  ext g
  simp only [mem_filter, mem_univ, true_and]
  rw [← V.neg_mem_iff, neg_sub]

/-- **Midpoint avoidance.** Let `X ⊆ c + V`, `Y ⊆ c + e + V`, `Z ⊆ c + 2e + V`, with no
`x + z = 2y`, and doubling injective. Then `|X + Z| + |Y| ≤ |V|`. -/
theorem card_add_card_le_of_noMidpoint (hdbl : Function.Injective (fun x : G => x + x))
    (X Y Z : Finset G) (c e : G) (hX : ∀ x ∈ X, x - c ∈ V) (hY : ∀ y ∈ Y, y - (c + e) ∈ V)
    (hZ : ∀ z ∈ Z, z - (c + e + e) ∈ V)
    (hfree : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x + z ≠ y + y) :
    (X + Z).card + Y.card ≤ (carrierFinset V).card := by
  set a := c + c + e + e
  have hS : X + Z ∪ Y.image (fun y => y + y) ⊆ univ.filter (fun g => g - a ∈ V) := by
    intro g hg
    simp only [mem_union, mem_add, mem_image] at hg
    simp only [mem_filter, mem_univ, true_and]
    rcases hg with ⟨x, hx, z, hz, rfl⟩ | ⟨y, hy, rfl⟩
    · have := V.add_mem (hX x hx) (hZ z hz)
      convert this using 1
      simp only [a]
      abel
    · have := V.add_mem (hY y hy) (hY y hy)
      convert this using 1
      simp only [a]
      abel
  have hdisj : Disjoint (X + Z) (Y.image (fun y => y + y)) := by
    rw [disjoint_left]
    intro g hg hg'
    simp only [mem_add, mem_image] at hg hg'
    obtain ⟨x, hx, z, hz, rfl⟩ := hg
    obtain ⟨y, hy, hyxz⟩ := hg'
    exact hfree x hx y hy z hz hyxz.symm
  have := card_le_card hS
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ hdbl,
    card_filter_mem_sub V a] at this
  exact this

/-- **Midpoint avoidance for 3AP-free sets.** If `A` is 3AP-free, doubling is injective and
`e ∉ V`, then `|A_c + A_{c+2e}| + |A_{c+e}| ≤ |V|`, where `A_g = A ∩ (g + V)`. -/
theorem card_add_card_le_of_threeAPFree (hdbl : Function.Injective (fun x : G => x + x))
    (A : Finset G) (hA : ThreeAPFree (A : Set G)) (c e : G) (he : e ∉ V) :
    ((A.filter (fun a => a - c ∈ V)) + (A.filter (fun a => a - (c + e + e) ∈ V))).card +
      (A.filter (fun a => a - (c + e) ∈ V)).card ≤ (carrierFinset V).card := by
  refine card_add_card_le_of_noMidpoint V hdbl _ _ _ c e (fun x hx => (mem_filter.1 hx).2)
    (fun y hy => (mem_filter.1 hy).2) (fun z hz => (mem_filter.1 hz).2) ?_
  intro x hx y hy z hz h
  rw [mem_filter] at hx hy hz
  have hxy : x = y := hA (mem_coe.2 hx.1) (mem_coe.2 hy.1) (mem_coe.2 hz.1) h
  apply he
  rw [hxy] at hx
  have := V.sub_mem hx.2 hy.2
  convert this using 1
  abel

omit [Fintype G] in
/-- Self-overlap is translation invariant. -/
theorem selfOverlap_image_add (B : Finset G) (t : G) :
    selfOverlap V (B.image (· + t)) = selfOverlap V B := by
  rw [selfOverlap, selfOverlap]
  refine (card_bij' (fun p _ => (p.1 + t, p.2 + t)) (fun p _ => (p.1 - t, p.2 - t))
    ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    refine ⟨⟨mem_image.2 ⟨p.1, hp.1.1, rfl⟩, mem_image.2 ⟨p.2, hp.1.2, rfl⟩⟩, ?_⟩
    simpa using hp.2
  · intro p hp
    simp only [mem_filter, mem_product, mem_image] at hp ⊢
    obtain ⟨⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩, h⟩ := hp
    refine ⟨⟨by rw [← ha']; simpa using ha, by rw [← hb']; simpa using hb⟩, ?_⟩
    simpa using h
  · intro p _
    simp
  · intro p _
    simp

/-- **Sheared products.** If every heavy `V`-coset piece of `A` is a translate of one finset `Q`
(of size `≥ θ`), and `Q` has local gain `1 + ε` at `V' ≤ V`, then `E_{V'} ≥ (1 + ε/2) E_V`:
one common subgroup serves all heavy cosets. -/
theorem relative_step_of_translates (A Q : Finset G) (h : V' ≤ V) {ε : ℝ} (hε : 0 ≤ ε)
    (θ : ℕ) (hθ : 2 * θ * Fintype.card G ≤ A.card * (carrierFinset V).card)
    (t : G → G) (htr : ∀ g, θ ≤ cosetCount V A g →
      A.filter (fun a => a - g ∈ V) = Q.image (· + t g))
    (hQ : (1 + ε) * ((carrierFinset V').card * Q.card ^ 2 : ℝ) ≤
      (carrierFinset V).card * selfOverlap V' Q) :
    (1 + ε / 2) * ((carrierFinset V').card * selfOverlap V A : ℝ) ≤
      (carrierFinset V).card * selfOverlap V' A := by
  refine relative_step_of_local V V' A h hε θ hθ fun g hg => ?_
  have e1 : cosetCount V A g = Q.card := by
    rw [cosetCount, htr g hg, card_image_of_injective _ (add_left_injective _)]
  rw [htr g hg, selfOverlap_image_add, e1]
  exact hQ

/-- Quadratic-shear construction (§8 of `docs/BIGJUMP_GENERAL.md`): the set
`{(u, y) : y - φ u ∈ Q}` is 3AP-free when `Q` is 3AP-free and no three translates
`Q + φ u`, `Q + φ (u + e)`, `Q + φ (u + e + e)` with `e ≠ 0` contain a 3AP. Every fibre is a
translate of `Q`, while the set of occupied cosets is the whole of `H`. -/
theorem threeAPFree_shear {H K : Type*} [AddCommGroup H] [AddCommGroup K] (φ : H → K)
    (Q : Set K) (hQ : ThreeAPFree Q)
    (hφ : ∀ u e, e ≠ 0 → ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ q₃ ∈ Q,
      φ u + q₁ + (φ (u + e + e) + q₃) ≠ φ (u + e) + q₂ + (φ (u + e) + q₂)) :
    ThreeAPFree {p : H × K | p.2 - φ p.1 ∈ Q} := by
  intro a ha b hb c hc habc
  change a.2 - φ a.1 ∈ Q at ha
  change b.2 - φ b.1 ∈ Q at hb
  change c.2 - φ c.1 ∈ Q at hc
  have h1 : a.1 + c.1 = b.1 + b.1 := congrArg Prod.fst habc
  have h2 : a.2 + c.2 = b.2 + b.2 := congrArg Prod.snd habc
  obtain ⟨e, he⟩ : ∃ e, e = b.1 - a.1 := ⟨_, rfl⟩
  have hb1 : b.1 = a.1 + e := by rw [he]; abel
  have hc1 : c.1 = a.1 + e + e := by
    have : c.1 = b.1 + b.1 - a.1 := by rw [← h1]; abel
    rw [this, hb1]; abel
  rw [hb1] at hb
  rw [hc1] at hc
  by_cases he0 : e = 0
  · rw [he0, add_zero] at hb hb1
    rw [he0, add_zero, add_zero] at hc
    have key : a.2 - φ a.1 + (c.2 - φ a.1) = b.2 - φ a.1 + (b.2 - φ a.1) := by
      calc a.2 - φ a.1 + (c.2 - φ a.1) = (a.2 + c.2) - (φ a.1 + φ a.1) := by abel
        _ = (b.2 + b.2) - (φ a.1 + φ a.1) := by rw [h2]
        _ = b.2 - φ a.1 + (b.2 - φ a.1) := by abel
    exact Prod.ext hb1.symm (sub_left_inj.mp (hQ ha hb hc key))
  · exfalso
    refine hφ a.1 e he0 _ ha _ hb _ hc ?_
    rw [add_sub_cancel, add_sub_cancel, add_sub_cancel]
    exact h2

/-- Shared-frequency pigeonhole (§8): if each of the pairs in `P` has a common element of
`S i` and `S j`, and every `S i` has at most `s` elements, then a single `k` lies in at least
`|P| / (|ι| s)` of the sets `S i`. -/
theorem exists_shared_of_pairs {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (S : ι → Finset κ) (K : Finset κ) (hK : ∀ i, S i ⊆ K) (s : ℕ) (hs : ∀ i, (S i).card ≤ s)
    (P : Finset (ι × ι)) (hPne : P.Nonempty) (hP : ∀ q ∈ P, (S q.1 ∩ S q.2).Nonempty) :
    ∃ k ∈ K, P.card ≤ (univ.filter (fun i => k ∈ S i)).card * (Fintype.card ι * s) := by
  set d : κ → ℕ := fun k => (univ.filter (fun i => k ∈ S i)).card with hd
  have hdk : ∀ k, d k = ∑ i, if k ∈ S i then 1 else 0 := fun k => by
    rw [hd]; exact card_filter _ _
  have hKne : K.Nonempty := by
    obtain ⟨q, hq⟩ := hPne
    obtain ⟨k, hk⟩ := hP q hq
    exact ⟨k, hK _ (mem_inter.mp hk).1⟩
  obtain ⟨k₀, hk₀, hmax⟩ := exists_max_image K d hKne
  refine ⟨k₀, hk₀, ?_⟩
  have hint : ∀ i j, (S i ∩ S j).card = ∑ k ∈ K, (if k ∈ S i then 1 else 0) *
      (if k ∈ S j then 1 else 0) := fun i j => by
    have : S i ∩ S j = K.filter (fun k => k ∈ S i ∧ k ∈ S j) := by
      ext k; simp only [mem_inter, mem_filter]
      exact ⟨fun h => ⟨hK i h.1, h⟩, fun h => h.2⟩
    rw [this, card_filter]
    refine sum_congr rfl fun k _ => ?_
    by_cases h1 : k ∈ S i <;> by_cases h2 : k ∈ S j <;> simp [h1, h2]
  have hA : P.card ≤ ∑ q ∈ P, (S q.1 ∩ S q.2).card := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun q hq => (hP q hq).card_pos
  have hB : ∑ q ∈ P, (S q.1 ∩ S q.2).card ≤ ∑ k ∈ K, d k * d k := by
    calc ∑ q ∈ P, (S q.1 ∩ S q.2).card ≤ ∑ q : ι × ι, (S q.1 ∩ S q.2).card :=
          sum_le_sum_of_subset (subset_univ _)
      _ = ∑ k ∈ K, d k * d k := by
          rw [Fintype.sum_prod_type]
          simp_rw [hint, hdk, sum_mul_sum]
          rw [Finset.sum_comm (s := K) (t := (univ : Finset ι))]
          refine sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
  have hC : ∑ k ∈ K, d k * d k ≤ d k₀ * ∑ k ∈ K, d k := by
    rw [mul_sum]
    exact sum_le_sum fun k hk => Nat.mul_le_mul_right _ (hmax k hk)
  have hD : ∑ k ∈ K, d k ≤ Fintype.card ι * s := by
    calc ∑ k ∈ K, d k = ∑ i, (S i).card := by
          simp_rw [hdk]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [← card_filter]
          congr 1
          ext k; simp only [mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hK i h, h⟩⟩
      _ ≤ ∑ _i : ι, s := sum_le_sum fun i _ => hs i
      _ = Fintype.card ι * s := by simp
  calc P.card ≤ d k₀ * ∑ k ∈ K, d k := hA.trans (hB.trans hC)
    _ ≤ d k₀ * (Fintype.card ι * s) := Nat.mul_le_mul_left _ hD

end Erdos142Lean.CapSet.BigJump
