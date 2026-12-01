/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.BigJumpRelative

/-!
# Confinement in the pair lift (`docs/BIGJUMP_GENERAL.md` §13, round 19)

* `card_inter_add_card_sub_le`, `card_inter_add_card_coset_le`: a symmetric 3AP-free set `R`
  in a group of odd order, meeting `x + H` in `X` with `2x ∉ H`, misses `½(X - X)` inside `H`.
  So `|R ∩ H| + |X - X| ≤ |H|`, and in particular `|R ∩ H| + |X| ≤ |H|`. Mass of a difference
  fibre `R_u` on the pair `±x + H` is paid for by a hole at `H` itself.
* `sum_translateOverlap_eq`, `sum_sq_translateOverlap_le`: the unconfined case. For `V' ≤ V`,
  `∑_{x ∈ V} t(x) = |V'|·count_V(A)` and `∑_{x ∈ V} t(x)² ≤ |V'|·count_V(A)·count_{V'}(A)`,
  where `t(x) = #{(a, b) ∈ A² : a - b ∈ x + V'}`. A second-moment gain of `1_A ∘ 1_A` over the
  `V'`-cosets of `V` is therefore a relative energy step `V → V'`.
-/

open Finset

namespace Erdos142Lean.CapSet.BigJump

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- In a group of odd order, `k • (y + y) = y` for `k = (|G| + 1) / 2`. -/
lemma half_nsmul_double (hodd : Odd (Fintype.card G)) (y : G) :
    ((Fintype.card G + 1) / 2) • (y + y) = y := by
  obtain ⟨t, ht⟩ := hodd
  have hk : (Fintype.card G + 1) / 2 = t + 1 := by omega
  rw [hk, ← two_nsmul, ← mul_nsmul', show (t + 1) * 2 = Fintype.card G + 1 by omega, add_nsmul,
    card_nsmul_eq_zero, zero_add, one_nsmul]

/-- **Symmetric 3AP-free sets are depleted at the origin coset.** Let `R = -R` be 3AP-free in a
group of odd order, `x + x ∉ H`, and `X = R ∩ (x + H)`. Then `R ∩ H` misses the halved
difference set `½(X - X)`, so `|R ∩ H| + |X - X| ≤ |H|`: the midpoint of `-r'` and `r` is
`(r - r')/2`. -/
theorem card_inter_add_card_sub_le [DecidableEq G] (H : AddSubgroup G) [DecidablePred (· ∈ H)]
    (hodd : Odd (Fintype.card G)) {R : Finset G} (hR : ThreeAPFree (R : Set G))
    (hsymm : ∀ r ∈ R, -r ∈ R) {x : G} (hx : x + x ∉ H) :
    (R.filter (· ∈ H)).card +
      (((R.filter (fun r => r - x ∈ H)) ×ˢ (R.filter (fun r => r - x ∈ H))).image
        (fun p => p.1 - p.2)).card ≤ (carrierFinset H).card := by
  set X := R.filter (fun r => r - x ∈ H)
  set D := (X ×ˢ X).image (fun p => p.1 - p.2)
  set k := (Fintype.card G + 1) / 2
  let φ : G → G := fun d => k • d
  have hφ2 : ∀ d, φ d + φ d = d := by
    intro d
    change k • d + k • d = d
    rw [← nsmul_add]; exact half_nsmul_double hodd _
  have hD : ∀ d ∈ D, ∃ r ∈ X, ∃ r' ∈ X, d = r - r' := by
    intro d hd
    obtain ⟨⟨r, r'⟩, hp, rfl⟩ := mem_image.1 hd
    exact ⟨r, (mem_product.1 hp).1, r', (mem_product.1 hp).2, rfl⟩
  have hφmem : ∀ d ∈ D, φ d ∈ H := by
    intro d hd
    obtain ⟨r, hr, r', hr', rfl⟩ := hD d hd
    have := H.sub_mem (mem_filter.1 hr).2 (mem_filter.1 hr').2
    rw [show r - x - (r' - x) = r - r' by abel] at this
    exact H.nsmul_mem this k
  have hφR : ∀ d ∈ D, φ d ∉ R := by
    intro d hd hm
    obtain ⟨r, hr, r', hr', rfl⟩ := hD d hd
    have hr1 := mem_filter.1 hr
    have hr2 := mem_filter.1 hr'
    have e : -r' + r = φ (r - r') + φ (r - r') := by rw [hφ2]; abel
    have h1 : -r' = φ (r - r') := hR (by exact_mod_cast hsymm r' hr2.1) (by exact_mod_cast hm)
      (by exact_mod_cast hr1.1) e
    have hrr : r = -r' := by
      have := hφ2 (r - r')
      rw [← h1] at this
      have : r = -r' + -r' + r' := by rw [this]; abel
      rw [this]; abel
    apply hx
    have hm' : -r' - x ∈ H := by rw [← hrr]; exact hr1.2
    have := H.neg_mem (H.add_mem hr2.2 hm')
    rwa [show -(r' - x + (-r' - x)) = x + x by abel] at this
  have hinj : Set.InjOn φ D := by
    intro a _ b _ hab
    have := congrArg (fun y => y + y) hab
    simp only [hφ2] at this
    exact this
  have hdisj : Disjoint (R.filter (· ∈ H)) (D.image φ) := by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hy'
    exact hφR d hd (mem_filter.1 hy).1
  calc (R.filter (· ∈ H)).card + D.card = (R.filter (· ∈ H)).card + (D.image φ).card := by
        rw [card_image_of_injOn hinj]
    _ = ((R.filter (· ∈ H)) ∪ D.image φ).card := (card_union_of_disjoint hdisj).symm
    _ ≤ (carrierFinset H).card := by
        refine card_le_card fun y hy => ?_
        simp only [carrierFinset, mem_filter, mem_univ, true_and]
        rcases mem_union.1 hy with hy | hy
        · exact (mem_filter.1 hy).2
        · obtain ⟨d, hd, rfl⟩ := mem_image.1 hy; exact hφmem d hd

/-- The weaker form `|R ∩ H| + |R ∩ (x + H)| ≤ |H|`, since `|X - X| ≥ |X|`. -/
theorem card_inter_add_card_coset_le (H : AddSubgroup G) [DecidablePred (· ∈ H)]
    (hodd : Odd (Fintype.card G)) {R : Finset G} (hR : ThreeAPFree (R : Set G))
    (hsymm : ∀ r ∈ R, -r ∈ R) {x : G} (hx : x + x ∉ H) :
    (R.filter (· ∈ H)).card + (R.filter (fun r => r - x ∈ H)).card ≤
      (carrierFinset H).card := by
  classical
  set X := R.filter (fun r => r - x ∈ H)
  have h := card_inter_add_card_sub_le H hodd hR hsymm hx
  rcases X.eq_empty_or_nonempty with hX | ⟨r₀, hr₀⟩
  · rw [hX, card_empty, add_zero]
    exact le_trans (Nat.le_add_right _ _) h
  change _ + ((X ×ˢ X).image (fun p => p.1 - p.2)).card ≤ _ at h
  have hle : X.card ≤ ((X ×ˢ X).image (fun p => p.1 - p.2)).card := by
    rw [← card_image_of_injective X (sub_left_injective (b := r₀))]
    refine card_le_card fun y hy => ?_
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hy
    exact mem_image.2 ⟨(r, r₀), mem_product.2 ⟨hr, hr₀⟩, rfl⟩
  omega

variable (V V' : AddSubgroup G) [DecidablePred (· ∈ V)] [DecidablePred (· ∈ V')] (A : Finset G)

/-- `∑_{x ∈ V} #{(a, b) ∈ A² : a - b ∈ x + V'} = |V'| · count_V(A)` for `V' ≤ V`. -/
theorem sum_translateOverlap_eq (h : V' ≤ V) :
    ∑ x ∈ carrierFinset V, translateOverlap V' A x =
      (carrierFinset V').card * selfOverlap V A := by
  have hc : ∀ d : G, ((carrierFinset V).filter (fun x => d - x ∈ V')).card =
      if d ∈ V then (carrierFinset V').card else 0 := by
    intro d
    split_ifs with hd
    · rw [← card_filter_sub_mem V' d]
      congr 1
      ext x
      simp only [carrierFinset, mem_filter, mem_univ, true_and]
      refine ⟨fun h' => h'.2, fun h' => ⟨?_, h'⟩⟩
      have := V.sub_mem hd (h h')
      simpa using this
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx hdx
      simp only [carrierFinset, mem_filter, mem_univ, true_and] at hx
      exact hd (by simpa using V.add_mem (h hdx) hx)
  simp only [translateOverlap, card_filter]
  rw [sum_comm, selfOverlap, card_filter, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← card_filter, hc (p.1 - p.2)]
  split_ifs <;> simp

/-- **Unconfined second-moment gain is a relative step.** For `V' ≤ V`,
`∑_{x ∈ V} t(x)² ≤ |V'| · count_V(A) · count_{V'}(A)` with `t(x) = translateOverlap V' A x`. -/
theorem sum_sq_translateOverlap_le (h : V' ≤ V) :
    ∑ x ∈ carrierFinset V, translateOverlap V' A x ^ 2 ≤
      (carrierFinset V').card * selfOverlap V A * selfOverlap V' A := by
  calc ∑ x ∈ carrierFinset V, translateOverlap V' A x ^ 2
      ≤ ∑ x ∈ carrierFinset V, translateOverlap V' A x * selfOverlap V' A :=
        sum_le_sum fun x _ => by
          rw [sq]; exact Nat.mul_le_mul_left _ (translateOverlap_le_selfOverlap V' A x)
    _ = (carrierFinset V').card * selfOverlap V A * selfOverlap V' A := by
        rw [← sum_mul, sum_translateOverlap_eq V V' A h]

end Erdos142Lean.CapSet.BigJump
