/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.NormGraph
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Lev's norm-graph cap sets

Let `K` be a finite field of characteristic `3` with `|K| = q²`, `q = 3^k`, and let
`Y = {y ∈ K | y^q = y}` (the subfield with `q` elements, as a `ZMod 3`-subspace). The norm map
`N x = x^(q+1)` sends `K` into `Y`, and its graph `A = {(x, N x)}` is a cap set in `V = K × Y`
with `|A| = q²` and `|V| = q³` (so the density is `α = 1/q`) and with a flat spectrum: every
non-zero functional `f` on `V` has `(3 |A ∩ {f = j}| - |A|)² ≤ 6 |A|`, i.e. no affine hyperplane
carries relative density more than `α (1 + √6 · α)`.

## Main results

* `Erdos142Lean.NormGraph.exists_flat_cap`: for every `k ≥ 1` there is a cap set `A` of size
  `9^k` in a `ZMod 3`-space of size `27^k` such that every non-zero functional `f` and level `j`
  satisfy `(3 |A ∩ {f = j}| - |A|)² ≤ 6 |A|`.

This rules out a codimension-one step of the form "a set with few three-term progressions has
a hyperplane with relative density increment `≥ c 𝒟 / L`" (`L = log₂(1/α)`): here
`𝒟 = 1 - 1/q` and the best increment is at most `√6 / q`, while `c 𝒟 / L ≍ 1 / k`.
Compare `Erdos142Lean.Meshulam.exists_increment_of_count`, which guarantees `≥ α 𝒟 / (1 - α)`.

## References

* The construction is due to V. Lev; see T. Gowers, *More on the cap-set problem* (blog post,
  18 January 2011), where its Fourier flatness is pointed out.
-/

namespace Erdos142Lean.NormGraph

open Finset Polynomial

section Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 3] [Algebra (ZMod 3) K] (k : ℕ)

omit [Fintype K] [Algebra (ZMod 3) K] in
lemma frob_add (a b : K) : (a + b) ^ 3 ^ k = a ^ 3 ^ k + b ^ 3 ^ k :=
  add_pow_char_pow (p := 3) ..

omit [Fintype K] [CharP K 3] in
lemma frob_smul (c : ZMod 3) (a : K) : (c • a) ^ 3 ^ k = c • a ^ 3 ^ k := by
  rw [Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card_pow, Algebra.smul_def]

/-- The fixed points of `y ↦ y^(3^k)`, as a `ZMod 3`-subspace. -/
def fixSub : Submodule (ZMod 3) K where
  carrier := {y | y ^ 3 ^ k = y}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [frob_add, ha, hb]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact zero_pow (pow_ne_zero _ (by norm_num))
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [frob_smul, ha]

omit [Fintype K] [CharP K 3] [Algebra (ZMod 3) K] in
lemma card_roots_le (p : K[X]) (hp : p ≠ 0) (S : Finset K) (hS : ∀ z ∈ S, p.eval z = 0) :
    #S ≤ p.natDegree :=
  card_le_degree_of_subset_roots (fun z hz => (mem_roots hp).2 (hS z hz))

variable {k} (hK : Fintype.card K = 3 ^ k * 3 ^ k)
include hK

omit [CharP K 3] [Algebra (ZMod 3) K] in
lemma pow_qq (x : K) : (x ^ 3 ^ k) ^ 3 ^ k = x := by
  rw [← pow_mul, ← hK, FiniteField.pow_card]

/-- The norm map `x ↦ x^(q+1)` into `fixSub k`. -/
def normMap (x : K) : fixSub (K := K) k :=
  ⟨x ^ (3 ^ k + 1), by
    change (x ^ (3 ^ k + 1)) ^ 3 ^ k = x ^ (3 ^ k + 1)
    rw [pow_succ, mul_pow, pow_qq hK]; ring⟩

/-- The relative trace `z ↦ z + z^q` into `fixSub k`. -/
def relTrace : K →ₗ[ZMod 3] fixSub (K := K) k where
  toFun z := ⟨z + z ^ 3 ^ k, by
    change (z + z ^ 3 ^ k) ^ 3 ^ k = z + z ^ 3 ^ k
    rw [frob_add, pow_qq hK, add_comm]⟩
  map_add' a b := by
    apply Subtype.ext
    simp only [Submodule.coe_add]
    rw [frob_add]; ring
  map_smul' c a := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, RingHom.id_apply]
    rw [frob_smul, smul_add]

lemma relTrace_surjective (hk : 1 ≤ k) :
    Function.Surjective (relTrace hK) ∧ Nat.card (fixSub (K := K) k) = 3 ^ k := by
  classical
  have hq : 1 < 3 ^ k := Nat.one_lt_pow (by omega) (by norm_num)
  -- `finrank K = 2k`
  have hfK : Module.finrank (ZMod 3) K = k + k := by
    have h := Module.card_eq_pow_finrank (K := ZMod 3) (V := K)
    rw [hK, ZMod.card, ← pow_add] at h
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 3) h).symm
  -- two root counts
  have hdeg1 : (X ^ 3 ^ k + X : K[X]).natDegree = 3 ^ k := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [hq]
  have hdeg2 : (X ^ 3 ^ k - X : K[X]).natDegree = 3 ^ k := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq]
  have hne1 : (X ^ 3 ^ k + X : K[X]) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg1; omega
  have hne2 : (X ^ 3 ^ k - X : K[X]) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg2; omega
  have hker : Fintype.card (LinearMap.ker (relTrace hK)) ≤ 3 ^ k := by
    rw [Fintype.card_of_subtype (univ.filter fun z : K => z ^ 3 ^ k + z = 0) (fun z => by
      simp only [mem_filter, mem_univ, true_and, LinearMap.mem_ker]
      rw [← Subtype.coe_inj]
      simp [relTrace, add_comm])]
    exact (card_roots_le _ hne1 _ (fun z hz => by simpa using (mem_filter.1 hz).2)).trans
      hdeg1.le
  have hY : Fintype.card (fixSub (K := K) k) ≤ 3 ^ k := by
    rw [Fintype.card_of_subtype (univ.filter fun z : K => z ^ 3 ^ k = z) (fun z => by
      simp [fixSub])]
    exact (card_roots_le _ hne2 _ (fun z hz => by simp [(mem_filter.1 hz).2])).trans
      hdeg2.le
  have hfker : Module.finrank (ZMod 3) (LinearMap.ker (relTrace hK)) ≤ k := by
    have h := Module.card_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker (relTrace hK))
    rw [ZMod.card] at h
    rw [h] at hker
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hker
  have hfY : Module.finrank (ZMod 3) (fixSub (K := K) k) ≤ k := by
    have h := Module.card_eq_pow_finrank (K := ZMod 3) (V := fixSub (K := K) k)
    rw [ZMod.card] at h
    rw [h] at hY
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hY
  have hrn := LinearMap.finrank_range_add_finrank_ker (relTrace hK)
  rw [hfK] at hrn
  have hle := Submodule.finrank_le (LinearMap.range (relTrace hK))
  have heq : Module.finrank (ZMod 3) (LinearMap.range (relTrace hK)) =
      Module.finrank (ZMod 3) (fixSub (K := K) k) := by omega
  have htop := Submodule.eq_top_of_finrank_eq heq
  refine ⟨LinearMap.range_eq_top.1 htop, ?_⟩
  have h := Module.card_eq_pow_finrank (K := ZMod 3) (V := fixSub (K := K) k)
  rw [Nat.card_eq_fintype_card, h, ZMod.card]
  congr 1
  omega

lemma normMap_poly (x d : K) :
    normMap hK x + normMap hK (x + d + d) =
      normMap hK (x + d) + normMap hK (x + d) + (normMap hK d + normMap hK d) := by
  apply Subtype.ext
  simp only [normMap, Submodule.coe_add]
  simp only [pow_succ _ (3 ^ k), frob_add]
  ring

lemma normMap_anis (d : K) (h : normMap hK d = 0) : d = 0 := by
  have := congrArg Subtype.val h
  simp only [normMap, ZeroMemClass.coe_zero] at this
  exact (pow_eq_zero_iff (n := 3 ^ k + 1) (Nat.succ_ne_zero _)).1 this

lemma normMap_flat (hk : 1 ≤ k) (β : fixSub (K := K) k →ₗ[ZMod 3] ZMod 3) (hβ : β ≠ 0)
    (h : K) (hh : h ≠ 0) :
    ∃ ℓ : K →ₗ[ZMod 3] ZMod 3, ℓ ≠ 0 ∧
      ∀ x, β (normMap hK (x + h)) = β (normMap hK x) + ℓ x + β (normMap hK h) := by
  refine ⟨β ∘ₗ relTrace hK ∘ₗ LinearMap.mulRight (ZMod 3) (h ^ 3 ^ k), ?_, ?_⟩
  · intro hzero
    obtain ⟨y, hy⟩ : ∃ y, β y ≠ 0 := by
      by_contra hc; push Not at hc; exact hβ (LinearMap.ext hc)
    obtain ⟨z, rfl⟩ := (relTrace_surjective hK hk).1 y
    have hq0 : h ^ 3 ^ k ≠ 0 := pow_ne_zero _ hh
    have := LinearMap.congr_fun hzero (z * (h ^ 3 ^ k)⁻¹)
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.zero_apply,
      inv_mul_cancel_right₀ hq0] at this
    exact hy this
  · intro x
    have key : normMap hK (x + h) =
        normMap hK x + relTrace hK (x * h ^ 3 ^ k) + normMap hK h := by
      apply Subtype.ext
      simp only [normMap, relTrace, Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk]
      rw [pow_succ, pow_succ, pow_succ, frob_add, mul_pow, pow_qq hK]
      ring
    rw [key, map_add, map_add]
    simp [LinearMap.comp_apply, LinearMap.mulRight_apply]

end Field

/-- **Flat-spectrum cap sets** (Lev's construction). For every `k ≥ 1` there is a cap set `A`
with `|A| = 9^k` in a `ZMod 3`-vector space `V` with `|V| = 27^k` (density `α = 3^{-k}`) such
that every non-zero functional `f` and level `j` satisfy `(3 |A ∩ {f = j}| - |A|)² ≤ 6 |A|`;
equivalently every affine hyperplane carries relative density at most `α (1 + √6 · α)`. -/
theorem exists_flat_cap (k : ℕ) (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 3) V) (_ : Fintype V)
      (_ : DecidableEq V) (A : Finset V),
      Fintype.card V = 27 ^ k ∧ #A = 9 ^ k ∧ ThreeAPFree (A : Set V) ∧
      ∀ f : Module.Dual (ZMod 3) V, f ≠ 0 → ∀ j : ZMod 3,
        (3 * (Meshulam.fiberCard f A j : ℤ) - #A) ^ 2 ≤ 6 * #A := by
  classical
  let K := GaloisField 3 (2 * k)
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 3 ^ k * 3 ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 (2 * k) (by omega), ← pow_add]
    ring_nf
  have hY := (relTrace_surjective hK hk).2
  refine ⟨K × fixSub (K := K) k, inferInstance, inferInstance, inferInstance, inferInstance,
    graph (normMap hK), ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, hK, ← Nat.card_eq_fintype_card, hY]
    rw [show (27 : ℕ) = 3 * 3 * 3 by norm_num, mul_pow, mul_pow]
  · rw [card_graph, hK, ← mul_pow]
    norm_num
  · exact graph_threeAPFree _ (normMap_poly hK) (normMap_anis hK)
  · intro f hf j
    exact graph_fiber_sq _ (fun β hβ h hh => normMap_flat hK hk β hβ h hh) f hf j

end Erdos142Lean.NormGraph

namespace Erdos142Lean.NormGraph

open Finset

/-- **No codimension-one step at rate `1/L`.** For every `c > 0` there are `k ≥ 1` and a cap set
`A` of density `3^{-k}` (so `log₃ (1/α) = k`) in which every affine hyperplane `{f = j}` has
relative density increment `(3 |A ∩ {f = j}| - |A|) / |A| ≤ c / k`. Hence no statement of the
form "a cap set of density `α` has a hyperplane with relative increment `≥ c' / log(1/α)`" holds
with a fixed `c' > 0`. -/
theorem no_hyperplane_step (c : ℝ) (hc : 0 < c) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 3) V) (_ : Fintype V)
      (_ : DecidableEq V) (A : Finset V),
      Fintype.card V = 27 ^ k ∧ #A = 9 ^ k ∧ ThreeAPFree (A : Set V) ∧
      ∀ f : Module.Dual (ZMod 3) V, f ≠ 0 → ∀ j : ZMod 3,
        (3 * (Meshulam.fiberCard f A j : ℝ) - #A) * k ≤ c * #A := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (6 / c ^ 2) (by norm_num : (1 : ℝ) < 9 / 4)
  set k := n + 1 with hk
  have hk1 : 1 ≤ k := by omega
  -- `6 k² ≤ c² 9^k`
  have hkey : 6 * (k : ℝ) ^ 2 ≤ c ^ 2 * 9 ^ k := by
    have h1 : (k : ℝ) ^ 2 ≤ 4 ^ k := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      have h' : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast this.le
      calc (k : ℝ) ^ 2 ≤ (2 ^ k) ^ 2 := by gcongr
        _ = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2 : 6 / c ^ 2 ≤ (9 / 4 : ℝ) ^ k := by
      refine hn.le.trans ?_
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hc2 : 0 < c ^ 2 := by positivity
    have h3 : 6 ≤ c ^ 2 * (9 / 4 : ℝ) ^ k := by
      rwa [div_le_iff₀ hc2, mul_comm] at h2
    have h4 : (9 : ℝ) ^ k = (9 / 4) ^ k * 4 ^ k := by
      rw [← mul_pow]; norm_num
    rw [h4]
    have h5 : (0 : ℝ) ≤ 4 ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h3 h5,
      mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 6)]
  obtain ⟨V, i1, i2, i3, i4, A, hV, hA, hcap, hflat⟩ := exists_flat_cap k hk1
  refine ⟨k, hk1, V, i1, i2, i3, i4, A, hV, hA, hcap, fun f hf j => ?_⟩
  have hsq := hflat f hf j
  set b : ℝ := 3 * (Meshulam.fiberCard f A j : ℝ) - #A with hb
  have hsq' : b ^ 2 ≤ 6 * (#A : ℝ) := by
    have : ((3 * (Meshulam.fiberCard f A j : ℤ) - #A) ^ 2 : ℤ) ≤ 6 * #A := hsq
    rw [hb]; exact_mod_cast this
  have hs : (#A : ℝ) = 9 ^ k := by rw [hA]; push_cast; ring
  have hs0 : (0 : ℝ) ≤ #A := by positivity
  rcases le_or_gt b 0 with hb0 | hb0
  · nlinarith [mul_nonneg hc.le hs0]
  · have hbk : (b * k) ^ 2 ≤ (c * #A) ^ 2 := by
      rw [mul_pow, mul_pow]
      have : 6 * (#A : ℝ) * k ^ 2 ≤ c ^ 2 * #A ^ 2 := by
        rw [hs]; nlinarith [hkey, pow_pos (by norm_num : (0:ℝ) < 9) k]
      nlinarith [mul_le_mul_of_nonneg_right hsq' (sq_nonneg (k : ℝ))]
    have h0 : 0 ≤ c * (#A : ℝ) := mul_nonneg hc.le hs0
    exact (pow_le_pow_iff_left₀ (by positivity) h0 (by norm_num)).1 hbk

end Erdos142Lean.NormGraph
