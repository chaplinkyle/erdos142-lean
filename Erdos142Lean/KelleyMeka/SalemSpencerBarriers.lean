/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Salem–Spencer and Level-2 Lasserre Algebraic Barriers

Formalizes three exact algebraic barriers for 3AP-free sets:

1. **Barrier 6 — One-Shot `A + A` Sumset Coverage**
   (`salemSpencer_full_sumset_and_offdiag_barrier`):
   The Salem–Spencer set `salemSpencer k ⊆ ZMod (3 ^ k)` of elements with base-3 digits in
   `{0, 1}` has cardinality `2 ^ k`, is strictly 3AP-free, yet achieves 100% full sumset
   coverage `S_k + S_k = ZMod (3 ^ k)` (at Bohr rank `d = 0, ρ = 1`), while its off-diagonal
   sumset is disjoint from `2 • S_k` and has exact cardinality `3 ^ k - 2 ^ k`.

2. **Barrier 7 — Circulant Reflection Minrank**
   (`salemSpencer_circulant_reflection_full_fourier_support`):
   For `S_k = salemSpencer k` and its reflection set `R(S_k) = {2a - b : a, b ∈ S_k, a ≠ b}`,
   `S_k` and `R(S_k)` partition `ZMod (3 ^ k)`. Hence every complex separator `f` with
   `f|_{S_k} = 1` and `f|_{R(S_k)} = 0` is uniquely forced to be `1_{S_k}`, whose discrete
   Fourier transform factors as `∏_{j < k} (1 + ω^{γ · 3^j}) ≠ 0` for every frequency `γ`,
   forcing full Fourier support `3 ^ k`.

3. **Barrier 8 — Level-2 Lasserre SDP** (`lasserre_level2_3ap_sdp_barrier`):
   For every `N ≥ 1`, the symmetric `(N + 1) × (N + 1)` matrix `M` with
   `M_{∅,∅} = 1`, `M_{∅,a} = M_{a,∅} = M_{a,a} = 1 / √3`, and `M_{a,b} = 1 / 3` (`a ≠ b`)
   is positive semidefinite (via an exact sum-of-squares identity), satisfies every distinct
   3AP moment inequality `M_{∅,a} + M_{∅,b} + M_{∅,c} - M_{a,b} - M_{b,c} - M_{a,c} ≤ 1`,
   and achieves linear objective value `∑ a, M_{∅,a} = N / √3`.
-/

noncomputable section

namespace Erdos142Lean.KelleyMeka.SalemSpencerBarriers

open Finset

/-! ### 1. Base-3 representation and Barrier 6: Salem–Spencer sumset coverage -/

/-- Base-3 evaluation of a length-`k` digit vector `v : Fin k → ℕ`. -/
def base3Nat (k : ℕ) (v : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, v j * 3 ^ (j : ℕ)

theorem base3Nat_lt : ∀ (k : ℕ) (v : Fin k → ℕ), (∀ j, v j < 3) → base3Nat k v < 3 ^ k
  | 0, _, _ => by simp [base3Nat]
  | k + 1, v, hv => by
    unfold base3Nat
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ j : Fin k, v j.castSucc * 3 ^ (j : ℕ) < 3 ^ k :=
      base3Nat_lt k (fun j => v j.castSucc) (fun j => hv j.castSucc)
    have hlast : v (Fin.last k) ≤ 2 := Nat.lt_succ_iff.mp (hv (Fin.last k))
    have hmul : v (Fin.last k) * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right (3 ^ k) hlast
    have hpow : 3 ^ (k + 1) = 3 ^ k + 2 * 3 ^ k := by ring
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

theorem base3Nat_injective :
    ∀ (k : ℕ) (v w : Fin k → ℕ),
      (∀ j, v j < 3) → (∀ j, w j < 3) → base3Nat k v = base3Nat k w → v = w
  | 0, v, w, _, _, _ => funext fun j => Fin.elim0 j
  | k + 1, v, w, hv, hw, heq => by
    unfold base3Nat at heq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    simp only [Fin.val_castSucc, Fin.val_last] at heq
    have hSv : ∑ j : Fin k, v j.castSucc * 3 ^ (j : ℕ) < 3 ^ k :=
      base3Nat_lt k (fun j => v j.castSucc) (fun j => hv j.castSucc)
    have hSw : ∑ j : Fin k, w j.castSucc * 3 ^ (j : ℕ) < 3 ^ k :=
      base3Nat_lt k (fun j => w j.castSucc) (fun j => hw j.castSucc)
    have hlast : v (Fin.last k) = w (Fin.last k) := by
      rcases lt_trichotomy (v (Fin.last k)) (w (Fin.last k)) with hlt | heql | hgt
      · have h1 : (v (Fin.last k) + 1) * 3 ^ k ≤ w (Fin.last k) * 3 ^ k :=
          Nat.mul_le_mul_right (3 ^ k) hlt
        have h2 : ∑ j : Fin k, v j.castSucc * 3 ^ (j : ℕ) + v (Fin.last k) * 3 ^ k <
            (v (Fin.last k) + 1) * 3 ^ k := by
          rw [add_mul, one_mul, add_comm]
          exact Nat.add_lt_add_left hSv _
        omega
      · exact heql
      · have h1 : (w (Fin.last k) + 1) * 3 ^ k ≤ v (Fin.last k) * 3 ^ k :=
          Nat.mul_le_mul_right (3 ^ k) hgt
        have h2 : ∑ j : Fin k, w j.castSucc * 3 ^ (j : ℕ) + w (Fin.last k) * 3 ^ k <
            (w (Fin.last k) + 1) * 3 ^ k := by
          rw [add_mul, one_mul, add_comm]
          exact Nat.add_lt_add_left hSw _
        omega
    have hS : base3Nat k (fun j => v j.castSucc) = base3Nat k (fun j => w j.castSucc) := by
      unfold base3Nat
      rw [hlast] at heq
      exact Nat.add_right_cancel heq
    have hinit : (fun j : Fin k => v j.castSucc) = (fun j : Fin k => w j.castSucc) :=
      base3Nat_injective k _ _ (fun j => hv j.castSucc) (fun j => hw j.castSucc) hS
    funext j
    refine Fin.lastCases hlast (fun i => ?_) j
    exact congrFun hinit i

theorem base3Nat_surjective :
    ∀ (k n : ℕ), n < 3 ^ k → ∃ v : Fin k → ℕ, (∀ j, v j < 3) ∧ base3Nat k v = n
  | 0, n, hn => by
    refine ⟨Fin.elim0, fun j => Fin.elim0 j, ?_⟩
    simp only [pow_zero] at hn
    simp [base3Nat]
    omega
  | k + 1, n, hn => by
    have hpos : 0 < 3 ^ k := by positivity
    have hq : n / 3 ^ k < 3 := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      simpa [pow_succ'] using hn
    have hr : n % 3 ^ k < 3 ^ k := Nat.mod_lt n hpos
    obtain ⟨v', hv', hsum'⟩ := base3Nat_surjective k (n % 3 ^ k) hr
    refine ⟨Fin.snoc v' (n / 3 ^ k), ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hq
      · simpa using hv' i
    · unfold base3Nat
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last]
      change base3Nat k v' + n / 3 ^ k * 3 ^ k = n
      rw [hsum', mul_comm, Nat.mod_add_div]

theorem base3Nat_eq_of_zmod_eq {k : ℕ} {v w : Fin k → ℕ}
    (hv : ∀ j, v j < 3) (hw : ∀ j, w j < 3)
    (h : (base3Nat k v : ZMod (3 ^ k)) = (base3Nat k w : ZMod (3 ^ k))) : v = w := by
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (base3Nat_lt k v hv),
      ZMod.val_natCast_of_lt (base3Nat_lt k w hw)] at hval
  exact base3Nat_injective k v w hv hw hval

/-- Embedding of binary digit vectors `Fin k → Fin 2` into `ZMod (3 ^ k)` via base 3. -/
def salemSpencerEmbed (k : ℕ) (v : Fin k → Fin 2) : ZMod (3 ^ k) :=
  (base3Nat k (fun j => (v j : ℕ)) : ZMod (3 ^ k))

theorem salemSpencerEmbed_injective (k : ℕ) : Function.Injective (salemSpencerEmbed k) := by
  intro v w h
  have hnat : (fun j => (v j : ℕ)) = (fun j => (w j : ℕ)) :=
    base3Nat_eq_of_zmod_eq (fun j => by omega) (fun j => by omega) h
  funext j
  exact Fin.ext (congrFun hnat j)

/-- The Salem–Spencer set in `ZMod (3 ^ k)`: elements whose base-3 digits lie in `{0, 1}`. -/
def salemSpencer (k : ℕ) : Finset (ZMod (3 ^ k)) :=
  Finset.univ.image (salemSpencerEmbed k)

/-- The off-diagonal sumset `{a + b : a, b ∈ A, a ≠ b}`. -/
def offdiagSumset {n : ℕ} (A : Finset (ZMod n)) : Finset (ZMod n) :=
  ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)

theorem salemSpencer_card (k : ℕ) : (salemSpencer k).card = 2 ^ k := by
  unfold salemSpencer
  rw [Finset.card_image_of_injective _ (salemSpencerEmbed_injective k), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem salemSpencer_threeAP_free (k : ℕ) :
    ∀ a ∈ salemSpencer k, ∀ b ∈ salemSpencer k, ∀ c ∈ salemSpencer k,
      a + c = 2 * b → a = b := by
  intro a ha b hb c hc heq
  rcases Finset.mem_image.mp ha with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨v, _, rfl⟩
  rcases Finset.mem_image.mp hc with ⟨w, _, rfl⟩
  have hlhs : salemSpencerEmbed k u + salemSpencerEmbed k w =
      (base3Nat k (fun j => (u j : ℕ) + (w j : ℕ)) : ZMod (3 ^ k)) := by
    simp only [salemSpencerEmbed, base3Nat, ← Nat.cast_add, ← Finset.sum_add_distrib, add_mul]
  have hrhs : 2 * salemSpencerEmbed k v =
      (base3Nat k (fun j => 2 * (v j : ℕ)) : ZMod (3 ^ k)) := by
    have h2 : (2 : ZMod (3 ^ k)) = ((2 : ℕ) : ZMod (3 ^ k)) := rfl
    rw [salemSpencerEmbed, h2, ← Nat.cast_mul]
    congr 1
    simp only [base3Nat, Finset.mul_sum, mul_assoc]
  rw [hlhs, hrhs] at heq
  have hdigits : (fun j => (u j : ℕ) + (w j : ℕ)) = (fun j => 2 * (v j : ℕ)) :=
    base3Nat_eq_of_zmod_eq (fun j => by omega) (fun j => by omega) heq
  have huv : u = v := by
    funext j
    have hj := congrFun hdigits j
    have hu : (u j : ℕ) < 2 := (u j).isLt
    have hv : (v j : ℕ) < 2 := (v j).isLt
    have hw : (w j : ℕ) < 2 := (w j).isLt
    exact Fin.ext (by omega)
  rw [huv]

theorem salemSpencer_full_sumset (k : ℕ) :
    ∀ z : ZMod (3 ^ k), ∃ a ∈ salemSpencer k, ∃ b ∈ salemSpencer k, a + b = z := by
  intro z
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  obtain ⟨d, hd, hsum⟩ := base3Nat_surjective k z.val (ZMod.val_lt z)
  let u : Fin k → Fin 2 := fun j => ⟨if d j = 0 then 0 else 1, by split_ifs <;> omega⟩
  let v : Fin k → Fin 2 := fun j => ⟨if d j = 2 then 1 else 0, by split_ifs <;> omega⟩
  refine ⟨salemSpencerEmbed k u, Finset.mem_image_of_mem _ (Finset.mem_univ u),
          salemSpencerEmbed k v, Finset.mem_image_of_mem _ (Finset.mem_univ v), ?_⟩
  have hadd : base3Nat k (fun j => (u j : ℕ)) + base3Nat k (fun j => (v j : ℕ)) = base3Nat k d := by
    unfold base3Nat
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_mul]
    congr 1
    have hdj := hd j
    simp only [u, v]
    split_ifs <;> omega
  simp only [salemSpencerEmbed, ← Nat.cast_add, hadd, hsum, ZMod.natCast_zmod_val]

theorem salemSpencer_offdiag_disjoint_two_smul (k : ℕ) :
    ∀ a ∈ salemSpencer k, ∀ b ∈ salemSpencer k, a ≠ b →
      ∀ c ∈ salemSpencer k, a + b ≠ 2 * c := by
  intro a ha b hb hab c hc heq
  have hac : a = c := salemSpencer_threeAP_free k a ha c hc b hb heq
  have hbc : b = c := salemSpencer_threeAP_free k b hb c hc a ha (by rw [add_comm]; exact heq)
  exact hab (hac.trans hbc.symm)

theorem salemSpencer_offdiag_sumset_eq (k : ℕ) :
    offdiagSumset (salemSpencer k) = Finset.univ \ (salemSpencer k).image (2 * ·) := by
  ext z
  simp only [offdiagSumset, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_sdiff, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
    rintro ⟨c, hc, hce⟩
    exact salemSpencer_offdiag_disjoint_two_smul k a ha b hb hab c hc hce.symm
  · intro hz
    obtain ⟨a, ha, b, hb, habz⟩ := salemSpencer_full_sumset k z
    refine ⟨a, b, ⟨⟨ha, hb⟩, ?_⟩, habz⟩
    intro hab
    apply hz
    refine ⟨a, ha, ?_⟩
    subst hab; rw [two_mul]; exact habz

theorem salemSpencer_offdiag_sumset_card (k : ℕ) :
    (offdiagSumset (salemSpencer k)).card = 3 ^ k - 2 ^ k := by
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  rw [salemSpencer_offdiag_sumset_eq, Finset.card_sdiff, Finset.inter_univ]
  have h2unit : IsUnit (2 : ZMod (3 ^ k)) := by
    change IsUnit ((2 : ℕ) : ZMod (3 ^ k))
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right k (by decide)
  have h2inj : Function.Injective (fun x : ZMod (3 ^ k) => 2 * x) :=
    fun x y h => h2unit.mul_left_cancel h
  rw [Finset.card_image_of_injective _ h2inj, salemSpencer_card, Finset.card_univ, ZMod.card]

/-- **Barrier 6 (One-Shot `A + A` Sumset Coverage):**
For every `k : ℕ`, the Salem–Spencer set `S_k ⊆ ZMod (3 ^ k)` has cardinality `2 ^ k`,
is strictly 3AP-free, covers 100% of `ZMod (3 ^ k)` via `S_k + S_k`, and has off-diagonal
sumset disjoint from `2 • S_k` of exact cardinality `3 ^ k - 2 ^ k`. -/
theorem salemSpencer_full_sumset_and_offdiag_barrier (k : ℕ) :
    (salemSpencer k).card = 2 ^ k ∧
    (∀ a ∈ salemSpencer k, ∀ b ∈ salemSpencer k, ∀ c ∈ salemSpencer k,
      a + c = 2 * b → a = b) ∧
    (∀ z : ZMod (3 ^ k), ∃ a ∈ salemSpencer k, ∃ b ∈ salemSpencer k, a + b = z) ∧
    (∀ a ∈ salemSpencer k, ∀ b ∈ salemSpencer k, a ≠ b →
      ∀ c ∈ salemSpencer k, a + b ≠ 2 * c) ∧
    (offdiagSumset (salemSpencer k)).card = 3 ^ k - 2 ^ k :=
  ⟨salemSpencer_card k,
   salemSpencer_threeAP_free k,
   salemSpencer_full_sumset k,
   salemSpencer_offdiag_disjoint_two_smul k,
   salemSpencer_offdiag_sumset_card k⟩

/-! ### 2. Barrier 7: Circulant reflection minrank and full Fourier support -/

/-- The reflection set `R(A) = {2a - b : a, b ∈ A, a ≠ b}` in `ZMod n`. -/
def reflectionSet {n : ℕ} (A : Finset (ZMod n)) : Finset (ZMod n) :=
  ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => 2 * p.1 - p.2)

theorem salemSpencer_disjoint_reflectionSet (k : ℕ) :
    Disjoint (salemSpencer k) (reflectionSet (salemSpencer k)) := by
  rw [Finset.disjoint_left]
  intro x hx hrx
  simp only [reflectionSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists] at hrx
  rcases hrx with ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
  have h3ap : b + (2 * a - b) = 2 * a := by ring
  have hba : b = a := salemSpencer_threeAP_free k b hb a ha (2 * a - b) hx h3ap
  exact hab hba.symm

theorem salemSpencer_union_reflectionSet_eq_univ (k : ℕ) :
    salemSpencer k ∪ reflectionSet (salemSpencer k) = Finset.univ := by
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  ext z
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  by_cases hz : z ∈ salemSpencer k
  · exact Or.inl hz
  · right
    obtain ⟨d, hd, hsum⟩ := base3Nat_surjective k z.val (ZMod.val_lt z)
    let u : Fin k → Fin 2 := fun j => ⟨if d j = 0 then 0 else 1, by split_ifs <;> omega⟩
    let v : Fin k → Fin 2 := fun j => ⟨if d j = 1 then 1 else 0, by split_ifs <;> omega⟩
    have hnat : 2 * base3Nat k (fun j => (u j : ℕ)) =
        base3Nat k d + base3Nat k (fun j => (v j : ℕ)) := by
      unfold base3Nat
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← add_mul]
      congr 1
      have hdj := hd j
      simp only [u, v]
      split_ifs <;> omega
    have hzmod : 2 * salemSpencerEmbed k u - salemSpencerEmbed k v = z := by
      have h2 : (2 : ZMod (3 ^ k)) = ((2 : ℕ) : ZMod (3 ^ k)) := rfl
      have hcast : (2 : ZMod (3 ^ k)) * salemSpencerEmbed k u =
          z + salemSpencerEmbed k v := by
        rw [salemSpencerEmbed, salemSpencerEmbed, h2, ← Nat.cast_mul, hnat, Nat.cast_add, hsum,
          ZMod.natCast_zmod_val]
      rw [hcast, add_sub_cancel_right]
    have hne : salemSpencerEmbed k u ≠ salemSpencerEmbed k v := by
      intro heq
      apply hz
      rw [← hzmod, heq]
      have hsimp : 2 * salemSpencerEmbed k v - salemSpencerEmbed k v = salemSpencerEmbed k v := by
        ring
      rw [hsimp]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
    simp only [reflectionSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    exact ⟨salemSpencerEmbed k u, salemSpencerEmbed k v,
      ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_univ u),
        Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩, hne⟩, hzmod⟩

theorem salemSpencer_separator_eq_indicator (k : ℕ) (f : ZMod (3 ^ k) → ℂ)
    (h1 : ∀ x ∈ salemSpencer k, f x = 1)
    (h0 : ∀ x ∈ reflectionSet (salemSpencer k), f x = 0) :
    ∀ x : ZMod (3 ^ k), f x = if x ∈ salemSpencer k then 1 else 0 := by
  intro x
  by_cases hx : x ∈ salemSpencer k
  · simp [hx, h1 x hx]
  · have hmem : x ∈ salemSpencer k ∪ reflectionSet (salemSpencer k) := by
      rw [salemSpencer_union_reflectionSet_eq_univ]
      exact Finset.mem_univ x
    rcases Finset.mem_union.mp hmem with h | h
    · exact absurd h hx
    · simp [hx, h0 x h]

/-- Discrete Fourier transform on `ZMod n` with respect to a root of unity `ω : ℂ`. -/
def dft {n : ℕ} [NeZero n] (ω : ℂ) (f : ZMod n → ℂ) (γ : ZMod n) : ℂ :=
  ∑ x : ZMod n, f x * ω ^ (γ.val * x.val)

theorem salemSpencer_dft_indicator_eq_prod (k : ℕ) (ω : ℂ) (γ : ZMod (3 ^ k)) :
    ∑ x ∈ salemSpencer k, ω ^ (γ.val * x.val) =
      ∏ j : Fin k, (1 + ω ^ (γ.val * 3 ^ (j : ℕ))) := by
  unfold salemSpencer
  rw [Finset.sum_image (fun a _ b _ h => salemSpencerEmbed_injective k h)]
  have hterm : ∀ v : Fin k → Fin 2,
      ω ^ (γ.val * (salemSpencerEmbed k v).val) =
        ∏ j : Fin k, ω ^ (γ.val * ((v j : ℕ) * 3 ^ (j : ℕ))) := by
    intro v
    have hval : (salemSpencerEmbed k v).val = base3Nat k (fun j => (v j : ℕ)) :=
      ZMod.val_natCast_of_lt (base3Nat_lt k _ (fun j => by omega))
    rw [hval]
    unfold base3Nat
    rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin k) (b : Fin 2) => ω ^ (γ.val * ((b : ℕ) * 3 ^ (j : ℕ))))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  simp

theorem salemSpencer_dft_indicator_ne_zero (k : ℕ) (ω : ℂ) (hω : ω ^ (3 ^ k) = 1)
    (γ : ZMod (3 ^ k)) :
    ∑ x ∈ salemSpencer k, ω ^ (γ.val * x.val) ≠ 0 := by
  rw [salemSpencer_dft_indicator_eq_prod]
  rw [Finset.prod_ne_zero_iff]
  intro j _ hzero
  have hζ : ω ^ (γ.val * 3 ^ (j : ℕ)) = -1 := by
    linear_combination hzero
  have hpow1 : (ω ^ (γ.val * 3 ^ (j : ℕ))) ^ (3 ^ k) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have hodd : Odd (3 ^ k) := Odd.pow (by decide : Odd 3)
  rw [hζ, hodd.neg_one_pow] at hpow1
  norm_num at hpow1

/-- **Barrier 7 (Circulant Reflection Minrank):**
For any `k : ℕ`, any primitive `3^k`-th root of unity `ω : ℂ`, and any separator
`f : ZMod (3 ^ k) → ℂ` with `f|_{S_k} = 1` and `f|_{R(S_k)} = 0`, the Fourier support
`{γ : dft ω f γ ≠ 0}` has full cardinality `3 ^ k`. -/
theorem salemSpencer_circulant_reflection_full_fourier_support (k : ℕ) (ω : ℂ)
    (hω : IsPrimitiveRoot ω (3 ^ k)) (f : ZMod (3 ^ k) → ℂ)
    (h1 : ∀ x ∈ salemSpencer k, f x = 1)
    (h0 : ∀ x ∈ reflectionSet (salemSpencer k), f x = 0) :
    (Finset.univ.filter (fun γ : ZMod (3 ^ k) => dft ω f γ ≠ 0)).card = 3 ^ k := by
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  have hsep := salemSpencer_separator_eq_indicator k f h1 h0
  have hall : ∀ γ : ZMod (3 ^ k), dft ω f γ ≠ 0 := by
    intro γ
    have hdft : dft ω f γ = ∑ x ∈ salemSpencer k, ω ^ (γ.val * x.val) := by
      unfold dft
      simp_rw [hsep, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hdft]
    exact salemSpencer_dft_indicator_ne_zero k ω hω.pow_eq_one γ
  have hfilt : Finset.univ.filter (fun γ : ZMod (3 ^ k) => dft ω f γ ≠ 0) = Finset.univ := by
    ext γ
    simp [hall γ]
  rw [hfilt, Finset.card_univ, ZMod.card]

/-! ### 3. Barrier 8: Level-2 Lasserre SDP -/

/-- The symmetric `(N + 1) × (N + 1)` level-2 Lasserre moment matrix for 3AP-free sets. -/
def lasserreMatrix (N : ℕ) : Matrix (Option (Fin N)) (Option (Fin N)) ℝ
  | none, none => 1
  | none, some _ => 1 / Real.sqrt 3
  | some _, none => 1 / Real.sqrt 3
  | some a, some b => if a = b then 1 / Real.sqrt 3 else 1 / 3

theorem lasserreMatrix_symm (N : ℕ) :
    ∀ i j : Option (Fin N), lasserreMatrix N i j = lasserreMatrix N j i := by
  intro i j
  cases i <;> cases j <;> simp [lasserreMatrix, eq_comm]

theorem lasserreMatrix_quadForm_eq (N : ℕ) (v : Option (Fin N) → ℝ) :
    ∑ i : Option (Fin N), ∑ j : Option (Fin N), v i * lasserreMatrix N i j * v j =
      (v none + (1 / Real.sqrt 3) * ∑ a : Fin N, v (some a)) ^ 2 +
        (1 / Real.sqrt 3 - 1 / 3) * ∑ a : Fin N, (v (some a)) ^ 2 := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [Fintype.sum_option]
  simp_rw [Fintype.sum_option]
  simp only [lasserreMatrix]
  have h1 : ∑ b : Fin N, v none * (1 / Real.sqrt 3) * v (some b) =
      (1 / Real.sqrt 3) * v none * ∑ b : Fin N, v (some b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ a : Fin N, (v (some a) * (1 / Real.sqrt 3) * v none +
        ∑ b : Fin N, v (some a) * (if a = b then 1 / Real.sqrt 3 else 1 / 3) * v (some b)) =
      (1 / Real.sqrt 3) * v none * ∑ a : Fin N, v (some a) +
        (1 / 3) * (∑ a : Fin N, v (some a)) ^ 2 +
        (1 / Real.sqrt 3 - 1 / 3) * ∑ a : Fin N, (v (some a)) ^ 2 := by
    rw [Finset.sum_add_distrib]
    have ha : ∑ a : Fin N, v (some a) * (1 / Real.sqrt 3) * v none =
        (1 / Real.sqrt 3) * v none * ∑ a : Fin N, v (some a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hb : ∑ a : Fin N, ∑ b : Fin N,
          v (some a) * (if a = b then 1 / Real.sqrt 3 else 1 / 3) * v (some b) =
        (1 / 3) * (∑ a : Fin N, v (some a)) ^ 2 +
          (1 / Real.sqrt 3 - 1 / 3) * ∑ a : Fin N, (v (some a)) ^ 2 := by
      have hsplit : ∀ a b : Fin N,
          v (some a) * (if a = b then 1 / Real.sqrt 3 else 1 / 3) * v (some b) =
            (1 / 3) * (v (some a) * v (some b)) +
              (if a = b then (1 / Real.sqrt 3 - 1 / 3) * (v (some a)) ^ 2 else 0) := by
        intro a b
        split_ifs with hab
        · subst hab; ring
        · ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.mul_sum]
      congr 1
      rw [sq, Finset.sum_mul]
    rw [ha, hb, add_assoc]
  rw [h1, h2]
  field_simp [hsqrt_ne]
  nlinarith [hsq3]

theorem lasserreMatrix_psd (N : ℕ) (v : Option (Fin N) → ℝ) :
    0 ≤ ∑ i : Option (Fin N), ∑ j : Option (Fin N), v i * lasserreMatrix N i j * v j := by
  rw [lasserreMatrix_quadForm_eq]
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hle3 : Real.sqrt 3 ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hcoeff : 0 ≤ 1 / Real.sqrt 3 - 1 / 3 := by
    rw [sub_nonneg, one_div_le_one_div (by norm_num) hpos3]
    exact hle3
  have hsum : 0 ≤ ∑ a : Fin N, (v (some a)) ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  exact add_nonneg (sq_nonneg _) (mul_nonneg hcoeff hsum)

theorem lasserreMatrix_threeAP_moment_le_one (N : ℕ) (a b c : Fin N)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    lasserreMatrix N none (some a) + lasserreMatrix N none (some b) +
      lasserreMatrix N none (some c) - lasserreMatrix N (some a) (some b) -
      lasserreMatrix N (some b) (some c) - lasserreMatrix N (some a) (some c) ≤ 1 := by
  simp only [lasserreMatrix, hab, hbc, hac, ↓reduceIte]
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hle2 : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hval : 1 / Real.sqrt 3 + 1 / Real.sqrt 3 + 1 / Real.sqrt 3 - 1 / 3 - 1 / 3 - 1 / 3 =
      Real.sqrt 3 - 1 := by
    field_simp [ne_of_gt hpos3]
    nlinarith [hsq3]
  linarith

theorem lasserreMatrix_obj_eq (N : ℕ) :
    ∑ a : Fin N, lasserreMatrix N none (some a) = (N : ℝ) / Real.sqrt 3 := by
  simp [lasserreMatrix, div_eq_mul_inv]

/-- **Barrier 8 (Level-2 Lasserre SDP):**
For every `N ≥ 1`, `lasserreMatrix N` is symmetric, positive semidefinite, satisfies every
distinct 3AP moment inequality, and attains linear objective value `N / √3`. -/
theorem lasserre_level2_3ap_sdp_barrier (N : ℕ) (_hN : 1 ≤ N) :
    (∀ i j : Option (Fin N), lasserreMatrix N i j = lasserreMatrix N j i) ∧
    (∀ v : Option (Fin N) → ℝ,
      0 ≤ ∑ i : Option (Fin N), ∑ j : Option (Fin N), v i * lasserreMatrix N i j * v j) ∧
    (∀ a b c : Fin N, a ≠ b → b ≠ c → a ≠ c →
      lasserreMatrix N none (some a) + lasserreMatrix N none (some b) +
        lasserreMatrix N none (some c) - lasserreMatrix N (some a) (some b) -
        lasserreMatrix N (some b) (some c) - lasserreMatrix N (some a) (some c) ≤ 1) ∧
    (∑ a : Fin N, lasserreMatrix N none (some a) = (N : ℝ) / Real.sqrt 3) :=
  ⟨lasserreMatrix_symm N,
   lasserreMatrix_psd N,
   lasserreMatrix_threeAP_moment_le_one N,
   lasserreMatrix_obj_eq N⟩

end Erdos142Lean.KelleyMeka.SalemSpencerBarriers
