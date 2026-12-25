/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Exact Slice-Rank Barrier for Diagonal, Simplex, and Cyclic 3AP Tensors

Formalizes the exact slice-rank lower bound `a + b + c ≥ N` for:
1. The diagonal unit tensor `diagTensor N i j l := if i = j ∧ j = l then 1 else 0`
   over any field `𝔽`.
2. The simplex tensor `simplexTensor N i j l := if i.1 + j.1 + l.1 = N - 1 then 1 else 0`
   over any field `𝔽` (which is `GL_N(𝔽_p)^3`-isomorphic to the cyclic 3AP tensor `T_{p^k}`
   over `𝔽_p`).
3. The cyclic 3AP tensor `cyclic3APTensor N x y z := if x + z = 2 * y then 1 else 0`
   on `(ZMod N)^3` for odd `N ≥ 1` over any field `𝔽` admitting a primitive `N`-th root
   of unity `ω` with `(N : 𝔽) ≠ 0` (and in particular over `ℂ`).

## Proof Outline
* Any `(a, b, c)`-slice decomposition induces three orthogonal kernel subspaces
  `K_U, K_V, K_W ≤ (Fin N → 𝔽)` of dimension at least `N - a, N - b, N - c`, on which
  the trilinear evaluation of the tensor vanishes (`trilinEval_eq_zero_of_sliceDecomp`).
* For any subspace `K ≤ (Fin N → 𝔽)`, the max-support pivot set `maxPivotSet K` satisfies
  `Module.finrank 𝔽 K ≤ (maxPivotSet K).card` (`finrank_le_card_maxPivotSet`), and `K`
  contains a vector nonzero on every pivot index (`exists_mem_ne_zero_on_maxPivotSet`).
* For `diagTensor N`, contracting the third mode with such a vector `γ ∈ K_W` yields a
  diagonal operator of rank `≥ (maxPivotSet K_W).card ≥ N - c` whose range lies in the span
  of `a + b` vectors, forcing `N ≤ a + b + c`.
* For `simplexTensor N`, choosing `l₀ = min(maxPivotSet K_W)` and applying pigeonhole on
  `[0, N - 1 - l₀]` finds pivots `i ∈ maxPivotSet K_U`, `j ∈ maxPivotSet K_V` with
  `i + j + l₀ = N - 1`; the corresponding pivot vectors give a unique nonzero term in
  `trilinEval`, contradicting orthogonality.
* For `cyclic3APTensor N`, the discrete Fourier transform expresses `diagTensor N` as an
  exact linear pullback of `cyclic3APTensor N`, transferring `N ≤ a + b + c` via
  `sliceDecomp_of_linear_pullback`.
-/

noncomputable section

namespace Erdos142Lean.KelleyMeka.SliceRankBarrier

open Finset

/-! ### 1. Slice decompositions, trilinear evaluation, and linear pullbacks -/

/-- A `(a, b, c)`-slice decomposition of a 3-tensor `T : ι₁ → ι₂ → ι₃ → 𝔽`. -/
def SliceDecomp {𝔽 : Type*} [Field 𝔽] {ι₁ ι₂ ι₃ : Type*}
    (T : ι₁ → ι₂ → ι₃ → 𝔽) (a b c : ℕ) : Prop :=
  ∃ (u : Fin a → ι₁ → 𝔽) (A : Fin a → ι₂ → ι₃ → 𝔽)
    (v : Fin b → ι₂ → 𝔽) (B : Fin b → ι₁ → ι₃ → 𝔽)
    (w : Fin c → ι₃ → 𝔽) (C : Fin c → ι₁ → ι₂ → 𝔽),
    ∀ i j l,
      T i j l =
        ∑ r : Fin a, u r i * A r j l +
        ∑ s : Fin b, v s j * B s i l +
        ∑ t : Fin c, w t l * C t i j

/-- Trilinear contraction of a 3-tensor `T` against vectors `α, β, γ`. -/
def trilinEval {𝔽 : Type*} [Field 𝔽] {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (T : ι₁ → ι₂ → ι₃ → 𝔽) (α : ι₁ → 𝔽) (β : ι₂ → 𝔽) (γ : ι₃ → 𝔽) : 𝔽 :=
  ∑ i : ι₁, ∑ j : ι₂, ∑ l : ι₃, T i j l * α i * β j * γ l

/-- Orthogonality lemma: if `α, β, γ` are orthogonal to the `u, v, w` factors of a slice
decomposition of `T`, then `trilinEval T α β γ = 0`. -/
theorem trilinEval_eq_zero_of_sliceDecomp {𝔽 : Type*} [Field 𝔽] {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] {a b c : ℕ}
    {T : ι₁ → ι₂ → ι₃ → 𝔽}
    {u : Fin a → ι₁ → 𝔽} {A : Fin a → ι₂ → ι₃ → 𝔽}
    {v : Fin b → ι₂ → 𝔽} {B : Fin b → ι₁ → ι₃ → 𝔽}
    {w : Fin c → ι₃ → 𝔽} {C : Fin c → ι₁ → ι₂ → 𝔽}
    (hT : ∀ i j l, T i j l =
      ∑ r : Fin a, u r i * A r j l +
      ∑ s : Fin b, v s j * B s i l +
      ∑ t : Fin c, w t l * C t i j)
    {α : ι₁ → 𝔽} {β : ι₂ → 𝔽} {γ : ι₃ → 𝔽}
    (hα : ∀ r : Fin a, ∑ i : ι₁, u r i * α i = 0)
    (hβ : ∀ s : Fin b, ∑ j : ι₂, v s j * β j = 0)
    (hγ : ∀ t : Fin c, ∑ l : ι₃, w t l * γ l = 0) :
    trilinEval T α β γ = 0 := by
  unfold trilinEval
  have hexp : ∀ i j l,
      T i j l * α i * β j * γ l =
        (∑ r : Fin a, (u r i * α i) * (A r j l * β j * γ l)) +
        (∑ s : Fin b, (v s j * β j) * (B s i l * α i * γ l)) +
        (∑ t : Fin c, (w t l * γ l) * (C t i j * α i * β j)) := by
    intro i j l
    rw [hT i j l]
    simp only [add_mul, Finset.sum_mul]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_; ring
      · refine Finset.sum_congr rfl fun s _ => ?_; ring
    · refine Finset.sum_congr rfl fun t _ => ?_; ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have h1 :
      (∑ i : ι₁, ∑ j : ι₂, ∑ l : ι₃, ∑ r : Fin a,
        (u r i * α i) * (A r j l * β j * γ l)) = 0 := by
    calc
      (∑ i : ι₁, ∑ j : ι₂, ∑ l : ι₃, ∑ r : Fin a, (u r i * α i) * (A r j l * β j * γ l))
          = ∑ r : Fin a, ∑ i : ι₁, ∑ j : ι₂, ∑ l : ι₃,
              (u r i * α i) * (A r j l * β j * γ l) := by
            trans (∑ i : ι₁, ∑ r : Fin a, ∑ j : ι₂, ∑ l : ι₃,
                (u r i * α i) * (A r j l * β j * γ l))
            · refine Finset.sum_congr rfl fun i _ => ?_
              trans (∑ j : ι₂, ∑ r : Fin a, ∑ l : ι₃,
                  (u r i * α i) * (A r j l * β j * γ l))
              · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
              · exact Finset.sum_comm
            · exact Finset.sum_comm
      _ = 0 := by
            refine Finset.sum_eq_zero fun r _ => ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hα r, zero_mul]
  have h2 :
      (∑ i : ι₁, ∑ j : ι₂, ∑ l : ι₃, ∑ s : Fin b,
        (v s j * β j) * (B s i l * α i * γ l)) = 0 := by
    calc
      (∑ i : ι₁, ∑ j : ι₂, ∑ l : ι₃, ∑ s : Fin b, (v s j * β j) * (B s i l * α i * γ l))
          = ∑ i : ι₁, ∑ s : Fin b, ∑ j : ι₂, ∑ l : ι₃, (v s j * β j) * (B s i l * α i * γ l) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            trans (∑ j : ι₂, ∑ s : Fin b, ∑ l : ι₃, (v s j * β j) * (B s i l * α i * γ l))
            · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
            · exact Finset.sum_comm
      _ = 0 := by
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ => ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hβ s, zero_mul]
  have h3 :
      (∑ i : ι₁, ∑ j : ι₂, ∑ l : ι₃, ∑ t : Fin c,
        (w t l * γ l) * (C t i j * α i * β j)) = 0 := by
    calc
      (∑ i : ι₁, ∑ j : ι₂, ∑ l : ι₃, ∑ t : Fin c, (w t l * γ l) * (C t i j * α i * β j))
          = ∑ i : ι₁, ∑ j : ι₂, ∑ t : Fin c, ∑ l : ι₃, (w t l * γ l) * (C t i j * α i * β j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = 0 := by
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
              Finset.sum_eq_zero fun t _ => ?_
            simp_rw [← Finset.sum_mul, hγ t, zero_mul]
  rw [h1, h2, h3, add_zero, add_zero]

/-- Slice decompositions are preserved under arbitrary linear pullbacks on the three modes. -/
theorem sliceDecomp_of_linear_pullback {𝔽 : Type*} [Field 𝔽]
    {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {a b c : ℕ} {T : ι₁ → ι₂ → ι₃ → 𝔽} {T' : κ₁ → κ₂ → κ₃ → 𝔽}
    (P : κ₁ → ι₁ → 𝔽) (Q : κ₂ → ι₂ → 𝔽) (R : κ₃ → ι₃ → 𝔽)
    (hpull : ∀ i j l,
      T' i j l = ∑ i' : ι₁, ∑ j' : ι₂, ∑ l' : ι₃, P i i' * Q j j' * R l l' * T i' j' l')
    (h : SliceDecomp T a b c) :
    SliceDecomp T' a b c := by
  rcases h with ⟨u, A, v, B, w, C, hT⟩
  refine ⟨fun r i => ∑ i' : ι₁, P i i' * u r i',
          fun r j l => ∑ j' : ι₂, ∑ l' : ι₃, Q j j' * R l l' * A r j' l',
          fun s j => ∑ j' : ι₂, Q j j' * v s j',
          fun s i l => ∑ i' : ι₁, ∑ l' : ι₃, P i i' * R l l' * B s i' l',
          fun t l => ∑ l' : ι₃, R l l' * w t l',
          fun t i j => ∑ i' : ι₁, ∑ j' : ι₂, P i i' * Q j j' * C t i' j',
          ?_⟩
  intro i j l
  rw [hpull i j l]
  have hexp : ∀ i' j' l',
      P i i' * Q j j' * R l l' * T i' j' l' =
        (∑ r : Fin a, (P i i' * u r i') * (Q j j' * R l l' * A r j' l')) +
        (∑ s : Fin b, (Q j j' * v s j') * (P i i' * R l l' * B s i' l')) +
        (∑ t : Fin c, (R l l' * w t l') * (P i i' * Q j j' * C t i' j')) := by
    intro i' j' l'
    rw [hT i' j' l']
    simp only [mul_add, Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_; ring
      · refine Finset.sum_congr rfl fun s _ => ?_; ring
    · refine Finset.sum_congr rfl fun t _ => ?_; ring
  simp_rw [hexp, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · trans (∑ r : Fin a, ∑ i' : ι₁, ∑ j' : ι₂, ∑ l' : ι₃,
          (P i i' * u r i') * (Q j j' * R l l' * A r j' l'))
      · trans (∑ i' : ι₁, ∑ r : Fin a, ∑ j' : ι₂, ∑ l' : ι₃,
            (P i i' * u r i') * (Q j j' * R l l' * A r j' l'))
        · refine Finset.sum_congr rfl fun i' _ => ?_
          trans (∑ j' : ι₂, ∑ r : Fin a, ∑ l' : ι₃,
              (P i i' * u r i') * (Q j j' * R l l' * A r j' l'))
          · refine Finset.sum_congr rfl fun j' _ => Finset.sum_comm
          · exact Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun r _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    · trans (∑ s : Fin b, ∑ j' : ι₂, ∑ i' : ι₁, ∑ l' : ι₃,
          (Q j j' * v s j') * (P i i' * R l l' * B s i' l'))
      · trans (∑ i' : ι₁, ∑ s : Fin b, ∑ j' : ι₂, ∑ l' : ι₃,
            (Q j j' * v s j') * (P i i' * R l l' * B s i' l'))
        · refine Finset.sum_congr rfl fun i' _ => ?_
          trans (∑ j' : ι₂, ∑ s : Fin b, ∑ l' : ι₃,
              (Q j j' * v s j') * (P i i' * R l l' * B s i' l'))
          · refine Finset.sum_congr rfl fun j' _ => Finset.sum_comm
          · exact Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun s _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  · trans (∑ t : Fin c, ∑ l' : ι₃, ∑ i' : ι₁, ∑ j' : ι₂,
        (R l l' * w t l') * (P i i' * Q j j' * C t i' j'))
    · trans (∑ i' : ι₁, ∑ j' : ι₂, ∑ t : Fin c, ∑ l' : ι₃,
          (R l l' * w t l') * (P i i' * Q j j' * C t i' j'))
      · refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => Finset.sum_comm
      · trans (∑ i' : ι₁, ∑ t : Fin c, ∑ j' : ι₂, ∑ l' : ι₃,
            (R l l' * w t l') * (P i i' * Q j j' * C t i' j'))
        · refine Finset.sum_congr rfl fun i' _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          trans (∑ i' : ι₁, ∑ l' : ι₃, ∑ j' : ι₂,
              (R l l' * w t l') * (P i i' * Q j j' * C t i' j'))
          · refine Finset.sum_congr rfl fun i' _ => Finset.sum_comm
          · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun t _ => ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-! ### 2. Orthogonal kernels and max-support pivot sets -/

/-- Linear map evaluating `a` functionals `u : Fin a → Fin N → 𝔽` on `α : Fin N → 𝔽`. -/
def orthMap {𝔽 : Type*} [Field 𝔽] {N a : ℕ} (u : Fin a → Fin N → 𝔽) :
    (Fin N → 𝔽) →ₗ[𝔽] (Fin a → 𝔽) where
  toFun α r := ∑ i : Fin N, u r i * α i
  map_add' α β := by
    ext r
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c α := by
    ext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- The orthogonal kernel `{α : Fin N → 𝔽 | ∀ r, ∑ i, u r i * α i = 0}`. -/
def orthKernel {𝔽 : Type*} [Field 𝔽] {N a : ℕ} (u : Fin a → Fin N → 𝔽) :
    Submodule 𝔽 (Fin N → 𝔽) :=
  LinearMap.ker (orthMap u)

/-- Membership in `orthKernel u`. -/
theorem mem_orthKernel_iff {𝔽 : Type*} [Field 𝔽] {N a : ℕ}
    (u : Fin a → Fin N → 𝔽) (α : Fin N → 𝔽) :
    α ∈ orthKernel u ↔ ∀ r : Fin a, ∑ i : Fin N, u r i * α i = 0 := by
  simp [orthKernel, LinearMap.mem_ker, orthMap, funext_iff]

/-- Rank-nullity lower bound `N ≤ finrank (orthKernel u) + a`. -/
theorem finrank_orthKernel_ge {𝔽 : Type*} [Field 𝔽] {N a : ℕ}
    (u : Fin a → Fin N → 𝔽) :
    N ≤ Module.finrank 𝔽 (orthKernel u) + a := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (orthMap u)
  have hdom : Module.finrank 𝔽 (Fin N → 𝔽) = N := by
    simp
  have hcod : Module.finrank 𝔽 (LinearMap.range (orthMap u)) ≤ a := by
    calc
      Module.finrank 𝔽 (LinearMap.range (orthMap u))
          ≤ Module.finrank 𝔽 (Fin a → 𝔽) := Submodule.finrank_le _
      _ = a := by simp
  change N ≤ Module.finrank 𝔽 (LinearMap.ker (orthMap u)) + a
  omega

/-- The set of maximum-support pivot indices of a subspace `K ≤ (Fin N → 𝔽)`. -/
def maxPivotSet {𝔽 : Type*} [Field 𝔽] {N : ℕ}
    (K : Submodule 𝔽 (Fin N → 𝔽)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => ∃ α ∈ K, α i ≠ 0 ∧ ∀ i' : Fin N, i < i' → α i' = 0)

/-- Membership characterization for `maxPivotSet K`. -/
theorem mem_maxPivotSet_iff {𝔽 : Type*} [Field 𝔽] {N : ℕ}
    (K : Submodule 𝔽 (Fin N → 𝔽)) (i : Fin N) :
    i ∈ maxPivotSet K ↔ ∃ α ∈ K, α i ≠ 0 ∧ ∀ i' : Fin N, i < i' → α i' = 0 := by
  classical
  simp [maxPivotSet]

/-- Every subspace `K ≤ (Fin N → 𝔽)` has at least `finrank K` max-support pivot indices. -/
theorem finrank_le_card_maxPivotSet {𝔽 : Type*} [Field 𝔽] {N : ℕ}
    (K : Submodule 𝔽 (Fin N → 𝔽)) :
    Module.finrank 𝔽 K ≤ (maxPivotSet K).card := by
  classical
  have hex : ∀ p : maxPivotSet K,
      ∃ α ∈ K, α p.1 ≠ 0 ∧ ∀ i' : Fin N, p.1 < i' → α i' = 0 := fun p =>
    (mem_maxPivotSet_iff K p.1).mp p.2
  choose g hgK hg_ne hg_zero using hex
  have hspan : K ≤ Submodule.span 𝔽 (Set.range g) := by
    have hind : ∀ (m : ℕ) (x : Fin N → 𝔽),
        x ∈ K → (∀ j : Fin N, m ≤ j.1 → x j = 0) → x ∈ Submodule.span 𝔽 (Set.range g) := by
      intro m
      induction m with
      | zero =>
        intro x _ hx0
        have hx : x = 0 := by
          ext j
          exact hx0 j (Nat.zero_le _)
        rw [hx]
        exact Submodule.zero_mem _
      | succ m ih =>
        intro x hxK hx0
        by_cases hm : m < N
        · let i : Fin N := ⟨m, hm⟩
          by_cases hxi : x i = 0
          · refine ih x hxK fun j hj => ?_
            rcases Nat.eq_or_lt_of_le hj with hjeq | hjlt
            · have : j = i := Fin.ext hjeq.symm
              simpa [this] using hxi
            · exact hx0 j hjlt
          · have hi_mem : i ∈ maxPivotSet K := by
              rw [mem_maxPivotSet_iff]
              refine ⟨x, hxK, hxi, fun i' hi' => hx0 i' hi'⟩
            let p : maxPivotSet K := ⟨i, hi_mem⟩
            let c : 𝔽 := x i * (g p i)⁻¹
            let y : Fin N → 𝔽 := x - c • g p
            have hyK : y ∈ K := K.sub_mem hxK (K.smul_mem c (hgK p))
            have hy0 : ∀ j : Fin N, m ≤ j.1 → y j = 0 := by
              intro j hj
              rcases Nat.eq_or_lt_of_le hj with hjeq | hjlt
              · have hji : j = i := Fin.ext hjeq.symm
                subst hji
                simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
                rw [mul_assoc, inv_mul_cancel₀ (hg_ne p), mul_one, sub_self]
              · have hgt : i < j := hjlt
                simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                  hx0 j hjlt, hg_zero p j hgt, mul_zero, sub_zero]
            have hy_span : y ∈ Submodule.span 𝔽 (Set.range g) := ih y hyK hy0
            have hgp_span : g p ∈ Submodule.span 𝔽 (Set.range g) :=
              Submodule.subset_span ⟨p, rfl⟩
            have hx_eq : x = y + c • g p := by
              simp [y]
            rw [hx_eq]
            exact Submodule.add_mem _ hy_span (Submodule.smul_mem _ c hgp_span)
        · refine ih x hxK fun j hj => ?_
          omega
    intro x hxK
    exact hind N x hxK fun j hj => absurd hj (not_le.mpr j.2)
  calc
    Module.finrank 𝔽 K
        ≤ Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range g)) := Submodule.finrank_mono hspan
    _ ≤ (Set.range g).toFinset.card := finrank_span_le_card (Set.range g)
    _ ≤ Fintype.card (maxPivotSet K) := by
          simpa [Set.toFinset_range] using Finset.card_image_le (f := g) (s := Finset.univ)
    _ = (maxPivotSet K).card := Fintype.card_coe _

/-- Every subspace `K ≤ (Fin N → 𝔽)` contains a single vector nonzero at every index in
`maxPivotSet K` (works over every field `𝔽`, including `𝔽_2`). -/
theorem exists_mem_ne_zero_on_maxPivotSet {𝔽 : Type*} [Field 𝔽] {N : ℕ}
    (K : Submodule 𝔽 (Fin N → 𝔽)) :
    ∃ γ ∈ K, ∀ i ∈ maxPivotSet K, γ i ≠ 0 := by
  have hind : ∀ k ≤ N, ∃ γ ∈ K, ∀ i ∈ maxPivotSet K, N - k ≤ i.1 → γ i ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, K.zero_mem, fun i _ hi => by omega⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨γ, hγK, hγ⟩
      let i₀ : Fin N := ⟨N - (k + 1), by omega⟩
      have hi₀_val : i₀.1 = N - (k + 1) := rfl
      by_cases hi₀ : i₀ ∈ maxPivotSet K ∧ γ i₀ = 0
      · rcases (mem_maxPivotSet_iff K i₀).mp hi₀.1 with ⟨α, hαK, hα_ne, hα_zero⟩
        refine ⟨γ + α, K.add_mem hγK hαK, fun i hi hge => ?_⟩
        by_cases heq : i = i₀
        · subst heq
          simp [hi₀.2, hα_ne]
        · have hne : i.1 ≠ i₀.1 := fun h => heq (Fin.ext h)
          have hlt : i₀ < i := by
            change i₀.1 < i.1
            omega
          have hge' : N - k ≤ i.1 := by omega
          simp [hα_zero i hlt, hγ i hi hge']
      · refine ⟨γ, hγK, fun i hi hge => ?_⟩
        by_cases heq : i = i₀
        · subst heq
          intro hzero
          exact hi₀ ⟨hi, hzero⟩
        · have hne : i.1 ≠ i₀.1 := fun h => heq (Fin.ext h)
          exact hγ i hi (by omega)
  rcases hind N le_rfl with ⟨γ, hγK, hγ⟩
  exact ⟨γ, hγK, fun i hi => hγ i hi (by omega)⟩

/-! ### 3. Diagonal unit tensor `⟨N⟩` -/

/-- The `N × N × N` diagonal unit tensor `⟨N⟩`. -/
def diagTensor {𝔽 : Type*} [Field 𝔽] (N : ℕ) (i j l : Fin N) : 𝔽 :=
  if i = j ∧ j = l then 1 else 0

/-- Exact slice-rank lower bound for the diagonal unit tensor `⟨N⟩`: every
`(a, b, c)`-slice decomposition satisfies `N ≤ a + b + c`. -/
theorem diagTensor_slice_rank_ge {𝔽 : Type*} [Field 𝔽] {N a b c : ℕ}
    (h : SliceDecomp (diagTensor (𝔽 := 𝔽) N) a b c) :
    N ≤ a + b + c := by
  classical
  rcases h with ⟨u, A, v, B, w, C, hT⟩
  have hKW : N ≤ (maxPivotSet (orthKernel w)).card + c := by
    have h1 := finrank_orthKernel_ge w
    have h2 := finrank_le_card_maxPivotSet (orthKernel w)
    omega
  set KW := orthKernel w
  rcases exists_mem_ne_zero_on_maxPivotSet KW with ⟨γ, hγK, hγ_ne⟩
  have hγ_orth : ∀ t : Fin c, ∑ l : Fin N, w t l * γ l = 0 :=
    (mem_orthKernel_iff w γ).mp hγK
  -- Define the contracted linear operator `L(x)_i = γ_i * x_i`.
  let L : (Fin N → 𝔽) →ₗ[𝔽] (Fin N → 𝔽) :=
    { toFun := fun x i => γ i * x i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun r x => by ext i; simp [mul_left_comm] }
  -- Express `L(x)` in the span of `a + b` vectors `u r` and `B' s`.
  let A' : Fin a → Fin N → 𝔽 := fun r j => ∑ l : Fin N, A r j l * γ l
  let B' : Fin b → Fin N → 𝔽 := fun s i => ∑ l : Fin N, B s i l * γ l
  let gens : Fin a ⊕ Fin b → Fin N → 𝔽 := Sum.elim u B'
  have hrange_le : LinearMap.range L ≤ Submodule.span 𝔽 (Set.range gens) := by
    rintro _ ⟨x, rfl⟩
    have hLx : L x =
        (∑ r : Fin a, (∑ j : Fin N, A' r j * x j) • u r) +
        (∑ s : Fin b, (∑ j : Fin N, v s j * x j) • B' s) := by
      ext i
      have hdiag : γ i * x i = ∑ j : Fin N, ∑ l : Fin N, diagTensor N i j l * γ l * x j := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp [diagTensor]
          · intro l _ hli
            simp [diagTensor, Ne.symm hli]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro j _ hji
          refine Finset.sum_eq_zero fun l _ => ?_
          simp [diagTensor, Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      change γ i * x i = _
      rw [hdiag]
      have hexp : ∀ j l,
          diagTensor N i j l * γ l * x j =
            (∑ r : Fin a, (A r j l * γ l * x j) * u r i) +
            (∑ s : Fin b, (v s j * x j) * (B s i l * γ l)) +
            (∑ t : Fin c, (w t l * γ l) * (C t i j * x j)) := by
        intro j l
        rw [hT i j l]
        simp only [add_mul, Finset.sum_mul]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun r _ => ?_; ring
          · refine Finset.sum_congr rfl fun s _ => ?_; ring
        · refine Finset.sum_congr rfl fun t _ => ?_; ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have h3 : (∑ j : Fin N, ∑ l : Fin N, ∑ t : Fin c, (w t l * γ l) * (C t i j * x j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun t _ => ?_
        simp_rw [← Finset.sum_mul, hγ_orth t, zero_mul]
      rw [h3, add_zero]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      · trans (∑ r : Fin a, ∑ j : Fin N, ∑ l : Fin N, (A r j l * γ l * x j) * u r i)
        · trans (∑ j : Fin N, ∑ r : Fin a, ∑ l : Fin N, (A r j l * γ l * x j) * u r i)
          · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun r _ => ?_
          simp only [A', Finset.sum_mul]
      · trans (∑ s : Fin b, ∑ j : Fin N, ∑ l : Fin N, (v s j * x j) * (B s i l * γ l))
        · trans (∑ j : Fin N, ∑ s : Fin b, ∑ l : Fin N, (v s j * x j) * (B s i l * γ l))
          · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun s _ => ?_
          simp only [B', ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hLx]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨Sum.inl r, rfl⟩
    · refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨Sum.inr s, rfl⟩
  -- Lower bound `finrank (range L)` by `(maxPivotSet KW).card`.
  let stdOnPivots : maxPivotSet KW → Fin N → 𝔽 := fun p => Pi.single p.1 (1 : 𝔽)
  have hstd_mem : Submodule.span 𝔽 (Set.range stdOnPivots) ≤ LinearMap.range L := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p.1 (γ p.1)⁻¹, ?_⟩
    ext i
    change γ i * (Pi.single p.1 (γ p.1)⁻¹ : Fin N → 𝔽) i = (Pi.single p.1 (1 : 𝔽) : Fin N → 𝔽) i
    by_cases hpi : i = p.1
    · subst hpi
      simp [mul_inv_cancel₀ (hγ_ne p.1 p.2)]
    · simp [Pi.single_eq_of_ne hpi]
  have hstd_indep : LinearIndependent 𝔽 stdOnPivots := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hp := congr_fun hc p.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdOnPivots, Pi.zero_apply] at hp
    rw [Finset.sum_eq_single p] at hp
    · simpa using hp
    · intro q _ hqp
      have : p.1 ≠ q.1 := fun h => hqp (Subtype.ext h.symm)
      simp [Pi.single_eq_of_ne this]
    · intro hp'; exact absurd (Finset.mem_univ p) hp'
  have hcard_le : (maxPivotSet KW).card ≤ a + b := by
    calc
      (maxPivotSet KW).card
          = Fintype.card (maxPivotSet KW) := (Fintype.card_coe _).symm
      _ = Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range stdOnPivots)) :=
          (finrank_span_eq_card hstd_indep).symm
      _ ≤ Module.finrank 𝔽 (LinearMap.range L) := Submodule.finrank_mono hstd_mem
      _ ≤ Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range gens)) := Submodule.finrank_mono hrange_le
      _ ≤ (Set.range gens).toFinset.card := finrank_span_le_card (Set.range gens)
      _ ≤ Fintype.card (Fin a ⊕ Fin b) := by
          simpa [Set.toFinset_range] using Finset.card_image_le (f := gens) (s := Finset.univ)
      _ = a + b := by simp
  omega

/-! ### 4. Simplex tensor `M_N` -/

/-- The `N × N × N` simplex tensor `M_N(i, j, l) = 1_{i + j + l = N - 1}`. -/
def simplexTensor {𝔽 : Type*} [Field 𝔽] (N : ℕ) (i j l : Fin N) : 𝔽 :=
  if i.1 + j.1 + l.1 = N - 1 then 1 else 0

/-- Exact slice-rank lower bound for the simplex tensor `M_N`: every
`(a, b, c)`-slice decomposition satisfies `N ≤ a + b + c`. -/
theorem simplexTensor_slice_rank_ge {𝔽 : Type*} [Field 𝔽] {N a b c : ℕ}
    (h : SliceDecomp (simplexTensor (𝔽 := 𝔽) N) a b c) :
    N ≤ a + b + c := by
  classical
  by_contra hlt
  push Not at hlt
  rcases h with ⟨u, A, v, B, w, C, hT⟩
  have hTU : N ≤ (maxPivotSet (orthKernel u)).card + a := by
    have := finrank_orthKernel_ge u; have := finrank_le_card_maxPivotSet (orthKernel u); omega
  have hTV : N ≤ (maxPivotSet (orthKernel v)).card + b := by
    have := finrank_orthKernel_ge v; have := finrank_le_card_maxPivotSet (orthKernel v); omega
  have hTW : N ≤ (maxPivotSet (orthKernel w)).card + c := by
    have := finrank_orthKernel_ge w; have := finrank_le_card_maxPivotSet (orthKernel w); omega
  set TU := maxPivotSet (orthKernel u)
  set TV := maxPivotSet (orthKernel v)
  set TW := maxPivotSet (orthKernel w)
  have hTW_ne : TW.Nonempty := Finset.card_pos.mp (by omega)
  let l₀ : Fin N := TW.min' hTW_ne
  have hl₀_mem : l₀ ∈ TW := Finset.min'_mem TW hTW_ne
  have hl₀_le : l₀.1 ≤ c := by
    let ltSet : Finset (Fin N) := Finset.univ.filter (fun l : Fin N => l.1 < l₀.1)
    have hdisj : Disjoint TW ltSet := by
      rw [Finset.disjoint_left]
      intro l hlTW hllt
      have hmin : l₀ ≤ l := Finset.min'_le TW l hlTW
      have hlt' : l.1 < l₀.1 := (Finset.mem_filter.mp hllt).2
      exact absurd hmin (not_le.mpr hlt')
    have hlt_card : ltSet.card = l₀.1 := by
      rw [← Finset.card_range l₀.1]
      refine Finset.card_bij (fun (l : Fin N) _ => l.1) ?_ ?_ ?_
      · intro l hl
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
      · intro l₁ _ l₂ _ h
        exact Fin.ext h
      · intro k hk
        have hklt : k < l₀.1 := Finset.mem_range.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩
    have hunion : (TW ∪ ltSet).card ≤ N := by
      simpa using Finset.card_le_univ (TW ∪ ltSet)
    rw [Finset.card_union_of_disjoint hdisj, hlt_card] at hunion
    omega
  let m : ℕ := N - 1 - l₀.1
  have hm_lt : m < N := by omega
  have hab_le_m : a + b ≤ m := by omega
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.1 ≤ m)
  have hS_card : S.card = m + 1 := by
    rw [← Finset.card_range (m + 1)]
    refine Finset.card_bij (fun (i : Fin N) _ => i.1) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkle⟩, rfl⟩
  have hTU_S : S.card ≤ (TU ∩ S).card + a := by
    have hsub : S \ TU ⊆ Finset.univ \ TU :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ S) Subset.rfl
    have hcompl : (Finset.univ \ TU).card ≤ a := by
      have : (Finset.univ \ TU).card + TU.card = N := by
        simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ TU)
      omega
    have hle : (S \ TU).card ≤ a := (Finset.card_le_card hsub).trans hcompl
    have hsplit : (S \ TU).card + (S ∩ TU).card = S.card :=
      Finset.card_sdiff_add_card_inter S TU
    rw [Finset.inter_comm] at hsplit
    omega
  have hTV_S : S.card ≤ (TV ∩ S).card + b := by
    have hsub : S \ TV ⊆ Finset.univ \ TV :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ S) Subset.rfl
    have hcompl : (Finset.univ \ TV).card ≤ b := by
      have : (Finset.univ \ TV).card + TV.card = N := by
        simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ TV)
      omega
    have hle : (S \ TV).card ≤ b := (Finset.card_le_card hsub).trans hcompl
    have hsplit : (S \ TV).card + (S ∩ TV).card = S.card :=
      Finset.card_sdiff_add_card_inter S TV
    rw [Finset.inter_comm] at hsplit
    omega
  let φ : Fin N → Fin N := fun j => ⟨m - j.1, by omega⟩
  have hφ_sub : (TV ∩ S).image φ ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.sub_le m j.1⟩
  have hφ_card : ((TV ∩ S).image φ).card = (TV ∩ S).card := by
    refine Finset.card_image_of_injOn ?_
    intro j₁ hj₁ j₂ hj₂ hφeq
    have h1 : j₁.1 ≤ m := (Finset.mem_filter.mp (Finset.mem_inter.mp hj₁).2).2
    have h2 : j₂.1 ≤ m := (Finset.mem_filter.mp (Finset.mem_inter.mp hj₂).2).2
    have heq : m - j₁.1 = m - j₂.1 := congrArg Fin.val hφeq
    exact Fin.ext (by omega)
  have hnot_disj : ¬ Disjoint (TU ∩ S) ((TV ∩ S).image φ) := by
    intro hdisj
    have hunion : ((TU ∩ S) ∪ (TV ∩ S).image φ).card ≤ S.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hφ_sub)
    rw [Finset.card_union_of_disjoint hdisj, hφ_card] at hunion
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨i, hiTUS, hiImg⟩
  rcases Finset.mem_image.mp hiImg with ⟨j, hjTVS, hφj⟩
  have hiTU : i ∈ TU := (Finset.mem_inter.mp hiTUS).1
  have hjTV : j ∈ TV := (Finset.mem_inter.mp hjTVS).1
  have hj_le : j.1 ≤ m := (Finset.mem_filter.mp (Finset.mem_inter.mp hjTVS).2).2
  have hsum_eq : i.1 + j.1 + l₀.1 = N - 1 := by
    have hi_val : i.1 = m - j.1 := congrArg Fin.val hφj.symm
    omega
  rcases (mem_maxPivotSet_iff (orthKernel u) i).mp hiTU with ⟨α, hαK, hα_ne, hα_zero⟩
  rcases (mem_maxPivotSet_iff (orthKernel v) j).mp hjTV with ⟨β, hβK, hβ_ne, hβ_zero⟩
  rcases (mem_maxPivotSet_iff (orthKernel w) l₀).mp hl₀_mem with ⟨γ, hγK, hγ_ne, hγ_zero⟩
  have hzero : trilinEval (simplexTensor (𝔽 := 𝔽) N) α β γ = 0 :=
    trilinEval_eq_zero_of_sliceDecomp hT
      ((mem_orthKernel_iff u α).mp hαK)
      ((mem_orthKernel_iff v β).mp hβK)
      ((mem_orthKernel_iff w γ).mp hγK)
  have hval : trilinEval (simplexTensor (𝔽 := 𝔽) N) α β γ = α i * β j * γ l₀ := by
    unfold trilinEval
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single l₀]
        · simp [simplexTensor, hsum_eq]
        · intro l' _ hl'
          by_cases hgt : l₀ < l'
          · simp [hγ_zero l' hgt]
          · have hlt' : l'.1 < l₀.1 := by
              have hle : l'.1 ≤ l₀.1 := not_lt.mp hgt
              have hne : l'.1 ≠ l₀.1 := fun h => hl' (Fin.ext h)
              omega
            have hne_sum : i.1 + j.1 + l'.1 ≠ N - 1 := by omega
            simp [simplexTensor, hne_sum]
        · intro hl₀'; exact absurd (Finset.mem_univ l₀) hl₀'
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun l' _ => ?_
        by_cases hgtj : j < j'
        · simp [hβ_zero j' hgtj]
        · by_cases hgtl : l₀ < l'
          · simp [hγ_zero l' hgtl]
          · have hltj : j'.1 < j.1 := by
              have hle : j'.1 ≤ j.1 := not_lt.mp hgtj
              have hne : j'.1 ≠ j.1 := fun h => hj' (Fin.ext h)
              omega
            have hlel : l'.1 ≤ l₀.1 := not_lt.mp hgtl
            have hne_sum : i.1 + j'.1 + l'.1 ≠ N - 1 := by omega
            simp [simplexTensor, hne_sum]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun l' _ => ?_
      by_cases hgti : i < i'
      · simp [hα_zero i' hgti]
      · by_cases hgtj : j < j'
        · simp [hβ_zero j' hgtj]
        · by_cases hgtl : l₀ < l'
          · simp [hγ_zero l' hgtl]
          · have hlti : i'.1 < i.1 := by
              have hle : i'.1 ≤ i.1 := not_lt.mp hgti
              have hne : i'.1 ≠ i.1 := fun h => hi' (Fin.ext h)
              omega
            have hlej : j'.1 ≤ j.1 := not_lt.mp hgtj
            have hlel : l'.1 ≤ l₀.1 := not_lt.mp hgtl
            have hne_sum : i'.1 + j'.1 + l'.1 ≠ N - 1 := by omega
            simp [simplexTensor, hne_sum]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  have hne : α i * β j * γ l₀ ≠ 0 := mul_ne_zero (mul_ne_zero hα_ne hβ_ne) hγ_ne
  exact hne (hval.symm.trans hzero)

/-! ### 5. Cyclic 3AP tensor `T_N` via Discrete Fourier Transform -/

/-- The cyclic 3-term arithmetic progression tensor `T_N(x, y, z) = 1_{x + z = 2y}`
on `(ZMod N)^3`. -/
def cyclic3APTensor {𝔽 : Type*} [Field 𝔽] (N : ℕ) (x y z : ZMod N) : 𝔽 :=
  if x + z = 2 * y then 1 else 0

private lemma geom_sum_mul_eq {𝔽 : Type*} [Field 𝔽] (x : 𝔽) (n : ℕ) :
    (∑ k ∈ Finset.range n, x ^ k) * (x - 1) = x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

private lemma pow_mod_eq_of_pow_eq_one {𝔽 : Type*} [Field 𝔽] {N : ℕ} {ω : 𝔽}
    (h1 : ω ^ N = 1) (k : ℕ) : ω ^ (k % N) = ω ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k N, pow_add, pow_mul, h1, one_pow, one_mul]

private lemma zmod_char_add {𝔽 : Type*} [Field 𝔽] {N : ℕ} [NeZero N] {ω : 𝔽}
    (h1 : ω ^ N = 1) (a b : ZMod N) :
    ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [ZMod.val_add, pow_mod_eq_of_pow_eq_one h1, pow_add]

private lemma zmod_char_sum {𝔽 : Type*} [Field 𝔽] {N : ℕ} [NeZero N] {ω : 𝔽}
    (hω : IsPrimitiveRoot ω N) (c : ZMod N) :
    (∑ x : ZMod N, ω ^ (c * x).val) = if c = 0 then (N : 𝔽) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [if_neg hc]
    have hne0 : c.val ≠ 0 := fun h => hc (by
      have := ZMod.natCast_zmod_val c
      rw [h, Nat.cast_zero] at this
      exact this.symm)
    have hlt : c.val < N := c.val_lt
    have hne1 : ω ^ c.val ≠ 1 := hω.pow_ne_one_of_pos_of_lt hne0 hlt
    have hsum_eq : (∑ x : ZMod N, ω ^ (c * x).val) = ∑ k ∈ Finset.range N, (ω ^ c.val) ^ k := by
      refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_range.mpr x.val_lt
      · intro x₁ _ x₂ _ h; exact ZMod.val_injective N h
      · intro k hk
        refine ⟨(k : ZMod N), Finset.mem_univ _, ?_⟩
        exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
      · intro x _
        rw [ZMod.val_mul, pow_mod_eq_of_pow_eq_one hω.pow_eq_one, pow_mul]
    rw [hsum_eq]
    have hgeom := geom_sum_mul_eq (ω ^ c.val) N
    have hpow : (ω ^ c.val) ^ N = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)

private lemma zmod_two_mul_eq_zero_iff {N : ℕ} [NeZero N] (hOdd : Odd N) (u : ZMod N) :
    2 * u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rcases hOdd with ⟨k, hk⟩
    have hinv : ((k + 1 : ℕ) : ZMod N) * 2 = 1 := by
      have hnat : ((k + 1 : ℕ) : ZMod N) * 2 = ((N + 1 : ℕ) : ZMod N) := by
        have : (k + 1) * 2 = N + 1 := by omega
        push_cast [← this]
        ring
      rw [hnat, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
    calc
      u = 1 * u := (one_mul u).symm
      _ = (((k + 1 : ℕ) : ZMod N) * 2) * u := by rw [hinv]
      _ = ((k + 1 : ℕ) : ZMod N) * (2 * u) := by rw [mul_assoc]
      _ = 0 := by rw [h, mul_zero]
  · intro h; rw [h, mul_zero]

/-- Exact DFT pullback identity: for odd `N ≥ 1` and a primitive `N`-th root of unity `ω`
with `(N : 𝔽) ≠ 0`, `diagTensor N` is an exact linear pullback of `cyclic3APTensor N`. -/
theorem diagTensor_eq_dft_pullback_cyclic3APTensor {𝔽 : Type*} [Field 𝔽] {N : ℕ}
    [NeZero N] (hOdd : Odd N) {ω : 𝔽} (hω : IsPrimitiveRoot ω N) (hN : (N : 𝔽) ≠ 0)
    (r s t : Fin N) :
    diagTensor (𝔽 := 𝔽) N r s t =
      ∑ x : ZMod N, ∑ y : ZMod N, ∑ z : ZMod N,
        ((N : 𝔽)⁻¹ ^ 2 * ω ^ (((r.1 : ZMod N) * x).val)) *
        (ω ^ ((-(2 * (s.1 : ZMod N)) * y).val)) *
        (ω ^ (((t.1 : ZMod N) * z).val)) *
        cyclic3APTensor (𝔽 := 𝔽) N x y z := by
  let r' : ZMod N := (r.1 : ZMod N)
  let s' : ZMod N := (s.1 : ZMod N)
  let t' : ZMod N := (t.1 : ZMod N)
  have hinner : ∀ x y : ZMod N,
      (∑ z : ZMod N,
        ((N : 𝔽)⁻¹ ^ 2 * ω ^ ((r' * x).val)) *
        (ω ^ ((-(2 * s') * y).val)) *
        (ω ^ ((t' * z).val)) *
        cyclic3APTensor (𝔽 := 𝔽) N x y z)
      = (N : 𝔽)⁻¹ ^ 2 * (ω ^ (((r' - t') * x).val) * ω ^ (((2 * (t' - s')) * y).val)) := by
    intro x y
    rw [Finset.sum_eq_single (2 * y - x)]
    · have hcond : x + (2 * y - x) = 2 * y := by ring
      simp only [cyclic3APTensor, hcond, ite_true, mul_one]
      rw [mul_assoc, mul_assoc]
      congr 1
      rw [← zmod_char_add hω.pow_eq_one, ← zmod_char_add hω.pow_eq_one,
          ← zmod_char_add hω.pow_eq_one]
      congr 2
      ring
    · intro z _ hz
      have hne : x + z ≠ 2 * y := fun h => hz (by
        have : z = 2 * y - x := eq_sub_of_add_eq' h
        exact this)
      simp [cyclic3APTensor, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  change diagTensor (𝔽 := 𝔽) N r s t =
    ∑ x : ZMod N, ∑ y : ZMod N, ∑ z : ZMod N,
      ((N : 𝔽)⁻¹ ^ 2 * ω ^ ((r' * x).val)) *
      (ω ^ ((-(2 * s') * y).val)) *
      (ω ^ ((t' * z).val)) *
      cyclic3APTensor (𝔽 := 𝔽) N x y z
  simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, zmod_char_sum hω]
  have hrt : (r' - t' = 0) ↔ r = t := by
    rw [sub_eq_zero]
    constructor
    · intro h
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt r.2, ZMod.val_natCast_of_lt t.2] at hval
      exact Fin.ext hval
    · intro h; subst h; rfl
  have hts : (2 * (t' - s') = 0) ↔ t = s := by
    rw [zmod_two_mul_eq_zero_iff hOdd, sub_eq_zero]
    constructor
    · intro h
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt t.2, ZMod.val_natCast_of_lt s.2] at hval
      exact Fin.ext hval
    · intro h; subst h; rfl
  by_cases hrs : r = s ∧ s = t
  · rcases hrs with ⟨rfl, rfl⟩
    have h1 : r' - t' = 0 := hrt.mpr rfl
    have h2 : 2 * (t' - s') = 0 := hts.mpr rfl
    simp only [diagTensor, and_self, ite_true, h1, h2]
    field_simp [hN]
  · simp only [diagTensor, hrs, ite_false]
    by_cases h1 : r' - t' = 0
    · have hrt_eq : r = t := hrt.mp h1
      have h2 : 2 * (t' - s') ≠ 0 := fun h => hrs ⟨hrt_eq.trans (hts.mp h), (hts.mp h).symm⟩
      simp [h1, h2]
    · simp [h1]

/-- Exact slice-rank lower bound for the cyclic 3AP tensor `T_N` over any field `𝔽`
admitting a primitive `N`-th root of unity `ω` with `(N : 𝔽) ≠ 0` (for odd `N ≥ 1`). -/
theorem cyclic3APTensor_slice_rank_ge {𝔽 : Type*} [Field 𝔽] {N a b c : ℕ}
    [NeZero N] (hOdd : Odd N) {ω : 𝔽} (hω : IsPrimitiveRoot ω N) (hN : (N : 𝔽) ≠ 0)
    (h : SliceDecomp (cyclic3APTensor (𝔽 := 𝔽) N) a b c) :
    N ≤ a + b + c := by
  have hdiag : SliceDecomp (diagTensor (𝔽 := 𝔽) N) a b c :=
    sliceDecomp_of_linear_pullback
      (fun r x => (N : 𝔽)⁻¹ ^ 2 * ω ^ (((r.1 : ZMod N) * x).val))
      (fun s y => ω ^ ((-(2 * (s.1 : ZMod N)) * y).val))
      (fun t z => ω ^ (((t.1 : ZMod N) * z).val))
      (diagTensor_eq_dft_pullback_cyclic3APTensor hOdd hω hN)
      h
  exact diagTensor_slice_rank_ge hdiag

/-- Exact slice-rank lower bound for the cyclic 3AP tensor `T_N` over `ℂ` (for odd `N ≥ 1`). -/
theorem cyclic3APTensor_complex_slice_rank_ge {N a b c : ℕ} [NeZero N] (hOdd : Odd N)
    (h : SliceDecomp (cyclic3APTensor (𝔽 := ℂ) N) a b c) :
    N ≤ a + b + c :=
  cyclic3APTensor_slice_rank_ge hOdd
    (Complex.isPrimitiveRoot_exp N (NeZero.ne N))
    (Nat.cast_ne_zero.mpr (NeZero.ne N))
    h

end Erdos142Lean.KelleyMeka.SliceRankBarrier
