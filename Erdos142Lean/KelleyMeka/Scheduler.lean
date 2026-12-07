/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.ThreeAP

/-!
# An adaptive scheduler: fibre steps, paid ledgers, window Parseval, coset masses
(`BIGJUMP_GENERAL.md` §91)

* `fibre_exists`: some fibre `G × {y}` carries at least the average mass.
* `fibre_prod`: for a product weight `u₁ ⊗ u₂` with `u₂ y = 1`, the fibre over `y` is `u₁` and the
  total mass is `Σu₁ · Σu₂`. So for `A_s × R` the fibre step multiplies the density by `1/β`
  exactly.
* `ledger_paid_total`: if every step costs at most `K` times its gain and the gains sum to at most
  `L`, then the total cost is at most `K·L`.
* `window_parseval_expand`, `window_parseval`: the second moment of a character sum
  `Σ_i c_i χ_i` against a window `Σ_m a_m ψ_m` equals `|G|` times the sum over the triples with
  `ψ_m + χ_i = χ_j`. If the frequencies are dissociated relative to the window spectrum
  (`ψ_m + χ_i = χ_j ↔ m = m₀ ∧ i = j`), this is Parseval: `|G| · a_{m₀} · Σ|c_i|²`. That is the
  second-moment core of a local Chang lemma relative to theta windows.
* `coset_mass_conv`: convolving with a kernel supported on `ker π` preserves the mass of every
  fibre of `π`. This is the exact "frozen coarse directions" statement of the fine/coarse split.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

section Fibre

variable {G H : Type*} [Fintype G] [Fintype H]

theorem fibre_exists [Nonempty H] (u : G × H → ℝ) :
    ∃ y, ∑ z, u z ≤ (Fintype.card H : ℝ) * ∑ x, u (x, y) := by
  have hs : (Finset.univ : Finset H).Nonempty := Finset.univ_nonempty
  have hle : ∑ _y : H, ∑ z, u z ≤ ∑ y, (Fintype.card H : ℝ) * ∑ x, u (x, y) := by
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.sum_prod_type, Finset.sum_comm]
  obtain ⟨y, -, hy⟩ := Finset.exists_le_of_sum_le hs hle
  exact ⟨y, hy⟩

theorem fibre_prod (u₁ : G → ℝ) (u₂ : H → ℝ) (y : H) (hy : u₂ y = 1) :
    (∑ x, u₁ x * u₂ y = ∑ x, u₁ x) ∧
      ∑ z : G × H, u₁ z.1 * u₂ z.2 = (∑ x, u₁ x) * ∑ y, u₂ y := by
  refine ⟨by simp [hy], ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

end Fibre

theorem ledger_paid_total {J : Type*} (s : Finset J) (c g : J → ℝ) (K L : ℝ) (hK : 0 ≤ K)
    (hc : ∀ j ∈ s, c j ≤ K * g j) (hg : ∑ j ∈ s, g j ≤ L) : ∑ j ∈ s, c j ≤ K * L := by
  calc ∑ j ∈ s, c j ≤ ∑ j ∈ s, K * g j := Finset.sum_le_sum hc
    _ = K * ∑ j ∈ s, g j := (Finset.mul_sum _ _ _).symm
    _ ≤ K * L := mul_le_mul_of_nonneg_left hg hK

section Parseval

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem window_parseval_expand (a : ι → ℂ) (ψ : ι → AddChar G ℂ) (c : κ → ℂ)
    (χ : κ → AddChar G ℂ) [DecidableEq (AddChar G ℂ)] :
    ∑ x, (∑ m, a m * ψ m x) * ((∑ i, c i * χ i x) * (starRingEnd ℂ) (∑ j, c j * χ j x)) =
      (Fintype.card G : ℂ) * ∑ m, ∑ i, ∑ j,
        if ψ m + χ i - χ j = 0 then a m * c i * (starRingEnd ℂ) (c j) else 0 := by
  have hpt : ∀ x, (∑ m, a m * ψ m x) * ((∑ i, c i * χ i x) * (starRingEnd ℂ) (∑ j, c j * χ j x)) =
      ∑ m, ∑ i, ∑ j, a m * c i * (starRingEnd ℂ) (c j) * (ψ m + χ i - χ j) x := by
    intro x
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [AddChar.sub_apply, AddChar.add_apply, AddChar.map_neg_eq_conj, map_mul]
    ring
  have hx : ∀ m i j, ∑ x, a m * c i * (starRingEnd ℂ) (c j) * (ψ m + χ i - χ j) x =
      (Fintype.card G : ℂ) *
        (if ψ m + χ i - χ j = 0 then a m * c i * (starRingEnd ℂ) (c j) else 0) := by
    intro m i j
    rw [← Finset.mul_sum, AddChar.sum_eq_ite]
    split_ifs <;> ring
  simp_rw [hpt]
  refine (Finset.sum_comm).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
  refine (Finset.sum_comm).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  refine (Finset.sum_comm).trans ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hx m i j

theorem window_parseval (a : ι → ℂ) (ψ : ι → AddChar G ℂ) (c : κ → ℂ)
    (χ : κ → AddChar G ℂ) (m₀ : ι)
    (hd : ∀ m i j, ψ m + χ i - χ j = 0 ↔ (m = m₀ ∧ i = j)) :
    ∑ x, (∑ m, a m * ψ m x) * ((∑ i, c i * χ i x) * (starRingEnd ℂ) (∑ j, c j * χ j x)) =
      (Fintype.card G : ℂ) * a m₀ * ∑ i, c i * (starRingEnd ℂ) (c i) := by
  classical
  rw [window_parseval_expand, mul_assoc]
  congr 1
  simp_rw [hd]
  rw [Finset.sum_eq_single m₀ (by intro m _ hm; simp [hm]) (by simp), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  simp [mul_assoc]

end Parseval

section Coset

variable {G Q : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup Q] [DecidableEq Q]

theorem coset_mass_conv (π : G →+ Q) (σ κ : G → ℝ) (hκ : ∀ y, π y ≠ 0 → κ y = 0) (q : Q) :
    ∑ x ∈ univ.filter (fun x => π x = q), ∑ y, σ (x - y) * κ y =
      (∑ y, κ y) * ∑ x ∈ univ.filter (fun x => π x = q), σ x := by
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : π y = 0
  · rw [← Finset.sum_mul, mul_comm]
    congr 1
    refine Finset.sum_nbij' (fun x => x - y) (fun x => x + y) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, hy, sub_zero]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_add, hx, hy, add_zero]
    · intro x _; simp
    · intro x _; simp
    · intro x _; rfl
  · rw [hκ y hy]; simp

end Coset

end Erdos142Lean.KelleyMeka
