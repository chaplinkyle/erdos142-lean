/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.RelativeStep2
import Erdos142Lean.KelleyMeka.RelativeSifting

/-!
# Kelley–Meka steps 1–3 relative to a Bohr set

Chains the two-scale Hölder step (`relative_balancedAutocorr_pow_ge₂`), relative unbalancing
(`relative_unbalance_sift`) and relative dependent random choice (`exists_relSift`) with the
weight `1_D ∘ 1_D` on a halved Bohr set `D`.
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Fourier Erdos142Lean.Bohr

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `∑ₓ (1_D ∘ 1_D)(x) = |D|²`. -/
lemma sum_autocorrR_indR (D : Finset G) : ∑ x, autocorrR (indR D) x = (D.card : ℝ) ^ 2 := by
  simp only [autocorrR]
  rw [Finset.sum_comm]
  have : ∀ y, ∑ x, indR D y * indR D (y + x) = indR D y * D.card := fun y => by
    rw [← Finset.mul_sum]
    congr 1
    rw [show (D.card : ℝ) = ∑ z, indR D z by simp [indR]]
    exact Fintype.sum_equiv (Equiv.addLeft y) _ _ fun x => rfl
  simp_rw [this, ← Finset.sum_mul]
  rw [show ∑ y, indR D y = (D.card : ℝ) by simp [indR]]
  ring

/-- **Relative steps 2–3 from a moment bound.** For a weight `1_D ∘ 1_D` with
`D ⊆ B(Γ, s₀)`, `2s₀ ≤ τ`, `B = B(Γ, ρ)` regular to scale `τ`, and
`∑(1_D ∘ 1_D)(c(F ∘ F))^K ≥ |D|²ε^K` (`K` even), some sifted set `A_s^D ⊆ D` has
`|A_s^D| > |D| α^p ((1 + ε/4)^p - (1 + ε/8)^p)/4` and fewer than `4ηₛ|A_s^D|²` pairs whose
difference lies in `T = {c(1_A ∘ 1_A) ≤ 1 + ε/8}`. -/
theorem relative_sift_of_moment (Γ : Finset (AddChar G ℂ)) {ρ τ s₀ κ ε α c : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) (A : Finset G) (hA : A.Nonempty) (hAB : A ⊆ bohr Γ ρ)
    (hα : α = (A.card : ℝ) / (bohr Γ ρ).card) (hc : c = ((bohr Γ ρ).card : ℝ) / A.card ^ 2)
    (hreg : ((bohr Γ (ρ + τ)).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card)
    (hη : 2 * κ * (bohr Γ ρ).card / A.card ≤ ε / 8)
    (D : Finset G) (hD : D ⊆ bohr Γ s₀) (hs₀ : s₀ + s₀ ≤ τ) (hDne : D.Nonempty)
    {K k p : ℕ} (hK : 1 ≤ K) (hKe : Even K) (hKk : K ≤ k) (hk : Odd k)
    (hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4)
    (hmom : (D.card : ℝ) ^ 2 * ε ^ K ≤ ∑ x, autocorrR (indR D) x *
      (c * autocorrR (fun y => indR A y - α * indR (bohr Γ ρ) y) x) ^ K)
    (hkp : 2 * k ≤ p) (hp : 64 * ((1 + ε / 4) ^ (2 * k) + 1) * (1 + ε / 4) ^ p ≤
      (ε / 2) ^ (2 * k) * (1 + 3 * ε / 8) ^ p)
    {ηs : ℝ} (hηs : 0 < ηs) (hpar : (1 + ε / 8) ^ p ≤ ηs * ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) :
    ∃ s : Fin p → G,
      (D.card : ℝ) * (α ^ p * ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) / 4 <
          (relSift A D s).card ∧
        ∑ a ∈ relSift A D s, ∑ b ∈ relSift A D s,
          (if b - a ∈ univ.filter (fun x => c * autocorrR (indR A) x ≤ 1 + ε / 8)
            then (1 : ℝ) else 0) < 4 * ηs * ((relSift A D s).card : ℝ) ^ 2 := by
  have hW : (0 : ℝ) < ∑ x, autocorrR (indR D) x := by
    rw [sum_autocorrR_indR]; exact pow_pos (Nat.cast_pos.2 hDne.card_pos) 2
  have hsupp : ∀ x, autocorrR (indR D) x ≠ 0 → x ∈ bohr Γ τ := fun x hx =>
    bohr_mono hs₀ (autocorrR_indR_ne_zero_mem Γ D hD hx)
  have hmom' : (∑ x, autocorrR (indR D) x) * ε ^ K ≤ ∑ x, autocorrR (indR D) x *
      |c * autocorrR (fun y => indR A y - α * indR (bohr Γ ρ) y) x| ^ K := by
    rw [sum_autocorrR_indR]; simp_rw [hKe.pow_abs]; exact hmom
  obtain ⟨h1, h2⟩ := relative_unbalance_sift Γ hτ hε A hA hAB hα hc hreg hη (indR D)
    (fun x => by unfold indR; split_ifs <;> norm_num) hsupp hK hKk hk hk4 hW hmom' hkp hp hηs.le
    hpar
  obtain ⟨s, hs1, hs2⟩ := exists_relSift A D _ p hηs hA hDne h2
  refine ⟨s, lt_of_le_of_lt ?_ hs1, hs2⟩
  have hB0 : (0 : ℝ) < (bohr Γ ρ).card := by
    obtain ⟨a, ha⟩ := hA; exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, hAB ha⟩)
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  have hD0 : (0 : ℝ) < D.card := Nat.cast_pos.2 hDne.card_pos
  have hc0 : 0 < c := by rw [hc]; positivity
  rw [sum_autocorrR_indR] at h1
  have e : ∑ x, autocorrR (indR D) x * (c * autocorrR (indR A) x) ^ p =
      c ^ p * ∑ x, autocorrR (indR D) x * autocorrR (indR A) x ^ p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [mul_pow]; ring
  rw [e] at h1
  set Q := ∑ x, autocorrR (indR D) x * autocorrR (indR A) x ^ p
  set R := (1 + ε / 4) ^ p - (1 + ε / 8) ^ p
  have hcA : c ^ p * (A.card : ℝ) ^ p * α ^ p = 1 := by
    rw [← mul_pow, ← mul_pow, hc, hα]; field_simp; simp
  rw [le_div_iff₀ (by positivity)]
  have : (D.card : ℝ) * (α ^ p * R) / 4 * (4 * (A.card : ℝ) ^ p * D.card) =
      (D.card : ℝ) ^ 2 * R * (α ^ p * (A.card : ℝ) ^ p) := by ring
  rw [this]
  have hαA : α ^ p * (A.card : ℝ) ^ p * c ^ p = 1 := by linarith [hcA]
  have hpos : 0 < α ^ p * (A.card : ℝ) ^ p := by
    by_contra h; push Not at h; nlinarith [pow_pos hc0 p]
  calc (D.card : ℝ) ^ 2 * R * (α ^ p * (A.card : ℝ) ^ p)
      ≤ c ^ p * Q * (α ^ p * (A.card : ℝ) ^ p) := mul_le_mul_of_nonneg_right h1 hpos.le
    _ = Q * (α ^ p * (A.card : ℝ) ^ p * c ^ p) := by ring
    _ = Q := by rw [hαA, mul_one]

/-- **Relative steps 1–3 (sifting relative to a Bohr set).** For a 3-AP-free `A ⊆ B(Γ, ρ)`
with `B(Γ, ρ)` regular to scale `4(σ' + σ)`, and `A' ⊆ A ∩ B(Γ, σ)`, there is a halved Bohr
set `D = B(Γ^{1/2}, ρ')`, `ρ' ∈ {σ', σ' + σ}`, and a shift vector `s` such that `A_s^D ⊆ D` has
relative density `> α^p((1 + ε/4)^p - (1 + ε/8)^p)/4` in `D` and few differences in the
level set `T`. The moment input needs only `ε^K ≤ (|A'|/|B(Γ, σ' + σ)|)/2^K`. -/
theorem relative_sift_step (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ σ' κ ε : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (hε : 0 < ε) (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ)
    (hA'A : A' ⊆ A) (hA'σ : A' ⊆ bohr Γ σ) (hA' : A'.Nonempty)
    (hreg : ((bohr Γ (ρ + 4 * (σ' + σ))).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card)
    (hκ : κ ≤ (A.card : ℝ) / (bohr Γ ρ).card / 8)
    (hdense : 4 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card)
    (hη : 2 * κ * (bohr Γ ρ).card / A.card ≤ ε / 8) (m : ℕ)
    (hεK : ε ^ (2 * m + 2) ≤ (A'.card : ℝ) / (bohr Γ (σ' + σ)).card / 2 ^ (2 * m + 2))
    {k p : ℕ} (hKk : 2 * m + 2 ≤ k) (hk : Odd k) (hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4)
    (hkp : 2 * k ≤ p) (hp : 64 * ((1 + ε / 4) ^ (2 * k) + 1) * (1 + ε / 4) ^ p ≤
      (ε / 2) ^ (2 * k) * (1 + 3 * ε / 8) ^ p)
    {ηs : ℝ} (hηs : 0 < ηs) (hpar : (1 + ε / 8) ^ p ≤ ηs * ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) :
    ∃ ρ', (ρ' = σ' ∨ ρ' = σ' + σ) ∧ ∃ s : Fin p → G,
      ((bohr (halveChars hinj Γ) ρ').card : ℝ) * (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
          ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) / 4 <
          (relSift A (bohr (halveChars hinj Γ) ρ') s).card ∧
        ∑ a ∈ relSift A (bohr (halveChars hinj Γ) ρ') s,
          ∑ b ∈ relSift A (bohr (halveChars hinj Γ) ρ') s,
          (if b - a ∈ univ.filter (fun x => ((bohr Γ ρ).card : ℝ) / A.card ^ 2 *
              autocorrR (indR A) x ≤ 1 + ε / 8) then (1 : ℝ) else 0) <
            4 * ηs * ((relSift A (bohr (halveChars hinj Γ) ρ') s).card : ℝ) ^ 2 := by
  set Γh := halveChars hinj Γ with hΓh
  have hsum : 0 ≤ σ' + σ := by linarith
  have hreg2 : ((bohr Γ (ρ + 2 * σ)).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card :=
    le_trans (by exact_mod_cast Finset.card_le_card (bohr_mono (by linarith))) hreg
  have hD : ∀ b ∈ A', ∀ y ∈ bohr Γh σ', y + (b + b) ∈ bohr Γh (σ' + σ) := fun b hb y hy =>
    add_mem_bohr hy ((add_self_mem_bohr_halve hinj Γ σ b).2 (hA'σ hb))
  have hne₁ : (bohr Γh (σ' + σ)).Nonempty := bohr_nonempty _ hsum
  have hne₂ : (bohr Γh σ').Nonempty := bohr_nonempty _ hσ'
  have h := relative_balancedAutocorr_pow_ge₂ hinj Γ hρ hσ A A' hA hAB hA'A hA'σ hreg2 hκ hdense
    hA' (bohr Γh (σ' + σ)) (bohr Γh σ') hne₁ hne₂ hD m
  have c₁ : ((bohr Γh (σ' + σ)).card : ℝ) = (bohr Γ (σ' + σ)).card := by
    rw [hΓh, card_bohr_halve]
  have p₁ : (0 : ℝ) < (bohr Γ (σ' + σ)).card := c₁ ▸ Nat.cast_pos.2 hne₁.card_pos
  have hA0 : (0 : ℝ) < A.card := by
    obtain ⟨a, ha⟩ := hA'; exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, hA'A ha⟩)
  have hAne : A.Nonempty := hA'.mono hA'A
  have hK2 : (0 : ℝ) < 2 ^ (2 * m + 2) := by positivity
  have hτ : 0 ≤ 4 * (σ' + σ) := by linarith
  have key : ∀ r, 0 ≤ r → r ≤ σ' + σ →
      ((bohr Γh r).card : ℝ) ^ 2 * ε ^ (2 * m + 2) ≤ ∑ x, autocorrR (indR (bohr Γh r)) x *
        (((bohr Γ ρ).card : ℝ) / A.card ^ 2 * autocorrR (fun y => indR A y -
          (A.card : ℝ) / (bohr Γ ρ).card * indR (bohr Γ ρ) y) x) ^ (2 * m + 2) →
      ∃ s : Fin p → G,
        ((bohr Γh r).card : ℝ) * (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
            ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) / 4 < (relSift A (bohr Γh r) s).card ∧
          ∑ a ∈ relSift A (bohr Γh r) s, ∑ b ∈ relSift A (bohr Γh r) s,
            (if b - a ∈ univ.filter (fun x => ((bohr Γ ρ).card : ℝ) / A.card ^ 2 *
                autocorrR (indR A) x ≤ 1 + ε / 8) then (1 : ℝ) else 0) <
              4 * ηs * ((relSift A (bohr Γh r) s).card : ℝ) ^ 2 := by
    intro r hr hrs hm
    have hsub : bohr Γh r ⊆ bohr Γ (σ' + σ + (σ' + σ)) :=
      (bohr_halve_subset hinj Γ r).trans (bohr_mono (by linarith))
    exact relative_sift_of_moment Γ hτ hε A hAne hAB rfl rfl hreg hη (bohr Γh r) hsub
      (by linarith) (bohr_nonempty _ hr) (by omega) ⟨m + 1, by ring⟩ hKk hk hk4 hm hkp hp hηs hpar
  rcases h with h | h
  · refine ⟨σ' + σ, Or.inr rfl, key _ hsum le_rfl (le_trans ?_ h)⟩
    rw [c₁]
    have := mul_le_mul_of_nonneg_left hεK (sq_nonneg ((bohr Γ (σ' + σ)).card : ℝ))
    calc _ ≤ ((bohr Γ (σ' + σ)).card : ℝ) ^ 2 *
          ((A'.card : ℝ) / (bohr Γ (σ' + σ)).card / 2 ^ (2 * m + 2)) := this
      _ = _ := by field_simp
  · refine ⟨σ', Or.inl rfl, key _ hσ' (by linarith) (le_trans ?_ h)⟩
    rw [c₁]
    have := mul_le_mul_of_nonneg_left hεK (sq_nonneg ((bohr Γh σ').card : ℝ))
    calc _ ≤ ((bohr Γh σ').card : ℝ) ^ 2 *
          ((A'.card : ℝ) / (bohr Γ (σ' + σ)).card / 2 ^ (2 * m + 2)) := this
      _ = _ := by field_simp

end Erdos142Lean.KelleyMeka
