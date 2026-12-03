/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Fourier.Chang
import Erdos142Lean.CapSet.SuperlevelBox

/-!
# Doubling ladders (`docs/BIGJUMP_GENERAL.md` §56)

* `half_ladder_chang`: Chang's lemma for the characters whose *double* is large. If
  `‖Σ_{x∈A} γ(e x)‖ ≥ δ|A|` on `Γ` for an automorphism `e` (doubling on `ℤ/N`, `N` odd), then `Γ`
  is spanned by `{0,±1}`-combinations of a dissociated `Λ ⊆ Γ` with
  `δ²|Λ| ≤ 2 log(|G|/|A|)`. (Apply `Fourier.chang` to `e(A)`.)
* `signed_binary_eq_zero`: a truncated doubling ladder `1, 2, …, 2^{J-1}` is dissociated in `ℤ`:
  `Σ_{j<J} ε_j 2^j = 0` with `ε_j ∈ {−1,0,1}` forces every `ε_j = 0`.
* `selfRep_map_equiv`, `sum_selfRep_pow_map`: the self-correlation `r_A(t) = #{a : a+t ∈ A}`
  and all its moments are invariant under an automorphism. The KM energy cannot see doubling.
-/

namespace Erdos142Lean.CapSet.DoublingLadder

open Finset

section Chang

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- **Half-ladder Chang.** Characters whose image under an automorphism `e` of `G` is in the
`δ`-large spectrum of `A` are spanned by a small dissociated subset. -/
theorem half_ladder_chang (A : Finset G) (hA : A.Nonempty) (e : G ≃+ G) {δ : ℝ} (hδ : 0 < δ)
    (Γ : Finset (AddChar G ℂ)) (hΓ : ∀ γ ∈ Γ, δ * A.card ≤ ‖∑ x ∈ A, γ (e x)‖) :
    ∃ Λ ⊆ Γ, Fourier.Dissociated Λ ∧ δ ^ 2 * Λ.card ≤ 2 * Real.log (Fintype.card G / A.card) ∧
      ∀ γ ∈ Γ, ∃ S ⊆ Λ, ∃ T ⊆ S, ∀ x, γ x = Fourier.patt S T x := by
  have hcard : (A.map e.toEquiv.toEmbedding).card = A.card := card_map _
  have hne : (A.map e.toEquiv.toEmbedding).Nonempty := hA.map
  have hsum : ∀ γ : AddChar G ℂ, ∑ y ∈ A.map e.toEquiv.toEmbedding, γ y = ∑ x ∈ A, γ (e x) :=
    fun γ => by rw [sum_map]; rfl
  obtain ⟨Λ, hΛΓ, hΛ, hcardΛ, hspan⟩ := Fourier.chang (A.map e.toEquiv.toEmbedding) hne hδ Γ
    (fun γ hγ => by rw [hsum, hcard]; exact hΓ γ hγ)
  exact ⟨Λ, hΛΓ, hΛ, by rwa [hcard] at hcardΛ, hspan⟩

end Chang

/-- **Ladders are dissociated in `ℤ`.** `Σ_{j<J} ε_j 2^j = 0` with `ε_j ∈ {−1, 0, 1}` forces
`ε_j = 0` for all `j < J`. -/
theorem signed_binary_eq_zero (J : ℕ) (ε : ℕ → ℤ) (hε : ∀ j, ε j = -1 ∨ ε j = 0 ∨ ε j = 1)
    (hsum : ∑ j ∈ range J, ε j * 2 ^ j = 0) : ∀ j < J, ε j = 0 := by
  induction J generalizing ε with
  | zero => intro j hj; omega
  | succ J ih =>
    rw [sum_range_succ'] at hsum
    have hrest : ∑ j ∈ range J, ε (j + 1) * 2 ^ (j + 1) = 2 * ∑ j ∈ range J, ε (j + 1) * 2 ^ j := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    rw [hrest, pow_zero, mul_one] at hsum
    have h0 : ε 0 = 0 := by
      have hev : 2 ∣ ε 0 := ⟨-∑ j ∈ range J, ε (j + 1) * 2 ^ j, by linarith⟩
      rcases hε 0 with h | h | h
      · rw [h] at hev; omega
      · exact h
      · rw [h] at hev; omega
    have htail : ∑ j ∈ range J, ε (j + 1) * 2 ^ j = 0 := by
      rw [h0] at hsum; linarith
    have := ih (fun j => ε (j + 1)) (fun j => hε (j + 1)) htail
    intro j hj
    rcases j with _ | j
    · exact h0
    · exact this j (by omega)

section Dilation

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The self-correlation is invariant under an automorphism: `r_{e(A)}(e t) = r_A(t)`. -/
theorem selfRep_map_equiv (A : Finset G) (e : G ≃+ G) (t : G) :
    BigJump.selfRep (A.map e.toEquiv.toEmbedding) (e t) = BigJump.selfRep A t := by
  unfold BigJump.selfRep
  rw [filter_map, card_map]
  congr 1
  refine filter_congr fun a _ => ?_
  simp only [Function.comp, Equiv.toEmbedding_apply, AddEquiv.toEquiv_eq_coe,
    AddEquiv.coe_toEquiv, mem_map]
  constructor
  · rintro ⟨b, hb, hbe⟩
    have : b = a + t := e.injective (by rw [hbe, map_add])
    exact this ▸ hb
  · intro h
    exact ⟨a + t, h, by rw [map_add]⟩

/-- **The KM energy is dilation-blind.** Every moment of `r_A` is invariant under an
automorphism, e.g. doubling on `ℤ/N` with `N` odd. -/
theorem sum_selfRep_pow_map [Fintype G] (A : Finset G) (e : G ≃+ G) (p : ℕ) :
    ∑ t, (BigJump.selfRep (A.map e.toEquiv.toEmbedding) t : ℝ) ^ p =
      ∑ t, (BigJump.selfRep A t : ℝ) ^ p := by
  symm
  exact Fintype.sum_equiv e.toEquiv _ _ fun t => by
    have := selfRep_map_equiv A e t
    simp only [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv] at this ⊢
    rw [this]

end Dilation

end Erdos142Lean.CapSet.DoublingLadder
