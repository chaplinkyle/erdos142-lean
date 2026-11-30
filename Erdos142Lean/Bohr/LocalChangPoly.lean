/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bohr.LocalChang

/-!
# A local Chang lemma with polynomial width

`Erdos142Lean.Bohr.local_chang_bohr` measures dissociativity against the uniform measure on
`S = B(Γ₀, ρ)`. A `{0, ±1}`-combination with `S`-sum larger than `η |S|` is then only known to
be `2κ/η`-close to `1`, and the Rudin inequality forces `η ≤ exp (-δ M)`: the width of the new
Bohr set is exponentially small in the rank increment `M`.

Following Sanders, we measure dissociativity against an iterated convolution instead: the
push-forward of counting measure on `Ω = S₁ × S₂^L` under `(a, b) ↦ a + b₁ + ⋯ + b_L`, where
`S₁ = B(Γ₀, ρ + L ρ₂)` and `S₂ = B(Γ₀, ρ₂)`. Its Fourier coefficients factor as
`Ŝ₁(χ) Ŝ₂(χ)^L`, so a combination with sum larger than `η |Ω|` has `|Ŝ₂(χ)| > η^(1/L) ≥ 1/2`
once `2^(-L) ≤ η`, i.e. `L ≈ δ M / log 2`. Such a combination is `4κ`-close to `1` on
`B(Γ₀, s)` whenever `|B(Γ₀, ρ₂ + s)| ≤ (1 + κ)|S₂|`, with no dependence on `η`. The measure
dominates `|S₂|^L` times counting measure on `S`, and `|Ω| / |S₂|^L = |S₁| ≤ (5/4)|S|` by
regularity at scale `ρ`, so the rank increment is unchanged.

The price is two regularity conditions at scales `ρ₂ ≈ ρ/(L d)` and `s ≈ κ ρ₂ / d`, both
polynomial in the rank `d` and in `M`.

* `sum_convMap_eq`: `∑_{ω ∈ Ω} ψ(φ ω) = (∑_{S₁} ψ) (∑_{S₂} ψ)^L` for multiplicative `ψ`.
* `local_chang_bohr_poly`, `local_chang_bohr_subset_poly`: if `X ⊆ S` is nonempty,
  `2 log (2|S|/|X|) < δ² M`, `η exp (δ M) ≤ 1` and `2^(-L) ≤ η`, then every set `Γ` of
  `δ`-large characters of `X` has `Λ ⊆ Γ` with `|Λ| < M` and
  `B(Γ₀ ∪ Λ, min s r) ⊆ B(Γ, 4κ + |Λ| r)`.

## References

* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012), Lemma 6.3.
* T. F. Bloom, O. Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, Essent. Number Theory 2 (2023).
-/

namespace Erdos142Lean.Bohr

open Finset Real Erdos142Lean.Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The sample space `S₁ × S₂^L` of an iterated convolution. -/
def convSpace (S₁ S₂ : Finset G) (L : ℕ) : Finset (G × (Fin L → G)) :=
  S₁ ×ˢ Fintype.piFinset fun _ => S₂

/-- The sum map `(a, b) ↦ a + b₁ + ⋯ + b_L`. -/
def convMap {L : ℕ} (ω : G × (Fin L → G)) : G := ω.1 + ∑ i, ω.2 i

omit [Fintype G] [AddCommGroup G] in
lemma card_convSpace (S₁ S₂ : Finset G) (L : ℕ) :
    (convSpace S₁ S₂ L).card = S₁.card * S₂.card ^ L := by
  simp [convSpace, Finset.card_product, Fintype.card_piFinset]

omit [Fintype G] in
/-- Multiplicative functions turn sums into products. -/
lemma map_sum_of_mul {ψ : G → ℂ} (hmul : ∀ x y, ψ (x + y) = ψ x * ψ y) (h0 : ψ 0 = 1)
    {ι : Type*} (s : Finset ι) (b : ι → G) : ψ (∑ i ∈ s, b i) = ∏ i ∈ s, ψ (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, hmul, ih]

omit [Fintype G] in
/-- **Fourier coefficients of an iterated convolution factor.** For multiplicative `ψ` with
`ψ 0 = 1`, `∑_{ω ∈ S₁ × S₂^L} ψ(a + ∑ bᵢ) = (∑_{S₁} ψ) (∑_{S₂} ψ)^L`. -/
lemma sum_convMap_eq (S₁ S₂ : Finset G) (L : ℕ) {ψ : G → ℂ}
    (hmul : ∀ x y, ψ (x + y) = ψ x * ψ y) (h0 : ψ 0 = 1) :
    ∑ ω ∈ convSpace S₁ S₂ L, ψ (convMap ω) = (∑ a ∈ S₁, ψ a) * (∑ b ∈ S₂, ψ b) ^ L := by
  simp only [convSpace, convMap, Finset.sum_product, hmul, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  simp_rw [map_sum_of_mul hmul h0 Finset.univ]
  rw [← Finset.prod_univ_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Sums of `L` elements of `B(Γ, ρ₂)` lie in `B(Γ, L ρ₂)`. -/
lemma sum_mem_bohr {Γ : Finset (AddChar G ℂ)} {ρ₂ : ℝ} {ι : Type*}
    (s : Finset ι) {b : ι → G} (hb : ∀ i ∈ s, b i ∈ bohr Γ ρ₂) :
    ∑ i ∈ s, b i ∈ bohr Γ (s.card * ρ₂) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_bohr Γ le_rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_succ, add_mul, one_mul,
      add_comm _ ρ₂]
    exact add_mem_bohr (hb i (Finset.mem_insert_self i s))
      (ih fun j hj => hb j (Finset.mem_insert_of_mem hj))

/-- **Domination.** For `X ⊆ B(Γ₀, ρ)` and `F ≥ 0`, the iterated convolution on
`B(Γ₀, ρ + L ρ₂) × B(Γ₀, ρ₂)^L` dominates `|B(Γ₀, ρ₂)|^L` times counting measure on `X`. -/
lemma convSpace_dominates (Γ₀ : Finset (AddChar G ℂ)) {ρ ρ₂ : ℝ} (L : ℕ) {X : Finset G}
    (hXS : X ⊆ bohr Γ₀ ρ) (F : G → ℝ) (hF : ∀ x, 0 ≤ F x) :
    ((bohr Γ₀ ρ₂).card : ℝ) ^ L * ∑ x ∈ X, F x ≤
      ∑ ω ∈ convSpace (bohr Γ₀ (ρ + L * ρ₂)) (bohr Γ₀ ρ₂) L, F (convMap ω) := by
  classical
  set S₁ := bohr Γ₀ (ρ + L * ρ₂)
  set P := Fintype.piFinset fun _ : Fin L => bohr Γ₀ ρ₂
  have hP : (P.card : ℝ) = ((bohr Γ₀ ρ₂).card : ℝ) ^ L := by
    simp [P, Fintype.card_piFinset]
  simp only [convSpace, convMap]
  rw [Finset.sum_product_right, ← hP, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun b hb => ?_
  have hmem : ∀ x ∈ X, x - ∑ i, b i ∈ S₁ := fun x hx => by
    have hbsum := sum_mem_bohr Finset.univ fun i _ => Fintype.mem_piFinset.1 hb i
    rw [Finset.card_univ, Fintype.card_fin] at hbsum
    exact sub_mem_bohr (hXS hx) hbsum
  calc ∑ x ∈ X, F x = ∑ a ∈ X.image (· - ∑ i, b i), F (a + ∑ i, b i) := by
        rw [Finset.sum_image fun x _ y _ h => sub_left_injective h]
        simp
    _ ≤ ∑ a ∈ S₁, F (a + ∑ i, b i) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun a ha => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
            exact hmem x hx)
          fun _ _ _ => hF _

omit [Fintype G] in
/-- A multiplicative `ψ` (`ψ 0 = 1`, `‖ψ‖ ≤ 1`) with `‖∑_{ω ∈ S₁ × S₂^L} ψ(φ ω)‖ > η |Ω|` and
`2^(-L) ≤ η` has `‖∑_{x ∈ S₂} ψ(x)‖ > |S₂| / 2`. -/
lemma half_lt_of_large_convSum (S₁ S₂ : Finset G) (L : ℕ) {ψ : G → ℂ}
    (hmul : ∀ x y, ψ (x + y) = ψ x * ψ y) (h0 : ψ 0 = 1) (hnorm : ∀ x, ‖ψ x‖ ≤ 1) {η : ℝ}
    (hL : (1 / 2 : ℝ) ^ L ≤ η)
    (hbig : η * (convSpace S₁ S₂ L).card < ‖∑ ω ∈ convSpace S₁ S₂ L, ψ (convMap ω)‖) :
    1 / 2 * S₂.card < ‖∑ x ∈ S₂, ψ x‖ := by
  rw [sum_convMap_eq S₁ S₂ L hmul h0, norm_mul, norm_pow, card_convSpace] at hbig
  push_cast at hbig
  have hA : ‖∑ a ∈ S₁, ψ a‖ ≤ S₁.card :=
    (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum fun a (_ : a ∈ S₁) => hnorm a)
  have hB : η * (S₂.card : ℝ) ^ L < ‖∑ x ∈ S₂, ψ x‖ ^ L := by
    by_contra h
    push Not at h
    have := mul_le_mul hA h (by positivity) (Nat.cast_nonneg _)
    linarith
  refine lt_of_pow_lt_pow_left₀ L (norm_nonneg _) ?_
  calc (1 / 2 * (S₂.card : ℝ)) ^ L = (1 / 2) ^ L * (S₂.card : ℝ) ^ L := mul_pow _ _ _
    _ ≤ η * (S₂.card : ℝ) ^ L := mul_le_mul_of_nonneg_right hL (by positivity)
    _ < _ := hB

/-- **Local Chang lemma with polynomial width.** Let `S = B(Γ₀, ρ)`, `S₂ = B(Γ₀, ρ₂)`
(`ρ₂ ≥ 0`), with `|B(Γ₀, ρ + L ρ₂)| ≤ (5/4)|S|` and `|B(Γ₀, ρ₂ + s)| ≤ (1 + κ)|S₂|`. Let
`X ⊆ S` be nonempty, `δ > 0`, `0 < η < 1` with `2^(-L) ≤ η`, and `M` with
`2 log (2|S|/|X|) < δ² M`, `η exp (δ M) ≤ 1`. For every set `Γ` of characters with
`‖∑_{x ∈ X} γ(x)‖ ≥ δ|X|` there is `Λ ⊆ Γ` with `|Λ| < M` such that every
`y ∈ B(Γ₀, s) ∩ B(Λ, r)` has `‖γ(y) - 1‖ ≤ 4κ + |Λ| r` for all `γ ∈ Γ`. -/
theorem local_chang_bohr_poly (X : Finset G) (Γ₀ : Finset (AddChar G ℂ))
    {ρ ρ₂ s κ δ η r : ℝ} (hρ₂ : 0 ≤ ρ₂) (hs : 0 ≤ s) (hr : 0 ≤ r) (hX : X.Nonempty)
    (hXS : X ⊆ bohr Γ₀ ρ) (L : ℕ)
    (hreg₁ : ((bohr Γ₀ (ρ + L * ρ₂)).card : ℝ) ≤ 5 / 4 * (bohr Γ₀ ρ).card)
    (hreg₂ : ((bohr Γ₀ (ρ₂ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ₂).card)
    (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1) (hL : (1 / 2 : ℝ) ^ L ≤ η) (M : ℕ)
    (hM : 2 * log (2 * (bohr Γ₀ ρ).card / X.card) < δ ^ 2 * M) (hηM : η * exp (δ * M) ≤ 1)
    (Γ : Finset (AddChar G ℂ)) (hΓ : ∀ γ ∈ Γ, δ * X.card ≤ ‖∑ x ∈ X, γ x‖) :
    ∃ Λ ⊆ Γ, Λ.card < M ∧ ∀ y ∈ bohr Γ₀ s, y ∈ bohr Λ r → ∀ γ ∈ Γ,
      ‖γ y - 1‖ ≤ 4 * κ + Λ.card * r := by
  classical
  set S₁ := bohr Γ₀ (ρ + L * ρ₂)
  set S₂ := bohr Γ₀ ρ₂
  have hS₂ : (0 : ℝ) < S₂.card := by exact_mod_cast (bohr_nonempty Γ₀ hρ₂).card_pos
  have hX0 : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hXS' : (X.card : ℝ) ≤ (bohr Γ₀ ρ).card := by exact_mod_cast Finset.card_le_card hXS
  have hΩ : ((convSpace S₁ S₂ L).card : ℝ) / ((S₂.card : ℝ) ^ L * X.card) ≤
      5 / 4 * ((bohr Γ₀ ρ).card / X.card) := by
    rw [card_convSpace]; push_cast
    rw [mul_comm ((S₂.card : ℝ) ^ L), mul_div_mul_right _ _ (pow_pos hS₂ L).ne', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hreg₁ hX0.le
  have hcnt := count_lt_of_log (a := δ ^ 2 / 2 * M) (by rwa [le_div_iff₀ hX0, one_mul])
    (by rw [← mul_div_assoc]; linarith) hΩ
  rw [show 2 * (δ ^ 2 / 2 * M) = δ ^ 2 * M by ring] at hcnt
  obtain ⟨Λ, hΛΓ, -, hΛM, hspan⟩ := local_chang_on hX (pow_pos hS₂ L)
    (fun F hF => convSpace_dominates Γ₀ L hXS F hF) hδ hη0.le hη1 M hcnt hηM Γ hΓ
  refine ⟨Λ, hΛΓ, hΛM, fun y hy hyΛ γ hγ => ?_⟩
  obtain ⟨R, hRΛ, T, hTR, h⟩ := hspan γ hγ
  have hP : ‖patt R (R \ T) y - 1‖ ≤ Λ.card * r := by
    refine (norm_patt_sub_one_le Finset.sdiff_subset y).trans ?_
    calc ∑ γ ∈ R, ‖γ y - 1‖ ≤ ∑ _γ ∈ R, r :=
          Finset.sum_le_sum fun χ hχ => (mem_bohr.1 hyΛ) χ (hRΛ hχ)
      _ = R.card * r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Λ.card * r := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card hRΛ) hr
  have hcompl : ∀ x, patt R T x * patt R (R \ T) x = 1 := fun x => by
    rw [mul_comm]; exact patt_mul_patt_compl hTR x
  have h4 : 2 * κ / (1 / 2) = 4 * κ := by ring
  rcases h with h | h
  · set φ : G → ℂ := fun x => γ x * patt R T x with hφ
    have hmul : ∀ x z, φ (x + z) = φ x * φ z := fun x z => by
      simp only [hφ, AddChar.map_add_eq_mul, patt_add]; ring
    have hnorm : ∀ x, ‖φ x‖ ≤ 1 := fun x => by
      simp only [hφ, norm_mul, AddChar.norm_apply, norm_patt, mul_one, le_refl]
    have h0 : φ 0 = 1 := by simp [hφ, patt]
    have hhalf := half_lt_of_large_convSum S₁ S₂ L hmul h0 hnorm hL h
    have hφy := norm_sub_one_le_of_large_sum Γ₀ hs (by norm_num) hreg₂ φ hmul hnorm hhalf hy
    have hγ : γ y = φ y * patt R (R \ T) y := by
      simp only [hφ]; rw [mul_assoc, hcompl, mul_one]
    rw [hγ, ← h4]
    exact (norm_mul_sub_one_le (hnorm y)).trans (add_le_add hφy hP)
  · set φ : G → ℂ := fun x => γ (-x) * patt R T x with hφ
    have hmul : ∀ x z, φ (x + z) = φ x * φ z := fun x z => by
      simp only [hφ, neg_add, AddChar.map_add_eq_mul, patt_add]; ring
    have hnorm : ∀ x, ‖φ x‖ ≤ 1 := fun x => by
      simp only [hφ, norm_mul, AddChar.norm_apply, norm_patt, mul_one, le_refl]
    have h0 : φ 0 = 1 := by simp [hφ, patt]
    have hhalf := half_lt_of_large_convSum S₁ S₂ L hmul h0 hnorm hL h
    have hφy := norm_sub_one_le_of_large_sum Γ₀ hs (by norm_num) hreg₂ φ hmul hnorm hhalf hy
    have hγ : γ (-y) = φ y * patt R (R \ T) y := by
      simp only [hφ]; rw [mul_assoc, hcompl, mul_one]
    rw [← norm_char_neg, hγ, ← h4]
    exact (norm_mul_sub_one_le (hnorm y)).trans (add_le_add hφy hP)

/-- Inclusion form of `local_chang_bohr_poly`: `B(Γ₀ ∪ Λ, min s r) ⊆ B(Γ, 4κ + |Λ| r)`. -/
theorem local_chang_bohr_subset_poly [DecidableEq (AddChar G ℂ)]
    (X : Finset G) (Γ₀ : Finset (AddChar G ℂ)) {ρ ρ₂ s κ δ η r : ℝ} (hρ₂ : 0 ≤ ρ₂)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hX : X.Nonempty) (hXS : X ⊆ bohr Γ₀ ρ) (L : ℕ)
    (hreg₁ : ((bohr Γ₀ (ρ + L * ρ₂)).card : ℝ) ≤ 5 / 4 * (bohr Γ₀ ρ).card)
    (hreg₂ : ((bohr Γ₀ (ρ₂ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ₂).card)
    (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1) (hL : (1 / 2 : ℝ) ^ L ≤ η) (M : ℕ)
    (hM : 2 * log (2 * (bohr Γ₀ ρ).card / X.card) < δ ^ 2 * M) (hηM : η * exp (δ * M) ≤ 1)
    (Γ : Finset (AddChar G ℂ)) (hΓ : ∀ γ ∈ Γ, δ * X.card ≤ ‖∑ x ∈ X, γ x‖) :
    ∃ Λ ⊆ Γ, Λ.card < M ∧ bohr (Γ₀ ∪ Λ) (min s r) ⊆ bohr Γ (4 * κ + Λ.card * r) := by
  obtain ⟨Λ, hΛΓ, hΛM, h⟩ := local_chang_bohr_poly X Γ₀ hρ₂ hs hr hX hXS L hreg₁ hreg₂ hδ hη0
    hη1 hL M hM hηM Γ hΓ
  refine ⟨Λ, hΛΓ, hΛM, fun y hy => ?_⟩
  have hy' := mem_bohr.1 hy
  refine mem_bohr.2 fun γ hγ => h y (mem_bohr.2 fun χ hχ => ?_) (mem_bohr.2 fun χ hχ => ?_) γ hγ
  · exact (hy' χ (Finset.mem_union_left _ hχ)).trans (min_le_left _ _)
  · exact (hy' χ (Finset.mem_union_right _ hχ)).trans (min_le_right _ _)

end Erdos142Lean.Bohr
