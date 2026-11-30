/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bohr.LocalRudin

/-!
# A local Rudin inequality and a local Chang lemma

Chang's lemma (`Erdos142Lean.Fourier.chang`) loses `log (|G| / |X|)`. Inside a Bohr set this is
far too much: for `X ⊆ S = B(Γ, ρ)` the relevant loss is `log (|S| / |X|)`, independent of the
rank of `S`. This file proves such a local version.

The local Rudin inequality and the dissociativity argument live in
`Erdos142Lean.Bohr.LocalRudin`, for general push-forward measures.

* `local_chang` (**local Chang lemma**): if `X ⊆ S`, `2 log (2|S|/|X|) < δ² M` and
  `η exp (δ M) ≤ 1`, every set `Γ` of `δ`-large characters of `X` contains an `(S, η)`-dissociated
  `Λ` with `|Λ| < M` such that every `γ ∈ Γ` becomes, after multiplying `γ(±x)` by a
  `{0, ±1}`-combination of `Λ`, a character with `S`-sum larger than `η |S|`.
* `norm_sub_one_le_of_sum` and `local_chang_bohr`: characters with a large `S`-sum are nearly
  `1` on `B(Γ₀, s)` when `|B(Γ₀, ρ + s)| ≤ (1 + κ)|S|` for `S = B(Γ₀, ρ)` (regularity). Hence
  `B(Γ₀, s) ∩ B(Λ, r) ⊆ B(Γ, 2κ/η + |Λ| r)`, so the large spectrum of `X` is controlled by a
  Bohr set whose rank grows only by `|Λ| < M ≈ 2 δ⁻² log (2 |S| / |X|)`.

## References

* T. Sanders, *Local versions of Chang's lemma*, 2011 (unpublished note); see also
  T. F. Bloom, O. Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, Essent. Number Theory 2 (2023).
* W. Rudin, *Fourier analysis on groups*, 1962.
-/

namespace Erdos142Lean.Bohr

open Finset Real Erdos142Lean.Fourier ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
/-- **Local Chang lemma.** Let `X ⊆ S` be nonempty, `δ > 0`, `0 ≤ η < 1`, and `M` with
`2 log (2|S|/|X|) < δ² M` and `η exp (δ M) ≤ 1`. Every set `Γ` of characters with
`‖∑_{x ∈ X} γ(x)‖ ≥ δ|X|` contains an `(S, η)`-dissociated `Λ` with `|Λ| < M` such that for
every `γ ∈ Γ` there is a `{0, ±1}`-combination `patt R T` of `Λ` for which `γ(x) patt R T x` or
`γ(-x) patt R T x` has `S`-sum of norm `> η |S|`. This is `local_chang_on` for `Ω = S`,
`φ = id`. -/
theorem local_chang [Finite G] (X S : Finset G) (hXS : X ⊆ S) (hX : X.Nonempty) {δ η : ℝ}
    (hδ : 0 < δ) (hη0 : 0 ≤ η) (hη1 : η < 1) (M : ℕ)
    (hM : 2 * log (2 * S.card / X.card) < δ ^ 2 * M) (hηM : η * exp (δ * M) ≤ 1)
    (Γ : Finset (AddChar G ℂ)) (hΓ : ∀ γ ∈ Γ, δ * X.card ≤ ‖∑ x ∈ X, γ x‖) :
    ∃ Λ ⊆ Γ, LocDissociatedOn S id η Λ ∧ Λ.card < M ∧ ∀ γ ∈ Γ, ∃ R ⊆ Λ, ∃ T ⊆ R,
      η * S.card < ‖∑ x ∈ S, γ x * patt R T x‖ ∨
        η * S.card < ‖∑ x ∈ S, γ (-x) * patt R T x‖ := by
  have hcov : ∀ F : G → ℝ, (∀ x, 0 ≤ F x) → 1 * ∑ x ∈ X, F x ≤ ∑ x ∈ S, F (id x) :=
    fun F hF => by
      rw [one_mul]; exact Finset.sum_le_sum_of_subset_of_nonneg hXS fun x _ _ => hF x
  have hXS' : (X.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hXS
  have hX0 : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hcnt := count_lt_of_log (r := S.card / X.card) (c := S.card / (1 * X.card))
    (a := δ ^ 2 / 2 * M) (by rwa [le_div_iff₀ hX0, one_mul])
    (by rw [← mul_div_assoc]; linarith)
    (by have : (0 : ℝ) ≤ S.card / X.card := by positivity
        rw [one_mul]; linarith)
  rw [show 2 * (δ ^ 2 / 2 * M) = δ ^ 2 * M by ring] at hcnt
  exact local_chang_on hX one_pos hcov hδ hη0 hη1 M hcnt hηM Γ hΓ

omit [DecidableEq G] in
/-- **Large Bohr-set sums force near-invariance.** Let `S = B(Γ₀, ρ)` with
`|B(Γ₀, ρ + s)| ≤ (1 + κ)|S|` (`s ≥ 0`), and let `φ` be multiplicative with `‖φ‖ ≤ 1`. Then
every `y ∈ B(Γ₀, s)` satisfies `‖φ(y) - 1‖ ‖∑_{x ∈ S} φ(x)‖ ≤ 2κ|S|`. -/
theorem norm_sub_one_mul_sum_le (Γ₀ : Finset (AddChar G ℂ)) {ρ s κ : ℝ} (hs : 0 ≤ s)
    (hreg : ((bohr Γ₀ (ρ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ).card)
    (φ : G → ℂ) (hmul : ∀ x y, φ (x + y) = φ x * φ y) (hnorm : ∀ x, ‖φ x‖ ≤ 1)
    {y : G} (hy : y ∈ bohr Γ₀ s) :
    ‖φ y - 1‖ * ‖∑ x ∈ bohr Γ₀ ρ, φ x‖ ≤ 2 * κ * (bohr Γ₀ ρ).card := by
  classical
  set S := bohr Γ₀ ρ with hS
  set S' := S.image (· + y) with hS'
  have hS'card : S'.card = S.card := Finset.card_image_of_injective _ (add_left_injective y)
  have hshift : ∑ x ∈ S, φ (x + y) = ∑ z ∈ S', φ z :=
    (Finset.sum_image fun a _ b _ h => add_right_cancel h).symm
  have key : (φ y - 1) * ∑ x ∈ S, φ x =
      ∑ z ∈ S' \ S, φ z - ∑ z ∈ S \ S', φ z := by
    rw [Finset.sum_sdiff_sub_sum_sdiff, ← hshift, sub_mul, one_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [hmul, mul_comm]
  have hle : ∀ U : Finset G, ‖∑ z ∈ U, φ z‖ ≤ U.card := fun U =>
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => hnorm z).trans (by simp))
  have hU : ((S ∪ S').card : ℝ) ≤ (1 + κ) * S.card := by
    refine le_trans ?_ hreg
    have hsub : S ∪ S' ⊆ bohr Γ₀ (ρ + s) := fun z hz => by
      rcases Finset.mem_union.1 hz with hz | hz
      · exact bohr_mono (by linarith) hz
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        exact add_mem_bohr hx hy
    exact_mod_cast Finset.card_le_card hsub
  have hc1 : ((S' \ S).card : ℝ) + S.card = (S ∪ S').card := by
    rw [Finset.union_comm]; exact_mod_cast Finset.card_sdiff_add_card S' S
  have hc2 : ((S \ S').card : ℝ) + S'.card = (S ∪ S').card := by
    exact_mod_cast Finset.card_sdiff_add_card S S'
  have hS'c : (S'.card : ℝ) = S.card := by exact_mod_cast hS'card
  rw [← norm_mul, key]
  calc ‖∑ z ∈ S' \ S, φ z - ∑ z ∈ S \ S', φ z‖
      ≤ ‖∑ z ∈ S' \ S, φ z‖ + ‖∑ z ∈ S \ S', φ z‖ := norm_sub_le _ _
    _ ≤ (S' \ S).card + (S \ S').card := add_le_add (hle _) (hle _)
    _ ≤ 2 * κ * S.card := by linarith

omit [Fintype G] [DecidableEq G] in
/-- `{0, ±1}`-combinations of characters have modulus one. -/
lemma norm_patt [Finite G] (R T : Finset (AddChar G ℂ)) (x : G) : ‖patt R T x‖ = 1 := by
  simp [patt, norm_prod, AddChar.norm_apply]

omit [DecidableEq G] in
/-- A multiplicative `φ` with `‖φ‖ ≤ 1` and `‖∑_{x ∈ S} φ(x)‖ > η|S|` (`η > 0`) moves by at most
`2κ/η` on `B(Γ₀, s)`, when `S = B(Γ₀, ρ)` and `|B(Γ₀, ρ + s)| ≤ (1 + κ)|S|`. -/
lemma norm_sub_one_le_of_large_sum (Γ₀ : Finset (AddChar G ℂ)) {ρ s κ η : ℝ} (hs : 0 ≤ s)
    (hη : 0 < η) (hreg : ((bohr Γ₀ (ρ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ).card)
    (φ : G → ℂ) (hmul : ∀ x y, φ (x + y) = φ x * φ y) (hnorm : ∀ x, ‖φ x‖ ≤ 1)
    (hbig : η * (bohr Γ₀ ρ).card < ‖∑ x ∈ bohr Γ₀ ρ, φ x‖) {y : G} (hy : y ∈ bohr Γ₀ s) :
    ‖φ y - 1‖ ≤ 2 * κ / η := by
  have h1 := norm_sub_one_mul_sum_le Γ₀ hs hreg φ hmul hnorm hy
  have hS : (0 : ℝ) < (bohr Γ₀ ρ).card := by
    by_contra h
    push Not at h
    have h0 : ((bohr Γ₀ ρ).card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    have : (bohr Γ₀ ρ) = ∅ := by exact_mod_cast Finset.card_eq_zero.1 (by exact_mod_cast h0)
    rw [this, Finset.sum_empty, norm_zero, Finset.card_empty, Nat.cast_zero, mul_zero] at hbig
    exact lt_irrefl _ hbig
  have h2 : ‖φ y - 1‖ * (η * (bohr Γ₀ ρ).card) ≤ 2 * κ * (bohr Γ₀ ρ).card :=
    (mul_le_mul_of_nonneg_left hbig.le (norm_nonneg _)).trans h1
  rw [le_div_iff₀ hη]
  have h3 : (‖φ y - 1‖ * η) * (bohr Γ₀ ρ).card ≤ (2 * κ) * (bohr Γ₀ ρ).card := by
    linarith [h2]
  exact le_of_mul_le_mul_right h3 hS

omit [DecidableEq G] in
/-- **Local Chang lemma, Bohr-set form.** Let `S = B(Γ₀, ρ)` with
`|B(Γ₀, ρ + s)| ≤ (1 + κ)|S|` (`s ≥ 0`), `X ⊆ S` nonempty, `δ > 0`, `0 < η < 1`, and `M` with
`2 log (2|S|/|X|) < δ² M`, `η exp (δ M) ≤ 1`. For every set `Γ` of characters with
`‖∑_{x ∈ X} γ(x)‖ ≥ δ|X|` there is `Λ ⊆ Γ` with `|Λ| < M` such that every
`y ∈ B(Γ₀, s) ∩ B(Λ, r)` has `‖γ(y) - 1‖ ≤ 2κ/η + |Λ| r` for all `γ ∈ Γ`. -/
theorem local_chang_bohr (X : Finset G) (Γ₀ : Finset (AddChar G ℂ)) {ρ s κ δ η r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hX : X.Nonempty) (hXS : X ⊆ bohr Γ₀ ρ)
    (hreg : ((bohr Γ₀ (ρ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ).card)
    (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1) (M : ℕ)
    (hM : 2 * log (2 * (bohr Γ₀ ρ).card / X.card) < δ ^ 2 * M) (hηM : η * exp (δ * M) ≤ 1)
    (Γ : Finset (AddChar G ℂ)) (hΓ : ∀ γ ∈ Γ, δ * X.card ≤ ‖∑ x ∈ X, γ x‖) :
    ∃ Λ ⊆ Γ, Λ.card < M ∧ ∀ y ∈ bohr Γ₀ s, y ∈ bohr Λ r → ∀ γ ∈ Γ,
      ‖γ y - 1‖ ≤ 2 * κ / η + Λ.card * r := by
  classical
  obtain ⟨Λ, hΛΓ, -, hΛM, hspan⟩ :=
    local_chang X (bohr Γ₀ ρ) hXS hX hδ hη0.le hη1 M hM hηM Γ hΓ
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
  rcases h with h | h
  · set φ : G → ℂ := fun x => γ x * patt R T x with hφ
    have hmul : ∀ x z, φ (x + z) = φ x * φ z := fun x z => by
      simp only [hφ, AddChar.map_add_eq_mul, patt_add]; ring
    have hnorm : ∀ x, ‖φ x‖ ≤ 1 := fun x => by
      simp only [hφ, norm_mul, AddChar.norm_apply, norm_patt, mul_one, le_refl]
    have hφy := norm_sub_one_le_of_large_sum Γ₀ hs hη0 hreg φ hmul hnorm h hy
    have hγ : γ y = φ y * patt R (R \ T) y := by
      simp only [hφ]; rw [mul_assoc, hcompl, mul_one]
    rw [hγ]
    exact (norm_mul_sub_one_le (hnorm y)).trans (add_le_add hφy hP)
  · set φ : G → ℂ := fun x => γ (-x) * patt R T x with hφ
    have hmul : ∀ x z, φ (x + z) = φ x * φ z := fun x z => by
      simp only [hφ, neg_add, AddChar.map_add_eq_mul, patt_add]; ring
    have hnorm : ∀ x, ‖φ x‖ ≤ 1 := fun x => by
      simp only [hφ, norm_mul, AddChar.norm_apply, norm_patt, mul_one, le_refl]
    have hφy := norm_sub_one_le_of_large_sum Γ₀ hs hη0 hreg φ hmul hnorm h hy
    have hγ : γ (-y) = φ y * patt R (R \ T) y := by
      simp only [hφ]; rw [mul_assoc, hcompl, mul_one]
    rw [← norm_char_neg, hγ]
    exact (norm_mul_sub_one_le (hnorm y)).trans (add_le_add hφy hP)

omit [DecidableEq G] in
/-- Inclusion form of `local_chang_bohr`: `B(Γ₀ ∪ Λ, min s r) ⊆ B(Γ, 2κ/η + |Λ| r)`. -/
theorem local_chang_bohr_subset [DecidableEq (AddChar G ℂ)] (X : Finset G)
    (Γ₀ : Finset (AddChar G ℂ)) {ρ s κ δ η r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hX : X.Nonempty) (hXS : X ⊆ bohr Γ₀ ρ)
    (hreg : ((bohr Γ₀ (ρ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ).card)
    (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1) (M : ℕ)
    (hM : 2 * log (2 * (bohr Γ₀ ρ).card / X.card) < δ ^ 2 * M) (hηM : η * exp (δ * M) ≤ 1)
    (Γ : Finset (AddChar G ℂ)) (hΓ : ∀ γ ∈ Γ, δ * X.card ≤ ‖∑ x ∈ X, γ x‖) :
    ∃ Λ ⊆ Γ, Λ.card < M ∧
      bohr (Γ₀ ∪ Λ) (min s r) ⊆ bohr Γ (2 * κ / η + Λ.card * r) := by
  obtain ⟨Λ, hΛΓ, hΛM, h⟩ :=
    local_chang_bohr X Γ₀ hs hr hX hXS hreg hδ hη0 hη1 M hM hηM Γ hΓ
  refine ⟨Λ, hΛΓ, hΛM, fun y hy => ?_⟩
  have hy' := mem_bohr.1 hy
  refine mem_bohr.2 fun γ hγ => h y (mem_bohr.2 fun χ hχ => ?_) (mem_bohr.2 fun χ hχ => ?_) γ hγ
  · exact (hy' χ (Finset.mem_union_left _ hχ)).trans (min_le_left _ _)
  · exact (hy' χ (Finset.mem_union_right _ hχ)).trans (min_le_right _ _)

end Erdos142Lean.Bohr
