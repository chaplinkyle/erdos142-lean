/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.AlmostPeriodic
import Erdos142Lean.Bohr.Bogolyubov

/-!
# Kelley–Meka, step 4 (second part): a Bohr set of almost periods

Combining Croot–Sisask (`Erdos142Lean.KelleyMeka.croot_sisask`) with Bogolyubov's lemma
(`Erdos142Lean.Bohr.bogolyubov`): for `0 ≤ f ≤ 1` and nonempty `A`, a whole Bohr set
`B(Γ, 1/2)` consists of `(8ε, 8ηN)`-almost periods of `μ_A ∗ f`. The rank is
`|Γ| ≤ 4N²/|T|²`, where `|T| ≥ |A|^(n+1)/(2|A - A|^n)`.

This bound on the rank is far weaker than the `polylog(1/α)` that Kelley–Meka get from Chang's
lemma and the `L^p` form of almost periodicity. So this is the right *shape* of step 4, but
iterating it would not reach `o(N / log N)`.

## Main results

* `Erdos142Lean.KelleyMeka.IsAlmostPeriod.neg`: almost periods are closed under negation.
* `Erdos142Lean.KelleyMeka.exists_bohr_almostPeriods`: the Bohr set of almost periods.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- **Almost periods are symmetric.** If `t` is an `(e, d)`-almost period, so is `-t`. -/
theorem IsAlmostPeriod.neg {g : G → ℝ} {e d : ℝ} {t : G} (ht : IsAlmostPeriod g e d t) :
    IsAlmostPeriod g e d (-t) := by
  classical
  unfold IsAlmostPeriod at *
  have hsub : (univ.filter fun x : G => e ≤ |g x - g (x - -t)|) ⊆
      (univ.filter fun x : G => e ≤ |g x - g (x - t)|).image (· - t) := by
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    refine Finset.mem_image.2 ⟨x + t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by abel⟩
    rw [abs_sub_comm, show x + t - t = x by abel, show x + t = x - -t by abel]
    exact hx'
  calc _ ≤ (((univ.filter fun x : G => e ≤ |g x - g (x - t)|).image (· - t)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ _ := le_trans (by exact_mod_cast Finset.card_image_le) ht

/-- **A Bohr set of almost periods.** Let `A` be nonempty, `0 ≤ f ≤ 1`, `ε > 0`, `η > 0` with
`4 exp(-(n+1) ε²/2) ≤ η`. There are `T` with `|A|^(n+1) ≤ 2 |A - A|^n |T|` and a set `Γ` of
characters with `|Γ| |T|² ≤ 4N²`, such that every `t ∈ B(Γ, 1/2)` is an `(8ε, 8ηN)`-almost
period of `μ_A ∗ f`. -/
theorem exists_bohr_almostPeriods (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (n : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hsmall : 4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ η) :
    ∃ T : Finset G, ∃ Γ : Finset (AddChar G ℂ),
      (A.card : ℝ) ^ (n + 1) ≤ 2 * ((A - A).card : ℝ) ^ n * T.card ∧
      (Γ.card : ℝ) * (T.card : ℝ) ^ 2 ≤ 4 * (Fintype.card G : ℝ) ^ 2 ∧
      ∀ t ∈ bohr Γ (1 / 2), IsAlmostPeriod (avgConv A f) (8 * ε)
        (8 * η * Fintype.card G) t := by
  obtain ⟨T, hT1, hT2⟩ := croot_sisask A hA f hf n hε.le hη hsmall
  have hTne : T.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h
    push Not at h
    have h0 : T.card = 0 := by omega
    rw [h0, Nat.cast_zero, mul_zero] at hT1
    have : (0 : ℝ) < (A.card : ℝ) ^ (n + 1) := pow_pos (by exact_mod_cast hA.card_pos) _
    linarith
  obtain ⟨Γ, hΓ1, hΓ2⟩ := bogolyubov T hTne (ρ := 1 / 2) le_rfl
  refine ⟨T, Γ, hT1, hΓ1, fun t ht => ?_⟩
  have hP : ∀ s ∈ T, IsAlmostPeriod (avgConv A f) (2 * ε) (2 * η * Fintype.card G) s :=
    fun s hs => hT2 s hs
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.1 (hΓ2 ht)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.1 hu
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_sub.1 hv
  have h := (((hP a ha).add (hP b hb).neg).add ((hP c hc).add (hP d hd).neg).neg)
  unfold IsAlmostPeriod at h ⊢
  rw [show a - b - (c - d) = a + -b + -(c + -d) by abel]
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by ring)))
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro hx <;> linarith

end Erdos142Lean.KelleyMeka
