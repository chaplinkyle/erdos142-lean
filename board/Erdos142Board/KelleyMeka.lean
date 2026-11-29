/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Board.Target
import Erdos142Lean.KelleyMeka.Sifting
import Erdos142Lean.KelleyMeka.OneStepParams

/-!
# Erdős 142 — Kelley–Meka milestones stated for the board's `Erdos142.r 3`

The Kelley–Meka route to `Erdos142.r 3 N = o(N / log N)` (via a bound
`N exp(-c (log N)^(1/12))`, see `Erdos142Board.isLittleO_div_log_of_isBigO_rpow`) starts from
the fact that a dense 3-AP-free set has a large balanced autocorrelation moment. This file
records that first step, and the unbalanced form `‖μ_A ∘ μ_A‖_p ≥ 9/8` from the second step,
and the sifting (dependent random choice) output of the third step, for an extremal set of size
`Erdos142.r 3 N`, and one full Kelley–Meka density-increment step (`r_three_increment`): the
extremal set has relative density `≥ (1 + 1/40) r/M` on a translate of a Bohr set whose rank is
logarithmic in the parameters.
-/

namespace Erdos142Board

open Erdos142Lean.Fourier Erdos142Lean.KelleyMeka

/-- **Kelley–Meka, step 1, for `Erdos142.r 3`.** Let `r = Erdos142.r 3 N` and `M = 2N + 1`.
If `2M ≤ r²`, there is a 3-AP-free `A ⊆ ZMod M` with `|A| = r` (an extremal set embedded in
`ZMod M`) whose normalised balanced autocorrelation has a large moment:
`∑_x |(M/r²)(1_A ∘ 1_A)(x) - 1|^(2m+2) ≥ r / 4^(m+1)` for every `m`. -/
theorem r_three_balancedAutocorr (N m : ℕ)
    (hdense : 2 * ((2 * N + 1 : ℕ) : ℝ) ≤ (Erdos142.r 3 N : ℝ) ^ 2) :
    ∃ A : Finset (ZMod (2 * N + 1)), A.card = Erdos142.r 3 N ∧
      ThreeAPFree (A : Set (ZMod (2 * N + 1))) ∧
      (Erdos142.r 3 N : ℝ) / 4 ^ (m + 1) ≤
        ∑ x, |((2 * N + 1 : ℕ) : ℝ) / (Erdos142.r 3 N : ℝ) ^ 2 * autocorrR (indR A) x - 1| ^
          (2 * (m + 1)) := by
  rw [erdos_142_r_three] at hdense ⊢
  exact rothNumberNat_balancedAutocorr N m hdense

/-- **Kelley–Meka, steps 1–2, for `Erdos142.r 3`.** With `r = Erdos142.r 3 N` and
`M = 2N + 1`, if `2M ≤ r²`, `M ≤ r 4^(m+1)`, `m ≥ 1` and
`4 (M/r)^(2m+3) (9/8)^p ≤ (1/4)^(2m+3) (19/16)^p`, there is a 3-AP-free `A ⊆ ZMod M` with
`|A| = r` and `∑_x ((M/r²)(1_A ∘ 1_A)(x))^p ≥ M (9/8)^p`, i.e. `‖μ_A ∘ μ_A‖_p ≥ 9/8`. -/
theorem r_three_normAutocorr (N : ℕ) {m p : ℕ} (hm : 1 ≤ m)
    (hdense : 2 * ((2 * N + 1 : ℕ) : ℝ) ≤ (Erdos142.r 3 N : ℝ) ^ 2)
    (hα : ((2 * N + 1 : ℕ) : ℝ) ≤ Erdos142.r 3 N * 4 ^ (m + 1))
    (hp : 4 * (((2 * N + 1 : ℕ) : ℝ) / Erdos142.r 3 N) ^ (2 * m + 3) * (9 / 8) ^ p ≤
      (1 / 4) ^ (2 * m + 3) * (19 / 16) ^ p) :
    ∃ A : Finset (ZMod (2 * N + 1)), A.card = Erdos142.r 3 N ∧
      ThreeAPFree (A : Set (ZMod (2 * N + 1))) ∧
      ((2 * N + 1 : ℕ) : ℝ) * (9 / 8) ^ p ≤
        ∑ x, (((2 * N + 1 : ℕ) : ℝ) / (Erdos142.r 3 N : ℝ) ^ 2 * autocorrR (indR A) x) ^ p := by
  rw [erdos_142_r_three] at hdense hα hp ⊢
  exact rothNumberNat_normAutocorr N hm hdense hα hp

/-- **Kelley–Meka, steps 1–3, for `Erdos142.r 3`.** Under the hypotheses of
`r_three_normAutocorr`, an extremal 3-AP-free `A ⊆ ZMod (2N+1)` has a sifted set
`A' = ⋂ᵢ (A + sᵢ)` of size `> M (9r/(8M))^p / 4` in which fewer than a `4 (17/18)^p` share of
the difference pairs land in the non-popular set `{x | (M/r²)(1_A ∘ 1_A)(x) ≤ 17/16}`. -/
theorem r_three_sifted (N : ℕ) {m p : ℕ} (hm : 1 ≤ m)
    (hdense : 2 * ((2 * N + 1 : ℕ) : ℝ) ≤ (Erdos142.r 3 N : ℝ) ^ 2)
    (hα : ((2 * N + 1 : ℕ) : ℝ) ≤ Erdos142.r 3 N * 4 ^ (m + 1))
    (hp : 4 * (((2 * N + 1 : ℕ) : ℝ) / Erdos142.r 3 N) ^ (2 * m + 3) * (9 / 8) ^ p ≤
      (1 / 4) ^ (2 * m + 3) * (19 / 16) ^ p) :
    ∃ A : Finset (ZMod (2 * N + 1)), A.card = Erdos142.r 3 N ∧
      ThreeAPFree (A : Set (ZMod (2 * N + 1))) ∧ ∃ s : Fin p → ZMod (2 * N + 1),
      ((2 * N + 1 : ℕ) : ℝ) * (9 / 8 * (Erdos142.r 3 N / ((2 * N + 1 : ℕ) : ℝ))) ^ p / 4 <
        (siftSet A s).card ∧
      ∑ a ∈ siftSet A s, ∑ b ∈ siftSet A s,
          (if b - a ∈ Finset.univ.filter (fun x => ((2 * N + 1 : ℕ) : ℝ) /
            (Erdos142.r 3 N : ℝ) ^ 2 * autocorrR (indR A) x ≤ 17 / 16) then (1 : ℝ) else 0) <
        4 * (17 / 18) ^ p * ((siftSet A s).card : ℝ) ^ 2 := by
  rw [erdos_142_r_three] at hdense hα hp ⊢
  exact rothNumberNat_sifted N hm hdense hα hp

/-- **One Kelley–Meka density-increment step for `Erdos142.r 3`.** With `r = Erdos142.r 3 N` and
`M = 2N + 1`, under the sifting hypotheses (`m`, `p`), `4 (17/18)^p ≤ 1/100`,
`R = 4 (8M/(9r))^p ≤ exp q` with `q ≥ 2`, `k ≥ 8q + 1`, and the sampling condition on `n` for
`ε = 1/(1600k)`: some extremal 3-AP-free `A ⊆ ZMod M` with `|A| = r` has
`|A ∩ (w - B)| ≥ (1 + 1/40) (r/M) |B|` for a Bohr set `B = B(Λ, exp(-8q)/(|Λ|+1))` with
`|Λ| ≤ 8 (log 2 + (n+1) log R)`. -/
theorem r_three_increment (N : ℕ) {m p : ℕ} (hm : 1 ≤ m)
    (hdense : 2 * ((2 * N + 1 : ℕ) : ℝ) ≤ (Erdos142.r 3 N : ℝ) ^ 2)
    (hα : ((2 * N + 1 : ℕ) : ℝ) ≤ Erdos142.r 3 N * 4 ^ (m + 1))
    (hp : 4 * (((2 * N + 1 : ℕ) : ℝ) / Erdos142.r 3 N) ^ (2 * m + 3) * (9 / 8) ^ p ≤
      (1 / 4) ^ (2 * m + 3) * (19 / 16) ^ p)
    (hp100 : 4 * (17 / 18 : ℝ) ^ p ≤ 1 / 100)
    {q : ℝ} (hq : 2 ≤ q)
    (hR : 4 * (8 * ((2 * N + 1 : ℕ) : ℝ) / (9 * Erdos142.r 3 N)) ^ p ≤ Real.exp q)
    {k : ℕ} (hk : 8 * q + 1 ≤ k) (n : ℕ)
    (hsmall : 4 * Real.exp (-((n + 1 : ℕ) * (1 / (1600 * k)) ^ 2 / 2)) ≤
      (2 * (1 / (1600 * k))) ^ q) :
    ∃ A : Finset (ZMod (2 * N + 1)), A.card = Erdos142.r 3 N ∧
      ThreeAPFree (A : Set (ZMod (2 * N + 1))) ∧ ∃ Λ : Finset (AddChar (ZMod (2 * N + 1)) ℂ),
      (Λ.card : ℝ) ≤ 8 * (Real.log 2 + (n + 1) *
        Real.log (4 * (8 * ((2 * N + 1 : ℕ) : ℝ) / (9 * Erdos142.r 3 N)) ^ p)) ∧
      ∃ w : ZMod (2 * N + 1), (1 + 1 / 40) * ((Erdos142.r 3 N : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) *
          (Erdos142Lean.Bohr.bohr Λ (Real.exp (-(8 * q)) / (Λ.card + 1))).card ≤
        ((Erdos142Lean.Bohr.bohr Λ (Real.exp (-(8 * q)) / (Λ.card + 1))).filter
          fun b => w - b ∈ A).card := by
  rw [erdos_142_r_three] at hdense hα hp hR ⊢
  exact rothNumberNat_increment N hm hdense hα hp hp100 hq hR hk n hsmall

end Erdos142Board
