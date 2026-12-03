/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.ThetaBohrGLC

/-!
# Gaussian divisibility on `ℤ/N`, rank one (`docs/BIGJUMP_GENERAL.md` §53)

The `ℤ/N` Fourier coefficients of the theta-Bohr factor `tbFac N w` are the residue
masses `ψ_w(ζ) = Σ_{m ≡ ζ} e^{-π w m²}`. Convolving two factors multiplies the
coefficients. On `ℤ` the product of Gaussians is exactly the Gaussian of width
`v + w`; on `ℤ/N` there is an aliasing term from pairs `m ≢ m'` in `ℤ` with
`m ≡ m' (mod N)`.

* `tbPsi_mul_eq`: `ψ_v(ζ) ψ_w(ζ) = ψ_{v+w}(ζ) + R(ζ)` with `R(ζ) ≥ 0` the
  off-diagonal sum.
* `tbPsi_add_le_mul`: hence `ψ_{v+w} ≤ ψ_v ψ_w` (exact divisibility from below).
* `offdiag_le`: `R(ζ) ≤ e^{-π u N²/4} θ(u/2)²` with `u = min(v, w)`.
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset Real

noncomputable section

variable {N : ℕ} [NeZero N]

/-- Pair term of `ψ_v(ζ) ψ_w(ζ)`. -/
def pairTerm (v w : ℝ) (ζ : ZMod N) (p : ℤ × ℤ) : ℝ :=
  (if (p.1 : ZMod N) = ζ then tbGw v p.1 else 0) *
    (if (p.2 : ZMod N) = ζ then tbGw w p.2 else 0)

/-- Off-diagonal (aliasing) part of `ψ_v(ζ) ψ_w(ζ)`. -/
def offdiag (v w : ℝ) (ζ : ZMod N) : ℝ :=
  ∑' p : ℤ × ℤ, if p.1 = p.2 then 0 else pairTerm v w ζ p

omit [NeZero N] in
theorem pairTerm_nonneg (v w : ℝ) (ζ : ZMod N) (p : ℤ × ℤ) : 0 ≤ pairTerm v w ζ p := by
  unfold pairTerm
  apply mul_nonneg <;> split_ifs <;> simp [(tbGw_pos _ _).le]

omit [NeZero N] in
theorem summable_pairTerm {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (ζ : ZMod N) :
    Summable (pairTerm v w ζ) := by
  have h1 := summable_tbPsi_term (N := N) hv ζ
  have h2 := summable_tbPsi_term (N := N) hw ζ
  refine (summable_mul_of_summable_norm (R := ℝ) h1.norm h2.norm).congr fun p => ?_
  rfl

omit [NeZero N] in
theorem tbPsi_mul_eq {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (ζ : ZMod N) :
    tbPsi N v ζ * tbPsi N w ζ = tbPsi N (v + w) ζ + offdiag v w ζ := by
  have h1 := summable_tbPsi_term (N := N) hv ζ
  have h2 := summable_tbPsi_term (N := N) hw ζ
  have hprod := tsum_mul_tsum_of_summable_norm (R := ℝ) h1.norm h2.norm
  have hs := summable_pairTerm (N := N) hv hw ζ
  unfold tbPsi
  rw [hprod]
  change ∑' p : ℤ × ℤ, pairTerm v w ζ p = _
  have hsplit : ∀ p : ℤ × ℤ, pairTerm v w ζ p =
      (if p.1 = p.2 then pairTerm v w ζ p else 0) +
        (if p.1 = p.2 then 0 else pairTerm v w ζ p) := by
    intro p; split_ifs <;> simp
  have hsD : Summable fun p : ℤ × ℤ => if p.1 = p.2 then pairTerm v w ζ p else 0 :=
    Summable.of_nonneg_of_le (fun p => by split_ifs <;> simp [pairTerm_nonneg])
      (fun p => by split_ifs <;> simp [pairTerm_nonneg]) hs
  have hsO : Summable fun p : ℤ × ℤ => if p.1 = p.2 then 0 else pairTerm v w ζ p :=
    Summable.of_nonneg_of_le (fun p => by split_ifs <;> simp [pairTerm_nonneg])
      (fun p => by split_ifs <;> simp [pairTerm_nonneg]) hs
  rw [tsum_congr hsplit, hsD.tsum_add hsO]
  congr 1
  have hinj : Function.Injective (fun m : ℤ => (m, m)) := fun a b h => by
    simpa using congrArg Prod.fst h
  have hsupp : Function.support (fun p : ℤ × ℤ => if p.1 = p.2 then pairTerm v w ζ p else 0)
      ⊆ Set.range (fun m : ℤ => (m, m)) := by
    intro p hp
    by_cases h : p.1 = p.2
    · exact ⟨p.1, by ext <;> simp [h]⟩
    · exact absurd (by simp [h]) hp
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun m => ?_
  simp only [if_true, pairTerm]
  split_ifs <;> simp [tbGw, ← Real.exp_add]
  ring_nf

omit [NeZero N] in
theorem offdiag_nonneg (v w : ℝ) (ζ : ZMod N) : 0 ≤ offdiag v w ζ :=
  tsum_nonneg fun p => by split_ifs <;> simp [pairTerm_nonneg]

omit [NeZero N] in
/-- **Divisibility from below:** `ψ_{v+w}(ζ) ≤ ψ_v(ζ) ψ_w(ζ)`. -/
theorem tbPsi_add_le_mul {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (ζ : ZMod N) :
    tbPsi N (v + w) ζ ≤ tbPsi N v ζ * tbPsi N w ζ := by
  rw [tbPsi_mul_eq hv hw]
  linarith [offdiag_nonneg (N := N) v w ζ]

omit [NeZero N] in
theorem sq_ge_of_cast_eq {m m' : ℤ} (hne : m ≠ m') (h : (m : ZMod N) = (m' : ZMod N)) :
    (N : ℝ) ^ 2 ≤ ((m : ℝ) - m') ^ 2 := by
  have hdvd : (N : ℤ) ∣ m - m' := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h, sub_self]
  have hpos : 0 < (m - m').natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hle : N ≤ (m - m').natAbs := Nat.le_of_dvd hpos (Int.natCast_dvd.mp hdvd)
  have hle' : (N : ℝ) ≤ |(m : ℝ) - m'| := by
    have : ((m - m').natAbs : ℝ) = |((m - m' : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast at this
    rw [← this]; exact_mod_cast hle
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc (N : ℝ) ^ 2 ≤ |(m : ℝ) - m'| ^ 2 := pow_le_pow_left₀ h0 hle' 2
    _ = ((m : ℝ) - m') ^ 2 := sq_abs _

omit [NeZero N] in
/-- **Aliasing bound:** `R(ζ) ≤ e^{-π u N²/4} θ(u/2)²` for `0 < u ≤ v, w`. -/
theorem offdiag_le {u v w : ℝ} (hu : 0 < u) (huv : u ≤ v) (huw : u ≤ w) (ζ : ZMod N) :
    offdiag v w ζ ≤ Real.exp (-(π * u * N ^ 2 / 4)) * tbTheta (u / 2) ^ 2 := by
  have hu2 : 0 < u / 2 := by linarith
  have hg := summable_tbGw hu2
  have hprod := tsum_mul_tsum_of_summable_norm (R := ℝ) hg.norm hg.norm
  have hsP : Summable fun p : ℤ × ℤ => tbGw (u / 2) p.1 * tbGw (u / 2) p.2 :=
    (summable_mul_of_summable_norm (R := ℝ) hg.norm hg.norm)
  have hv : 0 < v := hu.trans_le huv
  have hw : 0 < w := hu.trans_le huw
  have hsO : Summable fun p : ℤ × ℤ => if p.1 = p.2 then 0 else pairTerm v w ζ p :=
    Summable.of_nonneg_of_le (fun p => by split_ifs <;> simp [pairTerm_nonneg])
      (fun p => by split_ifs <;> simp [pairTerm_nonneg]) (summable_pairTerm hv hw ζ)
  unfold offdiag
  rw [pow_two (tbTheta (u / 2)), tbTheta, hprod, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun p => ?_) hsO (hsP.mul_left _)
  obtain ⟨m, m'⟩ := p
  simp only
  split_ifs with hmm
  · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (tbGw_pos _ _).le (tbGw_pos _ _).le)
  · unfold pairTerm
    simp only
    by_cases h1 : (m : ZMod N) = ζ
    · by_cases h2 : (m' : ZMod N) = ζ
      · rw [if_pos h1, if_pos h2]
        have hsq := sq_ge_of_cast_eq (N := N) hmm (h1.trans h2.symm)
        unfold tbGw
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hm2 : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
        have hm'2 : 0 ≤ (m' : ℝ) ^ 2 := sq_nonneg _
        have hpi := Real.pi_pos
        have hpair : ((m : ℝ) - m') ^ 2 ≤ 2 * ((m : ℝ) ^ 2 + (m' : ℝ) ^ 2) := by
          nlinarith [sq_nonneg ((m : ℝ) + m')]
        have h1' : π * u * (m : ℝ) ^ 2 ≤ π * v * (m : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ hm2; nlinarith
        have h2' : π * u * (m' : ℝ) ^ 2 ≤ π * w * (m' : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ hm'2; nlinarith
        have h3 : π * u * (N : ℝ) ^ 2 / 4 ≤ π * (u / 2) * ((m : ℝ) ^ 2 + (m' : ℝ) ^ 2) := by
          have : (N : ℝ) ^ 2 ≤ 2 * ((m : ℝ) ^ 2 + (m' : ℝ) ^ 2) := hsq.trans hpair
          have hpu : 0 ≤ π * u := by positivity
          nlinarith
        nlinarith
      · rw [if_neg h2, mul_zero]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (tbGw_pos _ _).le (tbGw_pos _ _).le)
    · rw [if_neg h1, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (tbGw_pos _ _).le (tbGw_pos _ _).le)

end

end Erdos142Lean.CapSet.BigJump
