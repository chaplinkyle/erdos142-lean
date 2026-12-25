# Removing the `log log` from the integer bound (angles 1 + 2 of `docs/ANGLES_50.md`)

*Written 2026-11-30. Lean: `Erdos142Lean/KelleyMeka/LogLog.lean`, `LogLogPaid.lean`.
Numerics: `docs/experiments/e13_loglog_budget.py`.*

## 0. Roadmap: the whole `log log`-removal picture (consolidated 2026-12-01)

*This section sums up rounds 9–45: §1–§7 below and `docs/BIGJUMP_GENERAL.md` §1–§50
(cited as BJ §n). The older sections are kept as they were written. Where they disagree with this
roadmap, the errata in §0.5 take precedence.*

### 0.1 Plain-language summary

The best proved bound for sets of integers with no three equally spaced elements loses an extra
`log log N` factor in the exponent. That loss comes from bookkeeping. Each round of the
Kelley–Meka argument zooms into a smaller "window" (a Bohr set). Each zoom shrinks every earlier
window direction by a factor that grows slowly with the problem size, roughly `1/log(1/density)`,
instead of by a fixed constant. In Lean we checked that this factor is the only source of the
`log log`. If every zoom shrank old directions by a constant, or if every larger shrink came with a
proportionally larger density gain (a *paid* step), the `log log` would disappear and give
`r₃(N) ≤ N·exp(−c(log N)^{1/6})`.

Rounds 13–26 then tried to build such a step. With Gaussian (theta) windows, most of the
ingredients are now in place, rigorous on paper and partly in Lean:

* relation control (Theorem Q);
* a constant-shrink local Chang lemma (Theorem GLC);
* a reduction of the step to "the set looks constant inside small Gaussian pieces"
  (`PieceSupply`).

What is still missing is one analytic statement, in two forms (§0.4):

* show that the set looks constant inside the pieces, except when there is a cheap density gain;
* or show that every expensive zoom at low density gains a power of the dimension.

Many natural shortcuts have been ruled out, with proofs or counterexamples (§0.3).

### 0.2 Dependency diagram

Legend:
* green: Lean (axiom-clean);
* blue: rigorous on paper;
* yellow: sketch, numerics or heuristic;
* red: open;
* grey: refuted (see §0.3).

```mermaid
flowchart TD
  GOAL["r₃(N) ≤ 12N·exp(−c(log N)^(1/6))<br/>rothNumberNat_le_of_logLogFreePaidStep<br/>(LogLogPaid.lean)"]:::lean
  PAIDSTEP["LogLogFreePaidStep / KmStepSupplyPaid<br/>step with ρ' ≥ λ₀(α/α')^C₀ ρ, M ≲ u⁴<br/>km_card_lt_exp_of_paid_supply (LogLogPaid.lean)"]:::lean
  CRIT["Paid criterion: g^C₀ ≥ λ₀/x; amortised Σlog(1/x_j)=O(u)<br/>paid_iff, prod_shrink_ge_of_paid, prod_shrink_ge_sparse<br/>(AmbientPeriods.lean, BJ §16)"]:::lean
  POLY["Polylog shrink (1+log u)^(−c) is not enough<br/>km_card_lt_exp_of_paid_supply_polylog,<br/>chain_cost_le, chain_cost_shrink_eq (RelationControl.lean, BJ §12)"]:::lean
  Q["Theorem Q: quotient smoothing, relation control<br/>(BJ §12.2; pieces: theta_tail_le, normaliser_sub_one_le_theta;<br/>FormData as GData, n-dim Poisson, form_tail_le: ThetaBohrForm.lean, BJ §37;<br/>primitive basis, LDL→gq, fibre merge, product packing: ThetaBohrCoord.lean, BJ §42–§45;<br/>place relation, fibre pick, direct quotient: ThetaBohrPlace.lean, BJ §48;<br/>remaining field FormCoordQ)"]:::paper
  GLC["Theorem GLC on ℤ/N: O(η⁻² log 1/ξ) births, constant shrink c<br/>(BJ §17; assembled in ThetaBohrGLC.lean glc_assembled,<br/>spectral fields (lattice Poisson) proved: thetaGLCSpectral, glc_assembled_theta<br/>(ThetaBohrSpectral.lean, BJ §30); glc_theta conditional only on ThetaQ<br/>(Theorem Q on births of smooth data, ThetaBohrQuotient.lean, BJ §32);<br/>general data: glc_general, unconditional via point masses;<br/>content = size field GQSized (ThetaBohrGeneral.lean, BJ §34);<br/>FormData as GData, n-dim Poisson (ThetaBohrForm.lean, BJ §37);<br/>primitive basis and LDL→gq (ThetaBohrCoord.lean, BJ §42);<br/>fibre merge and product packing (ThetaBohrCoord.lean, BJ §45);<br/>place relation, fibre pick, direct quotient, conditional glc_form_sized (ThetaBohrPlace.lean, BJ §48); remaining FormCoordQ; audited BJ §19; e38 BJ §26)"]:::paper
  PIECE["PieceSupply ⇒ gain on one piece (C₀ = 0)<br/>exists_piece_increment, PieceSupply.exists_increment<br/>(CovariantPeriods.lean, BJ §18)"]:::lean
  POO["Dichotomy interface PieceOrPaid ⇒ paid with C₀ = 1<br/>PieceOrPaid.exists_paid (PieceSpectral.lean, BJ §21)"]:::lean
  COV["Within-piece covariance = ⟨φ,(δ−σ∗σ̃)ψ⟩ = off-ball spectral mass<br/>sum_within_cov_eq_kernel, sum_spectral_tail_le (PieceSpectral.lean, BJ §21)"]:::lean
  SSTAB["(S) ⇔ spectral invariance at level ε/k; single-step drop<br/>moment_sq_le, single_step_drop, sum_low_mul_le_drop,<br/>sum_high_mul_le_pow (KFoldStability.lean, BJ §23)"]:::lean
  ANN["(O1) annulus case of (S)/PieceSupply: coherent part paid by anisotropic shrink<br/>(AnnulusCost.lean, BJ §25); diffuse annulus (O1′): no potential (DiffuseAmortise.lean, BJ §27);<br/>OPEN (O1″): few diffuse levels in the KM regime"]:::open
  SHELL["Thin/radial shells: moved-centre gain ≈ 0.7/x, d-free<br/>(e24, e30 B, e31 C)"]:::sketch
  ROUTEB["Route (b): translate steps shrink d^(−1/4)<br/>ℓ⁴ budget: sub_log_one_add_le_sq, sq_div_le_sub_log_one_add;<br/>amortisation card_late_le (RouteB.lean, BJ §16, §20)"]:::lean
  D["OPEN (O2): big-jump dichotomy (D), BJ §20.4<br/>joint peaks pay sparse non-flatness (BJ §30); blob regime: transference with A's own<br/>scale-λρ density as majorant, zero shrink (BJ §31); middle window: q = 2 restriction,<br/>KM moment test passed, energy split (BJ §33); (T-rel) reduced to constant-shrink<br/>Chang–Bogolyubov (C) (BJ §35); (C) in Gaussian measure reduced to a sub-η 4-energy bound (C″) (BJ §36); (C″) reduced to old-direction<br/>energy at many fine scales (D_fine) (BJ §38); (D_fine) reduced to a full-rank coherent<br/>faint cascade (D_full) (BJ §39); (D_full) identified as a fine Bohr/GAP of rank ω(D/J), the scale-profile form of (D) on X (BJ §40); literature on iterated Bohr shrink and a method-limit for unpaid 2^{-J} width (BJ §41); paid-radius law for a (D_full) increment: conditional, with an exact gap when r J = ω(D) (BJ §43); every shrink in Raghavan's Thm 1.4 listed, remaining factor is the CS doubling 1/poly(d) (BJ §44); large-K CS at constant shrink explodes rank, still R16 (BJ §46); twelve angles on condition (3), effective dimension is d (BJ §47); L^p-to-GLC bypass of Thm 4.9 fails when energy is on the old dual, F_q^n still uses CS (BJ §49); old-span case: torus/GAP/coarser/Bourgain/BR/SS/energy/Q/DRC do not give a constant-radius or new-frequency increment; reshaping cheapens only the anisotropic subcase (BJ §50)"]:::open
  JP["Joint-peak (Riesz) births: gain 1 + κ₁Σ_Δ abs(c_ξ) at O(1) log-volume per birth;<br/>dyadic pigeonhole cost-neutral<br/>one_add_sum_le_prod, exists_level_ratio_ge (ScaleProfile.lean, BJ §30)"]:::paper
  Z["(Z), BJ §22.5 (⇔ D for zero-bias sets)<br/>reduced in BJ §24 to (Z′)"]:::sketch
  ZP["OPEN (O3): (Z′) high-dimensional Roth-type count at scale σ, BJ §24.5"]:::open
  K["OPEN (K₀): 3AP-free ⇒ coherent increment on B_Γ or dilation mismatch<br/>frequency split, carrier arithmetic (CountSplit.lean, BJ §28);<br/>via KM: frequencies poly(L), in span Γ on average; residual = old-width shrink (R16), BJ §29"]:::open
  KMS["KM spectrum = Spec of a sifted Croot–Sisask set; average sifted spectrum = ĝ<br/>sum_normSq_siftSet, card_mul_le_of_mixture (KmSpectrum.lean, BJ §29)"]:::lean
  SZ["Piece dichotomy: dilation mismatch (paid) or local deficit<br/>sum_cube_ge_add_var, exists_piece_local_deficit3,<br/>sum_loss_le_of_paid (StatementZ.lean, BJ §24)"]:::lean
  RAD["Radial bias identity (BJ §22.3, paper) + DichotomyD.lean<br/>sum_second_diff_eq_zero, corr_det_le_one, exists_piece_mul_sub_ge"]:::paper
  FP["𝔽_pⁿ energy-chain track (BJ §1–§13): exists_energy_ge_of_step,<br/>relative_step_of_local_avg, relative_step_of_cover, crossOverlap_sq_le, …"]:::lean
  GAP1["Gap 1: common / constrained KM step at KM strength (BJ §8–§13)"]:::open
  WP["Width-preserving step (BJ §12 target)"]:::refuted

  PAIDSTEP --> GOAL
  CRIT --> PAIDSTEP
  POLY -.->|"rules out polylog shrinks"| PAIDSTEP
  Q --> GLC
  GLC --> PIECE
  COV --> PIECE
  SSTAB --> COV
  ANN --> SSTAB
  PIECE --> POO
  SHELL --> POO
  POO -->|"route a: C₀ ≤ 1, λ₀ = Θ(c·s)"| PAIDSTEP
  ROUTEB --> D
  RAD --> Z
  SZ --> Z
  ZP --> Z
  K -->|"3AP-free form"| ZP
  K -->|"paid step every stage"| ANN
  KMS -->|"reduces K₀ to old-width cost"| D
  Z --> D
  JP -->|"pays sparse / lacunary non-flatness"| D
  D -->|"route b: C₀ = O(1)"| PAIDSTEP
  FP --> GAP1
  GAP1 --> WP
  WP -.->|"false: shells, BJ §14"| CRIT

  classDef lean fill:#c8f7c5,stroke:#2e7d32;
  classDef paper fill:#cfe2ff,stroke:#1565c0;
  classDef sketch fill:#fff3bf,stroke:#b8860b;
  classDef open fill:#ffcdd2,stroke:#c62828;
  classDef refuted fill:#e0e0e0,stroke:#616161;
```

**How the pieces fit (route (a), constant shrink).**
1. Theorem Q keeps theta-Bohr measures smooth while relations are quotiented out (one-time cost
   per dimension).
2. Theorem GLC captures the large spectrum of the sifted set in a dual ball after
   `O(η⁻² log 1/ξ)` births. The final measure `B′` is a constant shrink `c = √(ν/(4 log(4/η)))` of
   every width.
3. Kelley–Meka's spread gives an ambient gain `(1+2ε)` for the pairing `⟨1_{A₁}/α, μ_{A₂}∗1_F⟩`.
   `exists_piece_increment` turns this into a gain `(1+ε)` on one Gaussian piece of `B′` (relative
   width `s`), provided the within-piece covariance is `≤ ε·baseline` (`PieceSupply`).
4. `PieceOrPaid.exists_paid` packages the alternative of a paid step with `C₀ = 1`, which thin
   shells need.
5. Plugged into `KmStepSupplyPaid`, this is a step with `C₀ ≤ 1` and `λ₀ = Θ(c·s)`.

The missing link is the supply of `PieceSupply`, or of a paid step: (O1), now reduced to (O1″),
which follows from the counting lemma (K₀) of §0.4.

**Route (b), translation steps.** Standard almost periodicity costs a shrink of `d^{−1/4}` per
step (BJ §16, §20, three independent reasons). Such steps are affordable at density `≥ u^{−c}`
(`card_late_le`: `O(log u)` steps of cost `O(log u)`). At lower density they must gain `d^{Ω(1)}`.
That is (D) = (O2). In the zero-bias case it is equivalent to (Z) (BJ §22), and BJ §24 reduces
(Z) to (Z′) = (O3).

**Status of the main paper results.**

| result | where | status |
|---|---|---|
| `log log` = per-step shrink `λ ≈ u^{−38}` | §1, `kmLamSix_le`, `kmLamW7` | Lean |
| constant or paid shrink ⇒ `(log N)^{1/6}` bound | §2, LogLog.lean, LogLogPaid.lean | Lean (conditional theorems) |
| polylog shrink gives only `log log log` | BJ §12, RelationControl.lean | Lean |
| Theorem Q (relation control by quotienting) | BJ §12.2, §32, ThetaBohrQuotient.lean | paper; audited BJ §19 (E13). Lean pieces: exact rank-one quotient identity `tbG_mul_tbG`, its extension to any finite family of equal frequencies `tbG_prod_mixture` (BJ §34), countable mixture lemma, phase-free smoothness. On general data (`GData`, BJ §34), the re-smoothing field `GQ` is discharged by point masses, so the content is the size field `GQSized` (§12(iv)). n-dimensional Poisson positivity, the finite expansion on `ZMod N`, and the `GData` fields for `FormData` (`S = 0`, real phases, non-diagonal form) are proved (BJ §37, `ThetaBohrForm.lean`), as is the tail bound `form_tail_le`. A primitive vector of `ℤⁿ` completes to a basis, and Mathlib's LDL factorisation transports a real `PosDef` matrix into the `gq` coordinates (BJ §42, `ThetaBohrCoord.lean`). The fibre merge and a product form of `form_tail_le` are proved (BJ §45). A primitive relation can be placed as the first frequency, a fibre can be picked with no loss of relative mass, and the first coordinate can be dropped as a direct quotient (BJ §48, `ThetaBohrPlace.lean`). The remaining field is `FormCoordQ` (a re-smoothing of births with smoothness, relative mass, and a useful `gColl` factor `K`) |
| regularity replaced by Gaussian divisibility | BJ §14 angle 2, GaussianWidth.lean | Lean on `ℝ^d` pieces; `ℤ/N` sketch |
| Theorem GLC on `ℤ/N` | BJ §17, §26, GaussianChangIter.lean, FourierIncrement.lean, ThetaBohrGLC.lean | assembled in Lean (`glc_assembled`) conditional on two named inputs (BJ §26); audited BJ §19; quotient-step iteration checked numerically (e38) |
| measure-level Mehler reduction (`PieceSupply`) | BJ §18, CovariantPeriods.lean | Lean |
| within-piece covariance as spectral mass; `PieceOrPaid` | BJ §21, PieceSpectral.lean | Lean (real-space form); Fourier form checked numerically (e31 A) |
| (S) ⇔ spectral invariance; single-step drop | BJ §23, KFoldStability.lean | Lean |
| `d^{−1/4}` law for translation steps | BJ §16, §20, AmbientPeriods.lean, RouteB.lean | Lean (scalar bounds, counting barrier) + exact computation |
| radial structure is paid (gain `≈ 0.7/x`) | BJ §14, §20 (e24, e30 B) | numerics, `d`-free |
| radial bias identity; CLT-type sets are 3AP-normal | BJ §22.3, DichotomyD.lean | paper + Lean pieces; joint CLT assumed |
| exact rank budget: `M ≤ 10¹⁶u^a` gives exponent `1/(a+2)`; log-volume form | BJ §24, `km_card_lt_exp_of_paid_supply`, `sum_loss_le_of_paid` | Lean |
| piece dichotomy for (Z): dilation mismatch or local deficit | BJ §24, StatementZ.lean | Lean; "mismatch is paid" on paper + numerics |
| annulus (O1): coherent part paid by anisotropic shrink; frame (diffuse) mass costs `(d/2) log(k/ε)` | BJ §25, AnnulusCost.lean | Lean (frame, trace, Markov, log-volume); coherent step on paper, needs theta-Bohr widths |
| (O1′) amortisation: potential counts, KL `≤ χ²`, persistence; scale-invariant diffuse model makes every step an event | BJ §27, DiffuseAmortise.lean | Lean (bookkeeping, KL `≤ χ²`, persistence) + e36 model |
| counting lemma (K₀)/(K) stated; (K₀) ⇒ (O1″) and (Z′) (3AP-free form), (K) ⇒ (Z′_κ) | BJ §28.1–28.2, CountSplit.lean | implications on paper with Lean pieces; (K₀) open |
| full GLC iteration with quotient steps | BJ §26.2 (e38) | numerics: 18 runs terminate in 14–23 births, gains `≥ 1.0138` vs `1 + 3.6·10⁻⁵`, mixture identity exact, smoothness restored, final `max q ≤ 2.15` vs bound `≈ 4.2` |
| Theorem GLC as one Lean statement (theta-Bohr data, widths, phases) | BJ §26.1, §30, ThetaBohrGLC.lean (`glc_assembled`), ThetaBohrSpectral.lean (`glc_assembled_theta`) | Lean, conditional only on Theorem Q. On general data (`GData`, BJ §34), `glc_general` is unconditional (`glc_general_point`) but carries no size conclusion, and `glc_general_sized` is conditional only on `GQSized`. On `FormData` (BJ §37), the `GData` fields are proved (`GData.ofForm`); BJ §42 adds a unimodular completion of primitive vectors and an LDL transport into `gq` coordinates; BJ §45 adds the fibre merge and a product packing bound; BJ §48 adds placement of a primitive relation, a fibre pick, a direct quotient, and `glc_form_sized` conditional on `FormCoordQ` (`ThetaBohrPlace.lean`); the remaining input is `FormCoordQ`. `glc_assembled_theta` is superseded. `glc_theta` (BJ §32) needs it only on births of smooth data (`ThetaQ`/`ThetaQMix`); the ∀-datum `requot` of `glc_assembled_theta` appears unsatisfiable in `ThetaData` (BJ §32, numerics, not formalised); the lattice Poisson fields `poisson`, `half`, `capture` of `GLCSpectral` are proved for `ThetaData` (`thetaGLCSpectral`, BJ §30); 1-D Poisson step, birth identity, step, iteration, mixture choice and final radius proved |
| (D_mid): `q = 2` restriction for own-density majorants; count error linear in `‖f̂ − ĝ‖_∞`; dense model costs `exp(−Õ(α^{−6}))` (corrects BJ §31); KM's unbalancing moment passed for `max‖ψ̂‖ ≲ 1/(u√V)`; high additive energy is coherent; left: (T-rel) | BJ §33, MidTransfer.lean | Lean (telescoping count, `L²` count stability, `q = 2` restriction, mixture of sifts) + paper + e42 |
| (T-rel): relative DRC, Croot–Sisask sampling from `f ≤ ν`, sampling variance and weight positivity port at the absolute cost; `(2p, u^{−O(1)})` condition met in the mid window (`U²` excess `≤ η²V`); sampling has no width loss; low-energy branch is coarse-flat, so the step is fine-scale; left: (C) | BJ §35, RelativeStep.lean | Lean (majorised moments and sampling, weighted DRC, sampling variance, `U²` bound, averaging pigeonhole) + paper + e43 |
| (C): Bogolyubov in ν's Gaussian sampling measure at constant old-width shrink, dimension-free in the theta-Bohr norm, only new frequencies get widths, rank `≤ M` for `η ≥ 10^{−8}/u`; ν's mid window harmless; left: sub-`η` 4-energy bound (C″) | BJ §36, WeightedSifting.lean | Lean (function-weight sifting and DRC, weight positivity as sum of squares, product-weight sampling error, Bogolyubov positivity split) + paper + e44 |
| (C″): sub-`η` 4-energy of `1_X γ` splits by new versus old frequencies; new-direction mass is noise or low-rank (paid); old-direction mass at constant depth is paid by BJ §30/§31; a telescoping potential caps definite-size levels; left: (D_fine) | BJ §38, EnergyRefine.lean | Lean (sub-`η` 4-energy bound, `L²`/`L^∞` jump, refinement-depth and level counting, pigeonhole) + paper + e45 |
| (D_fine): a mixture of dyadic kernels sees the average, not the sum; a Riesz product aggregates the gain at the finest-width cost; the §31 tilt has exponential spectrum on a lacunary cascade; low-dimensional cascades are paid by shrinking those directions; left: (D_full) | BJ §39, CascadeCombine.lean | Lean (LP expansion of `Λ`, equal-increment combine, AM-GM product, kernel mixtures, 4-energy additivity) + paper + e46 |
| (D_full): coherence plus 4-energy makes the fine spectrum a Freiman object (BSG + PFR); it is a fine approximate Bohr set or GAP of rank `ω(D/J)` in the old dual, which is the scale-profile form of (D) on `X`; Chang counts that rank once across scales; left: the unpaid shrink of those widths | BJ §40, CascadeRank.lean | Lean (`k`-largest pigeonhole, dissociated subsets, Freiman relation) + paper + e47 |
| literature and method-limit: current best integer bound is Raghavan Theorem 1.4, `exp(−Ω((log N)^{1/6}(log log N)^{−1/6})) N` ([arXiv:2603.27045](https://arxiv.org/abs/2603.27045); the abstract's `(log log)^{−1}` is not the theorem); Kelley–Meka `1/12` and Bloom–Sisask `1/9` have no `log log` in the exponent; removing `log log` from the `1/6` bound is not in the literature checked (2026-12-03); e48: a faint multi-ray cascade can be sampled 3AP-free at the noise floor, a hard Bohr set of the same rank and width is empty at feasible `N`; a constant-shrink iteration cannot close a depth-`J=ω(1)` increment unpaid, but a constant `J` is not itself a `log log` | BJ §41, e48 | paper + numerics |
| (D_full) paid-radius law: literal uniform shrink `2^{−J}` is paid iff `λ₀ 2^J ≤ g^{C₀}` (`paid_uniform_two_pow`); anisotropic volume form iff `λ₀^D 2^{r J} ≤ g^{C₀ D}` (`paid_volume_two_pow`); Raghavan's residual is `ℒ^6 log ℒ` from `1/poly(d, ℒ)`, which GLC would remove, not the `2^{−J}` width; e49: faint ripple gain `g ≈ 4–7`, uniform law unpaid at `C₀=1` and paid at `C₀=4` for `J≤8`; volume law paid for `D ≳ 10 r` at these depths, unpaid in the regime `r J = ω(D)` for bounded `g` | BJ §43, DFullPaid.lean, e49 | Lean + paper + numerics |
| Raghavan Thm 1.4 shrink table: regularity averaging and Chang old-width become constant or paid under GLC / theta-Bohr (`FormCoordQ`); the iteration does not perform a (D_full) shrink; the remaining factor is the Croot–Sisask doubling shrink `1/poly(d)` per step (R16), which reproduces `ℒ^6 log ℒ`; volume bookkeeping `exp(O(ℒ^6))` vs `exp(O(ℒ^6 log ℒ))` | BJ §44, RaghavanVolume.lean | Lean + paper |
| Large-`K` Croot–Sisask at constant shrink: `log K = Θ(d)` makes `ℒ(ξ) = O(ℒ² d)`, rank grows by a factor `1+O(ℒ²)` per step and becomes `exp(O(ℒ log ℒ))`; not a one-shot volume `O(d)`; Gaussian covariance-sum, Bloom–Sisask, Schoen–Sisask, and Sanders regular pairs do not remove this (it is R16); condition (3) still needs `ξ ≥ exp(−O(poly(ℒ)))` at constant shrink | BJ §46, RaghavanVolume.lean | Lean + paper |
| Twelve angles on condition (3) = R16, not among R1–R66: product doubling / tilted covariance still have effective dimension `d` when `A` is dense in `B`; re-widening and shrink-once fail because a constant dilate costs `C^d` independently of the current radius (`pow_dilate_ratio_independent`); energy potentials, multiplicative almost-periods, CS on `A−A`, and a direct `L^p`-to-GLC increment do not close the gap in general | BJ §47, RaghavanVolume.lean | Lean + paper |
| `L^p` unbalancing to a GLC increment, bypassing Thm 4.9: a `p`-fold / level-set / sifted spectrum stays in `span(Spec(h))`, hence in the old dual when energy is spread there; the `𝔽_q^n` proof still uses global CS, and what does not transfer is `V+V=V`; bounded-radius rank `O(ℒ^5)` would be a log-log-free `1/5` (`volume_exp_le_of_bounded_radius`), a further constant old-width shrink a log-log-free `1/6`, neither available in this case | BJ §49, RaghavanVolume.lean | Lean + paper |
| Old-span `L^p` bump: a density increment at bounded or constant-shrunk old radius, or a new frequency, is not obtained when the energy is isotropic and fine-scale on the old dual; ellipsoid reshaping (`reshape_volume_eq_of_prod`) cheapens only the anisotropic / low-rank subcase; a coarser same-rank box inherits density `≤ α` (`inherited_density_of_coarser_le`); an isotropic harmonic shrink of scale `poly(d)` costs `exp(O(ℒ^5 log ℒ))` (`harmonic_all_dir_cost`), while a constant factor would be a log-log-free `1/6` | BJ §50, RaghavanVolume.lean | Lean + paper |
| (D_blob): blob fields count-neutral and invisible to KM's `L^p` unbalancing; transference with majorant `ν = (1_A ∗ β_λ)/mean` gives density `α(1+V)` at zero shrink when `ν` is `α^{O(1)}`-pseudorandom; tilted majorant amortises `1+O(1/J)` drift; left: (D_mid) | BJ §31, BlobTransfer.lean | Lean (size bias `E_A ν ≥ 1`, weak-term joint peaks, transfer dichotomy) + paper + e41 (3AP-free blob sets exist; coefficient law `0.29√(log K/K)`) |
| (D) across dyadic scales: dyadic pigeonhole cost-neutral; joint-peak births pay non-flatness on `≲ εM²` relatively dissociated frequencies (axis frame, lacunary drift); remaining: blob-field regime | BJ §30, ScaleProfile.lean | Lean (pigeonhole, first-order joint-peak bound) + paper + e40 (gains 1.50 / 1.75 / 2.20; blob field none) |
| KM's Chang input traced; average sifted spectrum `= ĝ` (`q = p`); `dim span Γ_θ ≲ θ⁻¹pL`; KM residual = old-width shrink | BJ §29, KmSpectrum.lean | Lean (identity, Markov, mixture Chang, `L²` split) + trace + e39 |

### 0.3 Refuted targets and shortcuts (do not retry)

| # | target / shortcut | why it fails | where |
|---|---|---|---|
| R1 | "few 3APs (constant ratio `r₃ ≤ 1/2`) ⇒ `E_V ≥ L^δ` at codim `poly(L)`" | `A = ({0,1}^m × 𝔽₃^{n−m}) ∩ R`: `r₃ ≈ (3/4)^m` fixed, every gain `≤ (3/2)^m + o(1)` while `L → ∞` | BJ §2 |
| R2 | same, for permutation-symmetric sets, `p ≥ 29` | `{Σxᵢ ∈ B} ∩ T`: `E_V ≤ p + p^r/(αn)` | §7.3 |
| R3 | per-frequency (weighted) Bohr radii | AM–GM: cost `≥ n log(n/ε)`, same as uniform (`sum_log_inv_ge_of_sum_le`) | §3 angle 3 |
| R4 | bookkeeping tweaks (age weighting, rank-tied `J`, fewer nested narrowings, wider-scale almost periods) | change constants only | §3 angles 4–8 |
| R5 | batching `(1+c)` steps under one narrowing | paid only with `C₀ ≈ 76000 log u` (`kmStepSupplyPaid_of_supply_pow`) | §5 angle 5 |
| R6 | `𝔽_pⁿ` targets with codimension `poly(L)` of degree `≥ 5` | trivial: `n = O(L⁵)` (Kelley–Meka) or `n = O_p(L)` (Ellenberg–Gijswijt), `V = {0}` works | BJ §7, §9 angle 10 |
| R7 | mixture Croot–Sisask with one shift for all heavy cosets | sampling needs `#H·poly(L)` codimension, same as intersecting | BJ §7 |
| R8 | quasi-polynomial affordable case | gives a weaker bound than the current one | BJ §10 angle 1 |
| R9 | chains of radius-losing relative steps | never paid (`paid_chain_le`) | BJ §10 angle 2 |
| R10 | constrained Kelley–Meka without the stopping rule `E_V < L^δ` | random-dilation twisted shears | BJ §11 angle 7 |
| R11 | "confinement ⇒ `(1+c)` increment" as a paid step | `O(C₀δ)` per epoch allowed, `Θ(δ log L/ε)` needed | BJ §13 |
| R12 | per-step shrink `(1+log u)^{−c}` | leaves `log log log N` (`km_card_lt_exp_of_paid_supply_polylog`) | BJ §12 |
| R13 | width-preserving step (old widths exactly kept) | shells/Behrend sets carry structure in old directions | BJ §14 |
| R14 | dimension-free isotropic Gaussian Croot–Sisask | the ambient itself: translate cost `KL = πdx²` | BJ §14 angle 5 |
| R15 | containment-form Gaussian Chang with `ξ`-free radius | half-spaces force radius `√L` | BJ §15 |
| R16 | translation almost periodicity relative to any ambient at constant shrink | `d^{−1/4}` from counting, Hölder `exp(d/4p²)` and posterior width; `ℓ⁴` budget `Σ sᵢ⁴ = O(1)` | BJ §16, §20 |
| R17 | re-centring the ambient to escape the counting barrier | parallelogram identity about any centre (`sq_sub_le_of_shell`) | BJ §18 |
| R18 | §17.4 per-element translation interface | fails on thin shells (period mass `e^{−Θ(d)}`) | BJ §18 angle 8 |
| R19 | `L²` route to `PieceSupply` via GLC | sparse sets keep off-ball `L²` mass `≈ 1/α`, so `η ≲ ε√α` and `poly(1/α)` births (e31 B, e33 C) | BJ §21 angle 1, §23 |
| R20 | spectral positivity alone | needs pieces of shrink `1/p`, `log L` per step | BJ §21 angle 2 |
| R21 | martingale / OU square functions; hypercontractivity inside pieces | recover the `d^{−1/4}` law / act only on low Hermite levels | BJ §21 angles 3, 5 |
| R22 | `k`-fold device `(μ∘μ)^{∗k}` as a weaker route than `L²` | (S) implies the `k = 1` (`L²`) condition (`sum_low_mul_le_drop`, `β = η²`) | BJ §23 |
| R23 | Gaussian-smoothed `X` for (S) | `T_{k+1}/T₁` depends on `kc²`: shrink `k^{−1/2}`, or births `e^{2L/k}` | BJ §23 angle 5 |
| R24 | first-step drop as a paid increment | `L²` energy gain `ε/k`; paid only with `C₀ ≳ k log k` | BJ §23 angles 2, 10 |
| R25 | translates in `O(1)` cheap directions | silent directions must shrink to `0` | BJ §20 angle 6 |
| R26 | explaining a local-count deficit by energy across pieces | the direction is reversed: variance *raises* the normal count (`sum_cube_ge_add_var`) | BJ §24 angle 2 |
| R27 | recursing (Z) into pieces | cost-neutral: re-creates `(D/4) log d`, the `d^{−1/4}` loss | BJ §24 angle 4 |
| R28 | "radial flatness ⇒ normal local count" | a rank-1 Salem–Spencer set is radially flat and 3AP-poor (handled by a rank-1 step) | BJ §24 angle 5, e34 B |
| R29 | Kelley–Meka inside a `σ`-copy, or copy-relative Fourier | composite shrink `σu^{−38}`; gains `1 + O(α²)`; copy phases are incoherent | BJ §24 angles 1, 7 |
| R30 | anisotropic (per-direction) shrink for diffuse annulus mass | a tight frame forces `tr S ≤ dτ`, so cost `≥ (d/2) log(1/τ)`: R3 again (`trace_le_of_frame`, `sum_log_inv_diag_ge_of_frame`); partial capture needs `≥ φ(1−δ)d` directions (`captured_weight_le`) | BJ §25 angles 1, 2 |
| R31 | dyadic shells of `1 − b` with "`O(1/t)·poly(L)` directions at scale `t`" | true only for Chang-coherent mass; diffuse (axis-frame) mass sits on all `d` axes at every `t` | BJ §25 angle 5 |
| R32 | Hölder / `L^p` lifting of the annulus band-pass; larger `q` in `g = h^q` | band-pass with `ĝ ≥ 0` is an `L²` energy difference (R24), lifting to Bohr sets needs translates (R16); larger `q` moves mass outward | BJ §25 angles 4, 6 |
| R33 | energy, log-energy, KL or spectral-entropy potential for diffuse annulus events | drop per event `O(ε/k)` (KL `≤ χ²`: `sum_kl_le_chi_sq`), count `≲ kL/ε` (`card_mul_log_le_of_growth`); spectral entropy resets on restriction | BJ §27 angles 2–5 |
| R34 | rank, Bessel/frame across steps, or "directions spent" as a count of diffuse events | the resource is `(direction, scale)` pairs, whose total is the log-volume (circular); frame bounds hold per scale band only | BJ §27 angles 6–8 |
| R35 | lazy capture, batching levels, rebalancing `ε` | persistence needs `log(k/ε)/(2 log(1/c))` gainless steps (`log_div_le_of_clear`); batching gains `1 + O(ε log L)`; smaller `ε` raises the step count by `log L` | BJ §27 angles 9–11 |
| R36 | coefficient-size (`L²`) split of the count: diffuse frequencies carry little deficit | diffuse part `≤ θα²` needs `θ ≤ cα` (Roth barrier); at `θ*` off by `θ*/α`; the `ĝ` threshold gives no coefficient control (`norm_count_sub_le_of_split`, `single_le_sum_conv`); e37: diffuse share `±O(1)`, cancellations | BJ §28 angles 1–3, 11 |
| R37 | `L^p` upgrade of the diffuse part via sifting; local-count Fourier form | needs diffuse `ℓ²` mass `O(1)` (R19); the near-diagonal form costs `‖μ̂_σ‖₁ ≍ vol(B)/vol(B_σ)` | BJ §28 angles 4, 5 |
| R38 | Borell noise stability or rearrangement for the count | upper bounds only (half-spaces / symmetric rearrangements are extremal); (K) needs a lower bound | BJ §28 angles 7, 8 |
| R39 | "KM's new frequencies lie in `span Γ`, so KM's step is paid" | frequencies were never the cost (`< M ≲ u⁴`, and `dim span Γ_θ ≲ θ⁻¹pL`); the cost is the old-width shrink from the `k`-fold smoothing by almost periods, i.e. R16; lifting to `B_Γ` needs (D) | BJ §29 angles 5, 8–10 |
| R40 | "`Γ` coincides with KM's Chang spectrum" | only on average over sifts (`sum_normSq_siftSet`); KM use one sift, whose spectrum can be sift-specific (`sum_weight_le_of_markov`; e39 16-component union: 0% in `Γ_{0.02}`) | BJ §29 angles 2–4 |
| R41 | `L²` almost periods on `B(Γ_θ)` instead of Croot–Sisask | KM need `L^p`, `p ≍ L`; interpolation needs `θ ≈ η^p` (`sum_mul_mul_le_split`; R16, R19) | BJ §29 angle 7 |
| R42 | dyadic multi-scale (`L^p` or `L²`) pigeonhole between KM's radius and the ambient as a paid step | cost-neutral: growth `G` over `J` levels gives ratio `G^{1/J}` per level (`exists_level_ratio_ge`), so `J` constant shrinks cost one `λ`-shrink; `L²` budget `1/α` | BJ §30 angles 1, 2 |
| R43 | Gaussian-translate `L^p` almost periods via `r̂ ≥ 0` | the `L^∞` form needs self-overlap `E_τ‖A ∩ (A+τ)‖ ≥ (1 − O(εα))‖A‖` (blob unions only) | BJ §30 angle 4 |
| R44 | constant-shrink smoothing for 3AP-free sets despite R16 | Behrend shells (and products) are 3AP-free with curvature loss `s ≲ d^{−1/4}`; ambient `KL = πds²`; these instances are radial, paid by §24 | BJ §30 angle 8 |
| R45 | a 3AP-count contradiction from a blob field at KM's scale | blob fields are count-neutral (`1 + O(c²λ^d)`; e41 `1.0034`); subsets of 3AP-free sets give 3AP-free blob-modulated sets | BJ §31 angles 1, 8 |
| R46 | the blob field as the source of KM's `L^p` unbalancing | it lifts `μ_A∘μ_A` only on `‖h‖ ≲ λρ` (measure `λ^d`): share `λ^d(1+Θ(c²))^p ≪ 1` for `p ≍ u` | BJ §31 angles 2, 4 |
| R47 | restricting to the blob union (or a strong Riesz tilt) as a cheap step | volume / Rényi-2 cost `O(1)`, but the new ambient is almost-invariant only under translates `≲ λρ` | BJ §31 angle 3 |
| R48 | a generic dense model for `f = 1_A ν` at `α^{O(1)}` pseudorandomness | the model is a smoothing by the Bohr set of `Spec_{α³}(f)` (rank `(1+V)α^{−6}`), so `ν` must be `exp(−Õ(α^{−6}))`-uniform; only the count error is polynomial | BJ §33 angle 3 |
| R49 | single-shift sifting as a boost of mid coefficients | e42: noise-normalised peaks drop (`21.9 → 7.7`, `4.1 → 2.7`); amplification needs order-`p` sifts (R16) | BJ §33 angle 8 |
| R50 | an adaptive pseudorandomness threshold relaxing the first step | errors must satisfy `Σ e_k/α_k³ ≤ κ/2`; the first step still needs `e_0 ≲ κα_0³/u` | BJ §33 angle 6 |
| R51 | relative Croot–Sisask sampling as the source (or cure) of the old-width loss | periods lie in `X − X`, `X ⊆ S` for any `S`: sampling costs density only; the width loss is Bohr regularity plus Chang–Bogolyubov, the same as absolute | BJ §35 angles 6, 8 |
| R52 | lifting the low-energy increment to `B_Γ` | the coarse linear forms give `E_cell ν = 1 + O(η)`, so `A` is coarse-flat and no `B_Γ` increment exists | BJ §35 angle 9 |
| R53 | a relative-doubling gain from the majorant | `A + S` fills ν's support once `α‖S‖ ≫ 1`, so `K ≈ 1/α` | BJ §35 angle 7 |
| R54 | Schoen–Sisask-style Bohr sets at constant shrink | the radius carries `log^{−O(1)}(1/σ)` from Chang at `η = 1/polylog` | BJ §36 angle 9 |
| R55 | unconditional `kX − kX` Bogolyubov at constant shrink | needs `k ≈ log(1/σ)/log(1/η) = poly(u)`; `k`-fold almost periods compound the error to `kε` | BJ §36 angle 8 |
| R56 | an `ℓ^∞` Bohr set as the target of Gaussian Bogolyubov | the ball phase bound `Σᵢ‖ξᵢtᵢ‖` loses `√d`; the target must be theta-Bohr | BJ §36 angle 2 |
| R57 | inheritance of ν's low mid-window energy down to scales finer than `λ` | ν is resolved at `λ` and is silent below it: it neither forces nor forbids fine energy of `X` | BJ §38 angle 6 |
| R58 | Bloom–Sisask boosting of `o(1)` (or `1/J`) increments to a constant, at constant old-width shrink | the boost requires a further width shrink that depends on the starting increment | BJ §38 angle 8 |
| R59 | a one-shot shrink to the finest energetic annulus, for `J = ω(1)` | log-volume cost `D J`, paid only for `J = O(1)` (the constant-depth case) | BJ §38 angle 9 |
| R60 | aggregating a faint cascade by a sum of dyadic Gaussians | a mixture sees the weighted average of the per-level gains, not the sum (`sum_mul_weighted_eq`) | BJ §39 angle 1 |
| R61 | a `U²` energy-increment lemma bounding the number of faint levels more strongly than `Σ e_j` | 4-energy is additive over a frequency partition (`sum_pow_filter_add`) | BJ §39 angle 7 |
| R62 | the §31 power-`θ` tilt, as a polynomial-rank amortisation of a lacunary `J`-scale cascade | the tilt's spectrum has size `(O(θ))^J` | BJ §39 angle 3 |
| R63 | a Littlewood–Paley square-function lower bound from 3AP-freeness that would forbid the cascade | e46: a 3AP-free superlevel subset has `pk ≈ 0.19` at all eight tones | BJ §39 angle 5 |
| R64 | almost-period closure (`X + X` inside the coarse periods) as a low-rank or dissociated constraint on the fine spectrum of `X` | any subset of the sampling set `S` satisfies `X + X ⊆ S − S` | BJ §40 angle 3 |
| R65 | iterated direction-pigeonhole as a payment of the equidistributed cascade | `Ω(J)` peels shrink every old direction to the finest scale, at cost `Θ(D J)` | BJ §40 angle 5 |
| R66 | GLC as a paid step on a high-rank fine Bohr set | GLC applies in form, but the shrink of `ω(D/J)` widths by `2^{−J}` costs `ω(D)` in log-volume | BJ §40 angle 6 |
| R67 | anisotropic / product doubling (or tilted covariance) at constant shrink of silent directions | for `A` dense in a rank-`d` Bohr set the `d` old frequencies are essential, so the effective dimension is `d` and silent widening costs `exp(Θ(d))` (`pow_product_dilate_ratio`) | BJ §47 angles 1, 2 |
| R68 | multiplicative or dilation almost-periods of `1_A ∗ μ_B` | unit maps send Bohr sets to dilated frequencies and do not preserve a fixed additive Bohr set at constant width; conversion to additive periods is not known | BJ §47 angle 3 |
| R69 | re-widening a narrow increment to the old widths | a constant re-widening dilutes a constant increment by `C^d`, independently of the current radius (`pow_dilate_ratio_independent`) | BJ §47 angle 4 |
| R70 | amortising the CS `1/poly(d)` shrink against a cumulative-energy potential | `Θ(ℒ)` steps of cost `Θ(log ℒ)` exceed the paid sparse budget `O(u/log u)` | BJ §47 angle 5 |
| R71 | shrink only once, or Bourgain pre-chosen regular radii, for the CS doubling | a later constant dilate still costs `C^{d_j}` independently of pre-narrowing; shrinking once by the product of all later factors leaves volume `exp(−O(ℒ^6 log ℒ))` | BJ §47 angle 6 |
| R72 | Croot–Sisask on `A−A` or `1_A ∘ 1_A` for 3AP-free sets | Behrend-type difference sets are thick shells with the same translation cost as R16 / R44 | BJ §47 angle 7 |
| R73 | bypass Thm 4.9 by converting the `L^p` bump to a GLC increment on `A` | only when the bump is low-rank; when energy is spread on the old dual this is the (D) / R16 residual | BJ §47 angle 8 |
| R74 | one-direction-at-a-time local Croot–Sisask | repeating in all `d` directions is a constant shrink of the isotropic ambient, hence `K = e^{Θ(d)}` | BJ §47 angle 9 |
| R75 | Freiman modelling of the current Bohr set as a box in `ℝ^d` | the continuous model is where the Cameron–Martin obstruction was already computed | BJ §47 angle 10 |
| R76 | random low-dimensional families of translates | invariance of `1_A ∗ μ_B` uses all `d` old phases when `A` is dense in the ambient | BJ §47 angle 11 |
| R77 | `L^p` as an `L^2` of a pointwise power, or Chang on the `p`-fold sumset of `Spec(h)` | `span(pΛ) = span(Λ)`; when energy is on the old dual, no new frequency is born | BJ §49 angles 1, 8 |
| R78 | KM dependent random choice plus a large Fourier coefficient of the cross-correlation | the correlation is supported on a level set of `h`, so its spectrum follows `Spec(h)` | BJ §49 angle 2 |
| R79 | Bloom–Sisask spectral boosting from an `L^p` mass to an `L^∞` coefficient at constant old-width | on the old dual a higher spectral level is a finer old-width constraint (R58) | BJ §49 angle 3 |
| R80 | transferring the `𝔽_q^n` argument (global CS, then a subspace) to a theta-Bohr ambient | CS is still used; what does not transfer is `V+V=V`, which is condition (3) in group language | BJ §49 angle 5 |
| R81 | torus lift `φ: ℤ/Nℤ → T^d` and an equidistribution dichotomy as a constant-radius increment | after short relations are quotiented, lifted small torus moves are narrower dilates of `B`; high harmonics of a function on `T^d` are finer old widths | BJ §50 angle (a) |
| R82 | Minkowski / GAP coordinates, with polynomial sumset growth along short sides, removing the `exp(d)` cost | a general old-span bump, after short relations are removed, lives in a balanced box with `|B+B|/|B| ≍ 2^d`; short sides are Theorem Q | BJ §50 angle (b) |
| R83 | a `(1+ε)` increment on a coarser (larger-radius) theta set from a smooth function of old phases | inherited density on a coarser same-rank box is `≤ α` (`inherited_density_of_coarser_le`); the available gain does not pay the volume ratio | BJ §50 angle (c) |
| R84 | a Bourgain same-frequency increment at constant radius, in the oscillatory old-span case | a centre shift is already the translate alternative of Prop. 4.2; oscillation within `B` is a tighter constraint, and Bourgain's cost is a radius shrink | BJ §50 angle (d) |
| R85 | Sanders' local Bogolyubov–Ruzsa lemma as a new frequency or a constant-radius increment from old-span structure | doubling `K = e^{Θ(d)}` in the balanced case; `A-A` rediscovers a (possibly narrower) dilate of `B` | BJ §50 angle (e) |
| R86 | Schoen–Sisask `L^∞` almost-periodicity of an old-span function at constant shrink, when the function oscillates on the scale of `B` | variation `Ω(1)` across `B_ρ` forces a genuine shrink, typically stricter than Theorem 4.9 | BJ §50 angle (f) |
| R87 | an energy increment or potential over the old span, concentrating or amortising the spread case | spread energy yields a narrower Bohr set or a `2^{-Ω(d)}` increment; amortisation was R70 | BJ §50 angle (g) |
| R88 | ellipsoid reshaping of the Gaussian form to absorb an *isotropic* fine old-span bump at unchanged volume | a volume-preserving reshape requires the energy to be anisotropic or low-rank; an isotropic fine blob shrinks every width | BJ §50 angle (h) |
| R89 | quotienting by the old span via Theorem Q, as a new-frequency increment | Theorem Q quotients a short relation; collapsing all old coordinates erases the old-span bump | BJ §50 angle (i) |
| R90 | dependent random choice on old-span fibres, as a new frequency or a constant-radius increment | an old-span function is constant on fibres; fibrewise DRC is a level set of `H` on the image, with no complementary signal | BJ §50 angle (j) |

*Not refuted but unestablished:* three-variable power increments in `𝔽₃ⁿ` (§5). The data cannot
separate them from noise at `n ≤ 14`.

### 0.4 Open statements

Notation: `u = ℓ + 1 ≍ log(1/α)`, `L = log(1/α)`, `d` = rank of the current theta-Bohr measure.
"Paid" means `KmStepSupplyPaid` with the given `C₀`, `M ≲ u⁴` new frequencies and constant `λ₀`.
By `rothNumberNat_le_of_logLogFreePaidStep` (LogLogPaid.lean) any of the following gives
`r₃(N) ≤ 12N·exp(−c(log N)^{1/6})`, with `c` depending on `λ₀` and `C₀`.

**(O1) Annulus case of (S) / PieceSupply** (BJ §21, §23).

*Setting.*
* `B′` and the GLC-captured `X` are the output of Theorem GLC: `Δ_η(X) ⊆ {ν̂_{B′} ≥ 1 − ν}`.
* `σ` is a Gaussian piece of relative width `s` on `B′`.
* In the symmetric form (BJ §23 angle 7): `X = A_s` (sifted), `g = (μ_A∘μ_A)^q` (so `ĝ ≥ 0`),
  `a = ĝ`, `b = |μ̂_X|²`, `T_j = Σ a bʲ`, `k ≍ L/log(1/η)`.

*Statement.* If at least `ε T₁` of the `a·b` mass lies where `1 − b ≥ ε/k` (the annulus left by
`sum_high_mul_le_pow`), then there is a paid step with `C₀ = O(1)` and `poly(L)` births.

*Direct form.* For `(φ, ψ) = (1_{A₁}/α, μ_{A₂}∗1_F)` from the Kelley–Meka spread (with the
§18 local-count setup), either `Σ_t τ_t Cov_t(φ, ψ) ≤ εM·baseline`, or some piece of shrink `c`
gains `g` with `λ₀ ≤ c·g`. This is exactly `PieceOrPaid`.

*Would give.* With Theorem Q, Theorem GLC and `PieceOrPaid.exists_paid`: a paid step with
`C₀ ≤ 1`, `λ₀ = Θ(c·s)` and `M = O(η⁻² log 1/ξ) = poly(L)` births (`O(L²)` when
`ξ = α^{O(L)}`). Hence the `(log N)^{1/6}` bound, modulo Theorem Q on births of smooth data (`ThetaQ`, BJ §32), the one input of the assembled
Theorem GLC (BJ §26; the lattice Poisson fields are proved in BJ §30).

*Status (round 27, BJ §25).* Split the annulus mass at the Chang threshold
`θ* ≍ √(qL log(k/ε)/D)` (about `u^{−3/2}`).
* **Coherent part** (`ĝ ≥ θ*ĝ(0)`): it spans `≲ D/log(k/ε)` directions. Shrinking only those to
  `√(ε/k)` fits the `O(D)` log-volume budget, after which (S) and §21/§18 give a `C₀ = 0` piece
  gain. Paper; it needs theta-Bohr (anisotropic) widths in the iteration, while the Lean KM
  iteration has one radius.
* **Diffuse part**: frame-like mass costs `(d/2) log(k/ε)` (Lean `trace_le_of_frame`,
  `sum_log_inv_diag_ge_of_frame`; this is R3). It remains open as:

**(O1′) Diffuse annulus.** At least `(ε/2)T₁` of the `a·b` mass lies at `ε/k ≤ 1 − b ≪ 1`, on
frequencies with `ĝ < θ*ĝ(0)` and with effective dimension `≳ D/log(k/ε)`. Find a paid step, or a
potential showing this case occurs only `O(u/log L)` times.

*Status (round 28, BJ §27).* No potential found. A count `O(u/log L)` needs a quantity with budget
`O(u)` dropping `Ω(log L)` per event (`card_mul_le_of_potential`). Energy, KL (`≤ χ²`, Lean) and
spectral entropy drop only `O(ε/k)` or reset (R33). Rank, Bessel and "dimension spent" are the
log-volume itself (R34), and lazy capture, batching or a smaller `ε` change nothing (R35). In a
scale-invariant diffuse model within the KL budget, every step is an event (e36 C). What is left:

**(O1″) Few diffuse levels in the Kelley–Meka regime.** If the local 3AP count is `≤ (1 − c)α³`,
the sifted set has diffuse annulus mass `≥ (ε/2)T₁` at only `O(u/log L)` steps of the iteration,
or each such step gains `L^{Ω(1)}`. This needs 3AP-count input of the (O3)/(Z′) type: the diffuse
levels of the model are 3AP-normal (BJ §22), so they do not use up the count deficit.

**(O2) Big-jump dichotomy (D)** (BJ §20.4). Every translate-type step taken at density
`α ≤ u^{−c}` either shrinks old widths only by a constant, or gains `d^{Ω(1)}`.

*Would give.*
* Steps gaining `d^κ` at shrink `d^{−1/4}` are paid with `C₀ = ⌈1/(4κ)⌉`.
* Steps at density `≥ u^{−c}` number `O(log u)` (`card_late_le`), at cost `O(log u)` each, which
  `prod_shrink_ge_sparse` absorbs.
* So route (b) is paid with `C₀ = O(1)`, and the `(log N)^{1/6}` bound follows.

**(O3) High-dimensional count (Z′)** (BJ §24.5; it refines (Z) of BJ §22.5). Suppose a set has
no dilation mismatch about any piece centre at any depth, and no structure of dimension
`≲ D/log D`. Then its local 3AP count at `σ = d^{−1/4}` is `≥ (1 − o(1))α³`.

*Background.*
* (Z) states: if `E[1_A | ‖x‖] ≈ α`, then either the local count is `≥ (1 − o(1))α³`, or a
  constant-shrink or low-rank step gains `1 + Ω(1)`.
* By BJ §24, (Z) follows from (Z′), given three things:
  * mismatch is paid (moved-centre radial step; paper and numerics);
  * low-dimensional structure is paid by anisotropic shrinks (`k log k = O(D)`, which needs
    theta-Bohr widths in the iteration);
  * Kelley–Meka in dimension `k`.

*Would give.* (Z), hence (D) for zero-bias sets (BJ §22), hence (O2) with its consequence above.
Radial-bias sets are already paid. BJ §24 notes that a proof seems to need either a phase-coherence
principle across copies or a triple (midpoint) inequality for Gaussian-correlated non-monotone
sets.

**(K₀) Counting lemma for both (O1″) and (O3)** (BJ §28.1). Let `B_Γ` be `B` with the span of the
coherent spectrum `Γ = {ĝ ≥ θ*ĝ(0)}` shrunk to `√(ε/k)` and other directions by a constant
(log-volume `O(D)`). Suppose no piece of `B_Γ` has density `> (1 + c₁)α` and there is no dilation
mismatch `δ₀` (about centres in any theta-Bohr form of log-volume `O(D)`). Then `A` contains a
nontrivial 3AP with difference at scale `σ`. The robust form (K) asks for `Λ_σ(A) ≥ κα³`.

*Implications* (BJ §28.2). The paid inputs are (P1), an increment on `B_Γ` paid with `C₀ = 0`
(needs theta-Bohr widths), and (P2), mismatch paid by the moved-centre radial step.
* Since restrictions of a 3AP-free set are 3AP-free, (K₀) gives a paid step, via (P1) or (P2),
  at every stage of the integer iteration.
* Hence (O1″): no diffuse capture is ever needed. Route (a) then needs neither `PieceSupply`
  nor (S).
* Hence also (Z′) in the 3AP-free form, which is all (D) uses.
* (K) gives (Z′_κ), the form with count `≥ κα³` (Lean `sum_mul_mul_ge_of_no_mismatch`).
* (K₀) is equivalent to "every 3AP-free stage has a coherent increment or a mismatch", a
  Roth-type theorem at scale `σ`.

*Status (round 29).* Open. Coefficient-size splits cannot prove it (R36, R37; e37), and noise
stability and rearrangement point the wrong way (R38). A proof must use the dimension of the
coherent span, not coefficient size.

*Status (round 30, BJ §29).* Via Kelley–Meka: KM's Chang input is the `1/2`-spectrum of a
Croot–Sisask set, itself a sift. The shift-average of sifted spectra is exactly `ĝ` with `q = p`
(Lean), and `dim span Γ_θ ≲ θ⁻¹pL` (Lean), so the frequency side is `poly(L)`. What remains of
KM is its old-width shrink. Theta-Bohr widths remove the regularity and Chang-width parts, but the
`k`-fold smoothing by almost periods is the translation cost R16. Lifting KM's increment to `B_Γ`
needs flatness along old directions, i.e. (D). So this route reduces (K₀) to (O2) (R39–R41).

*Status (round 31, BJ §30).* (D) across the `J = O(log u)` dyadic levels between KM's radius and
the ambient:
* one-level density ratios are paid (greedy descent at constant shrink);
* non-flatness on `≲ εM²` relatively dissociated frequencies is paid by joint-peak births, gain
  `1 + κ₁Σ_Δ|c_ξ|` linear in the coefficients (axis frame, lacunary drift; e40);
* radial structure is paid (§24), and constant-shrink smoothing is not available even for
  3AP-free sets (R44).

What remains is (D_blob): rule out, for 3AP-free sets at every step, non-flatness spread over
`≫ εM²` frequencies, without radial bias, drifting by `1 + O(1/J)` per level (the blob-field
model), or extract a paid increment from it. Theorem GLC's spectral fields are now Lean
(`thetaGLCSpectral`), so GLC is conditional only on Theorem Q.

*Status (round 32, BJ §31).* The blob regime: blob fields are count-neutral and invisible to
KM's `L^p` unbalancing (R45, R46), so the 3AP deficit sits in `1_A/ν`, `ν = (1_A ∗ β_λ)/mean`.
With `ν` as a transference majorant (`f = 1_A ν ≤ ν`), a dense model `g` on the unchanged
ambient has few 3APs and density `α(1 + V)`, `V ≥ 0` (Lean `sum_mul_selfConv_ge`): a step with
no shrink, whenever `ν` is `α^{O(1)}`-pseudorandom. Random-centre blob fields of rank `d`
qualify once `d log(1/λ) ≳ Cu` (e41 law `0.29√(log K/K)`, `K = λ^{−d}`), and a tilted majorant
amortises a `1 + O(1/J)` drift at polynomial cost. What remains is (D_mid): non-flat mass of
`ν` on coefficients in `α^C ≲ ‖ν̂‖ ≲ 1/poly(u)`, plus two technical inputs (a robust-count KM
iteration for `[0,1]`-functions with summed transference errors, and a restriction estimate for
`ν`). Correction: BJ §30 angle 3 (one-level ratios paid) holds for levels at constant depth.

*Status (round 33, BJ §33).* The restriction input holds at `q = 2` (`Σ‖f̂‖² ≤ E ν² = 1 + V`,
Lean), and the count error is linear in `‖f̂ − ĝ‖_∞`. Correction to round 32: the dense model
`g` itself costs `exp(−Õ(α^{−6}))` uniformity of `ν` (R48), so random blob fields qualify only for
`d log(1/λ) ≳ α^{−6}`. The route forward replaces the dense model by tests:
* KM's unbalancing moment `E_h(E_x ν(x)ν(x+h))^p` is `1 + o(1)` when `max‖ψ̂‖ ≲ 1/(u√V)`,
  which covers the middle window for `V ≤ u` at high rank;
* higher coarse correlations reduce to additive energy, and high energy is coherent and paid.

Remaining: (T-rel), the paid step for majorised `0 ≤ f ≤ ν` under a `(2p, u^{−O(1)})`
linear-forms condition. Its parts are relative sifting, relative Croot–Sisask at constant
old-width shrink, and the §29 lift.

*Status (round 34, BJ §35).* Relative dependent random choice, Croot–Sisask sampling from `f ≤ ν`,
the sampling variance (for `V = O(1)`) and weight positivity (`ν ∘ ν` has transform `‖ν̂‖² ≥ 0`) port
at the absolute cost (Lean `RelativeStep.lean`). The `(2p, u^{−O(1)})` condition holds in the mid
window (`U²` excess `≤ η²V ≤ u^{−3}V`; e43 margin `22–28×`). Sampling loses no width, and in the
low-energy branch `A` is coarse-flat, so the step is fine-scale (R52). Remaining: (C), Chang–Bogolyubov
at constant old-width shrink for the almost-period set in ν's smooth sampling measure under the
low-energy hypothesis.

*Status (round 35, BJ §36).* In ν's Gaussian sampling measure, Bogolyubov for `F = μ∗μ∗μ̃∗μ̃`
(`μ = 1_Xγ`) gives `2X − 2X ⊇ {‖t‖_old ≤ cλ} ∩ Bohr(Spec_new, c)` at constant `c = 1/K`, dimension-free
in the theta-Bohr norm, with rank `O(η^{−2}u²) ≤ M` for `η ≥ 10^{−8}/u`, whenever the sub-`η` 4-energy
outside `γ`'s ball is `≤ ¼` of the rest (Lean `WeightedSifting.lean`: function-weight sifting, DRC,
weight positivity, sampling error, positivity split). ν's mid window lies inside the ball. e44: KM-type
level sets satisfy the condition (`E_hi′/E_lo ≤ 0.005`). Remaining: (C″), that bound for KM's
almost-period set; its failure is finer-scale structure, paid at constant depth.

*Status (round 36, BJ §38).* Sub-`η` 4-energy of `μ = 1_X γ` is an `L²` fluctuation (Lean `EnergyRefine.lean`).
It splits by new versus old frequencies: new-direction mass is noise or low-rank (paid, e45 excess `≈ 0`),
and old-direction mass at constant depth is paid by §30/§31. A telescoping density potential caps the number
of definite-size levels (`card_filter_mul_log_le`). e45: every test set has `E_rest/E_P ≤ 0.20`, and KM-type
level sets have `≤ 0.011`, with no excess in any of eight annuli. Remaining: (D_fine), old-direction sub-`η`
energy of `X` spread over `ω(1)` dyadic scales finer than ν's.

*Status (round 37, BJ §39).* The cascade is treated as one object (Lean `CascadeCombine.lean`). A sum of
dyadic kernels sees only the average gain (R60); a Riesz product aggregates it, but only at the finest width (R59).
The §31 tilt has exponential spectrum on a lacunary cascade (R62), and a `U²` energy increment does not cap the
number of faint levels (R61). Low-dimensional cascades are paid by shrinking those `r` old directions (cost `r J`).
e46: aligned Riesz cascades have a 3AP excess that grows with `ε`; random phases cancel 3APs and 4-energy; a
3AP-free superlevel subset inherits a large-coefficient cascade (`pk ≈ 0.19`). Remaining: (D_full), a coherent
full-rank faint sub-`η` cascade in the old dual.

*Status (round 38, BJ §40).* Coherence plus 4-energy makes the fine spectrum of `X` a Freiman object (Lean
`CascadeRank.lean`: a non-dissociated set has a `{0, ±1}`-relation; the heaviest `k` parts carry a `(k / n)` share).
By BSG and PFR, (D_full) is a fine approximate Bohr set or GAP of rank `ω(D/J)` in the old dual, and Chang counts
that rank once across scales (e47: 8 rays, not 48 tones). This is the scale-profile form of (D), on the
almost-period set. Almost-period closure, iterated pigeonhole, and GLC do not pay the shrink (R64–R66). e47: an
8-ray faint Riesz cascade exists at `pk ≈ 0.07`; a 3AP-free superlevel subset keeps all eight rays at `pk ≈ 0.10`.
Remaining: the unpaid shrink of those `ω(D/J)` old widths by `2^{−J}`.

*Status (round 39, BJ §41).* Prior-art check of the Bohr-set literature (sources and
links in BJ §41.1). Current best integer bound: Raghavan, Theorem 1.4,
`exp(−Ω((log N)^{1/6}(log log N)^{−1/6})) N`; the abstract's `(log log N)^{−1}` is not
the theorem. Kelley–Meka `1/12` and Bloom–Sisask `1/9` have no `log log` in the exponent.
Removing the `log log` from the `1/6` bound is not in the literature checked.
Raghavan's Proposition 4.2 is a paid radius law, with a residual `poly(d)` over
`O(ℒ(α))` steps. e48: a faint multi-ray (D_full) cascade exists and can be sampled
3AP-free at the noise floor; a hard Bohr set of the same rank and width is empty at
`N = 2^{20}`. A constant-shrink iteration cannot close a depth-`J = ω(1)` increment
inside `LogLogFreeStep` unless the density gain pays for the width; a constant `J` is
not a `log log`. Remaining: a paid radius law for a (D_full) increment, or a Lean
account of Raghavan's residual factor.

*Status (round 40, BJ §43).* A (D_full) increment admits a paid radius law only
conditionally (Lean `DFullPaid.lean`). The literal uniform law requires
`g ≥ λ₀^{1/C₀} 2^{J/C₀}`; the volume form, which matches the §40 cost, requires
`g ≥ λ₀^{1/C₀} 2^{r J/(C₀ D)}`. e49: a faint ripple has `g ≈ 4–7`, which fails the
uniform law at `C₀ = 1` and meets it at `C₀ = 4` for `J ≤ 8`, and pays the volume
law once `D ≳ 10 r`. In the (D_full) regime `r J = ω(D)` a bounded gain cannot
pay any fixed `C₀, λ₀` (`unpaid_volume_of_one_add_lt`). Raghavan's residual is
`ℒ(α)^6 log ℒ(α)` from a `1/poly(d, ℒ)` regularity shrink (proof of Theorem 1.4);
GLC would remove that factor, subject to `FormCoordQ`, and does not pay the
`2^{−J}` old-width shrink. Remaining: a (D_full) increment whose gain grows like
`2^{ω(1)/C₀}` at bounded `C₀`, or a proof that 3AP-freeness caps `r J / D`.

*Status (round 41, BJ §44).* Line-by-line check of the proof of Raghavan Theorem 1.4
(arXiv:2603.27045, including Prop. 4.2 and Appendix A). Every Bohr-radius shrink is in
the table of BJ §44.2. Assuming `FormCoordQ`, GLC / theta-Bohr makes the regularity
*averaging* and the Chang old-width factor constant or paid, and this iteration does
not perform a (D_full) shrink (he bootstraps at `Δ_{1/2}` with `k = O(1)`). The
remaining factor is the Croot–Sisask doubling shrink `1/poly(d)` per step (item 7 / R16),
which again produces `ℒ^6 log ℒ`. Lean `RaghavanVolume.lean` records the radius product
and the two volume shapes. A log-log-free `1/6` assembly would also need Gaussian
divisibility on `ℤ/N` and an ambient-relative almost-periodicity or doubling lemma at
constant shrink (§14.11, §16), which is not known. Remaining: that doubling lemma, or a
paid increment that avoids Thm 4.9; (D_full) remains on the project's other path.

*Status (round 42, BJ §46).* Condition (3) from §44 — an ambient-relative Croot–Sisask or
doubling step at constant shrink — is not obtained by accepting `K = e^{O(d)}`. Theorem 4.9
converts `log(2K) = Θ(d)` into `ℒ(ξ) = O(ℒ² d)`, and Chang then adds that many frequencies
(`cs_xi_log_le_of_logK`, `rank_chain_geom_le`, `one_add_mul_sq_pow_le`): after `O(ℒ)` steps
the rank is `exp(O(ℒ log ℒ))`, which is worse than the `1/poly(d)` radius shrink it was meant
to replace. This is the same obstruction as R16 (tight for the ambient Gaussian). Bloom–Sisask,
Schoen–Sisask, Sanders regular pairs, and Gaussian covariance-sum do not supply
`ξ ≥ exp(−O(poly(ℒ)))` at constant shrink. Named conditions unchanged: `FormCoordQ`, Gaussian
divisibility on `ℤ/N`, and that strong form of (3), which is not known. Remaining: condition
(3) in that form, or a paid increment that avoids Thm 4.9; (D_full) remains on the other path.

*Status (round 43, BJ §47).* Twelve angles on condition (3) = R16, not among R1–R66 (R67–R76).
The best accounting is anisotropic / product doubling (or a low-rank `L^p`-to-GLC increment):
if the cost were confined to `r = O(poly ℒ)` directions other than the old frequencies, Lean
`volume_exp_le_of_spectral_rank` would give a log-log-free `1/5`. The exact remaining gap is
that those old frequencies are essential for a set dense in a rank-`d` ambient, so the effective
dimension is `d`. Re-widening and shrink-once fail because a constant dilate costs `C^d`
independently of the current radius (`pow_dilate_ratio_independent`). Named conditions
unchanged. Remaining: condition (3) with `ξ ≥ exp(−O(poly ℒ))` at constant old-width shrink,
or a paid increment that avoids Thm 4.9 when energy is spread on the old dual; (D_full)
remains on the other path.

*Status (round 44, BJ §49).* The conversion of Kelley–Meka `L^p` unbalancing to a GLC increment,
bypassing Theorem 4.9, is not obtained when the energy is spread on the old dual: a `p`-fold
power, a level set, a sifted cross-correlation, and spectral boosting all have spectrum in
`span(Spec(h))`. The `𝔽_q^n` proof still uses global Croot–Sisask; what does not transfer to
theta-Bohr is additive closure of the ambient (`V+V=V`). Lean: a bounded-radius rank-`O(ℒ^5)`
iteration would be a log-log-free `1/5` (`volume_exp_le_of_bounded_radius`), and a further
constant old-width shrink a log-log-free `1/6`; neither is available in this case. Remaining:
condition (3), or a new-frequency increment from an old-span `L^p` bump; (D_full) remains on
the other path.

*Status (round 45, BJ §50).* In the old-span case — a Kelley–Meka `L^p` bump with spectrum in
the span of the current frequencies — a density increment at bounded or constant-shrunk old
radius, or a new frequency, is not obtained when the energy is isotropic and fine-scale.
Spectrum in `Λ` itself is almost constant on a narrow `B_ρ`; the surviving case uses high
harmonics (a finer old-width constraint). Ellipsoid reshaping cheapens only the anisotropic
or low-rank subcase (volume ratio `1` if the product of widths is preserved). A coarser
same-rank box inherits density at most `α`. An isotropic shrink of scale `poly(d)` costs
`exp(O(ℒ^5 log ℒ))`; a constant factor would be a log-log-free `1/6`, and is not obtained.
Remaining: condition (3), or a constant-factor shrink (or a new frequency) from isotropic
fine-scale old-span energy; (D_full) remains on the other path.

*Review (2026-12-03, `docs/PATHS_FORWARD.md`).* All of R1–R90 share one cause, rank–scale doubling
(`|A+δB| ≥ (1+δ)^d|A|`, so sumset-form Croot–Sisask with `log K = O(ℒ²)` forces `δ ≲ ℒ²/d`), and
five shared assumptions A1–A5. Saving one `log ℒ` in the shrink, in the births per step
(`volume_exp_le_of_log_radius_small_rank`), or in the number of paying steps suffices; amortising
over steps alone does not (`sum_rank_log_ge_of_shrink`). A localisation budget
(`box_rank_log_le_of_moment`) shows a box-like Kelley–Meka superlevel set is low-rank and gives a
direct increment at log-volume `O(ℒ²)`, so item 7 is needed only for spread superlevel sets. Ten
ranked paths are listed there; the top pick is the superlevel-shape dichotomy (box / periodic dust /
aperiodic dust).

*Status (Path 1, BJ §51).* The superlevel-shape split is stated with a paid curve
`κ(ω) ≤ d(C₁ + C₀ log σ)`. In the *box case* a window `ω` with `⟨h, ω⟩ ≥ σ` under the curve
gives a density increment `σα` on a translate by averaging alone, with no Thm 4.9, no
Lemma 4.10 and no item 7 (Lean `box_case_increment`, `exists_translate_density_ge_of_mean`,
`mean_ge_of_inner`; `SuperlevelBox.lean`). Under conditions 1–2 a box step costs `O(d)`
(paper). Slabs, one-direction combs, fine random blob unions and Behrend shells are box or
paid (examples). The *dust case* is characterised by (D1) `ν(E) ≥ α^p/2`, (D2) porosity at
constant-shrink scale, (D3) flat cheap smoothings, and (D4) high-pass mass
`≥ (αε/4)^p/2` on `E` (Lean `superlevel_weight_ge`, `highpass_moment_ge`). Remaining:
condition (3) on porous superlevel sets, attacked next by Paths 2 (periodic dust) and 4
(aperiodic dust).

*Status (Path 2, BJ §52).* Harmonic combs are priced as births: a comb on `|J|` fine harmonics at
constant width costs `κ(ν) + |J|log(1/c)` (Lean `exp_tail_le`, `comb_mass_le`). By spectral
positivity it averages `h` to at least `(β₀ + 2γ_cΣ_J c_ξ)/(1+E_J)` (Lean skeleton
`comb_numerator_ge`, `comb_ratio_ge`). A product bump in all `d` directions needs only
`O(√(pd)) = O(ℒ³)` harmonics (Lean `exists_comb_births`), so it is box case. Dust splits into
periodic (handled) and aperiodic: (AP1) spread dissociated spectrum of size `≫ ℒ⁷`, or (AP2)
structured fine spectrum. Aperiodic dust is left to Path 4. Open: baseline (B0) and `E_J` for
dependent directions.

*Status (Path 3, BJ §53).* Plumbing round. (1) The comb error `E_J` for dependent old directions
is `E = (ψ(0)−1) + D_t/gT(t,0)`; under a long-relation hypothesis the birth defect satisfies
`D_t ≤ θ(tw)e^{-(t−s)T²}gT(s,0)` (Lean `gT_le_of_long`, `birthDefect_le_of_long`,
`gSmooth_append_of_long`). (2) Baseline (B0) is reduced to a named regularity fact (REG_ν): the
density of `A` on the core `b·(b∗ν)` is at least `1−2^{-9}` times its density on `b` (Lean
Cauchy–Schwarz and positivity bounds in `BaselineCS`). For Bohr-set ambients REG holds at radius
`≲ α/d`; for theta ambients the outward-bias branch is open (the inward branch is a paid
increment). (3) `FormCoordQ` for births: `ratio` and `size` (`K = birthCollK`) are in Lean
(`birthQ`, `glc_form_sized_births`). The fixed-ε `smooth` field is false for births
(`append_not_smooth_of_tight`), so the remaining fields are (F1) a slack ladder and (F2) the
short-relation branch. (4) Rank-one Gaussian divisibility on `ℤ/N` is in Lean (`ThetaDivisible`,
`offdiag_le`); higher rank is stated on paper.

*Status (Path 4, BJ §54).* In the dust case the fine (high-pass) part is not count-neutral: it
carries the whole 3AP deficit. With `2k = 2⌈ℒ⌉`, the coarse part `h∗ω₀` has
`‖h∗ω₀ − 1‖_{2k} ≤ 3^{1/(2k)}ε/4` (Lean `coarse_even_moment_le`, odd-moment positivity), so
`‖h_f‖_{2k} ≥ 0.289` (deficit transfer, paper in the group model). R45 becomes an exact identity
(Lean `three_count_one_add`). (AP1): Chang's profile `a_(j) ≤ C_Chℒ/j` plus Rudin puts `ℓ¹ ≥ 0.094`
on the top `O(ℒ³)` characters for any spectrum size, so dissociated dust is periodic; no `ℒ⁷`
threshold (paper, group model; Lean level count `tail_sq_le`). (AP2a), spectrum at levels
`≥ C_Chℒ^{-3}`: a Chang-span / GAP comb at cost `½|Λ|log s + O(|Λ|)`, total `o(ℒ⁶)`, conditional
on a Theorem Q quotient at scale `√s`. Remaining gap (AP2b): fine `L^{2k}` mass `≥ 0.099` on
Fourier coefficients below `C_Chℒ^{-3}` with high additive energy; relative (theta) versions
are also unchecked.

*Status (Path 5, BJ §55).* A step with gain `σ ≥ ℒ^{c′}` (any `c′ > 0`, equivalently `d^κ`) pays
its item-7 shrink (Lean `log_le_of_gain`), and there are at most `ℒ/(c′ log ℒ)` such steps (Lean
`card_big_mul_log_le`). The potential `Σ log σ ≤ ℒ` does not bound the small-gain steps (Lean
`small_steps_exist`). The moment ladder at `3p` (Lean `high_level_moment_le`, `ladder_tail_le`)
splits each step: if `‖h‖_{3p} ≥ ℒ^{c′}`, sifting at moment `3p` gives a paid big jump (paper);
otherwise the bump lives at heights `< ℒ^{2c′}`. No argument found that (AP2b) forces a big
jump; a blob-field model shows its spectral description is compatible with bounded height
(heuristic). Remaining gap (BH): bounded-height (AP2b) dust steps must satisfy
`Σ_U log(d_j/c) = O(ℒ)`, e.g. number `O(ℒ/log ℒ)`, or get a paid window.

*Status (Path 6, BJ §56).* The 3AP count is an edge sum over `(γ, 2γ)`: it forces pair
correlation, not `×2` chains or ladders. In (BH) the non-(AP2a) fine count gives
`Σ_{S_<} ĥ_f(γ)|μ̂(2γ)| ≥ 0.164` (paper). Pairs whose double is in the large spectrum are
spanned by a dissociated set of size `≤ ℒ⁴` (Lean `half_ladder_chang`) and paid by a comb,
conditional on (Q_s) as in (AP2a) (paper). Ladders would be cheap (Lean `signed_binary_eq_zero`:
`O(1)` per rung), and KM's energy is dilation-blind (Lean `sum_selfRep_pow_map`). Numerics (e50):
greedy 3AP-free sets show no `×2` ladders, and their deficit is spread over `≈ 2|A|` doubly-small
pairs. Remaining gap (BH′): deficit `≥ 0.082` on pairs with `ĥ_f(γ), ĥ(2γ) < C_Chℒ^{-3}`.

*Status (Path 7, BJ §57).* Sandbox TG-0 / TG-d (prime `N`, optional rank-`d` theta window)
with (Def), size (S) `log(Nα²) ≥ ℒ^K`, bounded height (BH) and the paid cases excluded. (S) and
(BH) are necessary: sparse random 3AP-free sets and their periodic lifts realise (BH′) with
`D ≈ 0.8` on weak-weak pairs, failing (S) and (BH) respectively (e51). Under the model:
* dissociated or ladder carriers give `W ≤ 4√2·r·ℒ^{-1/2}` (Lean `chang_l2`,
  `dissociated_weak_mass_le`);
* carriers inside a Bohr dual of complexity `≲ ℒ log ℒ` are excluded by (BH) (Lean core
  `mean_pow_le` + paper);
* Riesz/product constructions give `D ≤ 8ℒ^{-2}` (paper; e51 matches `2Ka²b`).

The §56.6 greedy data are sparse random type. Remaining gap: weak-weak carriers that are neither
few-dissociated nor in a low-complexity Bohr dual (complexity between `ℒ log ℒ` and `ℒ⁵`); no
example and no exclusion.

*Status (Path 8, BJ §58).* In Raghavan's step as written, births stay `O(ℒ⁴)`:
* Chang is sharp at threshold `1/2` (Green). The recorded improvements (Shkredov, Bloom 2016,
  arXiv:2605.07916) save only at small threshold or in combination length.
* An accounting model gives total rank `≍ ℒ⁵ max(t^{-2}, t²e^{5t})` for `p = ℒ/t`, so `p ≍ ℒ` is
  optimal.

Lean `volume_exp_le_of_mixed_births`: only small-gain steps need `ℒ⁴/(1+log(ℒ+1))` births, since
the `≤ ℒ/(c′ log ℒ)` big jumps may keep `ℒ⁴`. In the group-model spectral route, raising the
Chang level to `2ℒ^{-3}(1+log(ℒ+1))` puts (AP2a) and the half-ladder case within budget (Lean
`births_le_of_raised_level`). A (BH′) carrier of `{0,±1}`-dimension `≤ ℒ⁴` gives a spectral-window
big jump (Lean `cos_combo_ge`, `sum_mul_ge_of_window` + paper). Remaining gap (BH″): weak carriers
of dimension `> ℒ⁴` with no low-dimensional sub-carrier of constant mass, plus the relative
versions.

*Status (Path 9, BJ §59).* Measured (non-Bohr) ambients make the step cheap for every `A`: a
superlevel set costs `O(ℒ²)` and gives a `(1+ε/2)` increment on a translate (Lean §51). Continuing
is the obstacle:
* one-scale counts have order-one linear terms (e52), and a cost-only 3AP baseline is ruled out
  by Behrend;
* the two-scale companion (almost-periods `T` of the ambient `E`) costs `log(N/|T|) ≥ dim_η(E)/8`
  in every ambient (Lean core `chang_renyi`, `sum_shift_parseval`, `re_sum_eq`, Markov);
* relative to a spread ambient it costs `(d/2)log d` per step (§16 `overlap_le_of_shift` + paper),
  which reproduces `ℒ⁶ log ℒ`.

Full capture of a (BH″) carrier costs `≥ δ²ℒ⁴/2` in any ambient (Rényi-2 Chang, Lean). Partial
capture is not excluded (`≳ εℒ^{2.5}`, below budget). For 3AP-poor sets the superlevel sets have no
almost-periods at all (e52). Remaining gap: (MA1) forgetting ambients, (MA2) a dimension-free
bound on one-scale linear-term increments, or (MA3) non-translational almost-periodicity. (BH″)
is unchanged for the Bohr route.

*Status (Path 10, BJ §60; end of the ten-path campaign).* The best `log log`-free exponent from
what is known is every `θ < 1/6`: an immediate corollary of the Raghavan-shape bound, now in Lean
(`kelley_meka_explicit_lt_sixth`, `ExponentTradeoff.lean`). `log log`-free `1/7` was already in
Lean (`kelley_meka_explicit_7`), and `5/41 < 1/7`. Only `1/6` itself remains, and it is
conditional:
* in Lean via `LogLogFreePaidStep`;
* on paper via (BH″) plus the relative versions (F6), the deficit transfer (F5) and the §51 box
  conditions; or, on the measured route, (MA1)–(MA3).

Gauge interpolation (Lean `volume_exp_le_of_partial_saving`): a births saving `(log ℒ)^γ` on the
small steps gives `ℒ⁶(log ℒ)^{1−γ}`, i.e. a gauge `(log log N)^{−(1−γ)/6}`. No such saving is
proved. Missing for an end-to-end `log log`-free `1/6`: F1 (BH″, open mathematics), then F2–F7
(Lean engineering or paper-to-Lean), listed in BJ §60.5.

*Status (round 1, BJ §61).* (BH″) is reduced to **(BH‴)**.
* Greedy use of Bloom's weighted large-spectrum theorem (2016, Thm 4.1) shows that, absent a
  paid `D₁`-dimensional window, weak-weak deficit can only live at `ĥ(γ) < t₀ ≈ 2³⁰ℒ⁻⁶log²ℒ`.
  This squares the old threshold `ℒ⁻³log ℒ`.
* It needs carrier mass `≳ ℒ³/log ℒ`.
* Lean core: `CapSet/LargeSpectrumGreedy.lean`. Still open: (BH‴) and F6.

*Status (round 2, BJ §62).*
* Lean now accepts paid steps of any constant gain (`LogLogFreePaidStepGain q`, constant `B·q⁶`).
* (BH‴) is reduced to one scalar: faint `ℓ³` mass `Σ_{0<ĥ<t₀}|μ̂|³ ≥ 0.044` under (NW_κ).
* Bloom–Sisask's non-smoothing machinery works at Roth scale and does not apply here.

*Status (round 3, BJ §63).*
* Bohr-rank windows: paid from the gain iff `8Xλ₀ ≤ (1+m/2)^{C₀}` (Lean). Short windows are
  in-chain; the long windows that Chang/Bloom give are not.
* §61 small steps therefore also need F3 (the partial-saving iteration).
* `ℓ³`-Chang in Lean. Behrend is excluded (sketch). (BH‴) is unchanged.

*Status (round 4, BJ §64).*
* F3 ledger in Lean (`KelleyMeka/Ledger.lean`). `LedgerSupply K ⇒` log-log-free `1/6` with
  `B = K + 4`. Long windows cost `O(u⁵)` there.
* Remaining: instantiate `LedgerSupply` on anisotropic Bohr sets; (BH‴); F5, F6.
* Phases give an exact `𝔽₃ⁿ` sign rule and rule out Riesz-product faint carriers. (BH‴) is
  unchanged.

*Status (round 5, BJ §65).*
* Width-vector Bohr geometry in Lean (volume lemma, doubling, shrink cost, regular scale).
* `WidthKMStep ⟹ LedgerRateSupply K ⟹` log-log-free `1/6` (Lean, explicit `K`).
* `WidthKMStep` = KM step on width-vector Bohr sets (paper) + paid shrink ((BH‴), F5, F6).
* F₃ sign rule in Lean. ℤ/N lift: (BH‴) ⇐ positive dependence (PD_d) of light-arc events plus
  the level condition (LV) (deficit at levels `≳ ℒ⁻⁴`). Both are open.

*Status (round 6, BJ §66).*
* Lean: `KMStepPoly` (poly shrink) `∧ PaidUpgrade` ((BH‴) excluded + F5 + F6, step form) `⟹
  WidthKMStep ⟹` log-log-free `1/6`. (a) alone gives a rate `∝ log(1/θ_KM)`, the `log log`.
* (PD_d) fails in microcanonical φ-shells with deficit directions (box gain `≤ e^{s²/2}`, Lean).
  (LV) is not forced. Next target: a niveau-set (measured-ambient) step for (BH‴).

*Status (round 7, BJ §67).*
* Threshold-set geometry in Lean. `ThresholdPairs ⟹ WidthKMStep ⟹` log-log-free `1/6`.
* One-boundary L² almost-periods have `d`-free width (Lean identity). The `log log` re-enters
  through the old Bohr cube's `|Γ|` walls (Bohr-state ledger), or through the depth `log(κ/ε)`
  (threshold-state ledger, under (CV_T); non-accumulating, and unavoidable by Gaussian
  isoperimetry).

*Status (round 8, BJ §68).*
* `ThresholdPairs ⟺` a paid translate increment (Lean). `EnergyStepAt ⟹ WidthStepAt` (Lean).
* The gap is exactly constant-width non-uniformity of 3AP-free sets, with `≤ O(u⁴)` new
  directions.
* Behrend-type sets satisfy it. Almost-periodicity routes lose `1/d` (L∞) or `1/√d` (L²).
* The axiom audit is hardened (error lines, zero count, floor 1151).

*Status (round 9, BJ §69).*
* Lean: the localised energy criterion is equivalent to the paid step. Small-sumset and
  averaged (random-`P`) criteria imply it.
* *Correction:* the global energy criterion has boundary baseline `(1 − θ/3)^d` and is the wrong
  target at large rank.
* The gap is the constant-width form of Kelley–Meka Q6.2 (Bloom–Sisask answer Q6.2 at width
  `≍ 1/d`).
* Twelve non-almost-periodicity angles each meet the Bohr boundary. Floor 1163.

*Status (round 10, BJ §70).*
* The `log log` is Raghavan's per-step radius factor `(c/2dℒ)^{O(log σ)}`, which comes from
  four subgroup substitutes. The three old-direction ones are regularity nestings.
* Lean: the weighted (smoothed-Bohr) paid step is equivalent to the paid step and bridges
  to the `1/6` bound.
* Smooth ambients: Gaussians reach `d^{−1/4}`. Scale mixtures are `d`-free in TV but non-flat
  (`Var log ν ≈ (dσ)²`).
* Still missing: an ambient that is flat, constant-width regular and translate-stable, or
  covariant almost periodicity. Floor 1173.

*Status (round 11, BJ §71).*
* Lean: the moved-centre kernel paid step is equivalent to the paid step and bridges to the
  `1/6` bound. Covariant AP would feed the ledger with no loss.
* In Raghavan's chain the ambient is charged by Thm 4.9's set doubling (`log K ≈ c²d/2`), not
  by Hölder. Mehler moves give the same cost (Jacobian / mutual information).
* Wide mixtures fix the counting. Log-concave ambients are provably stuck at `d^{−1/4}`.
* Still missing: a covariant Thm 4.9 with cost `o(c²d)`. Floor 1182.

*Status (round 12, BJ §72).*
* Lean barrier: box sumsets give `K ≥ (1+c)^d`, so any doubling-paid step (Croot–Sisask
  container, Bogolyubov–Ruzsa) costs `≥ d log(1+c)`.
* Sifting, Hölder and spectral positivity are `d`-free. The corners proof (JLLOS) still pays
  `d³` when it structures.
* Still missing: a measure-relative structuring lemma feeding `KernelPaidTranslateAt`.
  Floor 1188.

*Status (round 13, BJ §73).*
* Entropic doubling is `≥ (d/2)log(1+c²)` (EPI) and additive over coordinates (Lean). It is
  extensive even for scale mixtures, so it cannot replace set doubling as a `d`-free currency.
* Doubling = drift − KL (Lean): regularity is the `d`-free KL part.
* Still missing: a KL-relative structuring lemma feeding `KernelPaidTranslateAt`. Floor 1194.

*Status (round 14, BJ §74).*
* Lean: an abstract dense model over any weight (`⌈1/ε²⌉` distinguishers, `d`-free). The paid
  step may use centre-dependent frequencies (`LocalFreqPaidTranslateAt ⟺ KernelPaidTranslateAt`).
* Transference needs `ν` pseudorandom (false by design), or density-weighted linear forms
  (`e^{Θ(d)}`), or fixed-shift stability (`TV → 1`).
* Additive advantages give `α^{−O(1)}` frequencies. Still missing: a multiplicative-advantage
  local distinguisher counted with a moved-centre triple measure. Floor 1202.

*Status (round 15, BJ §75).*
* Lean: Markov selection of deficit centres (factor 2) and a bridge from a moved-centre
  deficit plus per-centre increments to `LocalFreqPaidTranslateAt`.
* Local flatness (KL `≈ θ²`) and average control are `d`-free. A single window fails
  convolution regularity; a mixture window spreads centres along `ŷ` by `≈ 2θσ_w√d` widths.
* Still missing: a local Kelley–Meka structuring lemma with no in-window doubling.
  Floor 1206.

*Status (round 16, BJ §76).* Per centre, flatness, regularity, average-form Chang (both factors of d removed) and the ℓ²→ℓ∞ increment are all d-free on 2-D axial-mixture windows. Tangential-Gaussian hybrids fail regularity. The log log factor now rests on a single step: the almost-periodicity (dense T) step, whose shared-shift sampling pays ≈ (d/2)log(1 + kc²) for any window shape.

*Status (round 17, BJ §77).* Removing the log log needs old-direction radius loss O(1) per step: Raghavan's (c/2dℒ)^{O(log σ)} gives ρ_J = e^{−O(ℒ log ℒ)}. Two lemmas would suffice per centre: (G1) convolution-form almost periods without per-shift pigeonholing (per-shift forms are barred by Chapman–Robbins; convolution forms are d-free on axial mixtures), and (G2) entropy-to-Bohr conversion with O(1) old-width loss (currently 1/√k on Gaussian windows, a correction to the round-16 note).

*Status (round 18, BJ §78).* (G1) is equivalent (Lean, uniform in S) to TV-smoothing of μ_{A₁}∘μ_{A₂} by a structured τ. Every known route pays either the counting Bessel constant K ≥ 2^{d/2} or a per-shift cost. The missing ingredient behind both (G1) and (G2) is a spectral system adapted to the window with a frame constant free of d, plus a Chang bound for it.

*Round 19 (BJ §79).* No change to the log log status.
- **What failed:** window-adapted tight frames exist with no dependence on d (Lean), but L²-type certification cannot see the d-free TV smoothness of scale-mixture windows. That is a Heisenberg-type barrier.
- **What survives:** measure-level modulated windows are d-free approximate eigenvectors in TV (Lean `tv_modulated_le`).
- **New prior art:** Hosseini–Kelley–Lovett (arXiv:2612.03344) give TV almost periods in global groups, so the gap is the local version.

*Round 20 (BJ §80).* Local HKL as written reproduces the log log.
- The common-shift orbit pigeonhole loses ≈ c·d_j in Chang rank per step.
- Keeping the rank growth at (1 + 1/ℒ) forces r ≲ (ℒM²)^{−1/4}, a per-step radius loss polynomial in ℒ.
- Over J = O(ℒ) steps that is exp(−O(ℒ log ℒ)).

*Round 21 (BJ §81).* Per-shift barrier (Lean). Per-shift certificates confine the shifts to relative radius √(8λ′/d).
- With d up to O(ℒ⁵) and λ = O(ℒ/ε), that is a per-step radius loss polynomial in ℒ, i.e. the log log.
- Avoiding it needs either total rank O(ℒ/ε) or a convolution-form certificate.

*Round 22 (BJ §82).* TV-form convolution certificates reproduce the log log.
- Higher cumulants of tilted (Lee-type) densities survive any Gaussian-shaped blur, forcing r² ≲ ε/√K.
- With K = O(ℒ²) that is a per-step radius loss polynomial in ℒ. The pairing form (G1-rel) avoids this on all examples.

*Round 23 (BJ §83).* The two-sided relative oscillation is ≈ r√(2K): demanding it ≤ η gives r ≲ η/ℒ, the log log again.
- The one-sided loss at the KM threshold is d-flat at constant r on semigroup-mixture windows (numerics), so a log-log-free route needs (G0) plus (G1-one-sided).
- Radial (mixing-variable) structure costs only exp(−O(ℒ)) in radius via 1-D increments (paper).

*Round 24 (BJ §84).* Convolution windows remove the d-cost of the window exactly (Lean), and the Mehler kernel keeps the radial variable.
- What remains is degree: a degree-k component dilutes like (1 − b)^k, so constant radius needs bounded effective degree; degree ≈ ℒ would force b ≈ 1/ℒ, the log log again.

*Round 25 (BJ §85).* The weighted-input ledger's combinatorics are in Lean (`WeightedLedger.lean`); weighted
inputs cost nothing over boxes. The log log factor would go if the Mehler parameter b per step can be held
≥ ℒ^{−o(1)}; numerics in a degree-k toy model show constant b suffices with no d-drift, but only for
ℒ ≤ 4.6. A heuristic degree budget (threshold height ≤ √(2ℒ)) gives b ~ 1/log ℒ, i.e. log log log in place of
log log. Neither is proved.

*Round 26 (BJ §86).* In the exact d → ∞ toy model the tolerable Mehler parameter is b ≍ δ/log ℒ, so the
Mehler route cannot remove log log completely. Feeding lam ≍ (log ℒ)^{−O(1)} into the B formula would
replace log log N with log log log N. That is conditional on (G1-deg″) for general A, a paid lemma for
linear components, and a `LogLogFreePaidStep` variant with ℒ-dependent lam. It is not claimed, and no such
3AP bound was found in a prior-art search. The level-k inequality alone yields b ~ 1/ℒ at best, which
reproduces Raghavan's log log.

*Round 27 (BJ §87).* The bookkeeping half of the log log log route is now in Lean.
`rothNumberNat_le_of_widthLogKMStep` (width ledger) and `rothNumberNat_le_of_logLogLogPaidStep` (paid
step) turn a step with λ ≥ c/(1 + log(ℓ+1)) into r₃(N) ≤ 12N·exp(−log 2·(log N/B_N)^{1/6}) with
B_N ≍ log log log N. Both are conditional on that step, exactly as the 1/6 bridge is conditional on its
step. The step needs (D), (Jmp), (Asym), (G0-in″) and the Bohr slab placement (BJ §87); none is proved. In
particular, the box-to-window transfer with a full-rank narrow factor costs λ ≈ u^{−8} and would bring back
log log. No improvement is claimed.

*Round 28 (BJ §88).* Partial Mehler kernels (`PartialWindow.lean`) make the carry-over cost nothing
in old widths, and freezing old directions is harmless for the loss. The real obstruction is
factor splitting. Every step consumes its Mehler factor, and a rank-d box splits at ratio s only with
TV loss 1 − (1 − s/4)^d, which is Bourgain regularity and brings back log log. Theta windows avoid this
up to wrap-around (F3, open). (D) is still open, and rearrangement cannot prove it because it goes the
wrong way. Prior art: Kıral's Zenodo preprint (2026-11-29) claimed the log log removal via rank
reduction and was retracted on 2026-12-02. No improvement is claimed.

*Round 29 (BJ §89).* The theta-window ledger (`ThetaWindow.lean`) removes every per-step regularity
loss except the one in the Mehler almost-periodicity step. That step still needs b ≍ δ/log ℒ, so even
granting (D), a local Chang lemma relative to Θ and the lattice anisotropic split, the shape is
log log log, not log-log-free. Two-step Hamilton bounds the Dirichlet energy only by C·b·ℒ. The Kıral
record is retracted, and its indexed text discloses an AI-generated proof not verified by the named author.
No improvement is claimed.

*Exponent bookkeeping* (BJ §24, read off the Lean statements). `LogLogFreePaidStep` needs:
* `M ≤ 10¹⁶u⁴` new frequencies per step;
* total rank `D = (2000u + 1)M`;
* `J ≤ 72002D`;
* gain `≥ 1 + 1/2000`.

With `M ≤ 10¹⁶u^a` the exponent is `1/(a + 2)`. Each of (O1)–(O3) therefore gives the `1/6`
statement when its step uses `M = O(u⁴)` frequencies, and a weaker `log log`-free exponent
`1/(a+2)` for `poly(u)` frequencies of degree `a`.

*Also open in the `𝔽_pⁿ` track* (superseded for the integer goal by route (a), kept for
reference): gap 1, the common or constrained Kelley–Meka step at Kelley–Meka strength for
3AP-rich heavy families (BJ §11.3, §13.3).

*Round 30 (BJ §90).* The §86 toy sets {T_k ≥ c} are 3AP-rich at the scales where they force
b ≍ δ/log ℒ (surplus ≈ e^{4ℒ2^{−k/2}}; P₁₂₃/α ≈ 0.5–0.8 at Mehler-scale steps), and they violate the
3AP-free pair constraint (`ThreeAP.lean`). Crossing with a Behrend set in ℤ/q, however, gives 3AP-poor sets
with the same Mehler loss and ℒ·(1 + o(1)). So 3AP-poorness alone does not revive constant b, and the
log log log shape stands. No improvement is claimed.

*Round 31 (BJ §91).* Scheduling the R factor first defeats round 30's transplant. The fibre step costs
log q ≍ √ℒ for a gain of log(1/β), and what remains is 3AP-rich, so the toy loss is never incurred (X13).
Every structured 3AP-poor family tried is resolved by a paid fibre or new-frequency step. The open
statement is (Sched): a 3AP-poor set either has KM L^p mass on spectrum outside the window, or admits
constant-b almost periodicity. With §89 that would remove the log log, but it is unproved. The curved
Gaussian-shell "virtual product" is the remaining candidate counterexample. No improvement is claimed.

*Round 32 (BJ §92).* The shell candidate and its variants (multiple shells, mixed chaos orders, a Behrend
set in the radius) are not counterexamples to (Sched). They are 3AP-rich unless their feature width w
satisfies log(1/w) ≍ ℒ, and then one zoom step (`exists_point_increment`) makes everything dense at
≈ (d/2)log(1/w) ≤ d × gain. What remains is (Sched-soft): soft spread degree-k structure on a generic
3AP-poor background, where both zooming and almost periodicity cost log k = log log ℒ per step. If that
configuration is realisable, log log log is the expected answer for the Mehler route. It has not been
constructed. No improvement is claimed.

*Round 33 (BJ §93).* In the d → ∞ model a soft degree-k modulation (k ≈ log₂ℒ, constant amplitude c)
survives sifting and carries a constant share of the KM L^p mass; constant-b almost periodicity loses ∝ k,
and a zoom removes one layer at cost (d/2)log k. A single layer is harmless. Only a cascade regenerating at
scale ratio 1/√k on a generic co-spread 3AP-poor background would cost log k per step (log log log). That
background has not been constructed or excluded. Lean adds the Rudin-type order-2m count. No improvement is
claimed.

*Round 34 (BJ §94).* The regenerating soft cascade is self-consistent in the d → ∞ model and beats a
scheduler that sifts the raw μ_A∘μ_A, which is where §93's log log log shape came from. But the cascade
carries no 3AP deficit: it is 3AP-neutral, and `ap3w_avg` shows that independent layers are invisible to the
count. Smoothing 1_A by a constant-scale window before sifting suppresses its footprint, keeps the
background's deficit, and transfers increments back exactly (`smooth_transfer`). So in the model the cascade
is not an obstruction. The open statement is (Smooth-sift) in ℤ/N: a fine-scale deficit must survive
constant-scale smoothing or pay a step. No improvement is claimed.

*Round 35 (BJ §95).* (Smooth-sift) as stated in §94 is false: smoothing by the current window can remove
the whole deficit (rank 0; Behrend sets in ℤ/N keep no deficit at any tested scale). In its corrected form it
splits into two statements:
* (CS-Θ, L¹): low-moment Croot–Sisask relative to theta windows with a constant old-direction shrink. This
  is a form of the original log log question.
* (Energy): the sifted function's energy at scale t/2 is bounded unless a paid step exists.
The second half now rests on a rigorous, dimension-free PD error bound (`pd_error_le`) and symmetric
functional sifting (`drc_moment`). No improvement is claimed.

*Round 36 (BJ §96).* (Energy) is no longer part of the gap. The sifting identity (Lean) makes the averaged
sifted energy a tilted moment of g∘g. For smoothed functions the flat lemma (Lean) turns any 3AP deficit
into a density increment directly. What remains is (Fine-Θ): deficits that live below the smoothing scale.
Through Croot–Sisask these meet three rank-dependent lines (regularity, iteration, local Chang). Theta
exactness handles only part of the iteration line. An exponential scale mixture of theta windows gives
a dimension-free one-sided regularity *dichotomy*, not yet a paid step. No improvement is claimed.

*Round 37 (BJ §97).* In a single frame, the first rank-dependent line (regularity) closes in the Gaussian
model. The fix is to choose the mixture's starting scale by maximising density times a mild scale bonus
(Lean: `max_scale_marginal`), which makes the marginal comparison dimension-free and the zoom paid. The
audit of Sanders' local Chang shows that its d² is two more uses of the same regularity. One becomes
dimension-free in averaged form via the theta semigroup (Lean: `semigroup_annihilate`). The other is the
same marginal comparison. What remains for ℤ/N is (L1-frame), (Int-Θ), (L2-high) and F3. No improvement
is claimed.

*Round 38 (BJ §98).* (L1-frame) closes in the Gaussian model. All directions share one scale parameter, the
almost-period window is taken as a mixture so the increment lands on a mixture, and the density potential
then telescopes with one selection loss per step (Lean: `net_gain`, `step_telescope`, `mix_annihilate`). In ℤ/N,
(Int-Θ) is exactly a lattice-aliasing statement: by Poisson summation the averaged character under an
intersection equals the frame value plus aliasing (Lean: `alias_ratio`). What remains is (F3-lattice), a
scale-gap lemma for fine deficits, and the Croot–Sisask constant. No improvement is claimed.

*Round 39 (BJ §99).* In this framework, the remaining log log is now a single question: how many octaves below
the selected scale a fine 3AP deficit can live. If it is O(1), every cost is constant. If it is ≍ ℒ, the
paid-step exponent must grow like log ℒ (N2). Aliasing in ℤ/N splits cleanly: averaged annihilation needs only
the measurable mass excess of the window (Lean: `coset_lower`), and Banaszczyk / Micciancio–Regev give
smoothing at a √D threshold that costs one constant per direction, not one per step. Short relations among
frequencies are still to be priced. No improvement is claimed.

*Round 40 (BJ §100).* Averaged annihilation under theta windows in ℤ/N needs no aliasing control at all:
pairing y with −y gives ρ(c+L) ≥ ρ(c)ρ(L) (Lean: `coset_ge`, `coset_ratio_ge`). The octave depth J of a fine
deficit below the selected scale turns out to be the wrong measure. A periodic lift of a 3AP-poor set in ℤ/m has J
across the whole range, but a single frequency captures it. The log log question becomes (Scale-gap′): bound the
Croot–Sisask moment by an invariant measured after the frequency step. Jensen (Lean: `sum_log_le`,
`mul_log_div_le`) then makes the total O(ℒ) per direction *if* the residual depths are charged to consumed scale.
No improvement is claimed.

*Round 41 (BJ §101).* On ℤ/N, the theta semigroup holds pointwise up to the unshifted alias at the harmonic
scale sb/(s+b) (Lean: `semi_ratio`). Maximal-scale selection needs the lower side, which fails without
smoothing. Compound-Poisson windows built from one base window are an exact semigroup and annihilate as well as
the Gaussian model (Lean: `poisson_annihilate`). That moves the aliasing condition to a single base scale. In
every tested construction, absorbing at most four frequencies in two rounds brought the deficit depth back to
O(1). Bounding the number of such rounds without density increments is open: energy alone gives only
`e^{O(ℒ)}`. No improvement is claimed.

*Round 42 (BJ §102).* Windows built as convolution powers of one base window are an exact semigroup on ℤ/N.
They have no atom, annihilate as well as the Gaussian model, and match theta-window volume once the base alias
is ≤ 1/(number of steps). That condition costs O(d·log log ℒ) of log-volume once, which is lower order (Lean:
`pow_annihilate`, `pow_core_le`). On (Absorb-O(1)): the hidden deficit does not decay monotonically. In all five
test constructions, however, one Chang-sized absorption round brought the depth to O(1), and that round came with
a density increment at a fixed effective exponent C₀ ≈ 2–2.4. The open lemma is that this always happens. No
improvement is claimed.

*Round 43 (BJ §103).* A generalised von Neumann telescope shows that a hidden 3AP deficit after absorption forces
a large residual Fourier coefficient, at level ≥ Hα/(3·M_fine). Absorbed frequencies cannot supply it, so
H ≤ 3·M_fine·max(δ, η) (Lean: `ap3form_add_sub`, `spec_level`, `absorbed_gap`). This does not close (Absorb-1),
because the fine concentration M_fine can grow like 2^{κJ′}, and then the Chang rank is exponential in depth.
The open statement is (M-fine). The numerical C₀ ≈ 2 of round 42 is the test sets' dimension, 1/(1−θ), not a
general exponent (X25). The base-alias bookkeeping is exact ((1+e′) = (1+e)(1+A); `alias_update`,
`prod_one_add_le_exp`). It is fine for far frequencies but fails for intermediate ones, the same depth question.
No improvement is claimed.

*Round 44 (BJ §104).* The hidden-deficit bound needs only the fine-scale energy, not the sup
(H ≤ 3·E_fine·max(δ, η); `abs_sum_mul3_le_cs`). Energy always shows up as a density gain on some translate
(`exists_ge_energy_ratio`). So either zooming to the fine scale is paid, or the energy is at most
M*·(2^{J′}/λ₀)^{1/C₀} and the Chang rank grows by at most 4^{J′/C₀}·λ₀^{−2/C₀} (`paid_of_energy`,
`unpaid_rank_le`). That factor is still exponential in the depth J′. A fixed C₀ pays every residual whose energy
grows at ≥ 1/C₀ bits per octave, which includes any fixed fractal dimension below 1. What remains is
near-full-dimensional residuals with deep deficits. Intermediate frequencies cannot be added as alias-free
directions that still annihilate anything (`aniso_alias_ge`), so they reduce to the same depth question. No
improvement is claimed.

*Round 45 (BJ §105).* Splitting the depth into octaves, the deficit in each octave is at most
3√(band energy × energy), and the band energy is at most that octave's energy increase (Lean: `band_energy_le`,
`band_need`). Summed over octaves, this gives H² ≤ 9·J′·E_fine·(E_fine − E*) (`depth_lower`): residuals whose
energy grows slowly can only hide a deficit by spreading it over many octaves. That bounds depth from below,
not above, so (Depth-energy) remains open. Entropy (Pinsker) charging points the same way and is weaker. More
constructions show the depth–rank exchange is linear where it works, but not monotone. No improvement is
claimed.

*Round 46 (BJ §106).* Treating a spread deficit as many one-octave steps does not help at a fixed exponent C₀.
Each octave's energy gain is only quadratic in its deficit share (`energy_ratio_ge`). Linear gains need a new
direction per octave, and a block of k octaves pays only if c·C₀·(block deficit)/E ≥ k·ln2 + ln(1/λ₀)
(`paid_block`). So C₀ must grow like J′E/H (53–224 in tests), which is the structure of a log-loss. Round 45's
suggested potential (energy at a fixed reference scale) saturates. The selection value V = max_j(log₂M_j − j/C₀)
was monotone in every test and rose ≥ 0.33 bits per round while J′ > 1 in 4 of 5. With `potential_rounds`, a
uniform rise would bound the rounds by log₂(1/α)/c. That is (Absorb-1) restated, not proved. No improvement is
claimed.

*Round 47 (BJ §107).* The selection value V uses the densest translate at each scale. It can drop by at most
one octave's worth (1/C₀) when a frequency is absorbed, provided the old window is an average of translates of the
new, finer one (`avg_le_of_le`, `V_shift`). That holds when the new frequency is well mixed on the old frame, the
same "far frequency" condition as before. Random additions did lower V slightly twice, so V is not exactly
monotone. The Roth step gains density by 1 + cH/E_fine on some translate (`exists_ge_half_l1`), but its new
direction pays only if C₀δ ≥ log(1/δ) (`roth_needs_C0`). So the rise is uniform only if the fine energy is O(1),
which is the open condition again. C12 has a 3AP surplus and is not a counterexample. No improvement is claimed.

*Round 48 (BJ §108).* Frequencies that the current frame only partly controls ("intermediate") hold little of
the hidden energy (4–21%) but a large share of the hidden 3AP deficit (29–100% in C1, C9 and C11), so energy
bounds cannot control them. Absorbing one such frequency by splitting the window into K phase classes (a coset
quotient when it has torsion) costs about log K/C₀ under the per-direction ledger (`quotient_paid`,
`paid_each_of_max`). That is cheaper than a Roth step when Kδ < 1, but no single split paid in the tests. The open
question is whether one joint split over all of them pays. No improvement is claimed.

*Round 49 (BJ §109).* Correction first: round 48 counted the constant λ₀ as a cost when it is slack (a split is
paid iff C₀·gain ≥ log₂K − log₂(1/λ₀)), so its "no split pays" verdict was wrong. Re-measured with the exact
ledger and no slack at all, splitting the frame by the phase of one intermediate frequency is paid on every test
construction, with a margin that does not shrink as N grows. Splitting by many intermediate frequencies at once
does not help: the gains do not add (`joint_energy_ge` says energy gains add only for orthogonal pieces). Cubic
(ℓ³) bounds and Kelley–Meka sifting do not price the band either. What is missing is a proof that a paid split
exists for every set, not just the structured examples. No improvement is claimed.

*Round 50 (BJ §110).* The ledger has a clean "cell-share" form: a piece of the frame is worth taking iff its
share of the set's points is at least the square root of its share of the frame (for C₀ = 2), proved in
`share_paid`. 108 stress runs (thinned, unioned, Behrend, greedy, products, lifts) found two small negative margins,
both where there was no intermediate deficit. But at the sizes we can compute, the sets are so sparse, or the
chosen frames so small, that even random sets "pass", and most passes come from trimming an empty tail of the
window. So the tests do not discriminate. The remaining question is a single inequality, (Cell-share): a deficit
carried by intermediate frequencies must force some phase arc to hold more than the square root of its share of the
frame. No improvement is claimed.

*Round 51 (BJ §111).* "No piece of the frame is worth taking" turns out to mean only that the set's share of every
piece is within a factor of 2 of the piece's share of the frame (proved in `lt_two_mul_of_unpaid_compl` and
`lower_of_unpaid_compl`). That is loose: it allows 41% fluctuations, and 3AP counts can drop by up to 7/8 without any
piece paying (`trilinear_ge`). On genuinely dense test sets with few 3APs, the phase pattern of any single chosen
frequency has no 3AP deficit at all. The deficit lives in the joint pattern of several frequencies, and the pieces
that do pay only trim a nearly empty edge. So the single-frequency version of the round-50 inequality fails on every example we tested (this is evidence, not a proof).
The remaining step is a several-frequency (Bohr-set) version. No improvement is claimed.

*Round 52 (BJ §112).* Looking at several frequencies together does reveal the missing 3APs: on the annealed test sets,
3–4 frequencies jointly account for up to 90% of the deficit, while one frequency accounts for none. But turning that
into a paid step is hard. Small joint cells can never pay, because the price of zooming into a cell grows with the
number of frequencies while the extra density stays below a factor of 2 (`rank_log_cost`). Large "boxes" can pay when
the thin slabs cut away are depleted to under half their fair share (`paid_of_depleted_compl`). That happens on the
torus-shell family, steadily in N, but not uniformly on the annealed sets. The remaining step is to prove such
depleted slabs exist. No improvement is claimed.

*Round 53 (BJ §113).* With better tuning (arcs fitted continuously, several frequency choices, six random seeds per
size), thin strips that are noticeably emptier than average do exist on every test family, and they beat random
controls. But cutting them away pays only when the strips are thin (20–30% of the frame). Even then, on one family the
payoff shrinks as the problem size grows, and it is never positive on average once the strips reach half the frame.
Round 52's "flip-flopping with size" turned out to be instance-to-instance variation (X35). A proved inequality
(`union_balanced`) shows that strips which each look fair one at a time can only be jointly emptier if the set's
points pile up where strips cross. So one-direction information is not enough. No improvement is claimed.

*Round 54 (BJ §114).* The bookkeeping is now exact and in Lean (`hybrid_total`). The expensive Kelley–Meka steps, which
cause the log log, can be tolerated only if there are few of them: at most about one in log log(1/density) of all
steps. The strip steps that would replace them can be small and still count, provided their side costs shrink with
their gains. The observed strips are worth 0.07–0.13 bits each, which is enough per step. And the emptier strips turn
out to be empty one direction at a time, rather than through points piling up where strips cross (X36). What is
still missing is a proof that such strips exist at almost every step, at every size. No improvement is claimed.

*Round 55 (BJ §115).* The puzzle from the last two rounds has an explanation. The test that sees no deficit in a
single direction only notices certain pairs of wave patterns, while the emptier strips come from the simplest wave
pattern, which that test is blind to. The bookkeeping from round 54 is now connected, in Lean, to the main bound: if
the expensive steps are few enough, the bound has no log log. Two limits were also proved. Information about one
direction alone can never force a strip that is less than half full, because a set can be evenly thinned out
everywhere. And averaging over rotations loses too much. The numbers show half-empty strips at every size for one
family (shells) but not for another (annealed sets). The missing piece is a lemma that uses the precise shape of the
frame together with the set's lack of 3-term progressions. No improvement is claimed.

*Round 56 (BJ §116).* Three corrections and one explanation. The strips need not be half empty: a strip that is about
a third empty already pays for itself if each step may cost a little more, and at that level the real sets separate
cleanly from random ones. The Lean machinery for boxes with a different width in each direction already existed;
this round proved that a strip cut symmetrically about the frame's centre leaves such a box with the old widths
untouched, so it needs no extra shrinking. On shells the emptiest strip comes from the shape of a sphere in a fixed
small dimension, whose edges are thin; on Behrend's spheres this effect fades like one over the dimension, which is
why it cannot work at every step. The decline seen last round on annealed sets was mostly because the search budget
did not grow with N. The missing piece is still a proof that such symmetric strips exist on almost every step. No
improvement is claimed.

*Round 57 (BJ §117).* An audit of the Lean proof showed that the Kelley–Meka step never uses the fact that its frame is
symmetric about a centre. So a strip cut off-centre can be carried as a box with shifted centres, without the costly
re-centring feared last round, once the step is rewritten for such boxes. The basic facts about these boxes are now in
Lean. The numbers suggest the boxes stay nearly as regular as the frame they came from. A cleaner bound shows that some
half-circle is always short by at least half the size of the first wave pattern. The missing pieces are the rewrite and
a proof that the first wave pattern stays large on almost every step. No improvement is claimed.

*Round 58 (BJ §118).* The size of the "first wave pattern" is measured relative to the set's own density, and the
only bound that always holds for it is proportional to the density, which is too weak. The Kelley–Meka step does not
fix this on its own: its gain lives on a box with very many directions, and spreading it over so many directions makes
each single wave tiny. A new Lean lemma makes the trade-off exact: either one wave is large, which pays for a strip,
or the gain needs a box with many directions. The basic geometry of off-centre boxes (halving, doubling, regularity) is
now in Lean too. The numbers show that three-term progressions inside a frame almost never wrap around a wave, so one
wave alone cannot explain the missing progressions, and that the off-centre strips that lacked a central point can be
fixed by trimming, at the price of about half the strip. No improvement is claimed.

*Round 59 (BJ §119).* A reviewer pointed out that we had been charging the cheap strip steps too much. In the
version of the proof that tracks each direction's width separately, cutting a strip adds one new direction and leaves
all the old widths alone, so its only real cost is that the number of directions grows. That makes a much smaller
wave enough: about one over the fourth power of the main parameter instead of a fixed 0.1, and on Behrend's sets the
waves are big enough by this measure. Lean now has this bookkeeping. The real target becomes: the total extra
shrinking of old widths over the whole run must stay proportional to the number of steps. Tests that fit on one half
of the data and check on the other show that the gains in our test sets are real, not noise, and come mostly from a
single direction. The missing piece is a proof that, apart from a few steps, every step has either such a wave, a gain
that needs no extra shrinking, or a gain big enough to pay for its own shrinking. No improvement is claimed.

*Round 60 (BJ §120).* We took one main step of the proof apart and measured how much each ingredient shrinks the old
directions. Only one ingredient, the radius of the new Chang directions, can be moved onto the new directions, and we
proved a version of that lemma in Lean. It accounts for about a tenth of the shrinking. The rest comes from six
"regularity" safety margins, each forced to be about one over the number of directions, and those cannot be moved. So
the log log is spread over many unavoidable margins rather than sitting in one factor. That turns the target into a
counting question: the expensive main steps must be rare, about one in log u. A test from last round seemed to show the
cheap strip steps running out after two or three rounds. That was a bug in how the test rebuilt its frame. Done
correctly, strip steps keep working until the test sets run out of room, and they do all the work at the sizes we can
test. No improvement is claimed.

*Round 61 (BJ §121).* We proved (in Lean) an exact version of Roth's "if the set has too few 3-term progressions, some
single frequency must be large" on the current frame, and found it carries a factor for the frame's own progression
density that the reviewer's version omitted. It supplies the needed slabs whenever the density is not tiny. We also
built the bookkeeping that charges cheap steps by their real cost and counts expensive ones. Two earlier test families
turned out not to be progression-free (erratum X47). The missing piece is unchanged in kind: showing expensive steps
are rare once the density is tiny. No improvement is claimed.

*Round 62 (BJ §122).* We connected last round's "some frequency must be large" result to the step that actually
raises the density: a large frequency now provably gives a strip of the frame where the set is denser. We also
pinned down exactly why that result weakens as the frame gains dimensions: its own count of evenly spaced triples
halves with each direction. This is a classical fact, now proved in Lean. Real test sets do not weaken that way, so
the loss belongs to the method, not to the sets. A refined count recovers about half of the lost factor. The
missing piece is unchanged in kind: show that expensive steps are rare once the frame has many directions. No
improvement is claimed.

*Round 63 (BJ §123).* Following the partner, we split the "too few triples" gap into two physical pieces. The
first is a plain shortage of the set near the centre of the frame. The second is a lopsidedness measured by an
average, which has no Fourier weight. Neither piece carries the dimension loss that limited last round's bound;
this is proved in Lean. On test frames the first piece carries almost all of the gap at every dimension tried. On
real test chains, the density gains survive when cut down to much smaller boxes in the old directions. The open
step is to prove that the shortage always localises like that, and that the second piece gives a single strip.
No improvement is claimed.

*Round 64 (BJ §124).*
- Averaging over tent translates loses 2^{−0.28d}, as the partner said and we checked. The Hoeffding level-1
  and level-2 parts of the tent deficit do localise, with loss 1/d or ¼ (`level1_slab`, `pair_region`).
- On free toys, levels ≤ 2 carry all of t₁ up to r = 6.
- On the structured sets (ss, beh), t₁ ≤ 0 at r ≥ 5, and the sifting term carries the gap.
- The log log question now rests on two points:
  - whether level-1 deficit concentrates on O(u⁴) old directions;
  - whether the sifting increment, which belongs to S = A∩(A−s), returns to A at constant ratio. It does on
    anfree and shfree; on beh it does not do so in one slab.

*Round 65 (BJ §125).*
- The level-1 loss now has three Lean payment routes: batch concentration, saturation, and a weighted-ledger
  clause with Cs ≍ d, which is the same order as KM's own narrowing.
- The partner's sign-adapted box adds the level-1 terms instead of averaging them (Lean: box_gain_of_levels).
  It costs one KM narrowing with no new directions.
- On beh the centre box gains 2.25–3.35, and S = A∩(A−s)'s slab returns a gain of 1.43–1.70 to A. Neither is
  on a dry step.
- The log log question now rests on two points:
  - whether levels ≥ 2 stay bounded on the box at uniform θ = ¼;
  - the KM return on a genuine dry step.
- Kill-criterion tests after the interruption (BJ §125, continued):
  - the uniform-θ box gain survives on beh;
  - the constant-ratio almost-periodicity error E_c is killed everywhere;
  - no dry step at scale yet.


*Round 66 (BJ §126).*
- Box, slab and KM steps now sit in one Lean ledger instance.
- The Green–Wolf/Elkin construction never goes dry: its coefficient is 2/π.
- Bloom–Sisask and Raghavan show 𝔽_qⁿ has no log factor, while in ℤ the log log is exactly a radius loss
  (c/(dℒ))^(O(log σ)) per increment. This independently confirms that the factor targeted here is the
  right one.
- The corners bound (JLLOS) also runs through Bohr sets in general groups.

*Round 67 (BJ §127).*
- Raghavan's per-increment radius (c/(2dℒ))^(O(log σ)) splits into five sub-steps. Only iterated sifting scales with
  log σ; ℒ comes only from local Chang; every 1/d is a regularity or nesting slack.
- Local Chang's ℒ also multiplies the old-frequency radius (Sanders' localised Rudin step). The new-frequency split
  removes only half of it.
- In Lean, `radius_budget` states the exact condition: O(1) log-radius per unit log-gain, plus per-call costs paid by
  the minimum gain, gives O(ℒ) with no log log.

*Round 68 (BJ §128).*
- Sanders' `|Λ|` comes from Claim 1's Cotlar sum `S(L)`. On generic greedy Chang `Λ` (`|Λ| = 4..11`), `L* = 1` (PASS),
  and the product-box worst case gives `L* = O(log |Λ|)`; formalised via `SiftCase.cotlar_split`. Bloom `1405.5800`
  and Sanders `1011.0107` L6.3 do not remove the linear `|Λ|`.
- Constant-ratio `c = 1/2` `L^p` smoothing is killed across `p = 2, 4, 8` (`(5/6)^{r/p}` decay), and Lemma 4.8 Case (2)
  occurs 100% of the time at accessible sizes (`local_lp_ge_peak` explains why: `|B₂| ≤ 16^p`).
- Window = frame box doubling `≥ (3/2)^d` is proved in Lean (`box_doubling`). Both `1/d` regularity and `L^p` smoothing
  are intrinsic to local refinements of Prop. 4.2; §128(7) lists 10 strategic angles.

*Round 69 (BJ §129).*
- Green–Wolf (`0810.0732`) inside its own `Γ`-box (`d = 7`) kills Angle 10: `κ_new = 4.45|A|^{-1/2} < u^{-4}` with
  `α²|K| = 675.4` and `Δ = 0.811`; all structure is old-span (`2θ_i`).
- Lean (`GiantCotlar.lean`, floor 1621): `giant_step_radius_budget` / `few_costly_radius_budget` prove giant steps
  (`g_big ≥ b`) or `O(ℒ/log ℒ)` costly steps remove `log log`, while `sigma_le_of_bounded_height` shows bounded height
  `H = O(1)` caps `σ' ≤ H` before local Chang (pinning the gap on `(BH)`).
- Audits of Lewko `2605.19310`, FHHK `2311.12248`, and GGMT PFR `2311.05762`/`2404.02244` kill them as Bohr-free routes.

*Round 70 (BJ §130).*
- Lean (`GiantLedger.lean`, floor 1627): `coupled_giant_log_volume_le` and `card_lt_of_coupled_giant` couple
  `D = D_cheap + costly.card · M` into `card_lt_of_box_slab` so `g_big ≍ log ℒ` cancels F3's `a ≍ log ℒ`;
  `rank0_slab_pricing` prices rank-0 halvings at `O(d)` for `κ ≥ c/d`; `l2_increment_le_of_bounded_height` seals `L²` under `(BH)`.
- Rotated-shell kill test (`rot_shell.out`, `d = 5..8`, `N = 2·10⁶`): rank-0 second-harmonic slabs **PASS** (`d · κ_old = 0.692..0.793`
  for `w = 0.25`, `0.292..0.742` for `w = 0.25/d`).
- Bloom–Sisask `2007.03528` §11 and Schoen `2005.01145` Thm 15 **KILLED** for `(BH)`; on `gw_d7`, a degree-2 quadratic shell
  carrier gets `σ = 3.868` at `log_vol = 1.35` vs `σ = 2.405` at `log_vol = 6.26` for the best linear sub-box.

*Round 71 (BJ §131).*
- Lean (`QuadTilt.lean`, floor 1633): `hard_shell_step_le` / `hard_shell_no_3ap_of_step_gt` formalize the parallelogram-law
  3AP obstruction on hard quadratic shells; `soft_tilt_3ap_ratio` / `soft_tilt_3ap_distortion_ge` formalize the `exp(Θ(d))`
  3AP distortion of outward soft quadratic tilts; `iter_rank0_volume_le` bounds iterated rank-0 slab log-volume by `O(d log G)`.
- Soft quadratic tilts `w_t` **KILLED** (`σ ≥ 2` needs `|t| ≫ 1/d`, distorting 3APs by `7.24 → 2799` for `d = 5..20` at `t = −30`).
- Iterated single-interval rank-0 trims reach `α ≥ 0.50` on `gw`/`rot_w25` (`d = 5..15`), but true `U³` mod-1 zero-diagonal
  quadratics (`math/0503014`) give `d·κ = 0.027..0.103 < 0.25` (**KILL** as universal `(BH)` route).
- Global hypercontractivity (`2307.01356v2`, `2103.04604v1`) **KILLED** for `1/log ℒ` Chang-rank compression.

*Round 72 (BJ §132).*
- Lean (`CombinedLedger.lean`, floor 1639): `rank1_slab_count_le`, `combined_rank_le`, `combined_log_volume_le`,
  `card_lt_of_combined_ledger`, `combined_sixth_exponent_budget` (proves full `L = log u` cancellation into `O(u⁶)`),
  and `exists_u2_coeff_ge_of_trilinear` (`U²` Fourier control of trilinear 3AP sums).
- `U³` mod-1 zero-diagonal quadratics confirmed as a **3AP-rich decoy** (`Gowers–Wolf` `0711.0185`, `1002.2210`):
  `Δ ∈ [−0.067, +0.017] < 0.1` for `β ∈ {20, 50, 200}`; 72(b) Weyl-differencing **ABORTED**.
- Finite-`N` (`N = 2,000,003`, `d = 5..8`, exact FFT) joint `(rank-1 ∨ rank-0)` dichotomy test on strictly 3AP-free
  `diag_ss_free` and `greedy_u3_free` sets: **8/8 SURVIVES** (`max_κ / u⁻⁴ = 1.34..66.98×`, `d · κ_old = 0.41..1.11`;
  caveat: modest `u = 1.88..3.31`, stress-test at `u ≥ 5` in Round 73).

*Round 73 (BJ §133).*
- Lean (`FlatSpectrum.lean`, floor 1645): `flat_spectrum_l2_l3_l4_witness` & `flat_spectrum_matches_u2_floor`
  seal the sharp `(L², L³, L⁴)` flat-spectrum boundary at `κ = Δ α`, `H₂ = 1 + Δ² α`;
  `parseval_weighted_rms_le_of_bh` & `l2_mass_above_threshold_le_of_bh` bound the Parseval-weighted RMS
  (`≤ √(H α)`) and tail `L²` mass (`≤ H α / η²`); `l2_sum_le_of_pointwise_bh` separates `GiantCotlar`'s
  pointwise `L^∞` `(BH)` from `L⁴` Fourier energy.
- Large-`u` (`N = 10,000,019`, `u ∈ [4.65, 6.04]`) joint `(rank-1 ∨ rank-0)` dichotomy **SURVIVES** (0 kills;
  `cantor_torus_m4_new` caught by rank-1 at `312× u⁻⁴ log u`; `greedy_u3_10M` caught by both).
- Strictly convex positive-definite shells (`d = 8 → 64`): rank-0 **SURVIVES** (`d · κ_old = Ω(1)` on
  Behrend `0.29`, `A₂` hex `0.33`, stretched `A₂` `0.55`, and dense random `Q = Oᵀ Λ O` `0.10` at `8–20σ`).

*Round 74 (BJ §134).*
- Lean (`BHConcentration.lean`, floor 1651): `bh_forbids_small_difference_concentration` proves
  `|D| / |K| ≥ (c² − c / |A|) / H`, ruling out Shao `2611.29676` (`H_max = e^u`), asymptotic smooth Behrend
  shells (`H_diff = 30.1 → 84.6` as `N = 1M → 10M`), and sparse thinned sets `S ∩ R_p` (`H_diff ≈ 1 / α_0`);
  `lp_sum_le_of_pointwise_bh` proves pointwise `(BH)` caps every `L^p` sifting moment by `H`.
- Genuine `(BH)` (`H_diff ≤ 20`) adversaries: 0 kills (`thin_a0=0.09` caught by rank-1 at `304.4× u⁻⁴ log u`;
  `greedy_u3_10M_d4` caught by both, with `d · κ_old = 0.745` diagnosed as a `+10%` Bohr-box boundary effect).
- Direct KM `L^p` sifting (`p ≍ u`) rank compression under pointwise `(BH)` alone is **KILLED**
  (`‖g‖_{2..8} = 0.37..0.51 ≤ H_diff = 2.12`, `L²` 50%-energy rank `930,429`).

*Round 75 (BJ §135).*
- Lean (`SumsetComplement.lean`, floor 1657): `density_increment_of_sumset_avoiding_in_twoK` and
  `twoK_slice_dilution_increment` separate the `d = 0` global `(BH)` bound `(1 − 1/|A|)/H_sum` from the
  `d ≥ 1` slice fraction `|(A+A) ∩ 2K| / |2K|`.
- **Noise-floor correction:** Periodic `(ℤ/Mℤ)^d` greedy 3AP-free sets (`H_diff = 3.0..3.5`) match matched
  random-subset noise (`0.82..1.09×` null, stopping at `|A| ≍ √|G|`); Rounds 72–74's `greedy_u3_10M` margin
  was inflated by the `22×` finite-sample noise floor (`null = 0.071` vs `u⁻⁴ log u = 0.0033`) + Bohr boundary.
- **CLEAN KILL** of naive `2A ⊂ (K+K)\(A+A)` via the `2⁻ᵈ` dilution wall (`cov_2K = 0.348 → 0.029` for
  `d = 2 → 6`, matching `2⁻ᵈ (|A+A|/|K|)` to 3 sig figs).

*Round 76 (BJ §136).*
- Lean (`SumsetComplement.lean`, floor 1661, `ce26f70`): `asymmetric_sumset_card_ge_of_bh`,
  `partial_narrowing_le_two_pow_neg_d`, `partial_narrowing_lt_two_pow_neg_d`, and
  `asymmetric_bohr_sumset_dilution` seal the entire `A + A` / `A + A'` Bohr sumset-complement family.
- **Low-noise FFT-gradient 3AP optimizer (`ℤ/500,009ℤ`, `ℤ/2,000,003ℤ`, `|A| = 50k–200k`, `null < u⁻⁴ log u`):**
  unconstrained `min T_3(A)` spontaneously condenses into an exact 3-adic Cantor tower `{ξ₀, ξ₀/3, ξ₀/9}`
  (`Δ = 0.62–0.71`, `H_diff ≤ 10`, `kap1 = 41–79×` null); forcing `kap1 < u⁻⁴ log u` triggers a sharp cliff
  collapse (`Δ: 0.389 → 0.043` between `μ_flat = 0.05` and `0.10`). Kill criterion **SURVIVES**.
- **4-paper meta-audit (KM `2302.05537`, BS `2309.02353`, Raghavan `2603.27045`, Shkredov `1212.6414`):**
  minimal energy `E(A) ≤ H α⁴ |K|³` (`H ≤ C log u`) improves **0** post-KM steps; strictly worst-case
  pseudorandom. Remaining route under `(BH)` is `{0,1}`-valuedness / nonnegativity.

*Round 77 (BJ §137).*
- Lean (`BHConcentration.lean`, floor 1661 → 1667, `e1b6527`, CI `51765662510` green): `shao_lp_barrier_at_sublinear_p` —
  Shao's `A = [η, 1)^m` with `c = (log u)^{1/8}`, `η = c/u`, `p = u/√(log u)` has `Λ₃(A) ≤ ε` (→ 0) and
  `‖f_A‖_p < 9/8`, so no counting-robust proof gives `‖f_A‖_{u/√(log u)} ≥ 1.125`.
- Post-Shao audit (RES-99): no May–Dec 2026 paper found removes `(log log N)^{−1/6}`; Shao-style products with all
  factors of density `> 1/2` cannot avoid `−2A`.

*Round 78 (BJ §138).*
- Lean (`HKLBarrier.lean`, floor 1667 → 1693, `bc32406`, CI `51772404974` green): `hkl_twofold_ap_codim_barrier`
  formalizes HKL `2612.03344v1` Theorem 4 (`k = 2`): codimension `Ω((log₂(1/α))²)`, i.e. `Ω(u^4)` on sifted sets.
- Audits (RES-100, RES-101): Fei `2611.38354v1`, HKL `2612.03344v1`, Yao Zhi `2610.03750v1`, and Leng–Milićević
  `2612.23392v1` / `2612.23514v1` do not beat Raghavan's `O(u^4)` rank per step as written.

*Round 79 (BJ §139).*
- Lean (`CantorBarrier.lean`, floor 1693 → 1717, `dd096f9`, CI `51775910876` / `51776158450` green):
  `cantor_density_increment_barrier` — `H = {0,1,3,4,9,10,12,13} ⊂ ZMod 27` lifted to `H × ZMod M`, density `8/27`,
  `Λ₃ = 27/64 < 1/2`, `(μ ∘ μ)(x) ≤ 27/8 < 4`, `‖μ ∘ μ‖_p < 4` for all `p ≥ 1`; counting-robust increments stay `O(1)`.
- Audit (RES-103): sifted sets with sparse tests raise the HKL barrier to `Ω(u^5 / (log u)³)`; Stam / Cramér–Rao
  keeps the per-step radius loss at `Θ(log u)`.

*Round 80 (BJ §140).*
- Lean (`CantorBarrier.lean`, floor 1717 → 1739, `7865cbf`): `generalized_cantor_super_increment_barrier` —
  `{0,1}^k × ZMod M` with `k(u) = ⌈√(log u)⌉`, `Λ₃ = (3/4)^k → 0`, `‖μ ∘ μ‖_p ≤ (3/2)^k < u^δ` for all `p ≥ 1`;
  seals `M = u^δ` and `O(1)`-round counting-robust global extraction.
- Kill tests (RES-106): no strictly 3AP-free counterexample to the Shao barrier found; exact `J`-round invariance
  `d_J log(1/ρ_J) = (6 − log J / log u) u^6 log u` in the sifting + HKL pipeline.

*Rounds 81–82 (BJ §141–§142).*
- Lean (`SliceRankBarrier.lean`, floor 1739 → 1751, `8dccdc9`, CI `51783032342` green): Round 81 —
  `diagTensor_slice_rank_ge`, `simplexTensor_slice_rank_ge`, `cyclic3APTensor_slice_rank_ge` (odd `N`, any
  field `𝔽` with a primitive `N`-th root `ω` and `(N : 𝔽) ≠ 0`), and `cyclic3APTensor_complex_slice_rank_ge`
  (`ℂ`): every `(a, b, c)`-slice decomposition satisfies `N ≤ a + b + c`, which rules out characteristic-0
  slice-rank / CLP / Strassen–Zuiddam asymptotic-spectrum attacks on `cyclic3APTensor N`.
- Lean (`SliceRankBarrier.lean`, floor 1751 → 1754, `ac01fd9`, CI `51785217474` green): Round 82 —
  `simplexTensor_eq_char_p_pullback_cyclic3APTensor`, `cyclic3APTensor_charP_slice_rank_ge`, and
  `cyclic3APTensor_char_p_slice_rank_ge`: for odd prime `p`, `CharP 𝔽 p` (and `ZMod p`), every
  `(a, b, c)`-slice decomposition of `cyclic3APTensor (p ^ k)` satisfies `p ^ k ≤ a + b + c`.
- Status: 1,754 axiom-audited theorems; the characteristic-0 and characteristic-`p` slice-rank barriers
  for the cyclic 3AP tensor are sealed. No improvement or novelty is claimed.

*Rounds 83–85 (BJ §143–§145).*
- Lean (`SalemSpencerBarriers.lean`, floor 1754 → 1778, `1c2b00c`, CI `51788125068` green): Round 83 —
  `salemSpencer_full_sumset_and_offdiag_barrier` (Barrier 6: strictly 3AP-free `S_k` with
  `S_k + S_k = ZMod (3 ^ k)`), `salemSpencer_circulant_reflection_full_fourier_support` (Barrier 7: full
  Fourier support `3 ^ k` for circulant reflection separators), and `lasserre_level2_3ap_sdp_barrier`
  (Barrier 8: level-2 Lasserre relaxation value `N / √3`).
- Lean (`ShrinkageAndLiftBarriers.lean`, floor 1778 → 1798, `7a8288d`, CI `51790418297` green): Round 84 —
  `multiscale_bohr_jensen_shrinkage_barrier`, `brunn_minkowski_convex_shrinkage_barrier`,
  `epi_gaussian_shrinkage_barrier`, `j_step_shrinkage_accumulation_barrier` (Barrier 9), and
  `productLift_lp_invariance_and_reflection_flip_barrier`,
  `salemSpencer_productLift_lp_invariance_and_reflection_flip_barrier` (Barrier 10: product lift keeps
  density and `L^p` moments but lies inside its own reflection set).
- Lean (`SalemSpencerBarriers.lean`, floor 1798 → 1809, `6424d19`, CI `51792400404` green): Round 85 —
  `matrix_rank_ge_of_diag_submatrix`, `salemSpencer_noncirculant_haemers_minrank_ge` (Barrier 11:
  `3 ^ (k − 1) ≤ B.rank` over every field `𝔽`, circulant or not), and
  `independent_zero_pattern_rank_eq_card` (`B.rank = N`).
- Status: 1,809 axiom-audited theorems; Barriers 6–11 are sealed. Active frontier: cumulative Bohr rank
  across `J = u` steps and the `L^u`-AP dichotomy (`Δd_j = O(u^3)` under Branch 1; Branch 2 under test).
  No improvement or novelty is claimed.

### 0.5 Errata and corrections so far

| # | where | what was wrong | status |
|---|---|---|---|
| X1 | BJ §17.2(a) (E1) | "No Kronecker step" wording: a translate shifts every phase, and for a unit `θ` the new phase alone is reachable. The real issue is keeping the old phases fixed. | Fixed in place (BJ §19); the proof never used a translate |
| X2 | BJ §17.4 (E2) | Claimed `dμ′/dν₀ ≤ θ₁^m`; no bound in `m` holds (births up to `1.19` each, quotient components up to `T^{r′}`) | Fixed in place (BJ §19); the conclusion only gets stronger |
| X3 | BJ §17.2(a) (E3), §17.1 (E5) | unstated strict inequality; redundant smoothness hypotheses | Tightened (BJ §19) |
| X4 | BJ §21 angle 6 | Presented "PieceSupply ⇐ GLC + (S)" as a reduction to a weaker statement. In fact (S) implies the `k = 1` (`L²`) condition and is strictly stronger. | Corrected in BJ §23 (`sum_low_mul_le_drop`) |
| X5 | BJ §8 angle 6 (caveat, BJ §9 angle 10) | The §8 dichotomy uses the polynomial method, which has no `ℤ/N` analogue. The transferable form is quasi-polynomial (`dim_lt_of_heavy_threeAPFree`), which by BJ §10 angle 1 is too weak for the paid accounting. | Caveat recorded in BJ §8; superseded |
| X6 | BJ §6 "if that lemma holds" | Must be read with the per-round codimension cap `≲ L⁴`. Without it the `𝔽_pⁿ` target is trivial (R6). | Scope correction in BJ §7 |
| X7 | BJ §14 angle 3 | The midpoint law `ν_{ρ/√2}` lives on a shell disjoint from the ambient bulk, so the `√2` dichotomy needs a radially aware count | Caveat in BJ §16.3 |
| X8 | this file, §2 and §5–§6 | Theorem counts (`352`, `355`, `358`) are historical. `scripts/AxiomCheck.lean` now lists every public theorem of `Erdos142Lean/CapSet` (604 `#print axioms` lines in total). | Updated 2026-12-01 |
| X9 | PATHS_FORWARD §6 literature check (2026-12-03) | Missed Kıral's Zenodo preprint (2026-11-29) claiming the `log log` removal; it was retracted 2026-12-02 | Added (PATHS_FORWARD §6, BJ §88) |
| X10 | BJ §87 / PATHS_FORWARD 4ac, (G0-in″) | "Narrow only the new frequencies" cannot be realised exactly in ℤ/N, since there is no pure new-direction factor. The real cost is splitting the consumed Mehler factor (box TV 1 − (1 − s/4)^d) | Corrected in BJ §88 |
| X11 | BJ §88 (round 28) | Called the theta split's error "wrap-around, i.e. GAP properness". More precisely it is the smoothing parameter of the phase lattice: directions with spacing ≳ θs break the isotropic split, and the fine-sublattice split repairs this (BJ §89) | Refined in BJ §89 |
| X12 | BJ §86 (round 26) | Presented the degree-k toy as the worst case without checking its 3AP count. The literal toy sets are 3AP-rich at Mehler-scale steps and are not 3AP-free. The b ≍ δ/log ℒ conclusion survives only through the product transplant A_s × R (BJ §90) | Corrected in BJ §90 |
| X13 | BJ §90 (round 30) | Called the q-coset increment for A_s × R "unpaid" and said the toy obstruction "survives in 3AP-poor sets through the transplant". The fibre G_s × {r} is a subgroup coset: restricting to it costs log q ≍ √ℒ, gains log(1/β), and leaves a 3AP-rich set. So the transplant is defeated by scheduling R first | Corrected in BJ §91 |
| X14 | BJ §91 (round 31) | Said the Gaussian shell is 3AP-poor at Mehler-scale steps (midpoint loses \|t\|² ≈ bd). That holds only in the curvature regime δ = b√(d/2) ≥ η; with a regular window (√(bd) ≲ 1) a thin shell is 3AP-rich. The zoom cost "O(d log(√d/η))" is refined to (d/2)log(1/η) plus a rank-1 ½log(1/η) | Corrected in BJ §92 |
| X15 | BJ §92 (round 32) | Said soft structure gives "gain ≈ δ per step" and might be washed out by sifting. In the d → ∞ model it is visible at first order (conditional-mean term 2c·2^{−k/2}U), keeps a constant L^p share, and a zoom gains ≈ c²/2 per layer at cost (d/2)log k + O(d); log log log needs regeneration | Corrected in BJ §93 |
| X16 | BJ §93 (round 33) | Said the regenerating cascade gives the log log log shape "conditional on realisability" and that constant-b loss ∝ k forces b ∝ 1/k. Both hold only for a scheduler that sifts the unsmoothed μ_A∘μ_A at p ≍ ℒ. In the d → ∞ model the cascade is 3AP-invisible and smoothing before sifting removes it | Corrected in BJ §94 |
| X17 | BJ §94 (round 34) | (Smooth-sift)(i) used the current window W_t as the smoothing kernel. That is false (at rank 0, 1_A ∗ W_t ≡ α; Behrend sets keep no deficit at any tested scale), and N3 ignored re-roughening of sifted products (factor 1 + m_eff). Corrected target: (CS-Θ, L¹) + (Energy) | Corrected in BJ §95 |
| X18 | BJ §95 (round 35) and earlier CS remarks | (Energy) was listed as half of the gap; for smoothed functions it is moot (flat lemma `ap3_flat`; smoothed sifting is a dichotomy). "CS shrinks old directions by ε/rank" is refined into three lines L1 (regularity; Bloom–Sisask ρ ≈ cδα/(dk)), L2 (k-fold iteration), L3 (local Chang); the scale-mixture fix for L1 gives a dichotomy, not a paid step | Corrected in BJ §96 |
| X19 | BJ §96 (round 36) | The mixture marginal "decays like a power of d" only for a fixed start; with maximal-scale selection it is dimension-free in a single frame (`max_scale_marginal`, N1). The L3 loss is two regularity uses (Sanders Lemmas 4.4 and 4.8), not an independent obstruction; what remains is (L1-frame) and (Int-Θ) | Corrected in BJ §97 |
| X20 | BJ §97 (round 37) | (L1-frame) block-additive loss is avoided in the model by a single combined form plus a mixture-valued Chang window; the ℤ/N N4 median ratio 0.21 used non-Fourier-exact windows exp(−‖x‖²/s) — with periodised theta windows the ratio is 0.997–1.000; (Int-Θ) in ℤ/N is aliasing (Poisson), not a correlation inequality | Corrected in BJ §98 |
| X21 | BJ §98 (round 38) | (Int-Θ) needs only the unshifted alias for averaged annihilation (`coset_lower`); the shifted sum matters only for two-sided statements. (c_CS) is not independent: constant given L1, F3 and low moments, so it folds into (Scale-gap) | Corrected in BJ §99 |
| X22 | BJ §98–§99 (rounds 38–39) | (i) Averaged annihilation in ℤ/N was said to need the unshifted alias / F3-lattice smoothing; in fact E_ν[γ₀] ≥ ρ(c) exactly (`coset_ge`), so F3 matters only for two-sided (semigroup) statements. (ii) "(Scale-gap) is the log log" / "C₀ ≍ log J" overstated: p ≍ κJ is an upper bound from κ-regularity; the periodic-lift construction has J ≍ whole range yet is caught by one frequency. Corrected target: (Scale-gap′) + (F3-semi) | Corrected in BJ §100 |
| X23 | BJ §100 (round 40) | (i) "(F3-semi) is two-sided": L1 needs only the lower pointwise bound ν_s∗ν_b ≥ c·ν_{s+b}, which is false without smoothing (1D ratio ≈ 2e^{−1/(4v)}); the two-sided bound holds up to the alias at σ = sb/(s+b). (ii) "a frequency step catches the lift at constant cost": one round of 3 frequencies left J′ ≈ 4–4.5 octaves; a second (residual) round was needed, so the cost is O(1) rounds, unproved in general | Corrected in BJ §101 |
| X24 | BJ §101 (round 41) | (i) Compound-Poisson windows were proposed as the fix; they carry an atom e^{−K} (any continuous semigroup on a finite group does) and their volume needs K ≳ max(d², log\|B\|). Convolution powers ν_b^{∗u} are the right family (exact, no atom, ε_b ≤ 1/u suffices). (ii) Tracking the hidden deficit H as the round potential was wrong: H is not monotone (ratios to 1.81); the stopping rule is J′ = O(1) | Corrected in BJ §102 |
| X25 | BJ §102 (round 42) | (i) "Absorption rounds are paid with C₀ ≈ 2" is specific to the test sets: C₀_eff ≈ 1/(1−θ) with θ the set's dimension at the zoom ratio, unbounded for Behrend-type sets. It was also measured in total volume; per direction it is ≈ 0.25. It is not evidence for (Absorb-1). (ii) (F3-base′) is not automatic: absorbed frequencies only moderately annihilated at t* have ν̂_b ≈ 1 and inflate the base alias. It holds only for far frequencies, or if t*/b = O(1). | BJ §103.3, §103.5 |
| X26 | BJ §103 (round 43) | (i) The generalised von Neumann bound needs only the fine energy E_fine = M2_fine. Passing to the sup M_fine and then to M*·2^{κJ′} was unnecessary, and (M-fine) should be stated for E_fine. (ii) "κ = D/(2C₀) makes selection equal to the paid-zoom criterion" holds for total-volume accounting. Under the per-direction ledger the paid threshold for a J′-octave zoom is (2^{J′}/λ₀)^{1/C₀}, independent of D, so the effective κ is 1/C₀. | BJ §104.1, §104.2 |
| X27 | BJ §104 (round 44) | (i) The "depth–rank exchange" read off C9 (about two octaves per frequency, linear) is not monotone: in C12 and C13 one absorbed frequency increased the measured depth (0→4, 8→10), because absorption moves t*. A monotone per-frequency statement is false as stated. (ii) "Choosing C₀ large pays everything except near-full-dimensional residuals" stands, but a large C₀ does not make unpaid deficits shallow: by `depth_lower` they are pushed to depth ≳ H√C₀/(3M*). | BJ §105.1, §105.4 |
| X28 | BJ §105 (round 45) | The suggested potential "log-energy (or KL) at a fixed reference scale plus rank" does not work: at the deficit scale it saturates at log₂(1/α) after 1–3 absorption rounds, while J′ keeps falling with ΔΦ = 0. The selection value V (which already includes t*) is the candidate that behaved monotonically. | BJ §106.4 |
| X29 | BJ §106 (round 46) | (i) "V was nondecreasing in all five constructions" holds for greedy absorption only. With random added frequencies V fell twice (C12 −0.134, C13 −0.043), so V is monotone only up to one octave (−1/C₀), and then only for frequencies that equidistribute on the old frame. (ii) The C12 "0.013 rise at J′ = 2" is an artefact: C12 has a 3AP surplus (raw deficit −3.887) and nothing hidden in that round (energy gap 0.028 bits). It is not a near-counterexample. | BJ §107.1, §107.3 |
| X30 | BJ §107 (round 47) | Round 47 named (Depth-energy) and far absorbed frequencies as the two irreducible inputs. The round-48 measurements change the emphasis: after absorption most hidden *energy* is in far frequencies, but 29–100% of the hidden *deficit* is carried by intermediate frequencies with little energy. So an energy bound (Depth-energy) would not by itself control the deficit, and absorbing far frequencies alone does not remove it. | BJ §108.3 |
| X31 | BJ §108 (round 48), PATHS_FORWARD 4ax, LOGLOG round-48 note, `Intermediate.quotient_paid` | Round 48 priced a K-class split at (log₂K + log₂(1/λ₀))/C₀ and reported that no single split paid at C₀ = 2. The paid condition ρ′ ≥ λ₀(α/α′)^{C₀}ρ makes λ₀ slack: the price is (log₂K − log₂(1/λ₀))/C₀. Re-priced, 18 of the 34 round-48 splits are paid at λ₀ = 1 and all 34 at λ₀ = ½; the exact ledger confirms paid single splits on every construction. `quotient_paid` remains true but is not sharp (`quotient_paid_sharp`). The λ₀ terms in §105/§106 are upper bounds in the unpaid branch and remain valid. | BJ §109.1 |
| X32 | BJ §108.5 (round 48) | Round 48 said the individual split gains "suggest it could pay if they compound" and that a joint split's gains add while the worst direction sets the cost. Measured joint gains are sub-additive (0.17–0.50 of the sum at L = 6), and with λ₀ as slack a joint step uses it once instead of L times (`joint_margin`). The joint split beats the best single split only on C13. | BJ §109.2 |
| X33 | BJ §109 (round 49), PATHS_FORWARD 4ay, LOGLOG round-49 note | Round 49 reported that single phase splits are paid on every construction with margins stable in N, while calling the evidence weak. Round 50 finds that these margins are driven by sparse frames (|A|·α ≤ 10), degenerate frames of effective size 1–14 (where random sets with no structure also give positive margins) and trimming of A-free window tails (tied to the [0, M) embedding or Cantor structure). They are not evidence for the intermediate-frequency mechanism, and the stability in N reflects self-similarity. | BJ §110.2 |
| X34 | BJ §110 (round 50), PATHS_FORWARD 4az, LOGLOG round-50 note | Round 50 stated the remaining gap as one inequality, (Cell-share), relating the intermediate deficit to the A-share of one phase arc, and proposed dense 3AP-poor sets as the test. On such sets (round 51) the selected phase laws carry no 3AP deficit (Def_γ ≤ +0.02), and all paid arcs are trimming arcs (μ ≥ 0.62). So on these examples a phase-law divergence argument cannot yield the single-line form (a numerical and model-based obstruction, not a theorem), and positive arc margins on dense sets are not evidence for the intermediate mechanism. The gap is restated in joint (multi-frequency) form. | BJ §111 |
| X35 | BJ §112 (round 52), PATHS_FORWARD 4bb, LOGLOG round-52 note | Round 52 reported that annealed box margins change sign with N and that box margins depend on the bin count (+0.09 with 6 bins against −0.04 with 4). With optimised arcs the bin dependence is ≤ 0.03, and with 6 seeds the sign changes are instance and frame-scale variance (selected frame sizes S = 134–87 005 at fixed N), not an N trend. The corrected picture is not better for the target: means at t ≥ 0.5 are negative on every family, and the α = 0.2 annealed family declines significantly in N. | BJ §113 |
| X36 | BJ §113 (round 53), PATHS_FORWARD 4bc, LOGLOG round-53 note | Round 53 put the emphasis of the remaining gap on pairwise clustering of points in slab intersections (`union_balanced`), and said large-radius boxes lack the regularity needed for the next step. On every tested set the slabs are individually depleted and intersections are not enriched, so clustering is not the mechanism. The regular-radius pigeonhole and arc addition hold for large-radius boxes, and smoothing costs ≤ 0.03 bits at κ = 1/64. What remains open is the next step's Fourier analysis relative to a smoothed-box frame. | BJ §114 |
| X37 | BJ §114 (round 54), PATHS_FORWARD 4bd, LOGLOG round-54 note | The figure "single slabs hold 0.16–0.49 of their share" refers to the slabs of round 54's optimised boxes, whose slab masses the optimiser chose. If each single band frequency is required to give a slab of mass ≥ 0.2, the best ratio has family means 0.24–0.64: below ½ for some families and sizes only, uniformly in N only on shells α = 0.1. At N ≤ 3·10⁵ the matched controls often reach similar depletion. The one-dimensional mechanism (X36) stands. | BJ §115 |
| X38 | BJ §115 (11) (round 55), PATHS_FORWARD 4be | Round 55 said the Lean KM step uses one radius for every frequency and must be restated for radius vectors. The width-vector step already exists (`Bohr/WidthVector.lean`, `KelleyMeka/WidthLedger.lean`: `WidthStepAt`, `card_lt_of_widthStepAt`, `WidthKMStep`, `ledger_rate_iteration`). The restatement needed only `centred_box_eq`; off-centre slabs still need the shrink. | BJ §116 (3) |
| X39 | BJ §115 (9) and gap (round 55), PATHS_FORWARD 4be | "c declines on annealed α = 0.2 (+0.26 → −0.14)" was measured with a fixed annealing budget. With the budget scaled with N the best depth at η = 0.2 is 0.878 at 3·10⁵ (3 seeds) and 0.910 at 10⁶ (1 seed), against 0.606 and 0.392. Λ/α³ and n_half are stable in N. The decline is largely an artefact, not evidence of a counterexample; N-trend claims on annealed sets are withdrawn. | BJ §116 (13) |
| X40 | BJ §112–§115 (rounds 52–55), PATHS_FORWARD 4bb–4be | The target "F(H) ≤ (½ − c)μ(H)" is the C₀ = 2, λ₀ = 1 convention. At any fixed C₀ a slab of mass t is paid iff q ≤ q*(t, C₀) = (1 − (1 − t)^{(C₀−1)/C₀})/t (0.69 at C₀ = 3, 0.77 at C₀ = 4, t = 0.2), as round 51's `lower_of_unpaid_compl` already implied. | BJ §116 (1) |
| X41 | BJ §116 (3) and gap (round 56), PATHS_FORWARD 4bf, Page round-56 section | "Off-centre slabs need translate averaging, which reintroduces the κ/d shrink" assumed the next step needs a centred frame. The KM chain uses no frame symmetry (BJ §117 (1)); an offset box has the closure, difference, regularity and volume properties the chain uses (`OffsetSlab.lean`), so off-centre slabs can be carried directly after a refactor of the chain. The R16 cost is not forced. Round 56's an20x figure at 10⁶ (1 seed) now holds on 3 seeds (0.902–0.910). | BJ §117 (1)–(2), (9) |
| X42 | BJ §116 (gap), §117 (6) | "κ ≍ α generically" stated a worst-case bound as a scaling. κ is the relative coefficient; the general lower bound is Roth's κ_rel ≳ δα_F (deficit spread over ≍ 1/α_F frequencies). It is not an observed law: on shells at N = 10⁶ κ_rel rises as α falls (0.024 → 0.12). The conclusion (no constant κ₀ in general) stands. | BJ §118 (1)–(2), (6) |
| X43 | BJ §117 (6) and gap (b), §118 (4) and gap (b), PATHS_FORWARD 4bg–4bh, Page rounds 57–58 | The coefficient threshold κ₀ ≈ 0.1 at C₀ = 3, and "Behrend spheres must fit in the exceptional budget", priced a slab in the single-radius ledger, where C₀ shrinks all D directions. In the width-vector ledger a slab adds one direction with θ = 1 and never charges old widths; it is limited by rank, and κ_rel ≳ u⁻⁴ suffices. Behrend's κ ≍ 1/k ≍ 1/u is then cheap. The gap is Σ_j b_j = O(K) for the extra old-width shrinks. (Reviewer, round 59.) | BJ §119 (1), (3) |
| X44 | BJ §118 (9), PATHS_FORWARD 4bh, Page round-58 section | "Half-core failures are repairable but at about half the slab's mass" used a core of mass 0.002–0.02. With the frame's own B_Γ(ρ/2) (mass 0.44–0.47) the strict test fails in 0 of 36 cases (1 of 36 at ρ/4), so no trimming is needed. | BJ §119 (7) |
| X45 | BJ §119 (8), PATHS_FORWARD 4bi, Page round-59 section | "Slab chains end after 2–3 steps with no band" came from `n13.py` rebuilding a frame from scratch for the kept set over all of G (S jumps to ≈ N and the local density becomes |A_cur|/N, so the band is empty by construction). With the ledger's frame carried (μ′ = μ·1_keep), chains run until finite size or saturation, every step paid on held-out data. | BJ §120 (4) |
| X46 | Round-60 reviewer brief ("log(1/λ) ≈ 44 log u", "about 40 without r") | 44 and 40 are the exponents of the absorbed forms (16384u)⁻⁴⁴ and (16384u)⁻⁴⁰. The true u-exponents are 38 and 34: log(1/λ) = 38 log u + 422. | BJ §120 (1), (2) |
| X47 | R59–R60 numerics on an10 and sh shells ("3AP-free families") | an10 has ≈10% of random's 3AP count and sh ≈62%: both are 3AP-poor, not 3AP-free. Exactly 3AP-free families: ss, beh (w=1), anfree/shfree (greedy-deleted, verified). | BJ §121 (3) |
| X48 | Round-61 reviewer floor "κ_rel ≳ δ·α_F, supply wherever α_F ≫ u⁻⁴" | The exact Fourier floor is κ_top ≥ (2/3)Δτ_Kα_F/(1+α_F): the frame's 3AP density τ_K (halving per slab) is missing, and Δ > 0 needs α_F²|K|τ_K ≳ 1. | BJ §121 (1), `FloorSupply` |
| X49 | R61 "τ_K halves per narrow slab direction" (numerical) | Exact statement: τ_K = Σ_ε(\|K_ε\|/\|K\|)² over midpoint-parity classes (N odd, ρ < 1/4); one direction gives 1/2 + boundary term, not exactly 1/2 (e.g. 0.0919 at r = 4 vs 2⁻⁴). | BJ §122 (2), `MidParity` |
| X50 | Round-62 partner estimate "class floor loses 2^{−d/2}" | Measured residual ≈ 2^{−0.6r} on rank 1–5 toys; the extra comes from the Σ\|q̂_ε\|² term (∝ α2^r). The 2^{−r/2} is the Parseval part only. | BJ §122 (4) |
| X51 | Round-63 brief "expose the §119(5) held-out KM increments" | The chain code has no KM steps; the §119(5) held-out increments are slab increments. What is now exposed and tested (n23) is the held-out slab increment localised on the old directions; a KM-localised test needs a KM step in the chain. | BJ §123 (4) |
| X52 | Round-62 "the located form says nothing once d ≳ 4 log₂ u" (prose) | Now in Lean (`located_vacuous`, `half_pow_le_of_log`). The partner's threshold d log 2 > U is weaker than needed; 2^{−d} ≤ 3κ already suffices. | BJ §123 (6) |
| X53 | R63 §123 gap item 1: tent-weighted deficit localisation via "averaging + level_sum_ge / Hoeffding on log T" | Full-tent averaging loses 2^{−0.28d} (gain t₁·w/(1−w), w ≈ 2^{−d}). Only the level-≤2 parts localise at constant ratio, with loss 1/d (`level1_slab`) or ¼ (`pair_region`). | BJ §124 (1)–(2) |
| X54 | R63 §123 gap item 2: "the sifting term is unmeasurable at toy sizes" | It is measured on the structured frames: on ss (N ≈ 9.6e6, r = 5–7) it carries the whole gap, with t₁ = −0.185. | BJ §124 (4) |
| X55 | R64 §124(5): "on beh A does not gain on S's slab; the KM increment for A needs DRC, not a single slab" | Those beh steps were not dry (κ₁ = 0.68–0.70 against null 0.17–0.23). On beh's Z_N frame A gains 1.43–1.70 on S's slab, but A's own top slab gives 2.00/4.00. No DRC conclusion follows. | BJ §125 (3) |
| X56 | R64 §124(4): "a density-matched re-centred control is the next test" | For ss no re-centring at points of A reaches half the frame count (best 1280 against 10752 in 400 tries). The true frame is a density extremum; the matched null is a random subset of K. | BJ §125 (4) |
| X57 | §125(3), first version: E_c values for ss, free and beh | Implementation error (S∘S evaluated on S). Withdrawn; replaced by T4 (‖f∗μ_B′ − f‖₁/‖f‖₁, f = A∘A), which is killed in every frame. | BJ §125 (continued) |
| X58 | §125(2), first version: "the box costs exactly one KM narrowing and counts toward R" | This reads off the clause shape of `card_lt_of_mixed`; there is no Lean theorem for box steps. It is downgraded to an unwired reading. | BJ §125 (continued) |
| X59 | §125 (continued) gap (i)–(iii) list: "dry frames at accessible sizes do not exist / T3 untested" | One dry frame exists (random-deletion, r = 6, α²\|K\| = 6.7). T3 there: PASS at c = ½, KILL at c = ¼. | BJ §126 (2) |
| X60 | Raghavan arXiv:2603.27045: abstract says log log(N)^(−1), Theorem 1.4 says log log(N)^(−1/6) | We cite Theorem 1.4. | BJ §126 (3) |
| X61 | LOGLOG round-66 note and BJ §126(3): "in ℤ the log log is exactly a radius loss (c/(dℒ))^(O(log σ)) per increment" | Only iterated sifting (F3) scales with log σ. The other factors (A.8 and Hölder nesting, Croot–Sisask window, local Chang ν/(d²ℒ⁴)) are fixed per call and are absorbed only because log σ ≥ log(1+2⁻¹²). | BJ §127 (1) |
| X62 | Round-67 partner: "ℒ from Chang is removable by the split" | Sanders math/0605520 L4.12 takes auxiliary radius κδ/(2\|Λ\|), κ ≍ 1/d, so \|Λ\| ≍ ℒ(ξ) also multiplies the old-frequency radius. The split removes only the new-frequency part (§120's r), not the M inside J₀. | BJ §127 (2) |

---

## Summary

* **Where the `log log` comes from (proved in Lean, pinned to one parameter).** Each zoom-in
  step shrinks the Bohr radius by a ratio `λ`. In the proved `1/6` step this ratio is
  `λ ≤ 1/u` (`kmLamSix_le`, `u = ℓ + 1 ≈ log(1/density)`); it is also `≥ (16384u)^(-44)`
  (`kmLam6_ge`). There are `K ≈ 2000u` steps and `D ≈ u⁵` frequencies, and the final Bohr set
  has size about `λ^(K·D)`, so `log N ≳ D·K·log(1/λ) ≈ u⁶·log u`. Solving for `u` gives
  `u ≈ (log N / log log N)^(1/6)`. **That `log u` is the `log log N`.**
* **A constant ratio would remove it (proved, conditional).** `km_card_lt_exp_of_const_supply`:
  if every step has `λ ≥ λ₀` (an absolute constant), with the same frequency budget, then
  `|G| < exp(C(1 + log(1/λ₀)) u⁶)`. `rothNumberNat_le_of_logLogFreeStep` turns this into
  `r₃(N) ≤ 12 N exp(-log 2 · (log N / B)^(1/6))`, i.e. `N exp(-c (log N)^(1/6))`, no `log log`.
* **A weaker hypothesis also suffices (proved, conditional).** `KmStepSupplyPaid`: a step may
  shrink the radius by any amount as long as the density gain pays for it,
  `ρ' ≥ λ₀ (α/α')^C₀ ρ`. Then the total radius loss is `≤ λ₀^K · 2^(-C₀ ℓ)`, linear in `u`,
  and `rothNumberNat_le_of_logLogFreePaidStep` gives the same `log log`-free bound.
* **One natural route is closed (proved).** `sum_log_inv_ge_of_sum_le`: giving each frequency
  its own narrowing factor `κᵢ` under an additive regularity budget `∑ κᵢ ≤ ε` costs at least
  `n log(n/ε)`, exactly the cost of uniform narrowing. Weighted Bohr sets alone cannot remove
  the factor.
* **Status: the `log log` is not removed unconditionally.** It is reduced to one precise
  missing step (`LogLogFreeStep` or the weaker `LogLogFreePaidStep`). The obstruction is the
  regularity scale `J ∝ D` and its relatives. Raghavan (arXiv:2603.27045, end of §2) explains
  that naive radius control loses `α^{O(1)}` per step; his careful control brings this to
  `poly(d)`, which is the remaining `log log`.

## 1. The accounting, line by line

`km_group_bound_of_supply` (StepSupply.lean) gives, for a step with `M` new frequencies,
regularity parameter `J` and radius ratio `λ`:

```
|G| < 16·4^ℓ / ((λ^K / (4J)) / 11)^(2D),   K = kmIt ℓ = 2000u,  D = (K+1)M.
log |G| < log(16·4^ℓ) + 2D·(K·log(1/λ) + log(44J)).
```

With `M ≈ u⁴`, the `K·log(1/λ)` term is everything (share of `log|G|` is `1.0000` to four
digits for every `ℓ` tested in e13). The ratio is `λ = r / (65536 · J⁴ · 12 · J₀)`
(`kmLamW7`, FullStep7.lean), and `log(1/λ) / log u` splits as (e13, `ℓ = 10⁹`):

| factor | where it comes from | asymptotic share of `log(1/λ)` |
|---|---|---|
| `J⁴`, `J = 2(36000 D + 1)` | four nested narrowings to the regularity scale `ρ/(2J)`; Lean needs `9D ≤ κJ` (`km_full_step_of7`, hypothesis `hJD`) | `20 log u` |
| `J₀ = 4·J₁₇·M·J₂₆` | local Chang / almost-periodicity scales, each `∝ D` | `14 log u` |
| `1/r = 1600 M` | Chang radius | `4 log u` |
| `65536·12` | constants | `O(1)` |

Total `≈ 38 log u` (e13 prints 57.2 at `ℓ = 10⁹`, still converging). The deep reason for the
`D` factors: a regular Bohr set of rank `d` grows like `(1+κ)^d` when dilated by `1+κ`, so a
narrower set `B'` with `B + B' ≈ B` (error `ε`) needs `κ ≈ ε/d`. Every factor above is a
version of this.

## 2. What is proved in Lean (all axiom-clean)

| name | file | statement (plain) |
|---|---|---|
| `km_card_lt_exp_of_const_supply` | LogLog.lean | constant ratio `λ ≥ λ₀` ⟹ `|G| < exp(10⁶⁰(a+1)(1+log(1/λ₀))u^(a+2))` |
| `LogLogFreeStep` | LogLog.lean | the missing step: the `1/6` budgets with `λ ≥ λ₀` |
| `rothNumberNat_le_of_logLogFreeStep` | LogLog.lean | ⟹ `r₃(N) ≤ 12N exp(-log 2·(log N / B)^(1/6))`, `B = 5·10⁶⁰(1+log(1/λ₀))` |
| `kmLamSix_le` | LogLog.lean | the proved step has `λ ≤ 1/u` (so it is not an instance) |
| `sum_log_inv_ge_of_sum_le` | LogLog.lean | weighted narrowing cannot beat uniform narrowing |
| `KmStepSupplyPaid`, `kmStepSupplyPaid_of_supply` | LogLogPaid.lean | paid step; constant ratio is the case `C₀ = 0` |
| `km_group_bound_of_paid_supply` | LogLogPaid.lean | the density iteration for paid steps |
| `km_card_lt_exp_of_paid_supply` | LogLogPaid.lean | paid ⟹ `|G| < exp(10⁶⁰(a+1)(1+log(1/λ₀)+C₀)u^(a+2))` |
| `LogLogFreePaidStep`, `rothNumberNat_le_of_logLogFreePaidStep` | LogLogPaid.lean | ⟹ `log log`-free `r₃` bound |

`scripts/check_axioms.py`: 352 theorems, only `propext`, `Classical.choice`, `Quot.sound`.

## 3. Angles tried (12)

1. **Constant ratio per step.** Formalized as the hypothesis `LogLogFreeStep`; it gives the
   `log log`-free bound. It is blocked by the regularity scale: narrowing by a constant factor
   multiplies `|B|` by `e^{Θ(d)}` and breaks `B + B' ≈ B`. *Open; this is the target.*
2. **Pay-as-you-gain (`KmStepSupplyPaid`).** Proved sufficient, and strictly weaker than (1).
   Sphere states (`docs/ROUTE_TO_1_5.md`: narrowing by `t` gains `t^{-2}`) satisfy the paid
   shape with `C₀ = 1`, so **the sphere barrier is not an obstruction to removing the
   `log log`**. The proved step gains only `1 + 1/2000` while losing `≈ u^{-38}`, so it would
   need gains `≥ u^{38/C₀}` per step, i.e. power-of-`log(1/α)` increments. *Open.*
3. **Per-frequency (weighted) radii.** Closed by `sum_log_inv_ge_of_sum_le` (AM–GM): under an
   additive budget the uniform choice is optimal. Constants only.
4. **Age-weighted bookkeeping** (frequencies added late suffer fewer shrinks). The cost becomes
   `∑_j (rank before step j)·log(1/λ) ≈ K²M log(1/λ)/2` instead of `2K·D·log(1/λ) ≈ 2K²M
   log(1/λ)`: a factor `4`, not the `log`.
5. **Regularity scale tied to the current rank** (`J_k ∝ kM` instead of the final `D`).
   `∑_k kM log(kM) ≈ (K²M/2) log(KM)`: constants only.
6. **Smooth (Gaussian) Bohr measures (angle 3 of ANGLES_50).** A shift by `κ` per coordinate
   moves a `d`-dimensional Gaussian by about `κ√d` in total variation, against `κd` for a sharp
   box. That halves the `J` share (`20 log u → 10 log u`) but every product-type smoothing
   still needs `κ ≲ ε/√d`. Heuristic, not formalized. Constants only.
7. **Fewer nested narrowings** (`J⁴ → J`). Saves `15 log u` of `38 log u`. Constants only.
8. **Local almost-periodicity at a wider scale (Sanders-style, angle 6).** Targets the `J₀`
   share (`14 log u`). Even with `J₀ = O(1)` the `J` share remains. Constants only.
9. **Batching `m` increments under one narrowing.** Each nested increment lands on a translate
   of a narrower Bohr set, so the KM step re-narrows each time (Raghavan §2: `A_{2j-1}` and
   `A_{2j}` must sit on different Bohr sets, one narrower). Batching works only if the `m`
   increments come out of one sifting round, which is exactly a paid step (angle 2).
10. **Bigger jumps (Schoen-style power increments, arXiv:2310.09584).** Schoen gets
    `α → α^{1-1/h}` increments for `x+y+z = 3w` (four variables) via `L^∞` almost-periodicity.
    A 3AP analogue with `M` unchanged would be a paid step and remove the `log log`. For three
    variables only `(1+c)`-increments are known in this framework. *Open; most promising.*
11. **Doubling dimension instead of rank.** Regularity and size bounds could use
    `log₂(|B_{2ρ}|/|B_ρ|)` instead of the rank. Worst-case inputs (generic frequencies, sphere
    states) have dimension `≈` rank, so this does not help in the worst case.
12. **Validate in `𝔽₃ⁿ`.** There the "radius" is a subspace and `λ = 1` exactly, so no `log log`
    appears (the repo's `𝔽₃ⁿ` exponent `1/5` has none). This confirms the factor is purely
    Bohr-set geometry, not combinatorics.

## 4. What is missing, and the best next attack

**Missing step.** A density-increment step on regular Bohr sets with `M ≲ u⁴` new frequencies
whose radius loss is either an absolute constant (`LogLogFreeStep`) or paid for by its
density gain (`LogLogFreePaidStep`, any fixed `C₀`). Either one, plugged into the Lean
theorems above, gives `r₃(N) ≤ N exp(-c (log N)^(1/6))`.

**Best next attack: angle 10 → angle 2.** Look for a 3AP step that produces an increment of
size `(log 1/α)^δ` at once, by running sifting at a higher threshold or several rounds without
re-regularizing in between, so that a single `1/d` narrowing is paid for by a polylog gain.
A first test can be done in `𝔽₃ⁿ`, where there is no radius at all. There, such a step would
cut the number of iterations from `≈ u` to `≈ u / log u`, which is directly measurable on our
threshold and Lev examples. As Raghavan notes, any Bohr-set density increment loses one power
of `log(1/α)` between `𝔽_qⁿ` and the integers. This plan targets only the extra `log log`.

---

## 5. Round 10: big density jumps in `𝔽₃ⁿ` (2026-11-30)

**Question.** Is there a 3AP density-increment step that multiplies the density by
`(log 1/α)^δ` in one round (a *power increment*)? With a bounded number of narrowings per round,
that is a paid step with bounded `C₀`, and `rothNumberNat_le_of_logLogFreePaidStep` then removes
the `log log`. `𝔽₃ⁿ` has no radius, so "one round" means one subspace chosen from information
available at the start (the global spectrum of `A`). "Adaptive" means nested choices, each made
after restricting to the previous coset.

**New Lean (axiom-clean, 355 theorems checked).**

| name | file | statement (plain) |
|---|---|---|
| `threeAPFree_fibred` | CapSet/PowerIncrement.lean | `{(c, v) : c ∈ S, v ∈ C c}` is 3AP-free in `G × H` when `S` and every fibre are; the fibres can be rotated independently |
| `exists_coset_card_mul_ge` | CapSet/PowerIncrement.lean | for a subgroup `V`, the best coset has gain `≥ E_{x∈V} μ_A∘μ_A(x)`; one-shot gain = self-correlation average, with no square-root loss |
| `kmStepSupplyPaid_of_supply_pow` | KelleyMeka/LogLogPaid.lean | every `(1+1/2000)`-step with ratio `λ` is paid with `C₀` such that `(1+1/2000)^(-C₀) ≤ λ`; for the `1/6` step that is `C₀ ≈ 76000 log u`, which reproduces the `log log` |

By Poisson summation, `E_{x∈V} μ_A∘μ_A = Σ_{ξ ∈ V^⊥} |Â(ξ)|² / |A|²`. So **a one-shot power
increment at codimension `r` is exactly spectral energy `≳ (log 1/α)^δ · |A|²` on an
`r`-dimensional subspace of frequencies**, out of a total energy of `|A|·N`.

**Experiments** (`e14_power_increment.py`, `e15_selfcorr_energy.py`). The columns are log₂ of the
gain at codimension `r` (adaptive | one-shot), at `n = 14`:

| family | α | u | adaptive r=1,2,3,4,7 | one-shot r=1,2,3,4,7 |
|---|---|---|---|---|
| greedy cap | .0019 | 9.0 | .09 .25 .50 .86 2.86 | .06 .15 .21 .37 1.72 |
| random set, same size | .0019 | 9.0 | .12 .29 .54 .90 2.96 | .12 .23 .32 .47 1.72 |
| product cap `C₇×C₇` | .0044 | 7.8 | .43 .99 1.57 2.33 3.90 | .43 .85 1.32 1.79 3.35 |
| fibred cap | .0044 | 7.8 | .43 .99 1.57 2.33 3.91 | .43 .90 1.38 1.97 3.91 |
| random set, same size | .0044 | 7.8 | .07 .19 .37 .65 2.26 | .07 .15 .20 .28 1.38 |
| spherical cap | .0018 | 9.1 | .12 .27 .55 .90 2.90 | .11 .22 .35 .69 1.85 |

The one-shot energy `E_V h` at `r = 6` (e15, `n = 14`) is 1.09 for the greedy cap and 1.10 for a
random set. It is 2.25 for the product cap, 6.12 for the fibred cap and 1.15 for the spherical
cap. The largest self-correlation off zero is 2.48 for the greedy cap and 2.43 for a random set;
the product cap reaches 36.8. At `n = 8` the fibred cap shows the hiding effect: one-shot
stalls at 2.17 bits while adaptive reaches 4.34.

**Angles (12).**
1. *Gain = self-correlation = spectral energy* (Lean + Poisson). This is an exact reformulation:
   a power increment needs `(log 1/α)^δ|A|²` of energy on a `poly(L)`-dimensional frequency
   subspace.
2. *Reduce 3AP to a 4-variable equation by averaging or Cauchy–Schwarz.* Cauchy–Schwarz bounds
   3AP counts *above* by additive energy (`x+y = z+w`, which is symmetric, not convex). It does not
   turn 3AP-freeness into deficiency for `x+y+z = 3w`. In `𝔽₃ⁿ`, Schoen's equation degenerates
   (`3w = 0`, so `(x,x,x,w)` is a nontrivial solution). No transfer found.
3. *KM sifting at higher thresholds.* After almost-periodicity, the gain is set by the height of
   the level set of `μ_A∘μ_A` that sifting sees. Hölder lifting forces only `‖μ_A∘μ_A‖_p ≥ 1+ε`
   at `p ≈ L`, not larger heights. Data: the greedy cap's heights match random.
4. *Spectral positivity / dependent random choice.* This gives `⟨μ_{A₁}∘μ_{A₂}, 1_S⟩ ≥ 1−ε` with
   `S` a level set of height `1+ε`. Bigger gains again need bigger heights, as in (3).
5. *Iterate several `(1+c)` steps on a common subspace.* `kmStepSupplyPaid_of_supply_pow`: nested
   batching is paid only with `C₀ ≈ 76000 log u`, which brings back the `log log`. A batch helps
   only if one global subspace carries all the sub-steps. That is the one-shot question.
6. *Fibred (hierarchical) caps.* Second-level structure can be hidden from the global spectrum
   (n = 8). But the first level already gives gain `1/α_S`, which is huge. These sets obstruct
   "one round sees everything", not paid steps.
7. *Product caps.* One-shot keeps pace with adaptive (log-gain linear in codimension). Structured
   sets give power increments easily.
8. *Greedy and spherical caps.* Their gains, energies and self-correlation heights are within
   noise of random sets of the same size for `n ≤ 14`. This is the same statistical limit as
   rounds 6–9.
9. *Hamming-ball (threshold) states.* They are 3AP-*rich*, not deficient (`T/α³` = 1.6 to 31 at
   `n ≤ 14`), so they do not model the hard case in `𝔽₃ⁿ`.
10. *The Ellenberg–Gijswijt degeneracy.* A genuine cap has `L ≥ c·n`, so "codimension `poly(L)`"
    is already `≥ n`, and any cap trivially has power increments within that budget. The regime
    that matters is 3AP-*deficient* sets with `u ≪ n`. Apart from products, we have no natural
    examples of these at testable `n`.
11. *Amortized paid shape.* The paid hypothesis only needs
    `Σ log(1/λ_k) ≤ C·K + C₀·log(total gain)`, so occasional big jumps can pay for many small
    steps. No family tested here produced big jumps beyond the structured (product/fibred) ones.
12. *Consequence in `𝔽_qⁿ`.* With `M` unchanged, a polylog power increment cuts the number of
    rounds from `≈ u` to `≈ u/log u`. That is itself a `log log` improvement of the KM-type
    `𝔽_qⁿ` iteration (Raghavan's Theorem 1.5 is stated without one). A power-increment lemma is
    at least as strong as that improvement.

**Verdict.** Power increments for three variables in `𝔽₃ⁿ` are **not established**. The
experiments cannot separate them from noise at `n ≤ 14`, and the known tools (Hölder lifting,
sifting, dependent random choice) give only `(1+ε)` gains. The problem now has an exact form,
backed by Lean: find `(log 1/α)^δ|A|²` of spectral energy on a `poly(L)`-dimensional frequency
subspace (equivalently, a large self-correlation average on a subgroup) for 3AP-deficient `A`.

**What transfers to the integers.** `exists_coset_card_mul_ge` holds in any finite abelian group,
and Bohr-set versions follow the same pigeonhole. A KM round whose single Bohr narrowing comes
with a self-correlation average `≥ u^{38/C₀}` on that Bohr set is a paid step with that `C₀`.
Plugged into `rothNumberNat_le_of_logLogFreePaidStep`, it would give
`r₃(N) ≤ 12 N exp(-c (log N)^(1/6))`. Nested batching alone does not do this
(`kmStepSupplyPaid_of_supply_pow`).

**Best next attack.** Look for a 4-variable *convex* consequence of 3AP-deficiency in `𝔽₅ⁿ` or
`𝔽₇ⁿ`, where `x+y+z = 3w` does not degenerate. For example, test whether 3AP-deficient sets are
forced to be deficient (or structured) for `x+y+z = 3w`, which would let Schoen's `L^∞`
almost-periodicity run. Then build 3AP-deficient test sets with `u ≪ n` (planted or
product-perturbed) so that step counts vs `u` can be measured outside the noise regime.

---

## 6. Round 11: `𝔽₅ⁿ` and `𝔽₇ⁿ`, Schoen's equation, planted sets (2026-11-30)

**Questions.**
- (a) Do sets with few 3APs in `𝔽₅ⁿ`/`𝔽₇ⁿ` also have few solutions of `x+y+z = 3w`? That is the
  hypothesis Schoen (arXiv:2310.09584) needs for his big-jump step.
- (b) On planted test sets with `u ≪ n`, how do one-round and step-by-step jumps compare?

**New Lean** (`CapSet/SchoenEquation.lean`; 358 theorems pass the axiom check; CI builds with
`--wfail`).

| name | statement (plain) |
|---|---|
| `card_threeAP_le_card_schoen` | every 3AP `(x,y,z)` gives the solution `(x,z,y,y)` of `x+y+z = 3w`, so #3APs ≤ #solutions in any abelian group. Few Schoen solutions ⇒ few 3APs; the converse is what is needed |
| `threeAPFree_of_val_lift` | a set in `(ZMod p)ⁿ` with `2·val < p` in every coordinate is 3AP-free if its lift to `ℕⁿ` is (no wrap-around) |
| `threeAPFree_zmod_sphere` | Behrend sphere sets (`2·val < p`, `Σ val² = k`) are 3AP-free in `(ZMod p)ⁿ` |

Earlier lemmas already hold for every `p`: `threeAPFree_fibred` (any product of groups) and
`exists_coset_card_mul_ge` (any finite group).

**Experiment e16 (exact, by dynamic programming over zero counts).** Threshold sets
`A = {z ∈ 𝔽_pᵏ : #zeros ≤ th}`. `r3` is the 3AP density over `α³`; `r4` is the density of
`x+y+z = 3w` over `α⁴`.

| p | k | u | r3 | r4 |
|---|---|---|---|---|
| 5 | 40 | 7.0 | 0.283 | 1.248 |
| 5 | 80 | 7.6 | 0.316 | 1.164 |
| 5 | 108 (= u³/2) | 5.6 | 0.536 | 1.064 |
| 7 | 40 | 8.9 | 0.324 | 1.203 |
| 7 | 80 | 8.9 | 0.360 | 1.130 |
| 7 | 256 (= u³/2) | 8.0 | 0.556 | 1.040 |

So **few 3APs do not force few solutions of Schoen's equation**: these sets have 30–70% fewer 3APs
than random and 3–25% *more* `x+y+z = 3w` solutions. In `𝔽₃` the two counts coincide (`r3 = r4`),
because `3w = 0`.

**Jump sizes in the Kelley–Meka-hard regime** (`k = u³/2`, e16 `scaling`, exact). These are
codimensions of a *single* coordinate subspace, so each is one round.

| p | u | codim for gain 2 | codim for gain `u` | codim to density ½ | (codim for gain `u`) / (u log₂ u) |
|---|---|---|---|---|---|
| 5 | 5.6 | 7 | 19 | 40 | 1.38 |
| 5 | 8.3 | 9 | 27 | 83 | 1.07 |
| 5 | 12.2 | 12 | 45 | 201 | 1.02 |
| 7 | 8.0 | 11 | 33 | 98 | 1.38 |
| 7 | 12.3 | 15 | 55 | 244 | 1.24 |

A one-round power jump (gain `u`) costs codimension `≈ u log₂ u`, and reaching constant density
costs `≈ 1.4–2 u²`. Both are far below the per-step budget `M ≈ u⁴`.

**Experiment e17 (FFT, planted sets in `𝔽₅⁸` and `𝔽₇⁷`).** Columns are log₂ gain at codim
1..4, step by step | one round, followed by the self-overlap `E_V h` for the one-round `V`.

| set | α | r3 | r4 | step by step | one round | `E_V h` |
|---|---|---|---|---|---|---|
| threshold, 𝔽₅⁸ | .168 | 0.60 | 1.13 | .32 .64 .97 1.29 | .32 .64 .97 1.29 | 1.25 1.56 1.95 2.44 |
| thinned threshold, 𝔽₅⁸ | .085 | 0.60 | 1.13 | .34 .72 1.13 1.59 | .33 .69 1.09 1.56 | 1.25 1.56 1.96 2.45 |
| Behrend, 𝔽₅⁸ | .0015 | (1.13)* | 1.88 | 2.25 3.16 4.26 5.26 | 2.25 3.16 4.26 4.99 | 4.6 7.8 13.9 25.6 |
| random, 𝔽₅⁸ | .168 | 1.00 | 1.00 | .05 .15 .38 .74 | .03 .09 .13 .34 | 1.00 1.00 1.00 1.01 |
| threshold, 𝔽₇⁷ | .340 | 0.82 | 1.03 | .22 .44 .67 .89 | .22 .44 .67 .89 | 1.17 1.36 1.59 1.85 |
| Behrend, 𝔽₇⁷ | .0010 | (1.11)* | 0.91 | 1.84 3.36 4.58 6.06 | 1.84 3.36 4.58 6.06 | 3.5 7.4 15.8 35.0 |

\*All of Behrend's 3APs are trivial (`d = 0`); the ratio is just `1/(α²N)`.

**Angles (12).**
1. *Direction of implication* (Lean). Schoen's hypothesis is stronger than 3AP-freeness, so it
   cannot be derived for free.
2. *Threshold sets as a test of the converse.* It fails exactly (e16 table), including the
   Kelley–Meka-hard regime `k ≈ u³/2`.
3. *Behrend sets in `𝔽_pⁿ`* (Lean). They are 3AP-free; `r4` is 1.88 in `𝔽₅⁸` and 0.91 in `𝔽₇⁷`.
   So Schoen's count is not controlled by 3AP-freeness in either direction.
4. *One round vs step by step.* These agree on every planted family (to within 0.3 bits for
   Behrend in `𝔽₅⁸`), because their structure is aligned with coordinate characters, which
   commute. Random sets stay at noise level.
5. *Self-overlap criterion.* On threshold sets `E_V h` equals the gain (`2^{1.29} = 2.44`), so
   `exists_coset_card_mul_ge` is sharp there.
6. *Scaling with `u`* (exact, above noise). The codimension for gain `u` is `≈ u log₂ u`, so
   big jumps take one round in the hard regime.
7. *Perturbation by random thinning.* It keeps `r3`, `r4` and the jump profile (e17): the
   profile is robust.
8. *Upper-tail threshold sets* (`#zeros ≥ th`) are 3AP-*rich* (`r3` = 1.5–7.9), so they are not
   test cases.
9. *Linear-form and product sets* `B^k × 𝔽ⁿ⁻ᵏ` are relatively 3AP-rich (`p/|B|² > 1` per
   coordinate), so they are not test cases either.
10. *Fibred sets in `𝔽_pⁿ`* (`threeAPFree_fibred` is general). As in `𝔽₃ⁿ`, they hide only the
    second level; the first level already gives a large jump.
11. *Why Schoen's equation helps.* His `L^∞` almost-periodicity runs on a three-fold convolution
    `μ_A∗μ_A∗1_A`, where relative error suffices. For 3APs the convolution is two-fold and the
    error must be `≈ α`. The data show the four-variable count can rise while 3APs fall, so
    there is no shortcut through Schoen's hypothesis. A direct three-variable argument is
    needed.
12. *Dichotomy shape.* Every few-3AP family built here has a one-round jump certified by
    self-overlap (`E_V h ≥ u^δ` at codim `O(u log u)`). Random-like sets have `r3 ≈ 1`, so they
    do not have few 3APs.

**Verdict.** Big jumps in `𝔽_pⁿ` are **achievable on every few-3AP family we could build**,
measured exactly and well above noise. Each takes one round at codimension `≈ u log u`, certified
by the self-overlap criterion. The Schoen route does **not** work as stated: few 3APs do not
force few solutions of `x+y+z = 3w` (threshold sets have more than random). What remains open is
a general theorem: *3AP-deficient `A` ⇒ a subgroup `V` of codimension `poly(L)` with
`E_{x∈V} μ_A∘μ_A(x) ≥ L^δ`*. With `exists_coset_card_mul_ge` that gives the big jump directly.
No counterexample was found.

**What transfers to the integers.** The self-overlap lemma is group-agnostic, and Behrend sets
lift (`threeAPFree_of_val_lift` runs the transfer in reverse). The integer analogue of threshold
sets are sphere states (narrowing by `t` gains `t^{-2}`), which have the paid shape
(`KmStepSupplyPaid`, `C₀ = 1`). If a single Kelley–Meka round on a regular Bohr set produced a
self-correlation average `≥ u^{38/C₀}` on its one narrower Bohr set, that would be a paid step;
fed into `rothNumberNat_le_of_logLogFreePaidStep`, it would give
`r₃(N) ≤ 12 N exp(-c (log N)^(1/6))`. That one-round self-correlation theorem is the missing
piece.

**Best next attack.** Try to prove the dichotomy for threshold-like sets in general: a
`p`-moment/level-set argument showing that 3AP-deficiency forces `μ_A∘μ_A` to have average
`≥ L^δ` on some codimension-`poly(L)` subgroup. Start with sets that are symmetric under
coordinate permutations, where e16's dynamic program gives exact answers, and then test
non-symmetric perturbations with e17.

## 7. Round 12: permutation-symmetric sets in `𝔽_pⁿ` (2026-11-30)

**Question.** For `A ⊆ 𝔽_pⁿ` invariant under permuting coordinates (a union of composition
classes), do few 3APs force a subgroup `V` of codimension `poly(L)` with average self-overlap
`E_V μ_A∘μ_A ≥ L^δ` (so, by `exists_coset_card_mul_ge`, a coset of `V` with density `≥ L^δ·α`)?
Here `α = |A|/pⁿ` and `L = ln(e/α)`. Following the parallel round-12 note
(`docs/BIGJUMP_GENERAL.md`), "few" must mean `r3 ≤ α^c` or 3AP-free: the constant-ratio version is
false in general, and §7.3 shows it is false even for symmetric sets once `p ≥ 29`.

**Answer: yes, for symmetric sets, for every odd prime `p`. The reason is blunt: few 3APs force the
dimension itself to be small.** Theorem S below gives `n ≤ C_p L³`, so `V = {0}` (codimension
`n = O_p(L³)`) has average self-overlap `1/α = e^{L-1} ≥ L^δ`. Equivalently, a symmetric set with
`r3 ≤ α^c` has density `α ≤ exp(-c_p n^{1/3})`. This is a statement about symmetric sets only and
says nothing new about general sets (§7.5).

### 7.1 Theorem S

Write `f = 1_A`, `f̂(ξ) = E_x f(x) ω^{-ξ·x}`, `Λ = E_{x,d} f(x)f(x+d)f(x+2d) = Σ_ξ f̂(ξ)² f̂(-2ξ)`,
and `r3 = Λ/α³`. Let `ν` be the law of `Σᵢ xᵢ mod p` for `x` uniform in `A`, and
`r3_diag = diagMass p ν = p·Σ_{s,e} ν(s)ν(s+e)ν(s+2e)` (Lean `diagMass`).

**Theorem S.** Let `p` be an odd prime and `A` symmetric, with `n ≥ pL` and
`β := (2epL)^{3/2}/√n ≤ 1/2`. Then `|r3 − r3_diag| ≤ 6pβ + p(e³L/n)^{L/2}`.

*Proof.* For each frequency `ξ`, let `a(ξ)` be its most frequent coordinate value (smallest on ties)
and `w(ξ) = n − #{i : ξᵢ = a}`. Write `class(a, w)` for the set of such `ξ`.
1. *Diagonal.* `w = 0` means `ξ = a·𝟏`, and `f̂(a𝟏) = α ν̂(a)`. So these terms sum to
   `α³ Σ_a ν̂(a)² ν̂(-2a) = α³ r3_diag`.
2. *Orbits.* `A` is symmetric, so `|f̂|` is constant on `Sₙ`-orbits of frequencies (Lean
   `sum_dot_perm`). The orbit of `ξ` stays in `class(a, w)` and has at least `C(n, w)` elements.
   Put `g_a = f·ω^{-aΣx}`; then `f̂(a𝟏 + η) = ĝ_a(η)`, and `η` has exactly `w` nonzero coordinates.
   So `Σ_{class(a,w)} |f̂|² ≤ W_w(g_a)`, the level-`w` Fourier weight of `g_a`. Orbit averaging
   (Lean `card_orbit_mul_le_sum`) then gives `max_{class(a,w)} |f̂|² ≤ W_w(g_a)/C(n, w)`.
   Multiplication by `−2` maps `class(a, w)` onto `class(−2a, w)`.
3. *Level-`k` inequality.* For `|g| = f` and `1 ≤ k ≤ L`: `W_k(g) ≤ 2α²(2epL/k)^k`.
   Use `W_k = ⟨g, g^{=k}⟩ ≤ ‖g‖_{q'}‖g^{=k}‖_q` with `‖g‖_{q'} = α^{1−1/q}`. The
   general-product-space hypercontractivity theorem (O'Donnell, *Analysis of Boolean Functions*,
   Thm 10.21, minimum probability `λ = 1/p`; applied to real and imaginary parts, hence the
   factor `2`) gives `‖g^{=k}‖_q ≤ √2 ρ^{-k}‖g^{=k}‖₂` with `ρ^{-2} ≤ (q−1)p`. Take `q = 2L/k`.
4. *Off-diagonal, `1 ≤ w ≤ L`.* Bound by `Σ_a (W_w(g_{−2a})/C(n,w))^{1/2} W_w(g_a)
   ≤ 2^{3/2}pα³(β/w)^w`, using `C(n,w) ≥ (n/w)^w`. Summing over `w ≥ 1` gives `≤ 6pα³β`.
5. *Off-diagonal, `w > L`.* Here `w ≤ n − n/p` and `n/p ≥ L`, so `C(n,w) ≥ C(n,⌈L⌉) ≥ (n/L)^L`.
   Combined with Parseval (`Σ_w W_w(g_a) ≤ α`), these terms total at most
   `pα^{3/2}(L/n)^{L/2} ≤ pα³(e³L/n)^{L/2}`. Divide by `α³`. ∎

**Corollary (big jump for symmetric sets).** Lean `diagMass_ge_inv` gives `r3_diag ≥ 1/p` for every
`ν`. Suppose `r3 ≤ α^c ≤ 1/(2p)`. A 3AP-free `A` has `r3 = 1/(α²pⁿ)`, which satisfies this unless
`α²pⁿ < 2p`, and in that case `n = O(L)` directly. Then Theorem S forces `6pβ + p(e³L/n)^{L/2} ≥ 1/(2p)`,
so `n ≤ C p⁷ L³`. Hence `V = {0}` has codimension `O(p⁷L³)` and gain `1/α ≥ L^δ`. For `p = 3` the
floor is `3/4`, attained at `ν = (½, ½, 0)` (Lean `diagMass_three_ge`, `diagMass_three_half`), so
`r3 ≤ 1/2` already suffices.

### 7.2 Diagonal floors `δ_p = min_ν r3_diag`

Computed by exhaustive search over uniform weights on subsets, plus 300 multiplicative-weights
restarts:
- `δ_3 = 3/4` (proved in Lean).
- `δ_5 ≈ 25/27` (uniform on `{0,1,2}`).
- `δ_7 ≈ 7/9` (`{0,1,3}`).
- `δ_11 ≈ 11/16` (`{0,1,3,4}`).
- `δ_13 ≈ 0.695` (non-uniform).

These are numerical except for `p = 3`. A maximal 3AP-free `B ⊂ ℤ_p` gives `δ_p ≤ p/|B|²`, which
falls below `1/2` at `p = 29` (`|B| = 8`, `0.453`) and `p = 37` (`|B| = 10`, `0.370`). By Behrend,
`δ_p → 0`.

### 7.3 Limits of the symmetric statement (the constant-ratio version fails)

Take `A = {x : Σxᵢ ∈ B} ∩ T`, with `B` attaining `δ_p` and `T` a symmetric threshold set in
huge `n`. Then `r3 → δ_p·r3(T)` and `r3(T) → 1`. Steps 2 and 5 give, for any `V` of codimension
`r`, `E_V μ_A∘μ_A ≤ p + p^r/(αn)`: at most `p` from `span(𝟏)`, and every other normalized
coefficient is `≤ 1/(α·C(n,w)) ≤ 1/(αn)`. So `L^δ` needs `r ≥ log_p(αn)`, which is unbounded as
`n → ∞` at fixed `α`.

For `p ≥ 29`, symmetric sets with `r3 < 1/2` therefore have no `poly(L)` jump; the constant-ratio
target fails even among symmetric sets. Under `r3 ≤ α^c` these sets are excluded, because
`r3 ≥ δ_p/2`.

### 7.4 Exact checks (e22) and non-symmetric perturbations (e17 `perturb`)

`e22_symmetric.py` uses an exact DP over (clamped zero counts of `x`, `x+d`, `x+2d`; `Σx`, `Σd`).
- *Threshold sets at fixed `u ≈ 4`.* The gap `1 − r3` shrinks with `n`:
  - `p=5`: `0.48 → 0.25` as `n` goes `10 → 160`.
  - `p=3`: `0.73 → 0.46` as `n` goes `10 → 80`.
  
  The scaled gap `|r3 − r3_diag|·√n/L^{3/2}` stays within `0.30–0.50` for `p=5` and `0.46–0.67`
  for `p=3`. It creeps up slowly, which is consistent with Theorem S up to that slow drift; the
  constants are not optimized. The coordinates needed to double the density grow like `√n`
  (`p=5`: `4 → 11`).
- *Diagonal family (`p=7`, `B={0,1,3}`, `u ≈ 3`).* `r3` rises `0.59 → 0.72` toward `7/9` as `n`
  goes `10 → 160`. The coordinates needed to double the density grow `5 → 20`, while the
  hyperplane `Σx = s` gives a fixed gain of `7/3`.

`e17_planted_fp.py p n seed perturb` (`𝔽₅⁸`, `𝔽₇⁷`) tests:
- weighted thresholds `Σ wᵢ[yᵢ=0] ≤ t`;
- 5% point swaps;
- the diagonal family, and the same with `Σyᵢ` replaced by a random linear form with half its
  coefficients zero.

All perturbations track their symmetric parents closely:
- `r3` within `0.04`.
- One-round gains equal adaptive gains to 2 decimals at `r ≤ 2`.
- `E_V h` lower-bounds the gain.
- Diagonal families gain `log₂(p/|B|)` at codimension 1 (`1.22` bits for `p=7`, `0.74` for
  `p=5`).
- The non-symmetric `diag-lin` gains slightly more at `r = 3, 4`.

At these sizes `th ∈ {0,1}`, so the weighted perturbation barely changes the set (identical for
`p=7`).

### 7.5 Angles tried (12)

1. Type-class / multinomial counting of 3APs: this gives `r3_diag` as the main term.
2. Symmetric Fourier analysis by orbit (`card_orbit_mul_le_sum`, `sum_dot_perm`).
3. Krawtchouk / level decomposition around `a·𝟏`, with the shifted functions `g_a`.
4. Hypercontractive level-`k` inequality on `𝔽_pⁿ` (step 3).
5. Fixing coordinates to a common value: gains grow only like `√n` per doubling (e22), so this is
   useless as `n → ∞`, but Theorem S makes `n` small anyway.
6. Entropy / concentration of types: an Edgeworth heuristic predicts that deficiency needs
   `n ≲ u³`, matching Theorem S.
7. Reduction to 3AP-poor weights on the simplex: `δ_p`, Schur for `p=3`, power mean for all `p`.
8. 3AP-free `B ⊂ ℤ_p` diagonal sets: the counterexample to the constant-ratio version (§7.3).
9. A Lean-checkable bound on the self-overlap ceiling `p + p^r/(αn)` (pen-and-paper only).
10. A Schoen-type count for symmetric sets: no advantage over the direct diagonal term.
11. Partial symmetry (invariance under a large subgroup of `Sₙ`): steps 2–5 need only orbits of
    size `≥ C(n,w)`, so a subgroup acting transitively on `w`-subsets for `w ≤ L` suffices. This
    is not pursued further.
12. Non-symmetric perturbations (e17): no qualitative change at testable sizes.

### 7.6 What remains

- **General sets in `𝔽_pⁿ`.** The proof uses symmetry twice: to bound single coefficients via orbit
  size, and to collapse all large coefficients onto `span(𝟏)`. General sets have no orbits, and
  the parallel note's counterexample (`({0,1}^m × 𝔽₃^{n−m}) ∩ random`) shows the right statement
  must use `r3 ≤ α^c`. A general proof would need a structural replacement for orbits, for example
  an almost-periodicity or sifting argument producing the subgroup.
- **Integer transfer.** There is no analogue: `ℤ/N` has no coordinate permutations. The nearest
  integer models are "sphere states" (functions of a Bohr-set type), which already have the paid
  shape. The missing piece is unchanged: a one-round self-correlation (paid) step on Bohr sets
  giving `ρ' ≥ λ₀(α/α')^{C₀}ρ` with `C₀ = O(1)`. Theorem S does not supply it.
