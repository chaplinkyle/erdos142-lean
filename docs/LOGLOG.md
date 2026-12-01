# Removing the `log log` from the integer bound (angles 1 + 2 of `docs/ANGLES_50.md`)

*Written 2026-11-30. Lean: `Erdos142Lean/KelleyMeka/LogLog.lean`, `LogLogPaid.lean`.
Numerics: `docs/experiments/e13_loglog_budget.py`.*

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
