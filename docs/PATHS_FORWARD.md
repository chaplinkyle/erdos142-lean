# Erdős 142: ten best paths forward (review of rounds 1–45)

*Written 2026-12-03, after Kyle stopped the round-by-round work. Sources: `docs/LOGLOG.md` §0
(R1–R90), `docs/BIGJUMP_GENERAL.md` §§1–50 (cited as BJ §n), `RaghavanVolume.lean`, and a
re-read of Raghavan, arXiv:2603.27045 (HTML, Prop. 4.2, Thm 4.9, Lemma 4.10). Notation:
`ℒ = log(1/α)`, `d` = rank of the current Bohr / theta-Bohr window, `p ≍ ℒ` the Kelley–Meka
moment, `K` the doubling constant fed to Croot–Sisask.*

No claim here is "first", "only" or "novel". The elementary inequalities in §2 are standard
(Markov / Hölder / Brunn–Minkowski); what is new to this repo is how they are applied to the
residual. Nothing below is a proof of the log-log-free `1/6` bound.

## 0. Plain-language summary

The extra `log log` comes from one repeated cost. At every step the argument has to make its
current "window" (a Bohr set) a little narrower in **every** one of its `d` directions, by a
factor about `1/d`. Doing that `ℒ` times in `d ≈ ℒ⁵` directions costs `ℒ⁶ log ℒ` instead of
`ℒ⁶`, and that extra `log ℒ` is the `log log N`.

Looking across all 90 failed routes, they hit the same wall. A `d`-dimensional window grows by
a factor `(1+δ)^d` when you add a `δ`-sized copy of itself to it, so "nearly closed under
addition" forces `δ ≲ ℒ²/d`. Every route either ran into that fact directly, or moved it into
Fourier language, where it shows up as energy spread over all old directions.

The review found three ways to save the one missing `log ℒ`:
* make each narrowing a constant;
* add `log ℒ` times fewer new directions per step;
* make most steps big jumps, so they pay for themselves.

It also found a new split of the hard case. When the region where the set is over-represented
is shaped like a box, it can be used directly at a tiny cost. Lean now proves that the
measurements force such a box to be low-dimensional. So the narrowing is needed only when that
region is spread out like dust. Paths 2 and 4 attack the two kinds of dust (regular combs and
irregular scatter).

## 1. Root cause and shared assumptions

### 1.1 The common root cause: rank–scale doubling

`ℤ/N` (with `N` prime) has no subgroups, so every ambient is a rank-`d` Bohr or theta set. In
the continuous model, Brunn–Minkowski gives, for every `A ⊆ B`,

    |A + δB| / |A|  ≥  (1 + δ(|B|/|A|)^{1/d})^d  ≥  (1+δ)^d .

Raghavan's Theorem 4.9 (Croot–Sisask) costs `log(1/ξ) = O(k²ε⁻²ℒ(η) log 2K)`, and the sifted
sets `A₁, A₂` of Lemma 4.5 have density `α^{O(ℒ)}`. So the budget is `log K = O(ℒ²)`, which forces
`d log(1+δ) ≤ O(ℒ²)` (Lean `rank_log_le_of_dilate_doubling`), i.e. `δ ≲ ℒ²/d = ℒ^{-3}`. This is
item 7 of the BJ §44 shrink table, and it is optimal up to the `ℒ²` for any CS step in sumset
form. (The Bohr-set version needs the usual GAP / Freiman-model approximations. It has not been
checked line by line.)

The same law reappears in every refuted route:
* translates and Gaussians: R14, R16, R43, R44;
* dilates and products: R67, R69, R71, R74, R76;
* GAP and torus coordinates: R75, R81, R82;
* Bogolyubov–Ruzsa: R85;
* reshaping: R88.

On the Fourier side it is "spread energy on the old dual":
* R19, R30–R37 (diffuse annulus);
* R52, R57–R66 (cascades);
* R73, R77–R80 (`L^p` → GLC);
* R83–R90 (old-span case).

One more illustration: Freiman-lifting a rank-`d` box into `𝔽_q^d` without wrap-around needs
`q > 2L_i`. That costs density `2^{-d}`, which is the same law again.

### 1.2 Assumptions every failed route shared

| # | shared assumption | consequence |
|---|---|---|
| A1 | One ambient is carried through the whole iteration. Its rank accumulates to `d ≍ ℒ⁵`, and every old direction is charged at every step | the cost is `Σ_i d_i log(1/λ_i)` |
| A2 | Almost-periodicity is used in sumset form (`|A₂+S| ≤ K|A₂|`), or through its spectral shadow | Brunn–Minkowski: `δ ≲ log K / d` |
| A3 | Progress is measured by the log-volume of a *structured* window | the information cost is only `O(ℒ²)` per step (§2.1), against `d log d` charged |
| A4 | Increments have size `σ = 1 + Θ(1)` | `≍ ℒ` steps, each paying item 7 |
| A5 | Births per step are `ℒ(η)·log K = ℒ²·ℒ² = ℒ⁴`, pinned by sifting at `p ≍ ℒ` | rank `ℒ⁵` |

New routes should break at least one of these. The ten paths below say which.

### 1.3 Three levers, each sufficient (exponent bookkeeping, Lean)

Final log-volume is `≈ (#paying steps) × (rank) × log(1/shrink)`. Saving one `log ℒ` in any
factor removes the `log log`:

* **shrink:** constant shrink gives volume `exp(O(ℒ⁶))` (`volume_exp_le_of_const_radius`,
  `volume_exp_le_of_full_rank_const`);
* **rank:** Raghavan's radius `e^{-Cℒ log ℒ}` with rank `d(1+log(ℒ+1)) ≤ Mℒ⁵` also gives
  `exp(O(ℒ⁶))` (**new** `volume_exp_le_of_log_radius_small_rank`);
* **steps:** a paid chain `ρ' ≥ λ₀(1/σ)^{C₀}ρ` (`paid_radius_chain`), i.e. the paying
  increments are big jumps.

Amortising over steps does *not* help in its natural form. Every step already has
`d_i ≥ M = ℒ⁴` and `λ_i ≤ 1/d_i`, so `Σ d_i log(1/λ_i) ≥ nM log M` (**new**
`sum_rank_log_ge_of_shrink`; compare R70).

## 2. New Lean (axiom-clean, `RaghavanVolume.lean` §51, in `scripts/AxiomCheck.lean`)

| theorem | content |
|---|---|
| `sum_mul_pow_le_of_le` | if `0 ≤ h ≤ H` on `E` and `w ≥ 0`, then `Σ_E w h^p ≤ w(E) H^p` |
| `log_inv_measure_le_of_moment` | if `m ≤ ν H^p`, then `log(1/ν) ≤ p log H + log(1/m)` |
| `box_rank_log_le_of_moment` | a box of relative measure `s^r` carrying moment `m` has `r log(1/s) ≤ p log H + log(1/m)` |
| `rank_log_le_of_dilate_doubling` | `(1+δ)^d ≤ K ⇒ d log(1+δ) ≤ log K` |
| `volume_exp_le_of_log_radius_small_rank` | log radius plus rank budget `/(1+log(ℓ+1))` gives `exp(2M(log 4 + C)ℓ⁶)` |
| `sum_rank_log_ge_of_shrink` | amortisation floor `nM log M ≤ Σ d_i log(1/λ_i)` |

### 2.1 The localisation budget (why A3 is wasteful)

Let `h = μ_A∘μ_A` be normalised relative to the window, so `h ≤ 1/α`. Suppose `E` carries a
fraction `θ` of `‖h‖_p^p ≥ (1+ε)^p` (Kelley–Meka). Then `ν(E) ≥ θα^p` and
`log(1/ν(E)) ≤ pℒ + log(1/θ) = O(ℒ²)`. If `E` is box-like, narrowed by `s` in `r` directions,
this gives `r log(1/s) ≤ O(ℒ²)` (`box_rank_log_le_of_moment`). So at `s = 1/poly(d)` we have
`r ≲ ℒ²/log ℒ`.

Averaging gives `E_{a∈A} |A∩(a+E)|/|E| = |A|⟨μ_A∘μ_A, μ_E⟩`. So a box-like superlevel set is
*directly* a `(1+ε/2)` density increment on a translate of an anisotropic window, at log-volume
cost `O(ℒ²)` per step. No Croot–Sisask is needed, and there is no item 7. This is the
translate alternative of Raghavan's Lemma 4.8(2), extended from dilates to anisotropic boxes.
The full increment in theta-Bohr form is on paper only: the averaging identity, the passage from
`ν` to the counting measure, and the box approximation of `E` are not yet in Lean.

## 3. Ranked table

Score = likelihood × payoff (each 1–5; these are judgement calls, not measurements).

| rank | path | breaks | L | P | score |
|---|---|---|---|---|---|
| 1 | Superlevel-shape dichotomy (box / periodic dust / aperiodic dust) | A2, A3 | 3 | 5 | 15 |
| 2 | Harmonic combs: high harmonics at constant width as new frequencies | A2 | 3 | 4 | 12 |
| 3 | Finish `FormCoordQ` + Gaussian divisibility on `ℤ/N` in Lean | (enabling) | 4 | 3 | 12 |
| 4 | Count-neutrality of aperiodic fine-scale dust | A2 (uses 3APs) | 2 | 5 | 10 |
| 5 | Paid big jumps at item 7 (σ′-paid doubling) | A4 | 2 | 5 | 10 |
| 6 | Dilation ladders: the `ξ ↔ 2ξ` coupling of the 3AP count | A2 | 1.5 | 4 | 6 |
| 7 | Obstruction-preserving sandbox (torus / Gaussian model with `d ≫ ℒ²`) | (testing) | 4 | 1.5 | 6 |
| 8 | Births-side saving: `ℒ⁴/log ℒ` new frequencies per step | A5 | 1 | 5 | 5 |
| 9 | Information-cost iteration over sifted (spread) ambients | A1, A3 | 1 | 5 | 5 |
| 10 | Exponent trade-off as a formal stepping stone | (formal) | 4 | 1 | 4 |

## 4. The paths

### Path 1. Superlevel-shape dichotomy

*Status (2026-12-03, BJ §51).* Developed. The dichotomy is now stated with a paid curve
(`κ(ω) ≤ d(C₁ + C₀ log σ)`). The box case gives an increment by averaging alone, with no
Croot–Sisask, no Chang and no item 7. Its finite-sum skeleton is in Lean
(`SuperlevelBox.lean`: `box_case_increment`, `superlevel_weight_ge`, `window_log_cost_le`,
and the rest). The Gaussian cost identity and the `O(d)` step cost under conditions 1–2 are
paper only. The dust case is characterised by (D1)–(D6): large, porous, flat under cheap
smoothing, with high-pass `L^p` mass `≥ (αε/4)^p/2`. The dust case is condition (3) on
porous superlevel sets, and it is open; it is handed to Paths 2 and 4.

*Plain language.* Kelley–Meka find a region where pairs of the set are over-represented. If that
region is shaped like a box, we can just zoom in on it, and the measurements force the box to be
cheap. The expensive narrowing is needed only when the region is spread out like dust.

*Idea.* Let `E = {h ≥ 1+ε/2}` in `L^p(ν)`, with `ν(E) ≥ α^{O(p)}`. There are three cases.
* **(i) Box-like** (`E` is approximated by a theta window): pay `O(ℒ²)` (§2.1).
* **(ii) Periodic dust:** `E` correlates with a high harmonic. Go to Path 2.
* **(iii) Aperiodic dust.** Go to Path 4.

Seed 7 (spectral-rank dichotomy plus reshaping, BJ §50(h)) is case (i). The budget explains why
the anisotropic subcase is cheap.

*Why it escapes.* Case (i) never uses sumset-form almost periods (A2). It charges only
information cost (A3).

*First lemma.* **Box increment.** Let `W` be a theta-Bohr window (FormData) with
`ν(W △ E) ≤ ε ν(E)/4`. Then `A` has density `≥ (1+ε/4)α` on a translate of `W`. Moreover
`log(μ(B)/μ(W)) ≤ pℒ + O(1)`, and the iteration continues on `W` with unchanged rank.

*In the repo.* `box_rank_log_le_of_moment`, FormData anisotropic widths (BJ §37, §48),
`reshape_volume_eq_of_prod`, `volume_exp_le_of_spectral_rank`, and the e-series superlevel
experiments (e44–e49).

*Main risk.* Hard examples may make `E` spread. In that case this path is a genuine reduction,
not the whole answer. "Box-like" also needs a robust, checkable definition (a John-ellipsoid or
covariance test).

*Next round.* Write the box-increment lemma on paper in theta-Bohr form. Then measure the shape
of `E` for 3AP-free sets in high-rank models (Behrend shells, products, greedy 3AP-free sets) by
covariance rank and volume ratio. Finally, state the trichotomy with explicit thresholds.

### Path 2. Harmonic combs (seed 1)

*Status (2026-12-03, BJ §52).* Developed. A comb window (`ν` plus `|J|` harmonics at constant
width `c`) has relative mass `c^{|J|}(1+E_J)` and costs `κ(ν) + |J|·log(1/c)`: `O(1)` per harmonic,
like a birth (Lean `exp_tail_le`, `comb_mass_le` for the 1-D Poisson tail; product form paper).
Spectral positivity (`ĥ ≥ 0`, `ν̂ ≥ 0`) makes the comb average at least `(β₀ + 2γ_c Σ_J c_ξ)/(1+E_J)`.
That gain is linear in the harmonic correlations (Lean skeleton `comb_numerator_ge`,
`comb_ratio_ge`). The main risk below is resolved for products. A product-like fine bump in all `d`
directions needs only `⌈√(log(1+ε)·pd/8)⌉ = O(ℒ³)` harmonics, not `d`, because the `L^p` bump is
quadratic in the amplitudes while the comb gain is linear (Lean `exists_comb_births`). So product
combs are box case. A single combined harmonic and random projections fail (high-weight characters).
Dissociated fine spectra of size `n` need `O(√(pn))` births (Rudin; paper). Dust is split into
*periodic* (some fine, ν-dissociated family of `≤ ℒ⁴` harmonics carries `ℓ¹` correlation above
threshold; handled here) and *aperiodic*: (AP1) spread spectrum of effective size `≫ ℒ⁷`, or (AP2)
structured non-dissociated fine spectrum. Aperiodic dust goes to Path 4. Open items: the baseline
(B0) `β₀ ≥ 1 − 2^{-8}` in Bohr/theta form, and `E_J` for non-independent old directions.

*Plain language.* Asking "is the phase close to a multiple of 1/k" picks out evenly spaced teeth
that cover a constant fraction of the window. That is cheap. The previous accounting priced it
as "make the window k times narrower", which is expensive.

*Idea.* Take `kγ` at constant width `c` inside a window of width `ρ` in `γ`. When `kρ ≫ 1` and
there is no short relation (Theorem Q), this is a comb of relative mass `≈ c`, not a dilate of
mass `1/k`. BJ §50.2 / `harmonic_all_dir_cost` price a harmonic as a narrow dilate. As a comb it
costs `O(1)` log-volume per harmonic, the same as a birth. Periodic Gaussians convolve exactly,
so divisibility holds.

*Why it escapes.* The comb is an honest Bohr set with one more frequency. There is no sumset
hypothesis, and old widths are untouched.

*First lemma.* **Comb mass.** For the theta window `Θ_ρ(γx)·Θ_c(kγx)` with `kρ/c ≥ C√ℒ`, the
relative mass is `c(1 + O(e^{-π(kρ/c)²}))`. This is a Poisson summation, using the repo's
n-dimensional Poisson. Then **comb increment:** a high-harmonic coefficient `≥ η` of the bump
gives a `1+Ω(η)` increment on the comb.

*In the repo.* ThetaBohrForm n-dim Poisson (BJ §37), GLC births (BJ §17, §30), Theorem Q placement
(BJ §48), `harmonic_one_dir_ratio`.

*Main risk.* (Original; resolved for products in BJ §52.5.) A product-like fine bump in all `d`
directions needs `d` births per step, so the rank doubles each step. Combs pay only when the fine energy sits on `poly(ℒ)` harmonics.

*Next round.* This is round 46 as planned. Prove comb mass. Then test, on the torus model, how
often the fine-scale `L^p` energy of 3AP-poor sets concentrates on few harmonics.

### Path 3. Finish conditions 1–2 in Lean (enabling)

*Plain language.* This is the plumbing. It is not the breakthrough, but once it is in place any
of the other ideas plugs straight in.

*Idea.* Prove `FormCoordQ` (re-smoothing of born frequencies, with size control) and Gaussian
divisibility on `ℤ/N`. Then Raghavan's items 1–6 and 9 become constant, and item 7 is the only
non-constant factor.

*Why it matters.* It turns Paths 1, 2, 4 and 5 into drop-in replacements for item 7.

*First lemma.* Hook the §48 packing factor to `gColl`. Then treat births as enlarged FormData
(the planned Lean round).

*In the repo.* `glc_form_sized` (conditional), `exists_basis_of_primitive`,
`FormCoords.ofPosDef`, `form_tail_le_prod`.

*Main risk.* Engineering size. Gaussian divisibility on `ℤ/N` is still a sketch.

*Next round.* The Lean round that was queued before the stop.

*Status (BJ §53).* `E_J` for dependent directions: Lean bound under a long-relation hypothesis.
(B0) reduced to (REG_ν) (core-density regularity), Lean CS/positivity bounds; the theta-ambient
outward-bias branch is open. `FormCoordQ` for births: `ratio` and `size` in Lean, fixed-ε `smooth`
proved false; remaining fields (F1) slack ladder and (F2) short-relation branch. Rank-one Gaussian
divisibility on `ℤ/N` in Lean; higher rank on paper. Note: divisibility does not give (REG_ν), which
narrows §44.3's claim that items 1–6 become constant.

### Path 4. Count-neutrality of aperiodic dust

*Plain language.* If the over-represented region is irregular scatter with no rhythm, it should
look random at fine scale. Random-looking structure cannot be what stops the set from having
3-term progressions.

*Idea.* Case (iii) of Path 1. Suppose the blob centres of `E` have no large Fourier coefficient
at any harmonic in the fine dual ball. Then the fine-scale part of `h` is count-neutral, so it
cannot carry the KM bump. This upgrades R45 / e41 (numerically count-neutral, `1.0034`) to a
deterministic statement.

*Why it escapes.* It uses 3AP structure rather than translation invariance.

*First lemma.* **Fine-scale neutrality.** If `|ω̂| ≤ τ` on the fine annulus, then
`‖h‖_{L^p(ν)} ≤ ‖h∗μ_{B_s}‖_{L^p(ν)} + O(τ·poly(ℒ))`.

*In the repo.* R45–R47, e41, the blob-field transference (BJ §31).

*Main risk.* Spread structures that are neither blobs nor combs ("random waves") are not covered.
It is not known whether they can carry the bump.

*Next round.* Prove neutrality for blob fields. Then run e41-style numerics on random-wave
superlevel sets.

*Status (BJ §54).* Reframed: in the dust case the high-pass part carries the whole deficit
(`‖h_f‖_{2k} ≥ 0.289`), so the target is "fine `L^{2k}` mass gives a paid window". (AP1) is
periodic for any spectrum size (Chang plus Rudin, `O(ℒ³)` births; group model, paper). (AP2a) is
handled by a Chang-span / GAP comb, conditional on a Theorem Q quotient at scale `√s`. Open:
(AP2b), small Fourier coefficients (`< C_Chℒ^{-3}`) with high additive energy, and the relative
versions. Lean: `DustNeutral.lean` (odd-moment coarse bound, deficit arithmetic, Chang level
count, R45 identity).

### Path 5. Paid big jumps at item 7

*Plain language.* A step that raises the density a lot pays for its own narrowing. Only the small
steps are a problem.

*Idea.* In Raghavan's Prop. 4.2, item 7 is used only in the final case (after Lemma 4.5), and
there the gain is `σ′`, the sifting level. With Path 3 in place, that step costs
`c^{O(log σ′)}·(c/d)`, which is paid once `σ′ ≥ d^κ`. So log-log-free follows if the
small-`σ′` final-case steps number `O(ℒ/log ℒ)`. With Path 1, only spread-`E` steps count.

*Why it escapes.* It breaks A4 rather than A2.

*First lemma.* A counting lemma: the number of final-case steps with `σ′ < ℒ^κ` and spread `E`
is `O(ℒ/log ℒ)`, via a potential that drops by `log ℒ` at each such step.

*In the repo.* `paid_radius_chain`, `card_late_le`, `prod_shrink_ge_sparse`, (O2)/(D).

*Main risk.* This is (D) in new clothing. Behrend-type shells do give big jumps; general sets are
unknown.

*Next round.* Instrument the e-series to record `σ′` per step.

*Status (BJ §55).* Big steps (`σ ≥ ℒ^{c′}`) pay item 7 and number `≤ ℒ/(c′ log ℒ)` (Lean).
`Σ log σ ≤ ℒ` does not bound small steps (Lean counterexample). The moment ladder at `3p` (Lean
truncation) turns every step with `‖h‖_{3p} ≥ ℒ^{c′}` into a paid big jump (paper) and leaves
bounded-height steps. (AP2b) is not shown to force a big jump; the blob-field model is a
bounded-height heuristic. BSG/Freiman costed: `α^{O(1)}` losses. Open: (BH), the count of
bounded-height (AP2b) dust steps. Lean: `BigJumpLadder.lean`.

### Path 6. Dilation ladders

*Plain language.* A 3-term progression links each frequency `ξ` to its double `2ξ`. So fine-scale
structure that matters for the count has to line up along chains `ξ, 2ξ, 4ξ, …`, and each chain
is one-dimensional.

*Idea.* The count `Σ 1̂_A(ξ)² 1̂_A(−2ξ)` couples `ξ` with `2ξ`. Show that the deficit in the fine
annulus sits on `poly(ℒ)` ladders, and capture each ladder with combs along one direction.

*Why it escapes.* It reduces isotropic energy to few directions by using the equation itself.

*First lemma.* A ladder decomposition of the fine-annulus deficit.

*In the repo.* (D_full) `2^{-J}` cascades (BJ §39–§40), e46–e49.

*Main risk.* The deficit may spread over `ω(poly ℒ)` ladders. Speculative.

*Next round.* A numerical ladder test on the e46 cascades.

*Status (BJ §56).* The identity forces `(γ, 2γ)` edges, not chains (paper). Half-ladders into
the large spectrum are paid: half-ladder Chang (Lean) plus a comb, conditional on (Q_s). Ladders
would cost `O(1)` per rung (Lean dissociation of `2^j`). KM energy is dilation-blind (Lean).
e50: no `×2` ladders in greedy 3AP-free sets; ladders appear only under digit dilations in
base-3/Behrend sets, which are large-coefficient (box) type. Open: (BH′), the doubly-small pairs
carrying `≥ 0.082` of the fine deficit. Lean: `DoublingLadder.lean`.

### Path 7. Obstruction-preserving sandbox (seed 5, recast)

*Plain language.* We need a toy world that still has the real difficulty. Finite-field spaces and
special choices of `N` both remove it, so they are the wrong toys.

*Judgement.* Neither of these serves:
* `𝔽_q^n` has `V+V=V`, which is exactly the obstruction removed (Raghavan Thm 1.5 already gives
  `1/5`).
* Structured `N` does not help. `r₃([N]) ≤ r₃(ℤ/M)` for any `M ≥ 2N+1`, so `M` can be chosen
  freely, but `ℤ/M` is cyclic and generic characters have trivial annihilators.

The right sandbox is the torus or Gaussian model at resolution `ρ` with `d ≫ ℒ²`.

*Next round.* Package e24–e49 as a single benchmark for Paths 1, 2, 4 and 6.

*Status (BJ §57).* Model defined: TG-0 / TG-d with size (S) and bounded height (BH), both shown
necessary by explicit (BH′) sets (sparse random 3AP-free sets fail (S); periodic lifts fail (BH)
and are §55 big jumps). Excluded under the model: `o(ℒ^{1/2})` dissociated sets or ladders (Lean
Chang `ℓ²`), Bohr duals of complexity `≲ ℒ log ℒ` (height, Lean core), and product constructions
(`O(ℒ^{-2})`). Open: carriers of intermediate complexity; no obstruction constructed. Lean:
`WeakPairs.lean`; numerics e51.

### Path 8. Births-side saving

*Plain language.* Instead of cheapening the narrowing, add fewer new directions per step. Saving
the same `log ℒ` there also works (proved in Lean).

*Idea.* `volume_exp_le_of_log_radius_small_rank`: births `ℒ⁴/log ℒ` per step suffice even with
Raghavan's radius.

*Main risk.* `ℒ⁴ = ℒ(η)·log K` is pinned by Hölder lifting at `p ≍ ℒ` (one needs
`α^{-1/p} = O(1)`), which forces sifted density `α^{O(ℒ)}`. The saving needs a Chang lemma that
counts only new directions modulo the old dual, or a new sifting.

*Next round.* Audit which of the `ℒ⁴` births in Lemma 4.10 are old-dual harmonics.

*Status (BJ §58).* Raghavan's step keeps `ℒ⁴` births: Chang is sharp at constant threshold, the
literature improvements don't apply there, and `p ≍ ℒ` is optimal in the accounting model. Lean:
only small-gain steps need `ℒ⁴/log ℒ` births (mixed budget with big jumps). Group-model spectral
route: the raised Chang level puts the paid sub-cases in budget, and low-dimensional (BH′)
carriers are spectral-window big jumps. Open: (BH″), carriers of dimension `> ℒ⁴`. Lean:
`BirthBudget.lean`.

### Path 9. Information-cost iteration (seed 2, recast)

*Plain language.* The measurements cost only `ℒ²` per step, but the structured window costs
`d log d`. Iterating on the measured regions themselves would close that gap.

*Idea.* Iterate over sifted measures (as in Raghavan's iterated sifting), keeping structure only at
the end.

*Main risk.* Sifted ambients lose translation invariance (R47), and dense models are expensive
(R48). Success would go far past `1/6`, which signals how hard this is.

*Next round.* Bound the 3AP count in a sifted measure in terms of its Rényi-2 cost.

*Status (BJ §59).* The measured step is cheap (`O(ℒ²)`, Lean §51) for every `A`. Continuing needs
a two-scale count, and its companion (almost-periods of the ambient) costs at least the ambient's
spectral dimension in every ambient (Lean core `SiftedAmbient.lean`), and `(d/2)log d` per step
for spread ambients. So a non-Bohr ambient reproduces the `log log`. A Rényi-2-only 3AP baseline is
ruled out (Behrend), answering the "next round" item in the negative. Full capture of (BH″)
carriers costs `≥ δ²ℒ⁴/2` in any ambient; partial capture is not excluded. Open: (MA1) forgetting
ambients, (MA2) one-scale counting, (MA3) non-translational almost-periods. Lean:
`SiftedAmbient.lean`; numerics e52.

### Path 10. Exponent trade-off (seed 6)

*Plain language.* A log-log-free bound with a smaller exponent is easier, but it would be weaker
than what is already published.

*Judgement.* `exp(−c(log N)^{1/7})` is weaker than Raghavan's
`exp(−c(log N/log log N)^{1/6})` for large `N`. So log-log-free `1/7`, `1/8`, or Bloom–Sisask's
`1/9` pushed toward `5/41`, are not literature improvements. Their value is a fully Lean-verified
chain. (Whether a Lean formalisation of Kelley–Meka already exists elsewhere was not checked.)

*Next round.* Only if formal verification becomes the goal.

*Status (BJ §60).* Every `θ < 1/6` without `log log` is in Lean as an immediate corollary of the
Raghavan-shape bound (`kelley_meka_explicit_lt_sixth`). `1/7` was already there, and `5/41 < 1/7`.
So the trade-off stepping stone is complete, and only `1/6` itself remains, conditional on
`LogLogFreePaidStep` (Lean) or, on paper, on (BH″) + F5 + F6 (+ the §51 box conditions), or on
(MA1)–(MA3). Lean: `ExponentTradeoff.lean` (also the gauge interpolation
`volume_exp_le_of_partial_saving`).

## 4b. Where we stand after all ten paths (2026-12-03)

* **Proved in Lean:**
  * the unconditional bounds `1/12`, `1/9`, `1/7`, `1/6`·`log log`, and every `θ < 1/6`;
  * the conditional wrappers for `log log`-free `1/6`;
  * the volume levers;
  * the per-path skeletons (BJ §§51–60).
* **Paper only:**
  * the box-case `O(d)` cost (conditions 1–2);
  * the deficit transfer;
  * (AP1);
  * the moment ladder;
  * the spectral-window assembly;
  * Theorem 59.4's assembly;
  * the spread-ambient `(d/2)log d` count.
* **Conditional:** (AP2a) and half-ladders (Theorem Q / (Q_s)).
* **Open mathematics:** (BH″) on the spectral route, or (MA1)–(MA3) on the measured route. Both
  are refinements of R16.
* **Next three rounds:**
  1. (BH″) construct-or-exclude: does a (BH″) carrier contain a dissociated set of mass `≥ ε`?
  2. Formal plumbing F2 + F4, so that `LogLogFreePaidStep ⇐ (BH″) ∧ F5 ∧ F6` is a single Lean
     implication.
  3. (MA1) forgetting ambients, by numerics and Theorem 59.4 across several steps.

## 4c. Round 1: settling (BH″) (BJ §61, 2026-12-04)

*Status.* **Sharp reduction, not settled.**
* Bloom's weighted large-spectrum theorem (J. LMS 2016, Thm 4.1), run greedily, bounds the
  `ĥ`-mass at every level `t ≥ t₀ ≈ 2³⁰ℒ⁻⁶log²ℒ` whenever no `D₁`-dimensional piece has mass
  `κ = 2·10⁻⁷`: `m(t) < max(2κ, 2²⁸κℒ_B/(tD₁))`. If such a piece does exist, Lemma 58.6 gives a
  paid small step.
* So weak-weak pairs with `ĥ(γ) ≥ t₀` carry `≤ 0.036` of the `0.082` deficit.
* **Remaining gap (BH‴).** Deficit `≥ 0.041` on `γ` with `|μ̂(γ)| < 2¹⁵ℒ_B/D₁`, on mass
  `≳ ℒ³/log ℒ`, with no `D₁`-dimensional piece of mass `κ`.
* **Lean.** The greedy, level-mass and pair-sum core is in `CapSet/LargeSpectrumGreedy.lean`
  (axiom-clean), with Bloom's theorem as an explicit hypothesis.
* Thirteen angles are tabulated in BJ 61.6. The two that worked are the greedy weighted Bloom
  extraction and the mixed-pair bound. The next lead is Bloom–Sisask non-smoothing / spectral
  boosting.
* Round 2 (F2 + F4) is deferred until (BH‴) moves.

## 4d. Round 2: (BH‴) and arbitrary-gain paid steps (BJ §62, 2026-12-04)

*Status.* **Lean plumbing done; (BH‴) sharpened to one scalar, not closed.**
* **Lean `LogLogPaidGain.lean`.** Paid steps with gain `1 + 1/(2000q)` (budget `q` times larger)
  give the same `log log`-free `r₃` bound with `B·q⁶`. The §61 step `κ/2` fits with `q = 5000`.
  The old `LogLogFreePaidStep` is the case `q = 1`.
* **Faint–strong pairs are cheap** (`≤ 2¹³κ`, Lean `faint_strong_le`).
* **Remaining gap (BH‴).** Under (NW_κ), faint `ℓ³` mass `Σ_{0<ĥ<t₀}|μ̂|³ ≥ 0.044`
  (Lean `faint_pair_sum_le`).
* **Bloom–Sisask (arXiv:2007.03528)**, read in full at Prop 8.1, Thm 9.1, Prop 11.8 and
  Lemma 7.10, works at Roth scale: increments of rank `≥ α^{-1/k}`, with hidden
  `log(4/α)^{C}` factors. It is not usable at the KM scale `ℒ⁴`.
* Thirteen angles are in BJ 62.3. Niveau, Behrend and random families are excluded as
  counterexamples, with an open caveat that `dim_±` overcounts Bohr-rank-structured carriers.
* Round 3 (F2 + F4) is deferred.

## 4e. Round 3: Bohr-rank windows with paid radius (BJ §63, 2026-12-04)

*Status.* **Payment rule proved; concentration not forced; (BH‴) open.**
* **Lean `BohrRankWindow.lean`.** A window `⟨Λ⟩_X` (`|Λ| ≤ M`, `ℓ¹` length `X`) is a paid step
  in `LogLogFreePaidStepGain` if `8Xλ₀ ≤ (1+m/2)^{C₀}` (`window_radius_paid`,
  `cos_l1_combo_ge`). Short windows (`X = O(1)`) are in-chain. Long windows (`X ≈` rank, which
  is what Chang and Bloom produce) need gain `≳ ℒ^{4/C₀}` or the partial-saving gauge.
* **Correction to §62.** The §61 small steps are long windows. Their gain fits `LogLogPaidGain`,
  but their radius needs F3 (gauge iteration in Lean).
* **`ℓ³`-Chang (`chang_l3`).** Dissociated faint pieces carry `ℓ³ ≲ 2¹⁶ℒ⁻²log ℒ`, so the faint
  carrier needs `≳ ℒ²/log ℒ` dissociated parts. This does not give a short window.
* **Behrend.** Circle-method sketch: rank `O(ℒ)`, `dim_± = O(ℒ log ℒ)`, inside (NW_κ) windows.
  This resolves the Round-2 caveat.
* 12 angles in BJ 63.3. Round 4 (F2 + F4) is deferred.

## 4f. Round 4: F3 volume ledger; phases (BJ §64, 2026-12-04)

*Status.* **F3 ledger in Lean; long windows paid; (BH‴) open.**
* **Lean `KelleyMeka/Ledger.lean`.** `ledger_iteration` mixes small steps and big jumps paid in
  log-volume. `LedgerSupply K ⇒ r₃(N) ≤ 12N exp(-log 2·(log N/(K+4))^{1/6})` is one
  implication, with no `log log`. `window_cost_le` shows a long window (`X ≤ K₃u⁴`) costs
  `O(u⁵)`. This is standard Bourgain/Bloom bookkeeping (Bloom 2016 §7); no novelty claimed.
* **Still to instantiate:** `LedgerSupply` from anisotropic Bohr sets (width vectors, volume
  lemma, regularity, KM step with paid shrink).
* **Phases.**
  * Exact `𝔽₃ⁿ` sign rule `Re μ̂(γ)³ = (27/2)b₀b₁b₂`: deficit directions have one light coset.
  * Riesz-product designed phases cannot carry faint deficit.
  * Neither closes (BH‴). 12 angles are in BJ 64.3.
* F2 + F4 is deferred.

## 4g. Round 5: width-vector Bohr sets; one named hypothesis (BJ §65, 2026-12-04)

*Status.* **Ledger inputs in Lean; `WidthKMStep ⟹ bound`; (BH‴) open.**
* **Lean `Bohr/WidthVector.lean`.** Covering, the volume lemma
  `∏(δ/11)²|B_Γ(ρ/2)| ≤ |B_Γ(ρ) ∩ B_Λ(δ)|`, doubling `81^{|Γ|}`, shrink cost, and a regular
  scale, all for width-vector Bohr sets.
* **Lean `KelleyMeka/WidthLedger.lean`.** `WidthKMStep ⟹ LedgerRateSupply K ⟹ r₃(N) ≤
  12N exp(-log 2(log N/(K+4))^{1/6})` with explicit `K`. States, invariants, rank budget and
  volume accounting are all proved.
* **What `WidthKMStep` bundles.** The KM step on width-vector Bohr sets (standard on paper, not
  in Lean) plus the paid shrink ((BH‴) excluded, F5, F6). It is not yet *only*
  (BH‴) + F5 + F6.
* **Lean `CapSet/CosetSign.lean`.** `Re(b₀+b₁ω+b₂ω²)³ = (27/2)b₀b₁b₂`.
* **ℤ/N lift.** Deficit directions have flat-topped circle marginals. (BH‴) ⇐ (PD_d), positive
  dependence of `d ≤ M₀u⁴` light-arc events, *plus* (LV): the deficit sits at levels
  `≳ ℒ⁻⁴` (paper, conditional). Both are open.

## 4h. Round 6: `WidthKMStep` split; (PD_d) tested (BJ §66, 2026-12-04)

*Status.* **(a) ∧ (b) ⟹ bound in Lean; (PD_d) fails in a model class; next target: niveau sets.**
* **Lean `KelleyMeka/WidthSplit.lean`.** `KMStepPoly` (a: poly shrink `(c₁/u)^{C₁}`, Bloom §7
  format) and `PaidUpgrade` (b: step form of (BH‴) excluded + F5 + F6). The chain
  `widthKMStep_of_split` / `rothNumberNat_le_of_split` is proved. `card_lt_of_kmStepPolyAt`
  shows that (a) alone gives a rate affine in `log(1/θ_KM)`, which is the `log log`.
* **Lean `CapSet/ArcDependence.lean`.** It contains:
  * PD ⟹ gain;
  * the dyadic pigeonhole;
  * the level/rank budgets;
  * the `ℓ³ ≤ τℓ²` bound;
  * Bonferroni;
  * the shell box-gain cap `e^{s²/2}`.
* **(PD_d).** It fails for genuine deficit directions in microcanonical φ-shells (local-CLT
  numerics plus the Lean cap). Those models are not 3AP-free, so (BH‴) is untouched, but (PD_d)
  must use 3AP-freeness. There the increments live on niveau sets.
* **(LV).** It is not forced by pigeonhole or by Parseval.
* **Correction.** The first Round-6 shell run used non-deficit directions. It is superseded by
  `shell_phi.py`.

## 4i. Round 7: threshold-set ambients (BJ §67, 2026-12-04)

*Status.* **Threshold-set geometry in Lean; `ThresholdPairs ⟹ bound`; one-boundary L²
almost-periods are `d`-free; the `log log` re-enters through old cube walls or through depth.**
* **Lean `Bohr/Threshold.lean`.**
  * Size bound.
  * L∞ almost-periods (`T_s + t ⊆ T_{s−η}`).
  * The L² shift identity `Σ(f(x+t)−f(x))² = |G|/2 Σwᵢ²‖χᵢ(t)−1‖²` and the one-boundary
    crossing bound.
  * Regular threshold, double-counting transfer, step cost identity.
* **Lean `KelleyMeka/ThresholdStep.lean`.** `ThresholdPairs` (constant shrink `θ ≥ λ₀`, pair
  count) `⟹ WidthKMStep ⟹` log-log-free `1/6`; it meets `PaidUpgrade`.
* **Paper.**
  * Inside the Bohr-state ledger the old cube's `|Γ|θ` wall loss returns. Taking `E = A`,
    `ThresholdPairs` becomes a constant-width self-correlation statement.
  * In a threshold-state ledger the companion width is `ε^{3/2}/κ` under (CV_T), which is
    `d`-free and non-accumulating. The Lean-only bound has an extra `e^{-κ²/4}`. By Borell / Gaussian isoperimetry, no ambient beats `ε/√V`.
* **Numerics.**
  * Linear-term CV `≈ 1.4/√d` at `κ = 1`.
  * Single half-space (forgetting) ambient: about 2× the quadrant cost, saturating in depth.
* **Prior art.** Ruzsa niveau sets (1991), Green–Ruzsa, Sanders (2011), Croot–Łaba–Sisask,
  KM, Bloom–Sisask, quadratic level sets (arXiv:2409.07962). No novelty is claimed.

## 4j. Round 8: `ThresholdPairs` identified; energy criterion; gap 1 (BJ §68, 2026-12-04)

*Status.* **Audit hardened; `ThresholdPairs ⟺ PaidTranslate` (Lean); energy criterion (Lean);
gap 1 = constant-width non-uniformity of 3AP-free sets.**
* **Audit.** `check_axioms.py` fails on any Lean error line (including `error(code):`), on zero
  theorems, and below the committed floor `scripts/axiom_floor.txt` (1151). CI uses `pipefail`.
* **Lean `KelleyMeka/PairEnergy.lean`.**
  * `thresholdPairsAt_iff_paidTranslateAt`: `E` adds no generality. *Correction to §4i:*
    ThresholdPairs is the paid step itself, not a weaker hypothesis.
  * `EnergyStepAt ⟹ WidthStepAt` (collision count criterion).
* **Paper / numerics.**
  * Behrend spheres gain about 1.8 under a constant shrink of every old coordinate, for any `d`;
    they are paid.
  * Variance-reduction increments exist but need `k ≍ d` directions.
  * The 3AP deficit at constant `θ` only sees an exponentially small centre.
  * *Correction to §4h:* the `e^{s²/2}` cap holds for equal-variance (heavy-arc) boxes only.

## 4k. Round 9: non-almost-periodicity angles; localised energy ⟺ paid step (BJ §69, 2026-12-04)

*Status.* **Three sufficient criteria and one equivalence in Lean; the global energy criterion
is exponentially wasteful at constant width; gap = constant-width form of KM Question 6.2.**
* **Lean `KelleyMeka/EnergyCriteria.lean`** (12 theorems; floor 1163):
  * the energy expansion;
  * the small-sumset criterion `(1+g)|A+P| ≤ |B|`;
  * the averaged / random-`P` criterion;
  * `LocalEnergyStepAt ⟺ PaidTranslateAt`.
* *Correction to §4j:* `EnergyStepAt` sums over boundary translates. Its baseline for uniform
  `A` is `(1 − θ/3)^d`, so at large rank it is far stronger than the paid step. Use the
  localised form instead.
* Twelve angles are recorded in BJ §69.2: dense model, entropy, slice rank, spectral boosting,
  random `P`, removal, U² inverse, the Behrend dichotomy, counterexamples, sumsets, KM Q6.2 and
  Bloom–Sisask, and the KM `ℤ^r` lift. Each meets the Bohr boundary: regularity `θ ≲ 1/d`,
  the wall loss, or the depth cost.
* The paid step is a constant-width strengthening of Kelley–Meka Q6.2. Bloom–Sisask answer
  Q6.2 with width `cδα/(dk)`.

## 4l. Round 10: Raghavan's subgroup steps; smooth Bohr measures; weighted paid step (BJ §70, 2026-12-04)

*Status.* **The `log log` is located in four places in Raghavan's Prop. 4.2. The weighted paid
step is in Lean and equivalent to the paid step. Smooth ambients trade regularity against
flatness.**
* Raghavan's `𝔽_qⁿ` proof uses subgroups:
  * in the restart of the iteration;
  * in sifting with no localisation;
  * in almost periodicity with `X ⊆ G`;
  * in the exact annihilator.

  On `ℤ/N` each costs `c/d` (Def. 4.1, Lemmas 4.8, 4.10, Thm 4.9, App. A). Heuristically
  (not proved), only the old-direction regularity matters for the ledger.
* **Lean `KelleyMeka/WeightedStep.lean`** (10 theorems; floor 1173):
  * the weighted energy expansion;
  * `WeightedPaidTranslateAt ⟺ PaidTranslateAt`;
  * weighted localised energy `⟹` the weighted step;
  * the bridge to `WidthKMStep` and the `1/6` bound.
* **Numerics (continuous model).**
  * `θ_crit`: box `1/d`; Fejér `≈ d^{−0.7}`; Gaussian `0.60 d^{−1/4}`.
  * Gaussian scale mixtures are `d`-free in TV. They are non-flat, with `Var log ν ≈ (dσ)²`,
    so the Hölder steps bring `d^{−1/4}` back.
* *Refinement of the Gaussian caveat (§§14–16):* it is right for single Gaussians and for
  translation routes, but the obstruction is flatness and translation, not convolution
  regularity.

## 4m. Round 11: covariant almost periodicity; kernel paid step (BJ §71, 2026-12-04)

*Status.* **The kernel (moved-centre) paid step is in Lean, equivalent to the paid step, and
bridges to the `1/6` bound. Covariant moves do not lower the cost of Raghavan's Thm 4.9.**
* **Lean `KelleyMeka/KernelStep.lean`** (9 theorems; floor 1182):
  * adjoint and reversibility identities;
  * `kernel_transfer` (covariant AP plus ambient gain `⟹` gain on `K^*μ`);
  * `KernelPaidTranslateAt ⟺ PaidTranslateAt`;
  * the bridge to `WidthKMStep` and the `1/6` bound.
* **Raghavan, re-read.** Lemma 4.4's Hölder step is measure-relative and free in any ambient.
  The ambient is charged in Thm 4.9 through the set doubling `log K ≈ c²d/2` at relative width
  `c` (shell expansion). This refines §4l / BJ §70, which blamed Hölder.
* **Covariant moves.** The Mehler Jacobian `s^{−d}` gives the same `log K`. In measure form the
  pigeonhole costs `(d/2) log(1 + kc²/s²)`, the same law as for translates. Dilations are cheap
  in mixtures but do not give Bohr-translate rows.
* **Positives.**
  * Wide scale mixtures lift the 3AP parallelogram barrier, `d`-free (N2).
  * Lattice OU needs only smoothness at the noise width (N3).
* **No-go.** No log-concave ambient has convolution regularity beyond `d^{−1/4}`
  (Klartag–Lehec thin shell), and all are flat (varentropy `≤ d`).
* Gap: a covariant Thm 4.9 whose cost does not grow like `c²d`.

## 4n. Round 12: replacing Thm 4.9; doubling barrier (BJ §72, 2026-12-04)

*Status.* **A formal barrier: every step paid for by a set doubling constant costs
`≥ d log(1+c)` in box ambients. Measure-relative steps are `d`-free. The gap is now a
measure-relative structuring lemma.**
* **Lean `KelleyMeka/DoublingBarrier.lean`** (6 theorems; floor 1188):
  * box sumsets are boxes;
  * Cauchy–Davenport for boxes, so `K ≥ (1+c)^d`;
  * the annulus dichotomy.
* **Read.**
  * Jaber–Liu–Lovett–Ostuni–Sawhney (corners): grid-norm sifting gives increments with no
    almost periodicity, but the structuring step (Thm A.1) has radius `∝ 1/d³`.
  * Sanders, Bogolyubov–Ruzsa: needs `|A+S| ≤ K|A|`, so the rank is `O((d+ℒ)⁶)` here.
* Twelve angles: sifting, grid norms and positivity are `d`-free. Almost periodicity,
  Bogolyubov–Ruzsa, BSG and container iteration pay doubling or shift information. Shell
  increments are paid only through mixture components.
* Gap: structuring from sifting output under TV-regularity hypotheses alone, with output
  `KernelPaidTranslateAt`.

## 4o. Round 13: entropic doubling; product additivity (BJ §73, 2026-12-04)

*Status.* **Entropic doubling is extensive: `≥ (d/2)log(1+c²)` for every law on `ℝ^d` (EPI),
including the `d`-free-regular scale mixtures. It cannot be the weighing-only currency.**
* **Lean `KelleyMeka/EntropyDoubling.lean`** (6 theorems; floor 1194):
  * entropy is additive on products;
  * convolution commutes with products, so entropic doubling is additive over coordinates;
  * doubling = drift − KL.
* **Read.** GGMT entropic/weak PFR over `ℤ^D` gives dimension bounds only. Torsion PFR is
  vacuous for `ℤ/N`. Tao's entropic inverse theorem is qualitative.
* Numerics: doubling/d ≈ 0.11 (Gaussian), 0.14 (σ = 0.3), 0.36 (σ = 1). The KL part is `d`-free
  (≤ 0.15) and the drift is extensive.
* Gap: a drift-free (KL-relative) structuring lemma feeding `KernelPaidTranslateAt`.

## 4p. Round 14: dense models relative to the ambient; centre-dependent frequencies (BJ §74, 2026-12-04)

*Status.* **Dense models and boosting are `d`-free relative to any ambient, but they only
consume distinguishers. Transference fails: it needs either pseudorandomness of `ν` (false by
design) or fixed-shift stability (`TV → 1`).**
* **Lean `KelleyMeka/DenseModel.lean`** (8 theorems; floor 1202):
  * energy-increment dense model over any weight, with at most `⌈1/ε²⌉` distinguishers;
  * `LocalFreqPaidTranslateAt ⟺ KernelPaidTranslateAt` (frequencies may depend on the
    centre), bridged to the `1/6` bound.
* **Read.** RTTV Thm 1.1 (GTZ), Gowers Prop 3.7 and Thm 3.8, BHK/Vadhan–Zheng
  (`O(KL/ε²)` rounds), Conlon–Fox–Zhao (linear forms condition), Conlon–Fox
  (`2^{Ω(ε^{−2})}` is tight).
* Numerics: the density-weighted linear-forms ratio is `(4/3)^{d/2}` for the Gaussian and
  `e^{Θ((dσ)²)}` for mixtures. Fixed-shift TV is `2Φ(c√d) − 1`.
* Gap: a multiplicative-advantage local distinguisher (`LocalFreqPaidTranslateAt`) counted with
  a moved-centre triple measure.

## 4q. Round 15: local moved-centre analysis; deficit-centre bridge (BJ §75, 2026-12-04)

*Status.* **Locally, the old directions are absorbed: on a moved Gaussian window of relative
width `θ`, the scale-mixture ambient is KL `≈ θ²` from a single window, `d`-free. Average
control is `d`-free too. The local structuring step still pays.**
* **Lean `KelleyMeka/LocalDeficit.lean`** (4 theorems; floor 1206):
  * Markov selection of deficit centres (factor 2, no shared shift);
  * bridge: global moved-centre deficit + per-centre deficit ⟹ increment gives
    `LocalFreqPaidTranslateAt`.
* **Read.** Chang–Sanders (Bloom–Sisask Lemma 6.6, radius `1/d²`), Bloom–Sisask Thm 6.7
  (needs `|A+S| ≤ K|A|`), Bloom Thm 5.1 / Lemmas 5.2–5.3 (only average control is used),
  Bourgain regularity, Stein–Strömberg / Aldaz / Criado maximal bounds.
* The conflict: a single window is flat but not regular (`KL = (d/2)(r² − log(1+r²))`). A
  mixture window is regular but its components' centres spread along `ŷ` by `≈ 2θσ_w√d`
  widths. The conflict sits in one radial direction plus scale.
* Gap: a local Kelley–Meka structuring lemma, with no in-window doubling, tolerant of the
  radial/scale discrepancy.

### 4r. Per-centre structuring on 2-D axial windows (round 16, BJ §76)

*Status: partial.* The Chang–Sanders 1/d² is two factors: Lemma 4.12 regularity and Lemma 4.8 pointwise control. Only the second is max-vs-average. Both vanish on Gaussian and 2-D axial-mixture windows in measure form (cf. Sanders arXiv:1011.0104 Lemma 3.5, already μ-relative; no novelty claim). The hybrid (tangential-Gaussian) window is flat but not regular: tangential KL is ((d−1)/2)(2r² − log(1+2r²)). The 2-D family F = {∫N(aŷ, vI)dπ} is closed and regular (d-free by data processing), and Sanders Lemma 5.2 in measure form works on it. Lean: `AverageControl.lean`, the average-form Lemma 5.2. **Open:** a dense almost-period lemma with log(1/μ(T)) = poly(ℒ) in a d-dimensional window, avoiding the shared-shift information cost (d/2)log(1 + c²Σs_i^{-2}) − O(k log d).

### 4s. Dense almost periods: per-shift versus convolution (round 17, BJ §77)

*Status: reduced, not solved.* Per-shift almost periods pay Fisher information (Chapman–Robbins, Lean), which forces per-coordinate scale ε/√d. Convolution almost periods (what Raghavan Thm 4.9 outputs and the increment uses) pay only second differences (Lean), and on axial mixtures this saturates in d (χ² ≈ 0.03–0.06 up to d = 10⁴). Croot–Sisask pays d through its per-shift pigeonhole, not through its statement. Correction to §4r: the Gaussian-window average Chang has old width ∝ 1/√k, which also breaks lam₀. **Open:** (G1) a convolution-form almost-period lemma proved by ensemble certification; (G2) entropy-to-Bohr conversion with O(1) old-width loss.

### 4t. (G1) as total-variation smoothing of the difference measure (round 18, BJ §78)

*Status: reformulated, open.* By Lean (`abs_conv_pairing_sub_le_tv`, sharp uniformly in S), pointwise convolution almost periodicity of μ_{A₁}∗μ_{A₂}∗1_S is exactly TV(τ∗ν, ν) ≤ ε for ν = μ_{A₁}∘μ_{A₂}. Croot–Sisask sampling with averaged functionals is circular (E_t F_{a+t} = τ∗F_a). The Fourier, L²(W), Rudelson and increment-fallback routes all pay the counting Bessel constant K ≥ 2^{d/2}. Fourier sampling (Croot–Laba–Sisask Thm 1.2) shows radius loss can be traded for rank. **Next:** a Chang-type entropy bound for a tight wave-packet frame (frame bound 1 in every d), centred at moved centres.

### 4u. Window-adapted frames and modulated windows (round 19, BJ §79)

- **Lean:** `WindowFrame.lean` (5 theorems):
  - the transported Parseval frame (frame bound 1 in every d);
  - TV ≤ √χ²;
  - the Hellinger step;
  - `tv_modulated_le`: a modulated window νχ is an approximate eigenvector of τ∗ in TV, with error TV(τ∗ν, ν) + avgCtrl τ χ and no dependence on d.
- **Barrier:** every L² certificate (wave packets, Wilson bases, Chang on √π) has a multiplier defect 1 − (1 + r²/2θ²)^{−d/2} on packets. More generally there is a Heisenberg-type cost r ≲ 1/√d on window-localized functions (scratch/r19/hell.out: Hellinger defect 0.61 at d = 10⁴, where TV is 0.03).
- **Prior art:** Hosseini–Kelley–Lovett, arXiv:2612.03344, prove TV almost periods in global groups at Croot–Sisask cost.
- **Open:** (a) an ℓ¹-sparse relative Fourier expansion of μ_{A₁}∘μ_{A₂} against the atoms νχ_j; or (b) a local HKL with TV-native certification. Then (G2).

### 4v. A local Hosseini–Kelley–Lovett (round 20, BJ §80)

- **Lean** (`LocalHKL.lean`, 5 theorems): Lee's exponential-approximation bound relative to a window ν; KL ≤ log R; ℓ¹ contraction; Gibbs; per-shift Hellinger affinity ≤ affinity of the convolution.
- **Local-ready:** Lemma 8, Thm 2 Steps 1–2, Lemma 10.
- **Not local-ready:**
  - the orbit pigeonhole: i.i.d. common-shift tuples lose ≈ 0.022·d on mixtures (single samples lose nothing). Through rank growth this forces a per-step radius loss polynomial in ℒ, i.e. the log log again;
  - the Hellinger/Chang step (Jensen gap);
  - the cubic estimator, which needs characteristic 2.
- **Open:** a translation-covariant sampling lemma with o(d/ℒ) shift-density loss.

### 4w. The local-HKL sampling lemma and the per-shift barrier (round 21, BJ §81)

- **Lean** (`SamplingBarrier.lean`, 6 theorems): any shift certified as in HKL Lemma 9 has BC(ν, τ_tν) ≥ (1 − η²/2)e^{−λ}. On a Gaussian window that means |t|² ≤ 8(λ + log 2), whatever the sampler.
- **Also in Lean:** `tv_mixture_le`, the d-free convolution certificate for scale mixtures.
- **Tuple designs** (common scale, equicorrelation, antithetic, r/√M, optimal transport, smart path, Lee tilt, decoupling, multiscale): each one is linear in d, circular, or loses covariance.
- **Open:** a convolution-form output, i.e. a structured τ′ with H(τ′∗π, π) ≤ η, e.g. via π ≈ κ∗W.

### 4x. Direct convolution certificates (round 22, BJ §82)

- **Lean** (`ConvCertificate.lean`, 6 theorems): Donsker–Varadhan, Lee KL ≤ K, product split, random-threshold pairing bound.
- **Negative:** TV/Hellinger-(G1) at constant radius fails for tilted families (anisotropic, cubic); needs r² ≲ ε/√K.
- **Open:** (G1-rel), relative log-Lipschitz smoothness of μ_A∘μ_A along structured τ at ν₁₂-typical points, then (G2).

### 4y. The relative form (G1-rel) (round 23, BJ §83)

- **Lean** (`RelativeOscillation.lean`, 8 theorems): one-sided random threshold, nested level sets, clipping, d-free KL budget of μ_{A₁}∘μ_{A₂}.
- **Random thresholds are compatible** with the KM sifting (sift once at the top threshold).
- **Negative:** two-sided (G1-rel) fails at constant radius (P ≈ 0.83–1.00); the relative form escapes the §81 barrier only on smooth semigroup-mixture windows (G0).
- **Positive numerics:** one-sided loss at the KM threshold ≤ 0.073 at r = ¼, d-flat, on mixture windows.
- **Open:** (G0) in ℤ/N and (G1-one-sided), e.g. via proportional dilution; then (G2).

### 4z. Convolution windows and the one-sided target (round 24, BJ §84)

- **Lean** (`ConvWindow.lean`, 9 theorems): convolution windows σ∗κ are exactly invariant under the shared-component (Mehler) kernel; its moved measure is the `KernelPaidTranslateAt` shape; slab increment.
- **(G0):** solved in convolution form on the output side; the input side needs a weighted-input ledger or regularity.
- **Negative:** proportional dilution is false as stated (degree-dependent, aimed at the window value).
- **Open:** (G1-deg), bounded effective degree of g_A or an increment; new-phase equidistribution; then (G2).

### 4aa. Degree dichotomy and weighted-input ledger (round 25, BJ §85)

*Status.* (G0-in) bookkeeping in Lean (`WeightedLedger.lean`, 9 theorems): window probabilities,
associativity, point masses = boxes, row extraction, ledger recursion, phase equidistribution. (G1-deg) open:
toy-model one-sided Mehler loss is flat in d and ≈ 1–1.6·b, unchanged within 0.04 from α = 0.1 to 0.01.
Energy dichotomy is false (random sets); level-set increments are not Bohr. *Next:* prove (G1-deg′) of §85
for spread even-degree structure, or show the degree budget λ ≤ √(2ℒ) ⟹ effective degree O(log ℒ) rigorously
(gives log log log, not full removal).

### 4ab. Degree budget and the toy-model scaling b ≍ δ/log ℒ (round 26, BJ §86)

*Status.* Threshold height λ ≤ √(2ℒ), the Hermite-addition coefficients, the Mehler rate ≤ kb, the degree
budget and the Bohr box-to-window transfer are in Lean (`DegreeBudget.lean`, 10 theorems).
* *Toy model.* An exact d → ∞ reduction makes spread degree-k structure one-dimensional. Over
  ℒ ∈ [9, 295] the tolerable b scales as δ/(0.48 log₂ℒ + 0.6): constant b fails, and the worst degree is
  k ≈ log₂ℒ.
* *Level-k.* Gives only effective degree O(ℒ) (halfspaces are extremal), i.e. at best Raghavan's shape.
* *Next.* (G1-deg″) for general A; a paid slab-increment lemma for linear components; a ledger variant
  with lam(ℒ); the multiplicative transfer at δ/ρ ≍ εα/rank.
* *Conditional on all of these:* a log log log shape. Not claimed.

### 4ac. The conditional log log log chain, slab increments, one-sided split (round 27, BJ §87)

*Status.*
* *(G-chain), Lean.* `rothNumberNat_le_of_logLogLogPaidStep` and `rothNumberNat_le_of_widthLogKMStep`:
  λ ≥ c/(1 + log(ℓ+1)) gives B_N ≍ log log log N, conditional on the step.
* *(Slab), Lean, abstract form.* Gain (m/2R)e^{m²/8}, free width on the new character, and the paid check.
  It fits when m ≳ √(log ℒ); below that, the Mehler loss is ≈ b·m, inside the budget.
* *(G1-deg″), Lean reduction (symmetric case).* Threshold-averaged one-sided loss ≤ Dirichlet energy of the
  clipped g plus crossing jumps. Numerics: the reduction keeps the log ℒ scaling, and superpositions and
  unions are no worse than single structures.
* *(G0-in′).* Does not fit with a full-rank narrow factor (λ ≈ u^{−8}). The window must narrow only new
  frequencies.

*Next.*
* (D): effective degree O(log ℒ) for the clipped level function.
* (Asym): μ_{A₁}∘μ_{A₂}.
* (G0-in″).
* The regular-Bohr slab placement.

### 4ad. Partial Mehler kernels and the factor-splitting obstruction (round 28, BJ §88)

*Status.*
* *(G0-in″), Lean.* `PartialWindow.lean`: the partial kernel mehlerJ(σ∗κo, κn) is exactly invariant for
  σ∗κo∗κn. Old × new product kernels are stationary, and the loss is exactly 0 on unmoved coordinates.
  The width ledger takes a constant lam.
* *Numerics.* The loss splits additively between old and new structure. Freezing old directions is harmless
  for the loss but gives no gain from old structure; those steps need b_old ≲ δ/log ℒ, which is inside the
  c/log ℒ budget.
* *Obstruction.* Each step consumes its Mehler factor. Splitting a rank-d box at ratio s costs
  TV = 1 − (1 − s/4)^d, which brings back log log. In ℤ/N no pure new-direction factor exists. Theta
  windows split exactly up to wrap-around (measured TV ≤ 7·10⁻⁶).
* *(D).* Borell/Ehrhard rearrangement goes the wrong way: the 1-D model minimises energy. Not proved.
* *Prior art.* Kıral (Zenodo 10.5281/zenodo.24643029, 2026-11-29) claimed the log log removal via a rank
  reduction. It was retracted 2026-12-02.

*Next.* The theta ledger (F3) for the carry-over; (D) via a two-step Hamilton gradient estimate on the
moved F; (Jmp); (Asym); the Bohr-slab placement.

### 4ae. The theta-window ledger and two-step Hamilton (round 29, BJ §89)

*Status.*
* *Lean.* `ThetaWindow.lean` (13 theorems):
  * theta splitting, exact without collisions and with an explicit wrap-around bound otherwise;
  * spectral positivity relative to any positive-definite window;
  * an error-tolerant ledger;
  * a discrete Harnack inequality.
* *Verdicts.* Sifting, Hölder lifting (constant-ratio midpoint dichotomy), spectral positivity and
  increment transfer all run at constant ratio in theta windows. Wrap-around stays negligible over O(ℒ)
  steps via the fine-sublattice split. Coarse directions cost O(d log ℒ) once in total. G2 costs δmin on
  new frequencies and the (D) budget on old ones; a local Chang lemma relative to Θ is still needed.
  The Mehler step still forces θ ≍ (log ℒ)^{−1/2}, so the conditional outcome is log log log.
* *(D) via two-step Hamilton.* Gives C·b·ℒ only, and is circular because the preliminary step's loss is
  the original problem.
* *Kıral record.* Retracted; the indexed text says it is AI-generated and was not verified by the named
  author. No public reason for the retraction found.

*Next.* A local Chang lemma relative to Θ; the lattice form of the anisotropic split; any almost-periodicity
replacement that tolerates constant b.

### 4af. 3AP counts of the degree-k toy and the product transplant (round 30, BJ §90)

*Status.*
* *Lean.* `ThreeAP.lean` (8 theorems):
  * the 3AP-free pair constraint |A∩(A−t)| + |A∩(A−2t)| ≤ |A|;
  * product formulas for the 3AP form and the autocorrelation, and the trivial-3AP count;
  * the three-point expansion, and nonnegative pair terms for positive-definite step windows.
* *Numerics.* The literal §86 toy sets are 3AP-rich: wide surplus ≈ e^{4ℒ2^{−k/2}}; at Mehler-scale steps
  P₁₂₃/α ≈ 0.45–0.77. They also violate the 3AP-free pair constraint for b ≤ 2⁻¹⁰.
* *Transplant.* A_s × R with R a Behrend set in ℤ/q (log q ≍ √ℒ) makes Λ/α³ as small as needed. ℒ changes by
  a factor 1 + o(1), and the Mehler loss is unchanged on windows that do not resolve ℤ/q. So "3AP-poor"
  alone cannot force constant b.
* *Verdict.* Log log removal is not back in reach by this route. No improvement is claimed.

*Next.* An argument that controls the iteration's trajectory, so that the 3AP-poor factor is used
first, or a proof that the R branch is always paid.

### 4ag. Iteration-path control: an adaptive scheduler (round 31, BJ §91)

*Status.*
* *Lean.* `Scheduler.lean` (6 theorems):
  * fibre pigeonhole and product fibres;
  * a paid-ledger sum;
  * window Parseval under relative dissociativity (the order-2 core of a local Chang lemma relative to Θ);
  * coset-mass preservation by kernels supported on a subgroup (the frozen directions of the anisotropic split).
* *Transplant defeated.* Restricting to a fibre G_s × {r} raises the density by 1/β at cost log q ≍ √ℒ, and
  the remaining A_s is 3AP-rich. This corrects round 30 (X13).
* *Other families.* Linear hiding is resolved by one new frequency (Fourier coefficient 0.8–0.9 of |A|).
  Nonlinear hiding is not 3AP-poor (Λ/α³ ≈ 1). Many factors, strong or weak, are paid together. The curved
  "virtual product" (a Gaussian shell) is the open candidate.
* *Open:* (Sched). Either spectrum outside the window carries the KM L^p mass, or almost periodicity runs
  at constant b. Unproved, so no log log removal and no improvement is claimed.

*Next.* Decide the shell candidate: centre a theta window on the shell while keeping the T_k density. Then
prove (Sched), or find a 3AP-poor set with no outside-window spectrum that carries the toy structure.

### 4ah. The shell candidate settled; zoom steps; (Sched-soft) (round 32, BJ §92)

*Status.*
* *Lean.* `ZoomStep.lean` (5 theorems):
  * the zoom step (`exists_point_increment`);
  * the deficit identity (the trilinear term carries the deficit);
  * the order-2m window-moment expansion (the core of a local Chang lemma relative to Θ).
* *Shell, multiple shells, mixed orders, radial Behrend.* None is a counterexample. In the regular regime
  they are 3AP-rich (log Λ/α³ = 2.3–13.7). They become poor only at feature width w with log(1/w) ≍ ℒ, and
  then one zoom to √w centred in A makes both factors dense (toy gain 99.9% of ℒ_T at ρ = 0.3/(c√k)), at
  ≈ (d/2)log(1/w) ≤ d × gain. Constant-b almost periodicity fails on them (loss 0.94–0.999).
* *`exists_slab_increment`.* Not paid on its own (ratio ≍ d·ℒ_rad); paid only together with the toy gain.
* *Open:* (Sched-soft). The candidate is soft spread degree-k structure on a generic 3AP-poor background,
  which would give log log log. It has not been constructed.

*Next.* Construct (or exclude) a generic 3AP-poor background with no zoom, fibre or frequency increment;
prove "one-sided loss ⇒ narrow peak" quantitatively; add the counting step of the order-2m local Chang.

### 4ai. The soft candidate in the d → ∞ model; Rudin-type order-2m count (round 33, BJ §93)

*Status.*
* *Lean.* `SoftLayer.lean` (5 theorems): self-correlation windows never lose (`autoc_selfconv_ge`); the
  permutation count and the Rudin-type moment bound under relative dissociativity (`window_moment_le`); the
  He₂ Mehler rate.
* *Soft modulation α(1 + c·h_k), k ≈ log₂ℒ.* Not washed out by sifting (constant L^p share 21–64%); constant-b
  one-sided loss grows ∝ k (loss/b up to 7.54 vs 0.88 background); one layer is zoomed at cost
  (d/2)log k + O(d) for gain ≈ c²/2; a cascade regenerating at ratio 1/√k costs d·ℒ·log k/c², i.e. the
  log log log shape.
* *Open:* (Sched-soft′): whether a generic co-spread 3AP-poor background exists that supports such a cascade.
  Not constructed; separable backgrounds are excluded by `loss_zero_of_fixed` and §91.

*Next.* Either show regeneration forces a fibre/frequency increment (rules out the cascade), or build a
structured co-spread background; turn `window_moment_le` into a dimension bound relative to Θ.

### 4aj. The regenerating cascade; smoothing before sifting; (Smooth-sift) (round 34, BJ §94)

*Status.*
* *Lean.* `SmoothSift.lean` (7 theorems): fibre averaging of 3AP counts (`ap3w_avg`); window-convolution
  transfer of increments (`smooth_transfer`, `conv_mass`); the frequency multiplier bound
  (`multiplier_le`); KL of a uniform set, KL additivity, and the layer cap.
* *Cascade.* Self-consistent in the d → ∞ model (KL, F ≤ 1/α, 3AP counts allow it), and it beats a raw-sifting
  scheduler (log log log). But it is 3AP-invisible (3AP share / L^p share 0.15 → 0.001), and a scheduler that
  sifts 1_A ∗ W_t at constant t suppresses its footprint by e^{−2kt}, with dimension-free AP loss O(b/t). So in
  the model it is not an obstruction (X16).
* *Open:* (Smooth-sift) in ℤ/N, i.e. deficit survival under constant-scale smoothing (or a paid step for
  fine-scale deficits), and the PD-to-1_S passage for (ii).

*Next.* A ℤ/N analogue of the degree dichotomy: fine-scale (off-window) 3AP deficit ⇒ paid zoom, fibre or
frequency step. Check the functional form of KM sifting for g = 1_A ∗ W_t.

### 4ak. (Smooth-sift) in ℤ/N: fine deficits, Behrend tests, a PD error bound (round 35, BJ §95)

*Status.*
* *Lean.* `FineDeficit.lean` (6 theorems): telescoping split of the 3AP deficit; concentration ⇒ zoom
  (`ap3_le_sup_mul_sq`); symmetric dependent random choice for functions (`drc_moment`); the PD error
  bound for smoothed sifted objects without a majorant of 1_S (`pd_error_le`, `multiplier_le'`); the energy
  dichotomy.
* *Part 1.* §94 (i) is false as stated (rank 0; Behrend Q ≥ 1 at every scale). Linear Fourier gives only Roth
  strength, and scale pigeonhole needs ≍ 1/(εα) bands. Croot–Sisask in L¹(μ_A) keeps the deficit after one
  step, but standard Bohr CS shrinks old directions by ε/rank.
* *Part 2.* Almost periodicity at constant b reduces to the sifted energy E_{A′}(t/2) and the effective order
  m_eff (≈ 2·log‖F‖_p = O(1) in the model).
* *Open:* (CS-Θ, L¹) and (Energy).

*Next.* Low-moment Croot–Sisask relative to theta windows with a constant old-direction shrink; a bound on
the energy of sifted sets for sets without a paid step.

### 4al. (Energy) moot, Part 1 isolated, and the three ε/rank lines of Croot–Sisask (round 36, BJ §96)

*Status.*
* *Lean.* `SiftEnergy.lean` (6 theorems): the sifting identity (`sift_pointwise`, `sift_avg`); the flat
  lemma (`l1_of_onesided`, `ap3_flat`); `pow_sub_pow_le'`; the discrete scale-mixture shift inequality
  (`mix_shift_ge`).
* *(Energy).* The averaged sifted energy is a tilted p-th moment, E_{W_t}[F^p]/E[F^p]. For smoothed g it is
  ≤ ((1+η)/(1+ε))^p, so it is bounded or there is a paid increment. By the flat lemma, smoothed deficits give
  increments directly, so (Energy) is moot.
* *(CS-Θ, L¹).* The ε/rank enters at L1 (regularity; Bloom–Sisask ρ ≈ cδα/(dk)), L2 (k-fold iteration) and
  L3 (local Chang). The scale-mixture windows give only a dichotomy (N1: the increment branch fires and η
  grows with d).
* *Open:* (Fine-Θ), a fine-scale deficit inside a theta window forces a paid step.

*Next.* An iteration-ready version of the scale-mixture dichotomy (density monotone under restart); L3
without ρ·dim²; Behrend-type fine-deficit tests relative to a window.

### 4am. (Fine-Θ): maximal-scale selection and the source of d² (round 37, BJ §97)

*Status.*
* *Lean.* `ScaleSelect.lean` (6 theorems): the restart identity; the iterated step bound; maximal-scale
  marginal comparability (`max_scale_marginal`); potential counting; total variation of mixture shifts;
  averaged semigroup annihilation (`semigroup_annihilate`).
* *L1.* Re-mixing the increment branch fails in general (exact restart identity). One-shot maximal-scale
  selection gives dimension-free marginal comparability in a single frame. N1: min log marginal ratio ≥ −0.082
  up to d = 10⁴, where the pure window reaches −13.9. Product mixtures lose K-fold across frame blocks.
* *L3.* Sanders' d² (Proposition 4.2) is two regularity uses (Lemmas 4.4 and 4.8). The theta semigroup makes
  averaged annihilation dimension-free, but this needs intersections to behave (model: Brascamp–Lieb; ℤ/N
  evidence at d ≤ 3).
* *Open:* (L1-frame), (Int-Θ), (L2-high), F3.

*Next.* Combined-frame re-mixing after a frequency step; an (Int-Θ) proof or counterexample in ℤ/N at
moderate rank.

### 4an. (L1-frame) closes in the model; (Int-Θ) reduces to lattice aliasing (round 38, BJ §98)

*Status.*
* *Lean.* `FrameStep.lean` (6 theorems): `net_gain`, `step_telescope`, `mix_annihilate`,
  `gauss_frac_pow`, `alias_ratio`, `select_regular`.
* *(L1-frame).* A single combined form plus a mixture-valued Chang window telescopes, with one selection
  loss per step. N1: min log marginal ratio ≥ −0.057 up to K = 256 blocks; product mixtures reach −17.2.
* *(Int-Θ).* The Poisson formula E_ν[γ₀] = ρ(c+L)/ρ(L) has a main term independent of the added
  frequencies. Rank 5–8 numerics agree to 2e−3.
* *(L2-high).* Selection makes finer scales κ-regular, so the Croot–Sisask moment is p ≍ κ·log(t*/t_def).
* *Open:* (F3-lattice), (Scale-gap), (c_CS).

*Next.* Smoothing parameter of combined annihilator lattices (or a quotient step for short relations); a
scale-gap lemma for fine deficits after selection.

### 4ao. (F3-lattice) dichotomy; (Scale-gap) is the log log; the c_CS audit (round 39, BJ §99)

*Status.*
* *Lean.* `LatticeAlias.lean` (7 theorems): `coset_lower`, `sq_norm_le_shift`, `gauss_shift_le`,
  `gauss_shift_sum_le`, `alias_scale`, `flat_octave`, `octave_pigeonhole`.
* *(F3-lattice).* Annihilation needs only the unshifted alias, which is measurable as the window mass excess.
  Banaszczyk / Micciancio–Regev give: either smoothing at the √D threshold or a short relation. √D is a state
  condition, not a per-step cost. Pricing short relations (F3-short) is open.
* *(Scale-gap).* Deficits sit ≳ Def/κ octaves below t*. Maximality is not contradicted, and the C₀–moment
  trade-off gives C₀ ≍ log J.
* *(c_CS).* Constant, given L1, F3 and low moments.
* *Open:* (Scale-gap), (F3-short).

*Next.* A structural reason for J = O(1) (or a construction with J ≍ ℒ in the model); a quotient step for
short relations.

### 4ap. Averaged annihilation is alias-free; J is the wrong invariant (round 40, BJ §100)

*Status.*
* *Lean.* `CosetPair.lean` (6 theorems): `exp_add_exp_neg_ge`, `gauss_pair_ge`, `coset_ge`, `coset_ratio_ge`,
  `sum_log_le`, `mul_log_div_le`.
* *(Int-Θ), averaged.* `ρ(c+L) ≥ ρ(c)ρ(L)` by ±y pairing, so `E_ν[γ₀] ≥ ρ(c)` in ℤ/N exactly (N1: 2160
  trials, min(E − ρ) = −4·10⁻¹⁴). Closed; no alias term.
* *(F3-short).* Moot for annihilation. Rank reduction is bookkeeping (same measure on `ker m ≅ T^{D−1}`). The
  semigroup defect (F3-semi) is open.
* *(Scale-gap).* Two-stage zoom is unpaid for deep J. Band-pass does not lower the moment. Jensen amortisation
  works only if J consumes scale, and in the CS + Chang route it does not. Periodic-lift construction: J ≍ the
  whole range with M ≈ 1, yet one frequency carries 0.85|A|. So J is not the obstruction.
* *Open:* (Scale-gap′) in the post-step combined form; (F3-semi).

*Next.* Bound the CS moment by a new-frame invariant; prove the approximate semigroup on ℤ/N or replace the shift
identity by a one-sided version.

### 4aq. The ℤ/N semigroup up to the harmonic alias; Poisson windows; absorption depth (round 41, BJ §101)

*Status.*
* *Lean.* `SemiAlias.lean` (6 theorems): `quad_split`, `gauss_split`, `sum_mul_le_mul_sum`, `semi_ratio`,
  `poisson_annihilate`, `card_large_mul_le`.
* *(F3-semi).* `ν_s∗ν_b/ν_{s+b} ∈ [(1−e_σ)/(1+e_σ)², 1+e_σ]` with `e_σ` the unshifted alias at
  `σ = sb/(s+b)`; N1 108/108. L1 needs the lower side. That side is false unconditionally (1D ratio
  `≈ 2e^{−1/(4v)}`).
* *Fix.* Compound-Poisson windows are an exact semigroup with model-strength annihilation. Volume is within a
  constant only with a smoothed base and K ≥ 10, which leaves (F3-base).
* *(Scale-gap′).* Absorbing ≤ 4 frequencies in ≤ 2 rounds brought J′ to ≤ 1 in every construction (N2). The
  energy potential counts only `e^{O(ℒ)}` conversions.
* *Open:* (F3-base) with the volume comparison; (Absorb-O(1)).

*Next.* Prove the Poisson-window volume comparison. Look for a spectral-boosting-type lemma: a deep residual
after absorption forces a paid increment.

### 4ar. Convolution-power windows; absorption rounds are paid in every test (round 42, BJ §102)

*Status.*
* *Lean.* `PowerWindow.lean` (6 theorems): `pow_annihilate`, `pow_core_le`, `atom_sq_le`, `one_sub_exp_neg_ge`,
  `poisson_core_le`, `decay_iter`.
* *(F3-semi)/(F3-base).* Use `W_u = ν_b^{∗u}`: an exact semigroup, no atom, model-strength annihilation. Volume
  matches theta within 0.5% when the base alias is ≤ 3·10⁻⁴ (N4). Compound-Poisson windows need
  `K ≳ max(d², log|B|)` (atom; `R ≈ e^{d²/16K}`).
* *(Absorb-O(1)).* Deficit decay per round fails (ratios up to 1.81). With the stopping rule J′ = O(1), one
  Chang-sized round suffices in all 5 constructions, and each such round is paid (sup ×1.26–×290,
  C₀_eff 1.98–2.43).
* *Open:* (Absorb-1) as a lemma; step-by-step bookkeeping of (F3-base′).

*Next.* Prove "deep residual ⇒ concentration in the absorbed frame" (spectral-boosting style), and write out the
smoothing state condition through frequency steps.

### 4as. (Absorb-1) via a generalised von Neumann telescope; (F3-base′) bookkeeping (round 43, BJ §103)

*Status.*
* *Lean.* `AbsorbGvN.lean` (7 theorems): `ap3form_add_sub`, `abs_sum_mul3_le`, `spec_level`,
  `sum_sq_le_sup_mul_sum`, `absorbed_gap`, `alias_update`, `prod_one_add_le_exp`.
* *(Absorb-1).* The contrapositive gives H ≤ 3·M_fine·max(δ, η). Depth enters only through M_fine ≤ M*·2^{κJ′},
  so the Chang rank is exponential in κJ′. Not closed. It reduces to (M-fine).
* *C₀.* C₀_eff ≈ 1/(1−θ) (test-set dimension), not Chang; per direction ≈ 0.25. Corrects round 42 (X25).
* *(F3-base′).* Exact update (1+e′) = (1+e)(1+A) and a product bound. Far frequencies are fine. Intermediate
  absorbed frequencies (b ≲ 1/q ≲ t*) break it, and they are the scale-gap cases.

*Next.* (M-fine): no fine concentration without increment in the absorbed frame. Alternatively, an intermediate
selection exponent κ, or a proof that t*/b = O(1) after absorption.

### 4at. Energy/zoom dichotomy for (M-fine); intermediate frequencies reduce to depth (round 44, BJ §104)

*Status.*
* *Lean.* `EnergyZoom.lean` (7 theorems): `exists_ge_energy_ratio`, `energy_mono`, `abs_sum_mul3_le_cs`,
  `paid_of_energy`, `unpaid_rank_le`, `aniso_alias_ge`, `geom_growth`.
* *(M-fine).* Only the energy E_fine is needed (H ≤ 3E_fine·max(δ, η)). Energy is realised as a zoom, so either
  the zoom is paid or the rank inflation is ≤ 4^{J′/C₀}λ₀^{−2/C₀}. κ = 1/C₀ is now forced, but the factor is still
  exponential in J′.
* *What is paid.* Energy growth ≥ 1/C₀ bits/octave is paid; any fixed dimension θ < 1 is paid with C₀ > 1/(1−θ).
  The unpaid regime is near-full-dimensional residuals.
* *(a) L^p, (c) profiles, anisotropic κ_j:* no gain (§104.1, §104.3, item 6).
* *(d).* An alias-free new direction annihilates nothing (A ≥ ρ′(1)ν̂_old(γ′)), so (d) reduces to depth J_γ.
* *Numerics.* In absorbed frames the rank factors are 1–21 against bounds 2–128. In C9, depth falls about two
  octaves per absorbed frequency (a linear exchange). The Behrend toys are too small to test the regime.

*Next.* (Depth-energy): slow-growth residuals cannot hide deficits more than O(C₀) octaves deep. Try a
depth–rank exchange lemma, and a Behrend-type test at scale (structured, not brute-force FFT).

### 4au. Octave bands, depth lower bound, and a non-monotone depth–rank exchange (round 45, BJ §105)

*Status.*
* *Lean.* `BandEnergy.lean` (7 theorems): `sq_sub_le_sq_sub_sq`, `band_energy_le`, `band_need`,
  `band_telescope`, `two_rpow_sub_one_le`, `band_sum_le`, `depth_lower`.
* *(a).* H_j ≤ 3√(B_jE_{j+1}) with B_j ≤ E_{j+1} − E_j (holds in all tests, tight to 0.92 in C1). Summed:
  H² ≤ 9J′E_fine(E_fine − E*), a *lower* bound on depth. Slow growth forces deep or spread deficits.
* *(b).* Band sifting via `drc_moment` would make depth dependence polynomial (heuristic). The (1+ε) increments
  are not paid at C₀.
* *(c).* Pinsker charging is weaker (slack 10²–10⁴) and also bounds depth from below.
* *(d).* The exchange is linear where it works (1.2–16 octaves/frequency in C1, C9, C10, C11, C13) but not
  monotone (C12, C13): absorption can raise the measured depth by moving t*.

*Next.* A potential Φ(frame, t*) (log-energy at a fixed reference scale plus rank) that each Chang round
decreases or pays for. Prove KM sifting relative to a band and price it in the ledger.

### 4av. Compounding shallow steps; the selection value V as a potential (round 46, BJ §106)

*Status.*
* *Lean.* `CompoundSteps.lean` (7 theorems): `energy_ratio_ge`, `one_add_sum_le_prod`, `sq_sum_le_card_mul'`,
  `log_one_add_ge_half`, `paid_block`, `unpaid_block_depth`, `potential_rounds`.
* *(1).* Energy gains per octave are quadratic, so compounding gives ≳ H²/(9E²J′). Linear gains need one new
  direction per octave. A block is paid iff cC₀H_block/E ≳ k·ln2 + ln(1/λ₀), so a spread deficit needs
  C₀ ≍ J′E/H (numerics: 53–224). Sub-steps restart, with no inheritance. This is the log-loss accounting; drop
  it unless J′ = O(1).
* *(2).* Fixed-reference energy/KL saturates (fails). The selection value V = max_j(log₂M_j − j/C₀) is
  nondecreasing in all 5 tests and rises ≥ 0.33 bits per round while J′ > 1 in 4 of 5 (C12: 0.013 at J′ = 2).
  This is (Absorb-1) in potential form.

*Next.* (V-step): prove ΔV ≥ c for a Chang round with J′ > 1, and that V is monotone under absorption.

### 4aw. V-step: monotonicity up to one octave; the Roth rise needs E_fine = O(1) (round 47, BJ §107)

*Status.*
* *Lean.* `VStep.lean` (7 theorems): `avg_le_of_le`, `exists_ge_avg`, `balanced_pos_part`, `exists_ge_half_l1`,
  `abs_coeff_le_l1`, `roth_needs_C0`, `V_shift`.
* *(1).* M is a sup over translates. V_new ≥ V_old − 1/C₀ when the old window factors through the new one; this
  needs the new frequency to equidistribute on the old frame (the far-frequency / alias condition). Random
  additions decreased V twice (−0.13, −0.04), so exact monotonicity is false.
* *(2).* The Roth step gives ΔV ≥ log₂(1 + c′H/E_fine), but its new direction is paid only if C₀δ ≥ log(1/δ),
  δ ≍ H/E_fine. The rise is uniform iff E_fine = O(1). Then the rounds are O(ℒ) at constant radius cost (no log ℒ).
* *(3).* C12 has a 3AP surplus (raw deficit −3.9): an artefact, not a counterexample. With gap > 0.25 stopping,
  min ΔV ≥ 0.18 in all tests.

*Next.* (Depth-energy): E_fine = O(1) after absorption; and the far-frequency condition. These are the two
irreducible inputs.

### 4ax. Intermediate frequencies: deficit-dense, priced at log K (round 48, BJ §108)

*Status.*
* *Lean.* `Intermediate.lean` (6 theorems): `paid_each_of_max`, `quotient_paid`, `log_q_lt_log_inv`,
  `exp_neg_comb`, `comb_var_scale`, `energy_split`.
* *Measured.* After absorption, intermediate frequencies hold 4–21% of the unpaid energy but carry 29–100% of the
  hidden deficit (C1, C9, C11). Far frequencies hold most of the energy.
* *(a)=(b).* An anisotropic or quotient split into K phase classes costs (log₂K + log₂(1/λ₀))/C₀ under the
  per-direction ledger (worst direction only). This is cheaper than Roth when Kδ < 1. Torsion type is rare
  (only q = 9 in C11).
* *(c)* is false: the alias increment is A-independent (correlation about 0), and the band bound is vacuous.
* *(d).* Single splits gain 0–1.24 bits against costs 1.0–2.08: none paid at C₀ = 2.

*Next.* A joint anisotropic refinement over all intermediate frequencies at once, so the gains add while the cost
is set by the worst direction. Test it on C1, C9 and C11.

### 4ay. Joint split, cubic and sifting routes for intermediate frequencies; λ₀ sign erratum (round 49, BJ §109)

*Status.*
* *Lean.* `JointSplit.lean` (12 theorems): `norm_add_sq_of_orth`, `norm_sq_sum_orth`, `norm_sq_le_of_orth`,
  `joint_energy_ge`, `joint_margin`, `cube_le_max_mul_sq`, `exists_large_of_cubic`, `amgm_cubic`, `moment_mono`,
  `sift_paid_needs`, `quotient_paid_sharp`, `roth_below_frame`.
* *Erratum X31.* λ₀ is slack: paid iff C₀·gain ≥ log₂K − log₂(1/λ₀). Round 48 added it. Re-priced, 18 of round
  48's 34 single splits are paid at λ₀ = 1 and all 34 at λ₀ = ½.
* *Exact ledger (λ₀ = 1, C₀ = 2).* Best single phase split is paid on every construction (+0.17 to +0.30), stable
  in N along the C9 and C13 families. Joint product splits: −0.01 to +0.45, better than single only on C13.
* *(1)* Joint sup gains are sub-additive (0.17–0.50 of the sum at L = 6). Energy increments add only when the
  pieces are orthogonal (`joint_energy_ge`): measured ratio 0.60–1.95. With λ₀ < 1 a joint step also uses the
  slack once instead of L times (`joint_margin`).
* *(2)* Cubic bound 1.3–4.2× tighter than ℓ²ℓ²ℓ^∞ but vacuous; forced coefficient 10⁻⁹–3·10⁻⁴. Global Roth is
  below the selected frame (−1.2 to −5.3 bits).
* *(3)* KM sifting of the band needs C₀ ≈ 56–3000: cost p log(1/α) regardless of band energy.

*Next.* (Int′): prove a uniform lower bound on the best in-frame single phase-split gain in terms of the deficit
carried by intermediate frequencies, for arbitrary sets. Test less structured sets (random subsets of Behrend-type
sets, C11-type thinnings at several densities) to see whether the positive margins survive.

### 4az. (Int′): stress tests and the cell-share form (round 50, BJ §110)

*Status.*
* *Lean.* `CellShare.lean` (8 theorems): `pos_part_eq_half_abs`, `exists_paid_cell`, `mul_rpow_neg_sub`,
  `paid_of_le_rpow`, `sum_sqrt_le_card`, `sum_sqrt_le_concentrated`, `share_paid`, `trim_paid`.
* *Exact criterion.* A cell is paid (λ₀ = 1) iff its share of the frame's A-mass is ≥ μ^{1−1/C₀}
  (√μ for C₀ = 2). Pigeonhole gives a Rényi-type sufficient condition.
* *Stress (108 runs, N up to 235 299).* Two negative margins at λ₀ = 1 (C9 ∪ random −0.04, C13 ∪ random −0.06, both
  without intermediate deficit); none at λ₀ = ½. Margins do not fall with thinning or N.
* *But not discriminating.* Sparse regime (|A|·α ≤ 10 for most sets), degenerate frames of size 1–14 (random sets
  then also show +0.03 to +0.27), and trimming of empty window tails (F_cell ≈ 1 in 71–96% of the window).
* *Partial annihilation* lowers the cost (≤ ½ bit for K = 2) but does not supply gain: a first-harmonic deviation must
  be κ ≥ 0.21–0.75; observed 0.13–0.36.

*Next.* (Cell-share): prove a frame-relative deficit ⇒ arc-discrepancy inequality, or test it on dense sets with few
3APs (n_eff ≫ 1) at N ≥ 10⁷.

### 4ba. (Cell-share): divergence form, phase-law deficit, dense test sets (round 51, BJ §111)

*Status.*
* *Lean.* `CellDivergence.lean` (5 theorems): `lt_two_mul_of_unpaid_compl`, `lower_of_unpaid_compl`, `kl_le_entropy`,
  `le_sqrt_of_perturb`, `trilinear_ge`.
* *Divergence form.* No paid cell or co-cell ⇔ bounded ratio μ/F < C/(C−1), i.e. D_∞(μ‖F) < log 2 for C₀ = 2. It
  allows 41% relative fluctuations and caps the cyclic phase deficit only at 7/8.
* *Circle model.* Unpaid perturbations carry phase deficits of 0.06–0.19 for |Ŵ| ≥ 0.5, so no single-line g beats f.
* *Dense sets* (torus shells and annealed sets, α = 0.05–0.2, |A|α = 242–4002, Def(A) up to 0.71).
  * With a non-degenerate selection, arc margins are +0.004 to +0.132.
  * But the payments are all trimming-type (μ ≥ 0.62), and the selected phase laws have Def_γ ≤ +0.02.
  * Random controls have no intermediate frequency, so the test is vacuous on them.
* *Erratum X34.* On the examples and in the circle model, the single-line (Cell-share) proof route is blocked (evidence, not a theorem).

*Next.* A joint-phase (multi-frequency) cell-share inequality excluding trimming cells, i.e. a Bohr-set increment that
keeps KM almost-periodicity in the intermediate band.

### 4bb. (Cell-share), joint form: joint phase laws, boxes and depletion (round 52, BJ §112)

*Status.*
* *Lean.* `JointCell.lean` (8 theorems): `exists_ratio_ge_energy`, `energy_refine`, `paid_iff_ratio`,
  `paid_needs_of_le`, `nontrim_paid_needs`, `rank_log_cost`, `box_mass_ge`, `paid_of_depleted_compl`.
* *Captured deficit.* The joint law of 3–4 band frequencies captures up to 90% of Def(A) on annealed sets (17–90% at d = 4) (0% with one
  frequency; random 0%).
* *Cells never pay.* A rank-d cell needs ratio ρ^{−d/2}. Observed ratios are ≤ 2 outside small-n_eff noise, and margins run from −0.6 to −2.6.
* *Boxes and unions.* Non-trimming boxes pay on the shells (η = 0.2: +0.09 to +0.17, stable in N). On the annealed
  sets the sign changes with N. Nothing pays at η = 0.5 on every instance. Margins are resolution-sensitive.
* *Routes.* DRC/sifting, the energy increment and L^p/almost-periodicity do not pay at fixed C₀. A box's rank cost is
  additive through Σ slab masses.

*Next (joint depletion).* Prove that band deficit forces O(1) slabs of total mass t ∈ [η₀, η] holding at most
(½ − c)t of the points, or find a family where this fails uniformly in N.

### 4bc. (joint depletion): optimised slabs, seeds, and the marginal obstruction (round 53, BJ §113)

*Status.*
* *Lean.* `DepletedSlab.lean` (6 theorems): `depleted_gain`, `bonferroni_count`, `bonferroni_weighted`,
  `union_balanced`, `prod_rpow_ge`, `steps_le`.
* *Numerics.* 5 families × 3 N × 6 seeds, optimised arcs, three frequency choices, controls.
  * Positive in mean at t ≥ 0.2 (+0.01 to +0.14), but annealed CIs reach 0. Negative at t ≥ 0.5 everywhere.
  * The α = 0.2 annealed family declines in N (+0.144 → +0.014). Shells are constant.
* *Diagnosis (X35).* Bin count ≤ 0.03; frequency choice ≤ 0.1; annealing frozen by round 100. Instance and
  frame-scale variance (S = 134–87 005) explains round 52's sign changes.
* *Routes.* One-dimensional slab balance does not certify joint depletion: pairwise clustering is needed
  (`union_balanced`). Lower-tail sifting collapses to the upper tail. Thin-slab boxes are large-radius Bohr sets that
  lack regularity. A bounded non-uniform C₀ is harmless (`prod_rpow_ge`, `steps_le`).

*Next.* A pairwise-clustering lemma from the band deficit, and a regularity substitute for large-radius boxes; or
families where c·t → 0 with N, which would refute the uniform gap.

### 4bd. Hybrid accounting and one-dimensional depletion (round 54, BJ §114)

*Status.*
* *Lean.* `HybridLedger.lean` (8 theorems): `hybrid_total`, `hybrid_fraction`, `hybrid_budget`,
  `paid_with_overhead`, `strip_gain_ge`, `exists_small_increment`, `soft_paid_of_sandwich`,
  `union_depleted_of_slabs`.
* *Accounting.* Costly KM steps (extra B = c·log(1 + log u)) are harmless iff there are O(K / log log u) of them. A
  constant fraction f adds f·c·log(1 + log u) per step. A strip step of margin m has 2m bits of slack for overhead and
  gain ≥ 2^m. Small c·t is fine only with overhead proportional to the gain.
* *Mechanism (X36).* The depletion is one-dimensional: single slabs hold 0.16–0.49 of their share (controls
  0.40–0.97). Intersections are not enriched, there is no corner structure, and additive closure is inconsistent
  across families.
* *Regularity.* Smoothing costs ≤ 0.03 bits at κ = 1/64. The regular-radius pigeonhole works for boxes, with a
  measured constant of 1–2.8.

*Next.* Prove multi-direction one-dimensional depletion from band deficit, uniformly in N, on all but
O(K / log log u) steps; wire `hybrid_total` into the KM step-supply theorem; and do the next step's Fourier analysis
relative to a smoothed-box frame.

### 4be. Deficit to slab: the tension resolved, phase-law limits, and the budget in the main bound (round 55, BJ §115)

*Status.*
* *Lean.* `HybridKM.lean` (4 theorems: the hybrid step supply, the iteration, and `km_card_lt_exp_of_hybrid_supply`
  and `_budget`, with no log log when R·B ≤ κK). `LowerTail.lean` (14 theorems: deficits, tails, dilution, rotation
  averaging, kernel pigeonhole, Wiener transfer).
* *Tension.* The single-phase cubic deficit Σp̂(k)²p̂(−2k) sees only (k, 2k) pairs, while depletion follows the first
  band coefficient: corr(κ, 1 − q) = 0.91. The exact example 1 + cos θ has D3 = 0 and empty arcs.
* *Limits.* A diluted law has κ up to 2δ and no slab below 1 − δ (`dilution_no_tail`), so phase-law moments cannot
  force a paid slab. Fejér averaging forces one only if 2κ + W cos Δ ≥ 1 (15 of 1080 frequencies).
* *Numerics.* c is not a function of H_int (corr 0.11). It is N-uniform on shells α = 0.1 (+0.073, +0.075; margin
  0.034 bits) but declines on annealed α = 0.2 (+0.26 → −0.14).
* *Soft boxes.* Wiener norm ≤ 2.41 per arc at κ = 1/64, so the Fourier analysis transfers at a constant loss.

*Next.* Prove an alignment lemma that uses the frame's phase-law shape and 3AP-freeness, not moments. Restate the KM
step for Bohr systems with radius vectors.

### 4bf. Centred slabs, the C₀ threshold, and why shells deplete (round 56, BJ §116)

*Status.*
* *Lean.* `AlignTail.lean` (10 theorems): slab payment at general C₀ (`slab_paid_pow`, `slab_gain`), deficit regions
  from a coefficient (`deficit_region_of_coeff`), cap concentration, `centred_box_eq` (a centred slab leaves a
  width-vector Bohr set with the old widths), and the constant-rank bound `km_card_lt_exp_sq_of_const_rank`.
* *Radii.* The width-vector KM step already exists (`WidthStepAt`, `WidthLedger`; erratum X38). Centred slabs need no
  shrink of the old radii; off-centre slabs do (rounds 3, 16).
* *Threshold.* Depth ½ is the C₀ = 2 convention; at fixed C₀ the threshold is q < q*(t, C₀) → 1 − 1/C₀ (0.69 at
  C₀ = 3, t = 0.2). C₀ = 3, η = 0.2 separates sets from controls on round 55's data.
* *Mechanism.* On shells the deepest frequency is a generator, aligned, with a single deficit arc centred at the
  antipode: a fixed-dimension sphere-marginal effect. On Behrend spheres the single-direction depth is ≈ 0.75/k and a
  paid box needs rank increment ≍ k/C₀ (model computation).
* *Annealed decline.* Largely a fixed annealing budget artefact (X39): with the budget scaled with N the depth is
  0.88–0.91, but the arcs are off-centre.

*Next.* Prove a centred-arc lemma with a higher-harmonic hypothesis (h1 ≥ h₀) on all but R steps; compute the joint
(γx, γd) law; run the alternating KM-proxy/slab simulation and the matched-S, N = 3·10⁶ checks.

### 4bg. Off-centre slabs as phase-offset boxes; regularity inheritance; κ/2 rotation bound (round 57, BJ §117)

*Status.*
* *Lean.* `OffsetSlab.lean` (12 theorems): offset-box closure, differences, translate form and sandwich,
  `shift_overlap_ge`, `exists_large_of_rotation_re` and `exists_neg_of_antiperiodic` (half-circle deficit ≥ κ/2),
  `kappa_accum` and `repairs_le_budget`.
* *Audit.* The KM chain (`FullStep7`, 58 modules) uses no frame symmetry: `pair_count_ge` is off-path and `neg_mem_bohr`
  is applied only to the shift set. Off-centre slabs need no translate (erratum X41); the chain needs a refactor to
  offset frames. Offset boxes need a half-core point for the doubling and volume bounds; a strict core test finds none
  for 25–44% of annealed off-centre arcs.
* *Regularity.* β/(1 − t) = 0.84–1.00; with shifts narrow in the new direction κ_new/κ_old = 1 + O(width) (1.02 at
  width 0.005 on shells).
* *Arcs.* Exactly centred arcs pass C₀ = 3 in 7/9 and C₀ = 4 in 8/9 top-κ cases; annealed depth comes from the offset.
* *Chain proxy.* 1–2 paid slabs per frame; the KM proxy cycles, so the no-slab fraction (0.4–0.6) is not a usable
  estimate.

*Next.* Refactor the KM chain to an abstract frame interface; prove κ_γ ≥ κ₀ with a small higher-harmonic tail on all
but R steps; build a faithful KM proxy.

### 4bh. κ normalisation settled; coefficient-or-rank dichotomy; offset-frame halving and doubling (round 58, BJ §118)

*Status.*
* *Normalisation.* κ is relative (A's phase law normalised to mass 1); κ_abs = α_F·κ_rel, and the paid threshold is
  C₀ ≥ 2/κ_rel. The only general lower bound is Roth's κ_rel ≳ δα_F, a worst case (erratum X42 qualifies "κ ≍ α
  generically").
* *KM.* A relative increment ε on a box of Wiener norm W gives κ_rel ≥ ε/W (`paid_of_box_increment`); at KM's polylog
  rank this is exp(−polylog), so KM does not supply a constant κ.
* *Dichotomy (Lean).* `coeff_or_wiener_large` with `paid_of_coeff`: either some κ_rel ≥ κ (paid at C₀ = ⌈2/κ⌉) or
  every increment box has rank ≥ log(ε/κ)/log 2.41. True but weak: it does not bound the costly steps.
* *Arithmetic (Lean).* `pow_le_of_bernoulli` (q* ≥ 1 − 1/C₀ for every t), `paid_of_depth`.
* *Offset frames (Lean).* `offBox_double`, `midpoint_mem` (halving), `offBox_card_two_mul_le` (volume doubling from a
  half-core point), `offBox_shift_overlap`; every frame property the chain uses now has an offset version, conditional
  on a half-core point.
* *Numerics.* On shells at N = 10⁶, κ_rel rises as α falls (0.024 → 0.061 → 0.12 at α = 0.05, 0.025, 0.0125); annealed
  sets at small α are unresolved. Rank-r box increments do not separate A from controls. The joint (γx, γd) law is far
  from a product, and with it a single band coordinate predicts no 3AP deficit. Half-core failures are all repairable
  by trimming, 21/23 still paid at C₀ = 3, but at a median cost of about half the slab's mass.

*Next.* Restate FullStep7 for offset frames; measure the frame mass in B_Γ(ρ/2); held-out estimates of box
increments; attack the bounded-rank branch of the dichotomy.

### 4bi. Per-direction pricing of gap (b); mixed ledger; held-out increments; B_Γ(ρ/2) half-core (round 59, BJ §119)

*Status.*
* *Re-pricing (reviewer, checked).* In the width-vector ledger a slab adds one direction with θ = 1
  (`slab_paid_shrink`), so it never charges old widths. Slabs are limited by rank: 4U/κ slabs fit D′ ≍ M₀u⁵ once
  κ_rel ≳ u⁻⁴ (`slab_count_le_of_kappa`), not κ₀ ≈ 0.1 (erratum X43). Behrend's κ ≍ 1/k ≍ 1/u is then cheap.
* *Mixed ledger (Lean).* `mixed_total`, `mixed_budget`: the target is Σ_j b_j = O(K) for the extra old-width shrinks
  b_j; `sum_b_le_of_big_gain`: big-gain costly steps self-pay; `card_costly_mul_le` counts the rest.
* *Held-out numerics.* Set increments survive on the held-out half (rank 1: +0.06–0.81; controls ≤ +0.05 on large frames, up to +0.10 on small ones); rank 1
  carries most of rank 3; no parity collapse; a new direction with old widths fixed gives a paid increment in 13/13
  set cases, so no observed case needs an old-width shrink (at small u, where u⁻⁴ is loose).
* *Half-core.* The frame's own B_Γ(ρ/2) (mass 0.44–0.47) contains a half-core point in 36/36 cases; trimming is not
  needed (erratum X44).
* *Not done.* FullStep7 for offset frames; a slab step type in the mixed ledger; wiring `mixed_total` into
  `card_lt_of_widthStepAt`; small-α annealed frames at 10⁶.

*Next.* Prove that on all but O(K / log u) steps one of: κ_rel ≳ u⁻⁴ on a new direction, a KM increment with old
widths within a constant, or b_j ≤ cℓ_j. Build the slab step type and wire the mixed ledger.

### 4bj. The KM step's old-width shrink, factor by factor; gap (b) is a count of KM steps; carried-frame slab chains (round 60, BJ §120)

*Status.*
* *Shrink ledger (Lean, `ShrinkDissect`).* log(1/λ) = log(1/r) + 4 log J + log J₀ + log 786432, with u-exponents
  4 (Chang radius r), 20 (J⁴, regularity), 14 (J₀ = 4J₁MJ₂): 38 in all; log(1/λ) = 38 log u + 422. The 44 of
  `kmLam6_ge` absorbs constants (erratum X46).
* *Not one factor.* Only r can be confined to new directions (`localChangSplitAt_poly`: s on Γ₀, r on Λ). Without it,
  (16384u)⁻⁴⁰ ≤ λ ≤ u⁻⁶ (`kmLam6_noChang_*`, true exponent 34). The remaining narrowings are regularity slacks κ/(9D),
  each ≥ log(9D/κ) ≈ 5 log u per old direction and not reweightable (R3's `sum_log_inv_ge_of_sum_le`).
* *Count.* `card_le_of_sum_le` with `mixed_budget`: Σ b_j = O(K) iff #KM = O(K / log u).
* *Slab chains (numerics).* §119 (8)'s "no band after 2–3 steps" came from re-framing the kept set from scratch
  (erratum X45). With the frame carried and held-out scoring, chains run 2–4 steps, every step paid (C 2.0–5.3),
  growing the density ×3.8–14. They stop only at finite size or saturation; no tested chain needed a KM step (small u).
* *Piece-averaging.* T(ν)/T(1_B) = (1 − c²/4)^d on Bohr boxes: the gap is ≈ dc²/4, so c ≲ d^{−1/2} is needed. That
  halves a regularity layer and no more. Only the frame-level count was tested.
* *Secondary.* `widthStepAt_of_unit_shrink` (θ = 1 steps are always paid), `widthStepAt_mono`, `paid_mono`. Slabs should
  be charged their mass, not through `WidthStepAt` (uniform g, |Γ| log 81). `ledger_potential_iteration` is the
  wiring target. FullStep7 for offset frames: not attempted.

*Next.* A slab-supply statement: on all but O(K / log u) steps, a paid new-direction slab with κ_rel ≳ u⁻⁴ (or a
big gain). Then the concrete mixed step type (slab by mass, KM by counter) into `ledger_potential_iteration`, and
FullStep7 restated with `LocalChangSplitAt` (saving 4 log u per step on old widths).

### 4bk. Slab supply: the exact Roth floor with the frame factor τ_K; the mixed ledger; patchwork adversary (round 61, BJ §121)

*Status.*
* *Lean.* `FloorSupply` (exact Fourier Roth floor: κ_top ≥ (2/3)Δτ_Kα_F/(1+α_F)) and `MixedLedger`
  (`costly_vol_le`, `card_lt_of_mixed`: mass-charged slabs plus counted costly KM steps); floor 1573; commit 513797d.
* *Easy phase* α_F τ_K Δ ≥ 3u⁻⁴ gets supply from the floor; τ_K halves per slab, so the reviewer's δα_F floor is
  optimistic (erratum X48).
* *Numerics.* an10/sh are not 3AP-free (X47). On exactly 3AP-free families (ss, beh, anfree, shfree) κ stays 0.35–0.92
  at every step until finite size; the hard phase (α_F ≲ 10⁻⁵ with α_F²|K|τ_K > 1) is out of numerical reach.
  Patchwork adversary: global κ_top 0.44–0.47 for m ≤ 256 in all modes; no dilution; inconclusive on affinity.
* *Open.* Hard-phase count: no slab ⇒ increment localised in old directions (via `exists_factor_ge_root`) ⇒ big gain
  only if good translates are sparse. Round-62: sharper patchwork (3AP-free by construction per piece), the c ≈ ½
  log-density conjecture, wiring `floor_supply` into Bohr-normalised `slab_keep_gain`.

### 4bl. Floor → paid slab wired; τ_K = Σ_ε(|K_ε|/|K|)² exactly; class floor; dry frames sparse (round 62, BJ §122)

*Status.*
* *Lean (11e1a1e, floor 1585).*
  * `FloorSlab`: discrete layer cake, a relative coefficient gives a paid keep slab of gain 1 + κ/2,
    `floor_slab_gain`, and `dry_density_lt` / `log_dry_density`.
  * `MidParity`: `mid_arc_iff`, `card_same_class` (τ_K is exactly the parity-class sum), `two_class_sq`,
    τ_K ≥ 2^{−d}, and the class floor `exists_class_coeff_ge`.
* *Numerics.*
  * log κ_top slopes per slab step lie in [−0.08, +0.06], against −0.69 for the floor: τ is a loss of the method.
  * Class floor: τ = 1, about 2^{0.4r} better than the standard floor, residual ≈ 2^{−0.6r}.
  * Constant-ratio localisation is not killed for r ≤ 3 (toy slabs only).
  * Sharper patchwork, 3AP-free by construction: κ_top 0.6–1.1, dilution ≤ 1.7×.
* *Open.*
  * Hard-phase count: slab, or localisable at ρ/C, or big gain.
  * A floor without 2^{−cd} loss: frame-normalised, using μ̂_K(−2ξ) concentration, or the sifted L^p floor.
  * KM-localised increments on chain data; FullStep7.

### 4bm. Sifted floor as a physical split; tent deficit carries the class gap; chain increments survive constant ratio (round 63, BJ §123)

*Status.*
* *Lean (7efac05, floor 1590).* `SiftSplit`: `gap_split`, `sift_term_le` (α^{−1/k}U_k, with no τ and no
  |E|/|M|), `sift_dichotomy`, `located_vacuous`, `half_pow_le_of_log`.
* *Numerics.*
  * Toys at r = 1, 5, 6, 7: the class gap is 0.78–0.95 and t₁ is 0.33–0.85, with no 2^{−cr} trend. U_k and
    κ_sift do not separate free from null at toy size.
  * Chains (beh, shfree, anfree): the held-out slab gain survives on x + B_old(cρ), down to c = ⅛, with up to 4 old
    directions.
  * Toys at r = 5–7: the median falls to the null at |B| ≤ 1583, which is finite size and inconclusive.
* *Parked.* L² single-frame and class floors (DoublingBarrier); the located c-lemma (vacuous from the first KM step).
* *Open.*
  * Tent deficit ⇒ constant-ratio localisation (a proof).
  * Sifting term ⇒ a single slab rather than a rank-u⁴ Chang output.
  * A KM step inside the chain code; FullStep7.

### 4bn. Tent shortfall at levels ≤ 2 localises with 1/d loss; ss/beh gaps are carried by the sifting term (round 64, BJ §124)

- The 2^{−0.28d} typical-region loss for full-tent averaging is verified. The Lean lemmas are
  `exists_superlevel_ge`, `gibbs_le` and `mixture_pigeonhole`.
- Proved in `TentLocal`:
  - `level1_slab`: level-1 deficit t ⇒ a centred old-direction slab with deficit ≥ t/(2d).
  - `pair_region`: the pair version, with t/4.
- Free toys: levels ≤ 2 carry all of t₁ for r ≤ 6. On the structured sets, t₁ ≤ 0: on ss the sifting term
  carries the whole gap; on beh it carries the positive part.
- KM emulation (S = A∩(A−s)): A's gain on S's slab survives at c = ½, ¼ on anfree and shfree, but not on beh.
- Next:
  - (i) a concentration lemma: level-1 mass on O(u⁴) directions, or a multi-slab version of `level1_slab`;
  - (ii) a density-matched control for the ss and beh frames;
  - (iii) on beh, dependent-random-choice from S's increment back to A.

### 4bo. Paying for the level-1 slab; the sign-adapted box costs one KM narrowing; beh returns S's increment to A but is not dry (round 65, BJ §125)

- `LevelLedger` (Lean):
  - batch concentration (`level1_slab_batch`, t/(4|E|));
  - saturation (`abs_sum_mul_le_coeffs`, `level1_slab_saturated`);
  - the weighted-ledger clause (`exp_log_le_of_gain`, Cs = 2 log C/κ);
  - the box expansion (`box_expand`, `powerset_sum_split`, `box_gain_of_levels`): the level-1 terms add,
    giving a gain ≥ t/2 independent of |I| when levels ≥ 2 lose ≤ t/2.
- The box costs θ = ¼ on all old widths at once, i.e. one costly-clause step with Λ = ∅. Uniform-θ caveat: the
  gain must survive on the centred ¼ sub-box.
- Toys: the L_j are spread evenly (d_eff ≈ r), and the box gains at r ≤ 3 and is empty from r = 5 at this N.
- beh (d = 6): an all-centre box gives 2.25–3.35, against a null of 1.07–1.35.
- beh drc: S's slab gives A a gain of 1.43–1.70, but A's own top slab already gives 2.00/4.00 (not dry).
- Next:
  - (i) a dry step at scale (longer chains);
  - (ii) E_c with the correct KM normalisation;
  - (iii) uniform-θ sub-box gain;
  - (iv) wire `exp_log_le_of_gain` and box steps into one `card_lt_of_mixed` instance.
- Kill tests (box3.py):
  - T1 passes at free r ≤ 4 and on beh, but beh has E_u[W] = 2–13, so it is not product-like;
  - T2 (uniform-θ sub-box) passes on beh, with gains 3.7–4.5 against a null q90 of 1.2;
  - T3 (KM return on a dry step) is untested at scale;
  - T4 (E_c) is killed everywhere.
- Gap (ii) and gap (iii) restate R64's gaps; gap (i) is new in form.

### 4bp. Known constructions do not go dry; the log log is Raghavan's per-step radius term; corners need Bohr sets too (round 66, BJ §126)

- Lean: `card_lt_of_box_slab` wires box, slab and KM steps into one `card_lt_of_mixed` instance;
  `dry_gap_lt` (restates `floor_supply`).
- Green–Wolf/Elkin sets keep a coefficient of 2/π (0.62–0.64) at every θ_i, through four chain steps. Only
  random-deletion sets at α²|K| < 10 went dry, and T3 there passes at c = ½ and fails at c = ¼.
- Audit of Bloom–Sisask and Raghavan: 𝔽_qⁿ is clean; in ℤ the log log is the radius factor
  (c/(2dℒ))^(O(log σ)) per increment (Raghavan, Prop. 4.2).
- Audit of JLLOS: corners in general groups use Bohr sets (§§6–7), so this is not a Bohr-free route (killed).
- Next: constant radius ratio per unit of log σ inside Raghavan's Proposition 4.2 framework.

### 4bq. Raghavan's Prop. 4.2 factor by factor; only iterated sifting scales with the gain; the radius ledger (round 67, BJ §127)

- Lean: `RadiusLedger` (`card_calls_le`, `radius_budget`, `log_volume_le`, `card_lt_of_unit_cost` via
  `card_lt_of_box_slab`). Per-call cost a·log σ + b gives a total of (a + b/g₀)ℒ, so the log log is absent iff a = O(1)
  and b = O(g₀).
- Raghavan's radius per call: F1 input nesting (A.8), F2 Hölder lifting (L4.4), F3 iterated sifting (L4.5/4.8,
  (c/2d)^{O(log σ′)}, the only gain-proportional term), F4 Croot–Sisask window (Thm 4.9), F5 local Chang (L4.10,
  ν/(d²ℒ⁴), the only 1/ℒ). F6 (passing back to a translate) costs nothing.
- F5's ℒ also sits on the old frequencies: Sanders math/0605520 L4.12 uses auxiliary radius κδ/(2|Λ|), κ ≍ 1/d. So the
  Chang split removes only the new-frequency half (kill test, done).
- Constant-ratio window measured: |B_{1.25ρ}|/|B_ρ| = 1.25^d and |B_{2ρ}|/|B_ρ| ≈ 2^d (KILL at d ≥ 6); the slack 1/(4d) keeps
  the ratio at 1.28 for every d.
- No mechanism forces σ′ ≥ d^c: small-gain calls are the §120(3) / Path 5 count (restatement).
- Next: L4.8 Case (2) as a constant-ratio increment (F3), and the frequency of Case (2) on our families.

### 4br. Sanders' Cotlar sum S(L) decays on our frames; Case (2) L^p smoothing killed; SiftCase in Lean (round 68, BJ §128)

- Lean: `SiftCase` (`exists_local_lp_ge`, `local_lp_ge_peak`, `box_sumset_card`, `box_doubling`, `cotlar_split`; floor
  1609 → 1614).
- Gap (iii) / Sanders `math/0605520` L4.12: `|Λ|` comes from Claim 1's Cotlar sum `S(L)`. Generic greedy Chang `Λ` gives
  `L* = 1` for `|Λ| = 4..11` (PASS); exact product-box worst case gives `L* = ⌈log₃(|Λ|/log 2)⌉ = O(log |Λ|)`; `cotlar_split`
  captures the decay-aware bound in Lean. Bloom `1405.5800` (`Γ`-dissociativity) and Sanders `1011.0107` L6.3 are killed
  (linear in `|Λ|`, and Bloom has `exp(−O(L²))` old-frequency slack).
- Case (2) `L^p` smoothing at `c = 1/2` (`smooth_v2.out`): KILLED for `p = 2, 4, 8` (slope `0.170` vs exact `log(6/5) = 0.1823`,
  i.e. `(5/6)^{r/p}`). Lemma 4.8 Case (2) frequency (`case2.out`): KILLED (100% Case (2), forced whenever `|B₂| ≤ 16^p`).
- Window = frame doubling proved in Lean (`box_doubling`: `K ≥ (3/2)^d`, approaching `2^d`).
- Strategic step back (§128(7)): 10 concrete angles listed beyond local refinement of Raghavan Prop. 4.2.

### 4bs. Green–Wolf in its own Γ-box kills new-direction slabs; giant-step budgets & bounded-height cap in Lean; Lewko/FHHK/PFR audited (round 69, BJ §129)

- Lean: `GiantCotlar` (`two_tier_radius_budget`, `giant_step_radius_budget`, `few_costly_radius_budget`, `cotlar_geom_le`,
  `cotlar_geom_le_two`, `cotlar_floor_le`, `sigma_le_of_bounded_height`; floor 1614 → 1621).
- Partner Item 1 (Angle 10): Green–Wolf (`0810.0732`) inside its own `Γ`-box at `d = 7` (`N = 2·10⁶`) has `α²|K| = 675.4`,
  `Δ = 0.8108`, and `κ_new = 0.0780 = 4.45|A|^{-1/2} < u^{-4} = 0.1642`: **KILLED** (structure is old-span `2θ_i`, R13).
- Partner Item 2 (Angles 1 & 8): `giant_step_radius_budget` shows `g_big ≥ b` eliminates the `log log` factor, while
  `sigma_le_of_bounded_height` shows bounded height `‖μ_A ∘ μ_A‖_∞ ≤ H μ(B)⁻¹` caps `σ' ≤ H = O(1)` before local Chang,
  pinning the obstruction on bounded-height dust `(BH)` (§55).
- Partner Item 3 (Angle 7 & Angle 9): Lewko `2605.19310` (`(log log N)^{-1/11}`), FHHK `2311.12248` (nested regular Bohr sets),
  and GGMT PFR `2311.05762`/`2404.02244` (bounded torsion) all **KILLED** as Bohr-free routes to `exp(−(log N)^{1/6})`.
- Angle 2 parked: `decay.out` kills geometric Hamming-weight decay on finite Bohr sets (noise floor `|B'|^{-1/2}`), captured
  by `cotlar_floor_le`.

### 4bt. Coupled giant-step ledger, rotated-shell rank-0 survival, and `gw_d7` `(BH)` lab (round 70, BJ §130)

- Lean: `GiantLedger` (`coupled_giant_log_volume_le`, `card_lt_of_coupled_giant`, `giant_step_count_le`,
  `rank0_slab_pricing`, `wing_slab_gain`, `l2_increment_le_of_bounded_height`; floor 1621 → 1627). Couples
  `D = D_cheap + costly.card · M` into `card_lt_of_box_slab` so `g_big ≍ log ℒ` cancels F3's `a ≍ log ℒ` directly.
- Rank-0 old-span slabs (`rot_shell.out`, `wing_scale.out`): **PASS** even on randomly rotated anisotropic shells
  (`d = 5..8`, `N = 2·10⁶`): `d · κ_old = 0.692 → 0.793` (`w = 0.25`, 4–8× above noise) and `0.292 → 0.742` (`w = 0.25/d`).
  By `rank0_slab_pricing`, `κ_old ≥ c/d` achieves `O(d)` log-volume per unit log-gain with zero new frequencies.
- Verified kills: Bloom–Sisask `2007.03528` §11 (`O(1)` increment, sealed by `l2_increment_le_of_bounded_height`) and
  Schoen `2005.01145` Thm 15 (`rk ≪ δ^{-1+c}`) **KILLED** for `poly(ℒ)`-rank `(BH)` dust.
- `gw_d7` `(BH)` lab: linear all-`d` shrink `c = 0.50` reaches `σ = 2.405` at `log_vol = 6.26` (`|S| = 30`), while a
  **degree-2 quadratic shell carrier** reaches `σ = 3.868` at `log_vol = 1.35` (`|S| = 4,041`), pointing to quadratic
  Bohr / nilmanifold carriers for Round 71.

### 4bu. Parallelogram-law quadratic-tilt kill, `U³` zero-diagonal kill of universal rank-0 slabs, and global hypercontractivity audit (round 71, BJ §131)

- Lean: `QuadTilt` (`parallelogram_sq_sum`, `hard_shell_step_le`, `hard_shell_no_3ap_of_step_gt`,
  `soft_tilt_3ap_ratio`, `soft_tilt_3ap_distortion_ge`, `iter_rank0_volume_le`; floor 1627 → 1633).
- Hard quadratic shells & soft quadratic tilts `w_t(v) = exp(−½ t ‖u‖²)` **KILLED**: `P₃/p_S³` collapses
  `0.227 → 0.0006` (`d = 5..20`), and soft tilts need `|t| ≫ 1/d` (`t = −30`) for `σ ≈ 1.5..1.9`, distorting
  3APs by `exp(Θ(d))` (`7.24 → 2799`, `50.1 → 1.16×10⁷` at `t = −50`; R14 wall).
- Iterated rank-0 single-interval Bohr trims reach `α ≥ 0.50` at `logV/(d·logG) = 0.55..1.34` on `gw` and `rot_w25`
  (`d = 5..15`), and survive `typ_shell` (`d·κ = 0.286..0.400`), but are **KILLED as a universal `(BH)` route**
  by true `U³` mod-1 zero-diagonal quadratics (`arXiv:math/0503014`, `β = 50, 200`: `d·κ = 0.027..0.103 < 0.25`, pure noise).
- Global hypercontractivity (`arXiv:2307.01356v2` Thms 1.3–1.4 & `arXiv:2103.04604v1` Thm 1.2) **KILLED** for
  `1/log ℒ` Chang-rank compression: requires `L^∞` restriction control on all `k`-slices AND Thm 1.4 is tight
  with the exact same `log(1/α)` factor as classical Chang.

### 4bv. `U²` vs `U³` decoy kill, finite-`N` joint `(rank-1 ∨ rank-0)` dichotomy survival, and closing combined ledger (round 72, BJ §132)

- Lean: `CombinedLedger` (`rank1_slab_count_le`, `combined_rank_le`, `combined_log_volume_le`,
  `card_lt_of_combined_ledger`, `combined_sixth_exponent_budget`, `exists_u2_coeff_ge_of_trilinear`; floor 1633 → 1639).
- Round 71's `U³` mod-1 zero-diagonal quadratic kill confirmed as a **3AP-rich decoy** (`Gowers–Wolf`
  `arXiv:0711.0185`, `arXiv:1002.2210`, true complexity 1 = `U²`-controlled): at `d = 7`, `β ∈ {20, 50, 200}`
  all have `Δ ∈ [−0.067, +0.017] < 0.1` (`d · κ_old = 0.032..0.039`). Round 72(b) Weyl-differencing **ABORTED**.
- Finite-`N` (`N = 2,000,003`, `d = 5..8`, exact FFT over all `ξ ≠ 0`) test of the joint
  `(rank-1 slab on ANY ξ ≠ 0 with κ(ξ) ≥ u⁻⁴) ∨ (rank-0 single-coord k θ_i slab with d · κ_old ≥ 0.25)`
  dichotomy on strictly 3AP-free (`Δ = 1`) sets: **8/8 SURVIVES** (`diag_ss_free`: `max_κ / u⁻⁴ = 8.74..66.98×`,
  `d · κ_old = 0.82..1.11`; `greedy_u3_free`: `max_κ / u⁻⁴ = 1.34..10.41×`, `d · κ_old = 0.41..0.53`,
  `H_max = 0.44..0.85`). Continuum wrapped-Cantor controls (`d · κ_old = 0.04..0.11`, `κ_lin = 0.85`) confirm
  the rank-1 arm is genuinely needed. Caveat: `u = 1.88..3.31` is modest; Round 73 must stress-test `u ≥ 5`.
- `combined_sixth_exponent_budget` proves that coupling rank-1 slabs (`κ₁ ≳ L / u⁴`), rank-0 halvings
  (`κ₀ ≳ 1 / D`), and giant KM steps (`g_big ≳ L`) cancels every `L = log u` factor into an `L`-free `O(u⁶)` bound.

### 4bw. Large-`u` / high-`d` dichotomy survival, `A₂`/dense-`Q` positive-definite shell survival, and sharp `(L², L³, L⁴)` flat-spectrum obstruction (round 73, BJ §133)

- Lean: `FlatSpectrum` (`flat_spectrum_moments`, `flat_spectrum_l2_l3_l4_witness`,
  `flat_spectrum_matches_u2_floor`, `parseval_weighted_rms_le_of_bh`,
  `l2_mass_above_threshold_le_of_bh`, `l2_sum_le_of_pointwise_bh`; floor 1639 → 1645).
- Sharp `(L², L³, L⁴)` flat-spectrum boundary sealed: `M = N / (Δ² α³ K)` frequencies at height
  `c = Δ α² K` (`κ = Δ α`) simultaneously satisfy `L²` Parseval, `L³` deficit `Δ`, and `(BH)` `L⁴`
  energy (`H₂ = 1 + Δ² α`), proving `L²/L³/L⁴` moments alone cannot beat `exists_u2_coeff_ge_of_trilinear`.
  `l2_sum_le_of_pointwise_bh` records that `GiantCotlar.sigma_le_of_bounded_height`'s pointwise `L^∞`
  `(BH)` is strictly stronger than `L⁴` Fourier energy.
- Finite-`N` (`N = 10,000,019`, `u ∈ [4.65, 6.04]`, exact FFT) joint `(rank-1 ∨ rank-0)` dichotomy
  **SURVIVES (0 kills)**: `cantor_torus_m4_new` (`b_j ∉ Γ`, `Δ = 0.877`, `|A| = 19,251`, `u = 4.87`)
  evades rank-0 (`d · κ_old = 0.0154`) but is caught by rank-1 at `312.4× u⁻⁴ log u`; `greedy_u3_10M`
  (`u = 4.65..6.04`, `Δ = 1`) is caught by both (`36.5..208.6× u⁻⁴ log u`, `d · κ_old = 0.40..0.75`).
- Strictly convex positive-definite shells on `[−¼, ¼]^d` (`d = 8 → 64`): single-coordinate rank-0
  halvings **SURVIVE** (`d · κ_old = Ω(1)`, NOT `o(1)`): Behrend `0.29`, `A₂` hex `0.33`, stretched
  `A₂` `0.55` (exact DP), and dense random `Q = Oᵀ Λ O` `d · |mean_k| = 0.09..0.12` (`8–20σ`, 10M MC).

### 4bx. Genuine `(BH)` (`H_max ≤ 20`) adversaries, direct KM `L^p` sifting kill, and `bh_forbids_small_difference_concentration` (round 74, BJ §134)

- Lean: `BHConcentration` (`bh_card_sq_le`, `bh_forbids_small_difference_concentration`,
  `bh_carrier_density_ge`, `bh_height_ge_of_small_diff`, `shao_1d_3ap_ratio_le`,
  `lp_sum_le_of_pointwise_bh`; floor 1645 → 1651).
- `bh_forbids_small_difference_concentration` proves `|D| / |K| ≥ (c² − c / |A|) / H` under pointwise
  `L^∞` `(BH)`, ruling out Shao `arXiv:2611.29676` (`H_max = e^u`), asymptotic smooth Behrend shells
  (`H_diff` climbs `30.1 → 70.5 → 84.6` for `N = 1M → 3M → 10M`), and sparse thinned sets `S ∩ R_p`
  (`H_diff ≈ 1 / α_0` verified to 2 sig figs; `α_0 = 0.09` gives `H_diff = 10.96` and `max_κ = 304.4× u⁻⁴ log u`).
- Direct KM `L^p` sifting (`p ≍ u`) rank compression under pointwise `(BH)` alone is **KILLED**:
  on genuine `(BH)` `greedy_u3_10M_d4` (`H_diff = 2.12`, `Δ = 1`), `‖g‖_{2,4,6,8} = (0.418, 0.369, 0.422, 0.514)`
  stays capped below `H_diff` (`lp_sum_le_of_pointwise_bh`) while `L²` energy spreads over `930,429` modes.
- `greedy_u3_10M_d4`'s `d · κ_old = 0.7448` is diagnosed as a uniform `+10%` Bohr-box boundary effect
  (`P(|u_j| ≥ 0.125)_A = 0.548..0.558` on all 4 coords); Round 75 will test a boundary-neutralized adversary.

### 4by. Finite-sample noise-floor audit, periodic-torus greedy null check, and `2⁻ᵈ` dilution kill of naive `2A ⊂ (K+K)\(A+A)` (round 75, BJ §135)

- Lean: `SumsetComplement` (`threeAPFree_double_disjoint_offDiag_sum`, `card_double_inter_le_sdiff`,
  `density_increment_of_sumset_avoiding_in_twoK`, `bh_sumset_coverage_ge`,
  `twoK_slice_dilution_increment`, `density_le_one_sub_coverage`; floor 1651 → 1657).
- **Noise-floor grounding correction:** On all 5 periodic tori `(ℤ/Mℤ)^d` (`d = 4..6`, `H_diff = 3.0..3.5`)
  and `glob_greedy_cap_K`, greedy 3AP-free sets have `kap1(A)/kap1(R) = 0.82..1.09×` (indistinguishable from
  random-subset noise, stopping at `|A| ≍ √|G|`, past the endgame `|G| ≤ e^{2u}`). In Rounds 72–74's
  `greedy_u3_10M` (`|A| = 6,000`), `kap1(R) ≈ 0.071` was `22×` above `u⁻⁴ log u`, so `greedy_u3_10M` cannot
  be cited as large-`u` evidence for `CombinedLedger`. In the true low-noise regime (`|A| = 219,479`,
  `null = 0.0085 < u⁻⁴ log u = 0.0254`), `low_noise_2Dcantor` (`H_diff = 9.95`, `Δ = 0.632`) still has
  `54.8×` null (`18.3× u⁻⁴ log u`).
- **CLEAN KILL of naive `2A ⊂ (K+K)\(A+A)` for `d ≥ 1`:** At `N = 2·10⁶` with fixed `α²|K| = 4`,
  `|(A+A) ∩ 2K| / |2K| = 0.3482, 0.1934, 0.1047, 0.0286` for `d = 2, 3, 4, 6` — matching `2⁻ᵈ (|A+A|/|K|)`
  to 3 sig figs (`twoK_slice_dilution_increment` records the `d = 0` vs `d ≥ 1` boundary).

### 4bz. Low-noise FFT-gradient 3AP optimizer, 4-paper minimal-energy meta-audit, and Lean seal of asymmetric Bohr sumset dilution (round 76, BJ §136)

- Lean: `SumsetComplement` (`asymmetric_sumset_card_ge_of_bh`, `partial_narrowing_le_two_pow_neg_d`,
  `partial_narrowing_lt_two_pow_neg_d`, `asymmetric_bohr_sumset_dilution`; floor 1657 → 1661, commit
  `ce26f70`), sealing both naive `A + A` and asymmetric/partially-narrowed `A + A'` sumset-complement
  increments via `2^{-(d-k)} (ε/d)^k ≤ 2^{-d}`.
- **Low-noise FFT-gradient 3AP-deficiency optimizer (`|A| = 50k–200k`, `u = 2.30`, `null < u⁻⁴ log u`, zero boundary):**
  Unconstrained `min T_3(A)` on `ℤ/500,009ℤ` (`|A| = 50k`) and `ℤ/2,000,003ℤ` (`|A| = 200k`) spontaneously
  condenses into an exact 3-adic Cantor harmonic tower `{ξ₀, ξ₀/3, ξ₀/9}` (`Δ = 0.62–0.71`, `H_diff = 9.7–9.9`,
  `kap1 = 0.93–0.99` = `41–79×` null, `31–33× u⁻⁴ log u`, top-3 `|f̂|/|A| ≈ 0.50`). Along the fine Pareto
  frontier (`μ_flat = 0..8`), forcing `kap1 < u⁻⁴ log u` triggers a sharp first-order cliff between `μ_flat = 0.05`
  (`Δ = 0.389`, `kap1 = 0.584`) and `μ_flat = 0.10` (`Δ = 0.043`, `kap1 = 0.025`). Kill criterion **SURVIVES**.
- **4-paper minimal-energy meta-audit (KM `2302.05537`, BS `2309.02353`, Raghavan `2603.27045`, Shkredov `1212.6414`):**
  Minimal additive energy `E(A) ≤ H α⁴ |K|³` (`H ≤ C log u`) improves **zero** intermediate post-KM steps
  (unbalancing, DRC/sifting, spectral entropy, Bohr regularity, higher energies `T_k`, or sumset expansion
  under `2⁻ᵈ` dilution); it is strictly the worst-case pseudorandom regime. Any `log log`-free step under `(BH)`
  must therefore exploit `{0,1}`-valuedness / nonnegativity rather than energy.

### 4ca. Lean seal of the Shao sublinear-`p` `L^p` barrier, and post-Shao audit (round 77, BJ §137)

- Lean: `BHConcentration` (`exp_le_one_add_add_two_sq`, `rpow_le_quadratic`, `rpow_avg_le_quadratic`,
  `shao_1d_lp_moment_le`, `shao_product_3ap_and_lp_bounds`, `shao_lp_barrier_at_sublinear_p`; floor 1661 → 1667,
  commit `e1b6527`, CI `51765662510` green). With `c = (log u)^{1/8}`, `η = c/u`, `m = ⌊u/η⌋`,
  `p = u/√(log u)`, `A = [η, 1)^m` has `Λ₃(A) ≤ ε` and `‖f_A‖_p < 9/8`, so no counting-robust inequality proves
  `‖f_A‖_{u/√(log u)} ≥ 1.125`.
- Post-Shao audit (RES-99): `O(u^4)` per step comes from both sifted sets paying `α^p`; `O(u log u)` radius loss has
  outer-step and inner-doubling sources; products with all factors of density `> 1/2` cannot avoid `−2A`.

### 4cb. Lean seal of the HKL Theorem 4 two-fold AP codimension barrier, and literature audits (round 78, BJ §138)

- Lean: `HKLBarrier` (`hkl_twofold_ap_codim_barrier` and 25 supporting theorems; floor 1667 → 1693, commit
  `bc32406`, CI `51772404974` green), formalizing HKL `arXiv:2612.03344v1` Theorem 4 (`k = 2`): codimension
  threshold `Ω_ε((log₂(1/α))²)`, i.e. `Δd = Ω(u^4)` on sifted sets of density `e^{−Θ(u²)}`.
- Audits (RES-100, RES-101): Fei `2611.38354v1` (martingale AP, `k² → k`; `k = O(1)` already in Raghavan),
  HKL `2612.03344v1`, Yao Zhi `2610.03750v1` (weighted branch budget; `log(1/ρ_J) = Θ(u log u)` remains), and
  Leng–Milićević `2612.23392v1` / `2612.23514v1` do not beat `O(u^4)` as written.

### 4cc. Lean seal of the Cantor-product density-increment barrier, and sifted-HKL / increment audits (round 79, BJ §139)

- Lean: `CantorBarrier` (`cantor_density_increment_barrier` and supporting theorems; floor 1693 → 1717, commit
  `dd096f9`, CI `51775910876` / `51776158450` green): `H = {0,1,3,4,9,10,12,13} ⊂ ZMod 27` lifted to
  `H × ZMod M`, density `8/27`, `Λ₃ = 27/64 < 1/2`, `(μ ∘ μ)(x) ≤ 27/8 < 4`, `‖μ ∘ μ‖_p ≤ 27/8 < 4` for all
  `p ≥ 1`; counting-robust density increments stay `O(1)`.
- Audit (RES-103): sifted sets with sparse `f` raise the HKL barrier to `Ω(u^5 / (log u)³)`; forcing `M = u^δ`
  by larger `p` costs an extra `log M`; Stam / Cramér–Rao keeps batched / Gaussian-weighted regularity at
  `Ω(u^6 log u)`.

### 4cd. Lean seal of the generalized Stanley `Λ₃ → 0` super-increment barrier, and strict-`Λ₃ = 0` / `O(1)`-round kill tests (round 80, BJ §140)

- Lean: `CantorBarrier` (`generalized_cantor_super_increment_barrier` and supporting theorems; floor 1717 → 1739,
  commit `7865cbf`): `{0,1}^k × ZMod M ⊆ (Fin k → ZMod 3) × ZMod M`, `k(u) = ⌈√(log u)⌉`, density `(2/3)^k`,
  `Λ₃ = (3/4)^k → 0`, `(μ ∘ μ)(x) ≤ (3/2)^k < u^δ`, `‖μ ∘ μ‖_p ≤ (3/2)^k < u^δ` for all `p ≥ 1`; seals
  `M = u^δ` at `Λ₃ → 0` and `O(1)`-round counting-robust global extraction.
- Kill tests (RES-106): no strictly 3AP-free counterexample with `‖f_A‖_{u/√(log u)} → 1` found; in the sifting +
  HKL pipeline, `d_J log(1/ρ_J) = (6 − log J / log u) u^6 log u` for every `J ∈ [1, u]`.

### 4ce. Lean seal of the characteristic-0 slice-rank barrier for the cyclic 3AP tensor (round 81, BJ §141)

- Lean: `SliceRankBarrier` (`diagTensor_slice_rank_ge`, `simplexTensor_slice_rank_ge`,
  `cyclic3APTensor_slice_rank_ge`, `cyclic3APTensor_complex_slice_rank_ge`; floor 1739 → 1751, +12,
  commit `8dccdc9`, CI `51783032342` green).
- For odd `N ≥ 1`, any field `𝔽` with a primitive `N`-th root `ω` and `(N : 𝔽) ≠ 0` (in particular `ℂ`),
  every `(a, b, c)`-slice decomposition of `cyclic3APTensor N` satisfies `N ≤ a + b + c`. This rules out
  characteristic-0 slice-rank / CLP / Strassen–Zuiddam asymptotic-spectrum attacks on `cyclic3APTensor N`.

### 4cf. Lean seal of the characteristic-`p` slice-rank barrier for the cyclic 3AP tensor (round 82, BJ §142)

- Lean: `SliceRankBarrier` (`simplexTensor_eq_char_p_pullback_cyclic3APTensor` at line 1002, using
  `charPShift` at line 923; `cyclic3APTensor_charP_slice_rank_ge` at line 1037;
  `cyclic3APTensor_char_p_slice_rank_ge` at line 1055; floor 1751 → 1754, +3, commit `ac01fd9`,
  CI `51785217474` green). All 12 Round 81 theorems are kept.
- For any odd prime `p`, any field `𝔽` with `CharP 𝔽 p` (and over `ZMod p`), and any `k : ℕ`, every
  `(a, b, c)`-slice decomposition of `cyclic3APTensor (p ^ k)` satisfies `p ^ k ≤ a + b + c`, via the
  nilpotent shift `u = single 1 1 − single 0 1` in `AddMonoidAlgebra 𝔽 (ZMod (p ^ k))` (`u ^ (p ^ k) = 0`)
  and the bijection `y ↦ −2 * y − 1`.

### 4cg. Lean seal of the Salem–Spencer sumset-coverage, circulant reflection, and level-2 Lasserre barriers (round 83, BJ §143)

- Lean: `SalemSpencerBarriers` (`salemSpencer_full_sumset_and_offdiag_barrier` at line 255,
  `salemSpencer_circulant_reflection_full_fourier_support` at line 383,
  `lasserre_level2_3ap_sdp_barrier` at line 498; floor 1754 → 1778, +24, commit `1c2b00c`,
  CI `51788125068` green).
- Barrier 6: for every `k`, the Salem–Spencer set `S_k ⊆ ZMod (3 ^ k)` has cardinality `2 ^ k`, is strictly
  3AP-free, and satisfies `S_k + S_k = ZMod (3 ^ k)`; its off-diagonal sumset is disjoint from `2 • S_k` and has
  cardinality `3 ^ k − 2 ^ k`. Barrier 7: every complex separator `f` with `f|_{S_k} = 1` and
  `f|_{R(S_k)} = 0` has full Fourier support `3 ^ k`. Barrier 8: for every `N ≥ 1`, `lasserreMatrix N` is
  symmetric, positive semidefinite, satisfies every distinct 3AP moment inequality, and attains value `N / √3`.

### 4ch. Lean seal of the multi-scale shrinkage and product-lift barriers (round 84, BJ §144)

- Lean: `ShrinkageAndLiftBarriers` (`multiscale_bohr_jensen_shrinkage_barrier` at line 61,
  `brunn_minkowski_convex_shrinkage_barrier` at line 92, `epi_gaussian_shrinkage_barrier` at line 124,
  `j_step_shrinkage_accumulation_barrier` at line 165,
  `productLift_lp_invariance_and_reflection_flip_barrier` at line 377,
  `salemSpencer_productLift_lp_invariance_and_reflection_flip_barrier` at line 405; floor 1778 → 1798, +20,
  commit `7a8288d`, CI `51790418297` green).
- Barrier 9: weighted Jensen (`∑ w i * δ i ≤ ε` gives `D * log (D / ε) ≤ ∑ w i * log (1 / δ i)`),
  Brunn–Minkowski (`(1 + δ) ^ d ≤ 1 + ε` gives `δ ≤ ε / d`), and EPI / Gaussian
  (`(d / 2) * log (1 + δ ^ 2) ≤ C` gives `δ ^ 2 ≤ 4 * C / d`) shrinkage bounds, with per-step losses
  accumulating to at least `(J * (J + 1) / 2) * Δd * log (Δd / ε)` over `J` steps. Barrier 10: the lift
  `H × ℤ/Mℤ` keeps the density and all `L^p` moments of the sum convolution (and, for odd `M`, of the
  reflection convolution) of `H`, yet lies inside its own reflection set; for `S_k` this contrasts with
  `S_k ∩ R(S_k) = ∅`.

### 4ci. Lean seal of the all-field non-circulant Haemers minrank barrier (round 85, BJ §145)

- Lean: `SalemSpencerBarriers` (`matrix_rank_ge_of_diag_submatrix` at line 518,
  `salemSpencer_noncirculant_haemers_minrank_ge` at line 652,
  `independent_zero_pattern_contains_offdiag` at line 706,
  `independent_zero_pattern_rank_eq_card` at line 718; floor 1798 → 1809, +11, commit `6424d19`,
  CI `51792400404` green). All 24 Round 83 theorems are kept.
- For every field `𝔽`, every `k ≥ 1`, and every matrix `B` on `ZMod (3 ^ k)` (circulant or not) with nonzero
  diagonal and `B x y = 0` whenever `x ≠ y` and `2 * x − y ∈ R(S_k)`, `3 ^ (k − 1) ≤ B.rank`, via the
  residue class `V₂ = {x ≡ 2 (mod 3)}` of size `3 ^ (k − 1)`. For odd `N ≥ 1`, a matrix with nonzero diagonal
  and zero off-diagonal entries has `B.rank = N`.

## 5. Seeds judged and set aside

* **Seed 3 (a different potential).** The final contradiction is the volume bound, so any
  potential reduces to the three levers of §1.3. Folded into Paths 5 and 8.
* **Seed 4 (amortise `log d`).** In its natural form this does not help: `d_i ≥ ℒ⁴` at every
  step (`sum_rank_log_ge_of_shrink`; R70).
* **Seed 7.** Merged into Path 1, case (i).

## 6. Literature check (2026-12-03)

* Raghavan, arXiv:2603.27045. Thm 1.4 displays `exp(−Ω((log N)^{1/6}(log log N)^{−1/6}))N`,
  while the abstract text shows `log log(N)^{−1}`. The repo uses Thm 1.4.
* Bloom–Sisask 2309.02353 (`1/9`, `5/41` remark), Kelley–Meka 2302.05537, and the Bloom–Sisask
  exposition 2302.07211.
* Newer: arXiv:2611.40206 (lower bounds, Nov 2026) and arXiv:2611.14464 (arbitrary groups). Both
  cite Raghavan as the current best. Neither removes the `log log`.
* **Added 2026-12-07 (correction).** B. C. Kıral, "Removing a Logarithmic Loss in a Bound for Roth's
  Theorem", Zenodo 10.5281/zenodo.24643029 (2026-11-29). It claims `r₃(N) ≤ CN exp(−c(log N)^{1/6})` by
  lowering the total rank to `O(L⁵/log L)`. The record was removed on 2026-12-02 with reason "retracted";
  the reason is not public and the argument is unchecked. It is not on arXiv. So the `log log` is
  still not known to be removed, but this attempt must be cited (BJ §88).
  Round 29 check (BJ §89): only a 410 Wayback snapshot survives. The indexed record text has a "Note on the
  use of AI tools": the proof was AI-generated and AI-checked, and the named author did not verify it. No
  public reason for the retraction and no public discussion were found.

## 7. Honest overall assessment

Progress:
* The residual now has one precisely named cause (§1.1).
* The three sufficient levers are each pinned in Lean (§1.3).
* Path 1's box case is a concrete reduction on paper: a box-like over-represented region is
  usable at `O(ℒ²)` per step, with no Croot–Sisask. Its Lean support is the budget lemma.

What is still open is the dust case, meaning spread superlevel sets and product-like fine energy.
That is genuine new mathematics, and no path above yet delivers a log-log-free `1/6`. The most
direct next step is Path 1's box-increment lemma together with Path 2's comb mass. Path 3 runs in
parallel on the Lean side.
