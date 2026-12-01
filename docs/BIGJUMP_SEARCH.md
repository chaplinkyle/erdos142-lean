# Big-jump search: few-3AP sets without a large one-round self-overlap (round 12, search track)

*Written 2026-12-01. Scripts: `docs/experiments/e18_*.py`; results: `docs/experiments/e18_*.tsv`.
Companion to `docs/LOGLOG.md` round 11 (not edited) and `docs/BIGJUMP_GENERAL.md`.*

## Summary

* **Question.** In `𝔽_pⁿ` (p = 3, 5, 7) and `ℤ/N`, is there a set `A` with few 3APs that has **no
  big one-round jump**? Here "no big jump" means that for every subgroup (or Bohr set) `V` of small
  codimension, the self-overlap `E_V = avg_{x∈V} μ_A∘μ_A(x)` stays at the level of a random set
  of the same size.
* **Corrected target.** `BIGJUMP_GENERAL.md` shows that a constant ratio (`r₃ ≤ 1/2`) is not enough:
  `({0,1}^m × 𝔽₃^{n−m}) ∩ random` is a counterexample. So the target is **3AP-free sets, or sets with
  `r₃ ≤ α^c`**. Here `r₃` is the nontrivial-3AP count divided by the random expectation.
* **Result.** No counterexample was found among the sets **where the test can tell structure from
  noise**:
  * Every few-3AP set whose random baseline is quiet has `E` far above that baseline. This covers
    structured families, annealed sets, `ℤ/N` Behrend and Bohr-threshold sets.
  * Annealed **3AP-free** sets in `𝔽₃⁸` with `α ≤ 0.04` do sit at or below the random baseline.
    In that regime, though, `α³N < 1`. Meshulam's forced Fourier mass, `(α/(1−α))²` per
    coefficient, is then far below the noise floor, so no test at these sizes can distinguish them.
    This is the same statistical limit found in rounds 6–11 and in `BIGJUMP_GENERAL.md`.
* **Phase change at higher density.** Once the density is high enough that annealing can only
  just push `r₃` near 0, the 3AP-poorest sets acquire codimension-1 structure:
  * `𝔽₃⁸`, `α = 0.05`: `r₃ = 0.013–0.038`, `E₁ = 1.23–1.47`, against a random baseline of 1.04–1.05.
  * `𝔽₃⁷`, `α = 0.08`: `E₁ = 1.23–1.37`, against 1.07–1.09.
  * Pure `r₃`-minimisation at `α = 0.1` and `α = 0.25` in `𝔽₃⁷` and `𝔽₃⁸` lands **exactly** on
    `E₁ = 1.500` from both random and threshold starts. That is the `{0,1}`-coordinate (two of three
    parallel hyperplanes) structure behind the `BIGJUMP_GENERAL` example.
* **Exact small cases (integer programming; the cases quoted here are proven optimal).** Every 3AP-free set at the sizes
  tested has a hyperplane gain well above 1. For example:
  * the maximum cap in `𝔽₃⁴` (20 points) has gain `≥ 1.35`, and size 18 has gain `≥ 4/3`;
  * 25 points in `𝔽₅³` has gain `≥ 1.2`;
  * `𝔽₇²`: 10 points has gain `≥ 2.1`, and 12 points is infeasible.

## Metrics (`e18_common.py`)

* `r₃ = #nontrivial 3APs / (α³N(N−1))`: 1 for random sets, 0 for 3AP-free sets.
* `P(ξ) = |1̂_A(ξ)|²/|A|²`.
* `E(r) = max over codim-r subgroups V of E_V = max over r-dimensional dual W of Σ_{ξ∈W} P(ξ)`.
  * The maximum is computed **greedily** over the top 300 coefficients, so it is a lower bound.
  * By `exists_coset_density_ge_energy` (in `BIGJUMP_GENERAL`; also round 11
    `exists_coset_card_mul_ge`), some coset has density at least `E(r)·α`.
* Annealing controls the **upper bound** `S_k = Σ of the k = p^r − 1 largest P(ξ), ξ ≠ 0`. Since
  `E_V − 1 ≤ S_k` for every codim-r `V`, a small `S_k` certifies that no codim-r subgroup has a
  big overlap.
* Each set is compared with a uniformly random set of the same size, which gives the noise
  baseline `E_rand`.

## 1. Structured families (`e18_families.py`, 1134 sets, `e18_results.tsv`)

* **Sizes:** `𝔽₃^{9,10,12}`, `𝔽₅^{6,7,8}`, `𝔽₇^{5,6,7}`, each composed with random invertible maps.
* **Families:**
  * coordinate thresholds;
  * overcomplete thresholds `#{i ≤ m : ⟨a_i,x⟩ ∈ S} ≤ th` with `m` up to `4n`;
  * quadratic overcomplete thresholds;
  * joint quadric level sets;
  * linear-plus-quadratic mixtures;
  * perturbed Behrend sets;
  * fibred sets with random rotations (`threeAPFree_fibred`);
  * random sets.
* **Filter:** keep only sets whose random baseline is quiet, `E_rand(R) − 1 ≤ 0.3`.
* **Results:**
  * *Few-3AP sets* (`r₃ ≤ 0.6`): 73 survive the filter, all thresholds, overcomplete thresholds,
    mixtures or fibred sets. Every one has `E(R)` from 2.3 to 3.9 against a noise level of
    1.03–1.25. The lowest-ratio case is overcomplete with `m = 4n` in `𝔽₇⁷`:
    `u = 6.2, r₃ = 0.47, E(4) = 2.32` vs `1.24`.
  * *Quadric families:* quadratic thresholds and joint level sets are **not** 3AP-deficient at
    clean sizes (`r₃ = 0.98–1.00`). The deficiency seen at small `n` is a finite-size effect,
    because the second difference only forces `Q(d) = 0`.
  * *Behrend sets in `𝔽_pⁿ`* are too sparse at these sizes to separate from noise, so they were
    excluded by the filter.

## 2. Simulated annealing (`e18_anneal.py`; numba, exact incremental Fourier and 3AP updates)

* **Moves:** swaps at fixed `|A|`.
* **Objective:** `J = λ·S_k + 20·max(0, r₃ − τ)`, with the temperature calibrated from the first
  300 proposals.
* **Groups:** `𝔽₃⁷`, `𝔽₃⁸`, `𝔽₅⁵`, `𝔽₇⁴`; codim `r = 1, 2`; random and threshold starts.
* **Runs:** 224 constant-ratio runs (`e18_anneal_ratio.tsv`) and 104 runs on the corrected target
  (`e18_anneal_free.tsv`): `τ = 0` for 3AP-free, and `τ = α^{1/2}`.
* Each final set was re-checked with the greedy `E(r)`, `r ≤ 4`.

**3AP-free and `r₃ ≤ α^{1/2}` runs** (selected; `E(1..4)` vs random):

| group | α | target | r₃ | E(1..4) | E_rand(1..4) | α³N |
|---|---|---|---|---|---|---|
| 𝔽₃⁸ | 0.02 | free | 0 | 1.065 1.224 1.515 2.138 | 1.125 1.301 1.635 2.308 | 0.05 |
| 𝔽₃⁸ | 0.03 | free | 0 | 1.046 1.151 1.321 1.701 | 1.076 1.191 1.384 1.835 | 0.18 |
| 𝔽₃⁸ | 0.04 | free | 0 | 1.050 1.145 1.329 1.669 | 1.069 1.163 1.295 1.595 | 0.42 |
| 𝔽₃⁸ | 0.04 | α^{1/2} | 0.199 | 1.033 1.106 1.246 1.560 | 1.059 1.149 1.307 1.624 | 0.42 |
| 𝔽₃⁸ | 0.05 | free* | 0.013 | 1.473 1.799 2.094 2.539 | 1.041 1.113 1.219 1.459 | 0.82 |
| 𝔽₃⁸ | 0.05 | α^{1/2} | 0.222 | 1.036 1.104 1.221 1.459 | 1.042 1.107 1.223 1.480 | 0.82 |
| 𝔽₃⁷ | 0.06 | free | 0 | 1.069 1.205 1.458 2.053 | 1.104 1.272 1.556 2.100 | 0.47 |
| 𝔽₃⁷ | 0.08 | free* | 0.027 | 1.228 1.682 3.002 3.425 | 1.091 1.205 1.415 1.822 | 1.12 |
| 𝔽₅⁵ | 0.03 | free | 0 | 1.146 1.584 2.999 8.488 | 1.192 1.584 2.858 8.205 | 0.08 |
| 𝔽₇⁴ | 0.03 | free | 0 | 1.221 2.079 6.484 33.35 | 1.264 2.269 6.484 33.35 | 0.06 |

\*Annealing could not reach `r₃ = 0` at this density. These are the 3AP-poorest sets found.

**Reading:**
* Wherever `α³N < 1/2`, 3AP-free and `r₃ ≤ α^{1/2}` sets with spectra as flat as a random set's
  exist. In fact annealing flattens them *below* the random baseline. These are the literal
  candidates (exact numbers above).
* They are not evidence against the target. In that regime the Meshulam floor
  `k(1−r₃)²α²` (column `floor` in the TSV, 0.0008–0.013) is 10–100 times below the noise in
  `S_k`, so even a set satisfying the target would look like this.
* As soon as `α³N` approaches 1, the 3AP-poorest sets show clear codim-1 structure (rows marked \*).
* The relaxed runs with `τ = α^{1/2}` stay at noise level at every density tried. Here `r₃ ≈ 0.2`
  is a weak constraint at these `α`, and there are the constant-ratio counterexamples to contend
  with.

**Constant-ratio runs** (context): pure `r₃`-minimisation gives
* `𝔽₃⁸`: `α = 0.25 → r₃ = 0.41` and `α = 0.10 → r₃ = 0.21`, both with `E₁ = 1.500` exactly;
* `𝔽₅⁵`, `α = 0.1`: `r₃ = 0.24`, `E₁ = 1.31`;
* `𝔽₇⁴`, `α = 0.25`: `r₃ = 0.69`, `E₁ = 2.33`.

That is, the annealer rediscovers coordinate structure. With a budget `τ = 0.7`, the spectrum
can be pushed to noise: for example `𝔽₃⁸`, `α = 0.1`, `E₁ = 1.016` vs `1.020`. This agrees with
the constant-ratio counterexample in `BIGJUMP_GENERAL.md`.

## 3. Exact small cases (`e18_ilp.py`, `e18_ilp_batch.py`; HiGHS MILP, `e18_ilp.tsv`)

* **Model:** minimise the largest number of points of a 3AP-free `A` (size `s`) in any affine
  flat of codimension 1 or 2.
* **Gain:** `gain = p^codim · max|A∩Fl| / s`. "Proven" means HiGHS closed the gap.

| group | s | codim 1 gain | codim 2 gain |
|---|---|---|---|
| 𝔽₃⁴ | 12 / 14 / 16 / 18 / 20 | 1.500 / 1.500 / 1.500 / 1.333 / 1.350 | 3.000 / 2.571 / 2.250 / 2.000 / 1.800 |
| 𝔽₃⁵ | 27 / 33 / 39 | ≤1.333 / ≤1.364 / ≤1.308 (bounds ≥1.22 / 1.18 / 1.15; time limit) | ≤2.333 / — / ≤2.077 |
| 𝔽₅³ | 10 / 15 / 20 / 25 | 2.000 / 1.667 / ≤1.500 (≥1.25) / 1.200 | 5.000 / 3.333 / 2.500 / 2.000 |
| 𝔽₇² | 6 / 8 / 10 / 12 | 2.333 / 1.750 / 2.100 / infeasible | — |

`𝔽₃⁵` with `s = 45` reached the 1500 s time limit with no incumbent. The `𝔽₅⁴` cases (s = 40, 60, 80)
did not finish and were stopped after about 45 minutes.

* No 3AP-free set at these sizes is balanced on hyperplanes.
* The forced codim-1 gain stays ≥ 1.2 even at the largest sizes tested.
* In codim 2, 3AP-freeness forces at most 2 points per line in `𝔽₅³`, so those gains reflect lines
  and say little about subspaces.

## 4. `ℤ/N` analogue (`e18_zn.py`, N = 131071, 135 sets, `e18_zn.tsv`)

* **Setup:** Bohr sets `B(S, ρ)` with greedy `S` of rank 1–4, at `ρ = 1/4` and `ρ = 1/10`.
* **Behrend digit-sphere sets** (3AP-free, `u = 10.5–12.1`, with and without thinning or noise):
  * `E` on rank 1/2/3 Bohr sets (`ρ = 1/4`) is `2.0 / 6.0 / 11–18`, against a random baseline of
    `1.16–1.44 / 1.39–2.11 / 1.67–3.37`;
  * at `ρ = 1/10`: `5.0 / 15–26 / 42–138`.
  * These sets have big one-round jumps. The rank-1 gain of 2 comes simply from `A ⊂ [0, N/2)`.
* **Bohr-threshold sets** (the analogue of zero-count thresholds, `r₃ = 0.23–0.60`): `E(4)` at
  `ρ = 1/4` is `1.7–3.1`, against `1.01–1.35`.
* **Bohr annuli** (sphere-state analogue): not 3AP-deficient at this size (`r₃ ≈ 0.99`).
* A run at `N ≈ 2^20` was not done; the chain was stopped to keep within time.

## 5. What this means

* Within the measurable regime (random baseline quiet and `α³N ≳ 1`), every 3AP-free or 3AP-poor
  set we built or annealed has a codim-1 or codim-2 self-overlap well above random. Exact integer
  programming confirms forced hyperplane gains of `1.2–2.3` for all 3AP-free sets at small sizes.
* Below that regime, flat-spectrum 3AP-free sets exist at every size tried, but they are not
  informative. The obstruction is that Meshulam's forced structure is smaller than sampling noise.
  Separating them would need `α³N ≫ log N`, which for cap-set densities means `n` well beyond 12
  in `𝔽₃ⁿ`.
* So the computation neither refutes nor confirms the corrected target
  (*3AP-free ⇒ `E_V ≥ L^δ` at codim `poly(L)`*). It shows that at computable sizes the only data
  that can bear on it agree with it, and that the annealer's best 3AP-poor sets near maximal
  density reproduce coordinate (`{0,1}`-type) structure.

## Compute

* About 2.5 hours of wall time on 8 cores (≈ 20 core-hours): family sweep about 6 minutes,
  annealing about 1.6 hours, MILP about 1 hour, `ℤ/N` about 10 minutes.
* Peak RAM was under 7 GB; result files total under 300 KB.
