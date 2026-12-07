# Big jumps for general sets (round 12, general-set track)

*Written 2026-11-30. Lean: `Erdos142Lean/CapSet/BigJumpGeneral.lean`, `BigJumpRelative.lean` (§6), `BigJumpMixture.lean` (§7), `BigJumpCoherence.lean` (§8), `BigJumpLabel.lean` (§9), `BigJumpBohr.lean` (§10). Numerics:
`docs/experiments/bigjump_general_energy.py`, `docs/experiments/bigjump_cylinder_random.py`.
Companion to `docs/LOGLOG.md` rounds 9–11 (not edited here); a separate track handles
coordinate-symmetric sets.*

## Summary

* **The target from round 11, as stated, is false. A corrected version is open.** Round 11 asked:
  *if `A ⊆ 𝔽_pⁿ` has few 3APs relative to its density `α` (`L = log 1/α`), is there a subgroup
  `V` of codimension `poly(L)` with `E_V := avg_{x∈V} μ_A∘μ_A(x) ≥ L^δ`?* If "few" means a
  constant ratio (`r₃ := T(A)/α³ ≤ 1/2`), the answer is **no**. Take
  `A = ({0,1}^m × 𝔽₃^{n-m}) ∩ R`, where `R` is a random set of density `α₁`. Then
  `r₃ ≈ (3/4)^m` stays fixed (`0.42` for `m = 3`) while `L → ∞` as `α₁ → 0`. But
  `E_V ≤ (3/2)^m + 3^r/|A|` for every `V` of codimension `r`, and every coset of such a `V` has
  density at most `(3/2)^m α (1 + o(1))`. The numerics in §3 agree: `L` grows from 1.2 to 7.8
  while `log₂ E` stays at `1.75–1.87`.
* **What survives.** The integer iteration only ever sees *3AP-free* sets (every restriction of a
  3AP-free set is 3AP-free), where `r₃` is essentially `1/(α²|B|)`, not a constant. So the right
  target is: *3AP-free* (or `r₃ ≤ α^c`) ⇒ big jump. The example shows that **any proof must use
  that strength**. Kelley–Meka's spectral step only sees the bounded deficit `1 − r₃ ≤ 1`, which
  is identical for `r₃ = 1/2` and `r₃ = 0`. On its own it cannot give more than a bounded gain in
  one round.
* **New Lean (axiom-clean):**
  * an exact calculus for one-shot gains (refinement inequality, Pythagoras identity, floor,
    ceilings);
  * a reduction showing that an *energy*-increment step iterates into the big jump with no passing
    to cosets;
  * a measure version: smoothing never raises energy. This isolates the Bohr-set loss as a failure
    of the exact factorisation `μ_B = μ_{B'} * τ`.
* **Generic few-3AP sets look random at computable sizes.** Greedy 3AP-free sets and "alteration"
  sets in `𝔽₅⁶` and `𝔽₇⁵` have the same greedy one-shot energy as random sets of the same size,
  within noise. Structured (sphere) sets are far above random. This is the same statistical limit
  as rounds 6–11.

## 1. Lean: `Erdos142Lean/CapSet/BigJumpGeneral.lean`

Throughout, `G` is a finite abelian group, `A` a finset and `V ≤ W` subgroups. The count is
`count(V) = #{(x,y) ∈ A² | x − y ∈ V}`, the coset counts are `c_V(g) = |A ∩ (g+V)|`, and the
normalised energy is `E_V = |G|·count(V)/(|V||A|²)`, the average of `μ_A∘μ_A` over `V`.

| name | statement (plain) |
|---|---|
| `sum_sq_cosetCount` | `∑_g c_V(g)² = |V|·count(V)` |
| `card_mul_cosetCount_eq_sum` | `|V|·c_W(g) = ∑_{w∈W} c_V(g+w)` |
| `card_mul_selfOverlap_le` | **refinement**: `|V|·count(W) ≤ |W|·count(V)`, i.e. `E_W ≤ E_V` |
| `sum_sq_sub_eq` | **Pythagoras**: `∑_g (|W|c_V − |V|c_W)² = |V||W|(|W|count(V) − |V|count(W))` |
| `card_mul_sum_cosetCount_mul`, `cosetCount_add_mem` | cross term and `W`-invariance used above |
| `selfOverlap_mono`, `selfOverlap_le_card_mul`, `card_sq_mul_le_selfOverlap` | count monotone; `count ≤ |V||A|`; `|A|²|V| ≤ |G| count` |
| `energy_mono`, `energy_le_index_mul` | `E_W ≤ E_V ≤ [W:V]·E_W` |
| `one_le_energy`, `energy_le_card_div`, `energy_top`, `energy_le_index` | `1 ≤ E_V ≤ min(1/α, [G:V])`, `E_G = 1` |
| `exists_coset_density_ge_energy` | some coset `a + V` (`a ∈ A`) has density `≥ E_V·α` |
| `chain_energy_jump` | `k` global steps `E ↦ (1+ε)E` give `(1+ε)^k ≤ E_{V_k} ≤ 1/α` and a coset of density `≥ (1+ε)^k α` |
| `exists_energy_ge_of_step` | **reduction**: if every `V` with `E_V < K` has `V' ≤ V` of index `≤ M` with `E_{V'} ≥ (1+ε)E_V`, then for every `k` some `V` of index `≤ M^k` has `E_V ≥ min(K, (1+ε)^k)` |
| `sum_sq_smooth_le` | `∑_x (∑_y τ(y) f(x−y))² ≤ ∑_x f(x)²` for probability weights `τ` |

**What these say.**

1. *Energy increments chain; density increments don't.* A density increment moves to a coset and
   changes the set. An energy increment is a statement about the same `A` on a smaller subgroup,
   and the refinement inequality makes it monotone. By `exists_energy_ge_of_step`, the round-11
   target follows from an **energy-increment lemma**: if `E_V < L^δ`, find `V' ≤ V` with
   codimension `+poly(L)` and `E_{V'} ≥ (1+c)E_V`. Iterating `O(δ log L)` times gives
   `E ≥ L^δ` at codimension `poly(L)·log L`.
2. *What such a step must produce* (`sum_sq_sub_eq`). The gain from `W` to `V` is exactly the
   variance of the `V`-coset densities inside each `W`-coset. A step must show that a 3AP-free
   set cannot be equidistributed among the `V`-cosets of *every* low-codimension refinement.
3. *Floors and ceilings.* `E_V ≤ [G:V]`, so a jump by `K` needs codimension at least
   `log K / log p`. `E_V ≤ 1/α` caps the total.
4. *Where the Bohr loss lives* (`sum_sq_smooth_le`). Energy relative to a measure `σ` is
   `‖1_A * σ‖₂²`. If the coarse measure equals the fine one convolved with a probability `τ`,
   energy is exactly monotone; this is how the group case works (`μ_V * μ_W = μ_W`). For Bohr
   sets, `μ_B = μ_{B'} * τ` holds only up to an error of about `d·ρ'/ρ`, and paying for that
   error is the `1/d` narrowing behind the `log log` (LOGLOG §1).

## 2. The counterexample to the constant-ratio target

Let `S = {0,1}^m ⊆ 𝔽₃^m`, which is 3AP-free (each coordinate of a nontrivial 3AP takes three
distinct values or is constant). Let `C = S × 𝔽₃^{n−m}` (density `β = (2/3)^m`), and let `R` be
uniformly random of density `α₁` with `α₁²·3ⁿ → ∞`. Put `A = C ∩ R`.

* **3APs.** Every nontrivial 3AP of `C` survives with probability `α₁³`, and the count
  concentrates. So `T(A) ≈ α₁³ T(C) = α₁³ β 3^{−m}` and
  `r₃ = T/α³ ≈ 3^{−m}/β² = (3/4)^m`.
* **Energy.** `Â = Ĉ * R̂`. The structured part of the energy is that of `C`, which is at most
  `1/β = (3/2)^m`. The random part adds about `[G:V]/|A|` in expectation (Parseval on `V^⊥`) and
  `≲ n·3^r/|A|` uniformly over `V`. So for codimension `r` with `n·3^r ≪ |A|`,
  `E_V ≤ (3/2)^m (1+o(1))`.
* **Cosets.** By Chernoff and a union bound over the `≤ 3^{nr}` subspaces, a coset of
  codimension `r ≤ n/3` has density at most `α₁(1+o(1))` on its `C`-part (for, say,
  `α₁ ≥ 3^{−n/4}`). So the best gain is
  `(3/2)^m (1+o(1))`.
* **Conclusion.** With `m` fixed and `α₁ → 0`, `L → ∞` while every one-shot gain (energy or
  coset) at codimension `≤ n/3` stays `≤ (3/2)^m + o(1)`. The constant-ratio target fails for
  every `δ > 0`.

The same works with `S` a cap set in `𝔽₃^m` (`r₃ = 3^m/|S|² → 0`) or a Behrend set in `ℤ/p`. In
every case `r₃` is a function of `β` alone, so `r₃ ≫ α^c` once `α₁ ≪ β`.

**Corrected target (open).** *If `A ⊆ 𝔽_pⁿ` is 3AP-free (or `r₃ ≤ α^c`) with `L ≤ n^{1/C}`, is
there a `V` of codimension `poly(L)` with `E_V ≥ L^δ`?* For *density* jumps on a coset this holds:
iterate Bloom–Sisask `O(δ log L)` times on nested cosets, since 3AP-freeness is inherited. The open
part is the one-shot energy version, which is what transfers to one Bohr narrowing.

## 3. Numerics

**Cylinder ∩ random** (`bigjump_cylinder_random.py 11 3 4`, `𝔽₃¹¹`, `m = 3`, greedy energy at
codimension `r = 1..4`):

| `α₁` | `|A|` | `L` | `r₃` | `log₂ E` at `r = 1, 2, 3, 4` |
|---|---|---|---|---|
| 1 | 52488 | 1.22 | 0.422 | 0.58 1.17 1.75 1.75 |
| 3⁻² | 5820 | 3.42 | 0.421 | 0.59 1.17 1.76 1.76 |
| 3⁻⁴ | 649 | 5.61 | 0.416 | 0.59 1.19 1.77 1.86 |
| 3⁻⁵ | 218 | 6.70 | 0.000 | 0.59 1.19 1.80 2.04 |

`log₂ (3/2)³ = 1.75`. The energy stays at the cylinder's own value while `L` grows. In the last
row `R` has become genuinely 3AP-free (`α₁²3ⁿ` is small) and the noise floor `3^r/|A|` starts to
lift the energy.

At `𝔽₃¹³` (`bigjump_cylinder_random.py 13 3 4`) the range extends to `L = 7.78`:
`r₃ = 0.42, 0.42, 0.42, 0.42, 0.42, 0.38, 0.56` and `log₂ E` at `r = 4` is
`1.75, 1.76, 1.76, 1.76, 1.77, 1.80, 1.87` for `α₁ = 3⁰, …, 3⁻⁶` (`L = 1.22 … 7.78`).

**Generic few-3AP sets** (`bigjump_general_energy.py`, 3 seeds, ranges over seeds; "alter" =
random set with the points in most 3APs deleted until `r₃ ≤ 0.3`):

| group | family | `α` | `log₂ E`, `r = 1, 2, 3, (4)` |
|---|---|---|---|
| `𝔽₅⁶` | greedy 3AP-free | .017 | .10–.16, .32–.37, .82–.93, 1.95–2.04 |
| `𝔽₅⁶` | alteration | .017 | .12–.14, .31–.38, .80–.85, 1.91–2.01 |
| `𝔽₅⁶` | random, same size | .017 | .10–.14, .30–.36, .83–.86, 1.92–2.00 |
| `𝔽₅⁶` | half of a sphere (structured) | .002 | 2.32, 3.44–3.51, 4.62–4.67, 5.82–5.98 |
| `𝔽₅⁶` | random, same size | .002 | .75–.96, 1.70–2.07, 2.97–3.44, 4.70–5.21 |
| `𝔽₇⁵` | greedy 3AP-free | .016 | .13–.21, .46–.52, 1.43–1.46 |
| `𝔽₇⁵` | alteration | .016 | .13–.15, .46–.49, 1.41–1.43 |
| `𝔽₇⁵` | random, same size | .016 | .11–.18, .43–.50, 1.40–1.45 |
| `𝔽₇⁵` | half of a sphere | .002 | 1.81–1.87, 3.26–3.43, 4.98–5.32 |
| `𝔽₇⁵` | random, same size | .002 | .83–1.20, 2.25–2.83, 4.00–4.75 |

Generic 3AP-free sets cannot be told apart from random ones at these sizes. The noise floor
`[G:V]/|A|` dominates, so whether 3AP-freeness forces power jumps cannot be tested at
`n ≤ 7`. The sphere family (box-supported, hence product-like) has large jumps, as in round 11.

## 4. Angles (14)

1. **Energy formulation and chaining** (Lean, §1). The target reduces to a relative
   energy-increment step `E_V ↦ (1+c)E_V` at codimension `+poly(L)`. Proved reduction; the step is
   open.
2. **Pythagoras / variance** (Lean). The step is equivalent to unequal distribution of `A` among
   the `V'`-cosets inside `V`-cosets. A natural route is a *relative* Kelley–Meka: run Hölder
   lifting and sifting on the balanced function `1_A − 1_A*μ_V`. The difficulty is that KM finds a
   different subspace for each `V`-coset, and the step needs one common `V'`. *Most promising open
   direction.*
3. **Constant-ratio counterexample** (§2, numerics). It kills every argument that uses only
   `r₃ ≤ 1/2`: one-round spectral positivity, unbalancing, Hölder lifting and sifting at higher
   moments. *Closed for `r₃ ≍ 1`; heredity or `r₃ ≤ α^c` is required.*
4. **KM sifting at higher thresholds.** Unbalancing gives `‖μ_A∘μ_A − 1‖_k ≥ c(1 − r₃)` at
   `k ≈ L`, so the deviation it sees is bounded. By angle 3, no sharpening of this step alone can
   give height `L^δ`. *Closed as a one-round tool; usable inside an iteration (angle 2).*
5. **Almost-periodicity at the spike.** `E_V = (μ_A∘μ_A * μ_V)(0)`, and `μ_A∘μ_A(0) = 1/α` is a
   spike of measure `1/|G|`. `L^p` almost-periodicity with `p ≈ L` cannot see it; it would need
   `p ≳ log|G|`, i.e. codimension `≈ nL`. It works if a *dense high level set* exists:
   `μ({μ_A∘μ_A ≥ 2L^δ}) ≥ α^C`. Then Croot–Sisask at `p ≈ CL` gives the jump at codimension
   `poly(L)`. *Reformulation; the dense high level set property fails in the counterexample, open
   for 3AP-free sets.*
6. **Bateman–Katz clumped/spread spectrum.** In the counterexample the structured spectrum is
   clumped (in an `m`-dimensional subspace) and the random spectrum is spread. The dichotomy
   would have to show that 3AP-freeness rules out "spread + bounded clump". BK work at density
   `≈ 1/n`; here `L ≪ n^{1/C}`, so their additive-energy bounds give nothing at codimension
   `poly(L)`. *Open, unpromising in this regime.*
7. **Chang + Meshulam one-shot.** `V = Spec_η(A)^⊥` has codimension `O(η^{−2}L)` and gain
   `1 + Σ_{Spec}|Â|²/α²`. Roth's identity only forces a constant gain at `η ≈ α`, i.e.
   codimension `α^{−2}`. *Closed (wrong regime).*
8. **PFR / polynomial Bogolyubov.** These give a subspace of codimension `O(L^4)` inside
   `2A − 2A`, which says the four-fold energy is positive on `V`, not that it is large. Entropic
   PFR gives `H` with `d(U_A, U_H) ≤ C·L`. Since `log E_H ≥ log[G:H] − H(π_H X)` and
   `H(π_H X) = d(U_A,U_H) − (log|H| − log|A|)/2`, this yields
   `log E_H ≥ ½ log[G:H] − (C − ½)L`. That is useful only when `codim H ≳ 2CL/log p`, and PFR does
   not control `codim H` (for random `A`, `H = G`).
   *Closed for one round without 3AP input.*
9. **Entropy / collision entropy.** `log E_V = log[G:V] − H₂(π(X))` for `X` uniform on `A` and
   `π : G → G/V`. So the target says some projection to `poly(L)` dimensions has a collision-entropy
   deficit of `δ log L`. 3AP-freeness says `X + Z` avoids `2·A` (`Pr[X + Z ∈ 2·A] ≈ 0`). An
   entropic "avoidance ⇒ low-dimensional deficit" inequality would suffice. *Open; clean target
   for entropy methods.*
10. **Dependent random choice with higher-order structure.** DRC gives `A₁, A₂ ⊆ A` with
    `⟨μ_{A₁}∘μ_{A₂}, 1_S⟩ ≥ 1 − ε` on a level set `S` of height `1 + ε`. Iterating DRC inside `S`
    is the KM iteration (adaptive, angle 11). *No one-round gain beyond angle 4.*
11. **Adaptive versus one-shot in `𝔽_pⁿ`.** For 3AP-free sets, nested-coset iteration gives a
    density jump `L^δ` at codimension `poly(L)·log L`, because the nested cosets are a single coset
    of the intersection. The one-shot *energy* is not forced to be large by this (a single dense
    coset only gives `E ≥ g²/[G:V]`). In `𝔽_pⁿ` the adaptive version is all one needs. In `ℤ/N`
    each nested step costs a narrowing. *Settled in `𝔽_pⁿ` (no `log log` there); the integer
    question is angle 12.*
12. **Exact measure chains in `ℤ/N`** (`sum_sq_smooth_le`). Energy is exactly monotone along
    measures `σ_{j−1} = σ_j * τ_j`. A chain of Bohr *measures* built so that each coarser one is
    the finer one smoothed would make global energy increments cost no regularity. The obstacle
    is causality: `σ_j` is chosen after `σ_{j−1}`, and `μ_B = μ_{B'} * τ` holds only up to
    `dρ'/ρ`. *Open; this exactly isolates the `log log`.*
13. **Hypergraph-regularity flavour (energy increment with bounded complexity).** Green's
    arithmetic regularity gives additive increments `ε^{O(1)}` in `‖1_A * μ_V‖²` per step, i.e.
    `E ↦ E + ε^{O(1)}`, not `E ↦ (1+c)E`. That is `L^δ/ε^{O(1)}` steps, too many. *Closed (tower
    or additive losses).*
14. **Constructions.** All known large 3AP-free families in `𝔽_pⁿ` (Edel-type tensor powers,
    products, Behrend lifts) are product-like. Products satisfy the target (fixing one factor
    gives `1/β` per factor). A counterexample to the corrected target would need a 3AP-free set
    that is pseudorandom beyond a bounded amount of structure at codimension `poly(L)`. None is
    known; by angle 3 it must use heredity in a non-product way. *Open; search space identified.*

## 5. Remaining gap

* **Proved:** the exact calculus (§1); the reduction of the big jump to an energy-increment step;
  the measure-chain monotonicity.
* **Shown false (rigorous sketch plus numerics):** the constant-ratio version of the target.
* **Open, in order of promise:**
  1. A relative Kelley–Meka energy-increment step for 3AP-free sets (angle 2). This needs a
     common refinement `V'` across `V`-cosets.
  2. The dense high level set property (angle 5).
  3. A causal exact measure chain on Bohr sets (angle 12). It transfers any `𝔽_pⁿ` energy step to
     one narrowing and so to `rothNumberNat_le_of_logLogFreePaidStep`.

---

## 6. Round 13: the three gaps for the corrected target (2026-11-30)

**Target.** `A ⊆ 𝔽_pⁿ` is 3AP-free (or `r₃ ≤ α^c`) with `L = log 1/α ≤ n^{1/C}`. We want a
subgroup `V` of codimension `poly(L)` with `E_V ≥ L^δ`. The integer transfer needs the same
statement with Bohr sets.

### Summary

* **Gap 1 (relative Kelley–Meka step).**
  * *Proved in Lean:* all the bookkeeping. A relative step from `V` to a common `V' ≤ V` follows
    once the heavy `V`-cosets have local energy `≥ 1 + ε` at `V'`, on average with weights
    `|A ∩ coset|²`. The conclusion is `E_{V'} ≥ (1 + ε/2) E_V`. Light cosets are covered by a
    proved local floor. A Kelley–Meka-type output, "`μ_A∘μ_A` averages `≥ 1+c` over some
    *translate* `x + V'`", is already a *global energy* increment, so no common translate is
    needed.
  * *Still missing:* one analytic ingredient, a **mixture Croot–Sisask lemma** that produces one
    `V'` for all heavy cosets at once. The sampling argument looks like it extends; sketch in
    §6.2.
  * *If that lemma holds:* the corrected target follows in `𝔽_pⁿ`, with `E ≥ L^δ` at codimension
    `poly(L)·log L` for 3AP-free sets.
* **Gap 2 (dense high level set).**
  * *Proved in Lean:* one direction. A jump `E_V ≥ K` forces `{μ_A∘μ_A ≥ K/2}` to have measure
    `≥ αK/(2[G:V])`.
  * At codimension `poly(L)` this is far below `α^C`. So the level-set route is weaker than the
    gap-1 route in `𝔽_pⁿ`, and I set it aside.
* **Gap 3 (exact smoothing chain on Bohr sets).**
  * *Proved in Lean:* Young's inequality, which prices an approximate factorisation
    `σ' = σ * τ + e`. The error must satisfy `‖e‖₁ ≲ ε√(αK)`, which is worse than the
    Kelley–Meka accounting. Sharp Bohr sets with approximate factorisation are therefore closed.
  * *New, elementary but not formalised:* a criterion for **theta-Bohr measures**, positive-definite
    products of periodised Gaussians. Adding one frequency `γ'` lowers every Fourier coefficient by
    at most a factor `1 + D(γ')`. Here `D` measures how much the old measure already sees `γ'`; it
    has no dimension factor.
  * *Open:* bounding `D` for Kelley–Meka's new frequencies, and running sifting and
    almost-periodicity with theta measures.

### 6.1 New Lean: `Erdos142Lean/CapSet/BigJumpRelative.lean` (16 theorems, axiom-clean)

| name | statement (plain) |
|---|---|
| `card_mul_selfOverlap_eq_sum` | **localisation**: for `V' ≤ V`, `|V|·count_{V'}(A) = ∑_g count_{V'}(A ∩ (g+V))` |
| `selfOverlap_restrict_eq`, `card_mul_cosetCount_sq_le` | inside a `V`-coset all differences lie in `V`; **local floor** `|V'|·c_V(g)² ≤ |V|·count_{V'}(A ∩ (g+V))` |
| `sum_cosetCount`, `sum_sq_cosetCount_light_le`, `two_mul_sum_sq_light_le` | `∑ c_V = |V||A|`; cosets with `< θ` points carry `≤ θ|V||A|` of `∑ c_V²`, and at most half when `2θ|G| ≤ |A||V|` |
| `relative_step_of_local_avg`, `relative_step_of_local` | **relative step**: `|A∩coset|²`-weighted local energy `≥ 1+ε` on heavy cosets at a common `V'` ⟹ `(1+ε/2)|V'|·count(V) ≤ |V|·count(V')`, i.e. `E_{V'} ≥ (1+ε/2)E_V` |
| `translateOverlap`, `card_mul_translateOverlap_eq`, `translateOverlap_le_selfOverlap`, `sum_weight_translateOverlap_le` | `#{a−b ∈ x+V} ≤ #{a−b ∈ V}` for every `x`, and for every probability average over `x` |
| `repCount`, `repCount_le`, `selfOverlap_eq_sum_repCount`, `card_levelSet_mul_add_ge` | **level sets**: `#{x∈V : r(x) ≥ t}·|A| + t|V| ≥ count(V)` |
| `sum_sq_conv_le_l1` | **Young**: `∑_x (∑_y h(y) f(x−y))² ≤ (∑|h|)² ∑ f²` |

Together with `exists_energy_ge_of_step` (round 12), the chain is: per-coset steps on a common
`V'` (`relative_step_of_local_avg`) ⟹ global step `E ↦ (1+ε/2)E` ⟹ iterate ⟹ `E ≥ L^δ` at
index `≤ M^k`. Every link is in Lean except the existence of the common `V'`.

### 6.2 Sketch of the missing ingredient (gap 1). Not written in full, not formalised

> **Superseded by §7.** Writing out step 3 shows that its cost grows with the number of heavy
> cosets, so the sketch below does not give codimension `poly(L)` in general.

Fix `V` of codimension `r₀` with `E_V < L^δ`. Let `H` be the heavy cosets, those with
`|A ∩ c| ≥ α|V|/2`. They carry at least half of `∑ c_V²` (Lean).

1. **Local deficiency.** For `c ∈ H`, `A_c = A ∩ c` has relative density `a_c ≥ α/2` and is
   3AP-free. So `T(A_c) ≤ a_c/|V| ≤ a_c³/2` once `|V| ≥ 8/α²`, i.e. `r₀ ≤ n − (2L + 3)/log p`.
2. **Per-coset unbalancing, Hölder lifting and sifting** (Kelley–Meka / Bloom–Sisask, applied
   inside the affine copy `c + V`). This gives `A¹_c, A²_c` of relative density `≥ a_c^{O(k)}`,
   `k = O(L)`, with `⟨μ_{A¹_c}∘μ_{A²_c}, 1_{S_c}⟩ ≥ 1 − ε` on `S_c = {μ_{A_c}∘μ_{A_c} ≥ 1 + ε}`.
3. **Mixture Croot–Sisask** (the new step). Sample `k'` pairs `(c_i, a_i)` from the mixture
   `∑_c w_c μ_{A¹_c}` with `w_c ∝ |A_c|²` on `H`. The Marcinkiewicz–Zygmund bound applies to
   i.i.d. *function-valued* samples `a ↦ g_{c}(· − a)`, so it does not care that `g_c` depends on
   `c`.
   * The pigeonhole works coset-tuple by coset-tuple. Shifting all `a_i` by one `t ∈ V` keeps each
     `a_i` in its own coset, and the per-element weight `∏ w_{c_i}/|A¹_{c_i}|` is constant on each
     diagonal class.
   * This gives a set `T ⊆ V` of common almost-periods with `|T| ≥ ¼·(min_c density of A¹_c)^{k'}|V|`.
     The same Cauchy–Schwarz count as in the one-set case applies.
4. **Bogolyubov/Chang in `𝔽_pⁿ`** (as in Bloom–Sisask). This gives `V' ≤ V` with
   `codim_V V' = poly(L, 1/ε)` such that `∑_c w_c ⟨μ_{A¹_c}∘μ_{A²_c} * μ_{V'}, 1_{S_c}⟩ ≥ 1 − 3ε`.
5. **Back to energy.** `∑_c w_c ⟨μ_{A_c}∘μ_{A_c}, μ_{A¹_c}∘μ_{A²_c} * μ_{V'}⟩ ≥ (1+ε)(1−3ε)`.
   Each term is a probability average of translate overlaps, so it is `≤` the local energy at
   `V'` (`sum_weight_translateOverlap_le`). The weighted local energy is therefore `≥ 1 + ε/2`.
6. **Conclude.** `relative_step_of_local_avg` gives `E_{V'} ≥ (1 + ε/4)E_V`. Iterating
   `O(δ log L)` times with `exists_energy_ge_of_step` gives `E ≥ L^δ` at codimension
   `poly(L)·log L`.

**Where this could break:**
* step 3, if the min-density bound or the `L^p` norms (`‖μ_{A²_c} * 1_{S_c}‖`) cannot be
  controlled uniformly over `c ∈ H`. They are powers of `1/a_c ≤ 2/α`, so uniform control looks
  fine;
* step 4, if Bogolyubov loses more than `poly(L)` with mixture almost-periods.

The cylinder ∩ random example (§2) does not contradict the sketch. Its heavy cosets after one step
are random sets, so they are *not* 3AP-deficient and step 1 fails there, as it must.

### 6.3 Gap 3: what an exact chain needs

* **Fourier domination is enough.** Energy relative to a positive-definite measure is
  `E(σ) = ∑_ξ |Â(ξ)|² σ̂(ξ)`. If `σ̂_new ≥ (1−η) σ̂_old ≥ 0` pointwise, then
  `E(σ_new) ≥ (1−η) E(σ_old)`. Exact factorisation `σ_old = σ_new * τ` (round 12,
  `sum_sq_smooth_le`) is the case `η = 0`. For Gaussians on `ℝ^d` this holds exactly when the
  covariances are ordered.
* **Sharp Bohr sets.** `|μ̂_{B'}|² ≥ |μ̂_B|²` fails pointwise. The approximate version costs
  `‖e‖₁ ≲ ε√(αK)` by `sum_sq_conv_le_l1`, which is worse than paying `1/d`. *Closed.*
* **Theta-Bohr measures.** Put `g_{Γ,ρ}(x) = ∏_{γ∈Γ} θ_ρ(γx/N)`, with `θ_ρ` the periodised
  Gaussian on `ℝ/ℤ`, whose Fourier coefficients are `c_ρ(m) ∝ e^{−2π²ρ²m²} > 0`. Then `g ≥ 0`
  and `ĝ ≥ 0`. Adding one frequency `γ'` at width `ρ'` gives exactly
  `σ̂_new(ξ) ≥ σ̂_old(ξ) / (1 + D(γ'))`, with `D(γ') = ∑_{m≠0} (c_{ρ'}(m)/c_{ρ'}(0)) σ̂_old(mγ')`.
  * The proof is two lines: every term of `ĝ_new(ξ) = ∑_m c(m) ĝ_old(ξ − mγ')` is `≥ 0`.
    Equivalently, by Schur products, `⟨μ_A∘μ_A · σ_old, w⟩ ≥ ŵ(0)⟨μ_A∘μ_A, σ_old⟩`.
  * The loss depends only on how much the old measure already "sees" `γ'`, not on the rank `d`.
  * *Open:* bounding `D` for Kelley–Meka's new frequencies, and redoing sifting and
    almost-periodicity with theta measures. The other `J`-factors of LOGLOG §1 come from
    regularity in those steps.

### 6.4 Angles (14)

1. **Localisation identity** (Lean). A relative step is a `|A∩coset|²`-weighted average of local
   steps; in entropy terms it is a chain rule for collision entropy.
2. **Local floor and light cosets** (Lean). Only heavy cosets need to step; half the weight
   suffices, at a cost of a factor 2 in `ε`.
3. **Kelley–Meka output is an energy statement** (Lean). Translate overlaps never beat the
   subgroup, so no common translate is needed.
4. **Mixture Croot–Sisask** (sketch §6.2, step 3). *The one missing analytic ingredient; looks
   workable.*
5. **Per-coset deficiency from heredity.** Heavy cosets of a 3AP-free set have `r₃ ≤ 1/2` as soon
   as the codimension is `≤ n − O(L)`. This is exactly where the corrected hypothesis is used.
   *Done (elementary).*
6. **Aggregated-spectrum Chang** (common `V'` = annihilator of joint large spectrum). The joint
   Chang bound `|Λ| ≲ η^{−2} L` holds, but Kelley–Meka gains are not large-coefficient gains (the
   threshold would be `η² ≈ p^{−d}`). *Closed.*
7. **Intersecting per-coset subgroups over sampled cosets.** Codimension grows with the number of
   samples, and the cosets do not share subgroups. *Closed.*
8. **Level-set route** (Lean, one direction). Weaker than angle 4 at codimension `poly(L)`.
   *Deprioritised.*
9. **Iteration count.** `E ≤ 1/α` and steps `×(1 + ε/4)` give `O(δ log L)` steps, hence
   codimension `poly(L)·log L` (Lean: `exists_energy_ge_of_step`). *Done.*
10. **Approximate Bohr factorisation** (Lean: Young). Costs `ε√(αK)` in `ℓ¹`. *Closed.*
11. **Fourier-domination criterion** for measure chains. Weaker than factorisation and sufficient.
    *Done (elementary).*
12. **Theta-Bohr measures**: exact positivity, per-frequency loss `1 + D(γ')`, no `d`. *Open,
    most promising for gap 3.*
13. **Gaussian covariance ordering on `ℝ^d` lifted through the Bohr embedding `x ↦ (γx/N)_γ`.**
    Exact on the torus, but the pushforward to `ℤ/N` is not a product, so this reduces to angle
    12. *Reduced.*
14. **Cylinder test of the sketch.** On `C ∩ R` the per-coset deficiency (step 1) fails after one
    step, which is consistent with the counterexample. *Sanity check passed.*

### 6.5 Remaining gap

* **`𝔽_pⁿ`:** write out and check the mixture Croot–Sisask lemma (§6.2, steps 3–4). Everything
  around it is proved in Lean.
* **`ℤ/N`:**
  * bound `D(γ')` for Kelley–Meka's new frequencies;
  * run sifting and almost-periodicity relative to theta-Bohr measures without `1/d`
    narrowing.

  Together with the `𝔽_pⁿ` argument transported, this would give the paid step for
  `rothNumberNat_le_of_logLogFreePaidStep`.

---

## 7. Round 14: writing out the mixture Croot–Sisask step (2026-11-30)

### Summary

* **The counting half is rigorous and in Lean.** `card_mul_card_le_card_mul_card_periods` is the
  Croot–Sisask pigeonhole: a set `X` of good sample tuples inside a `V`-invariant `Y` has at least
  `|V||X|/|Y|` common shifts. The weighted version for mixtures, with per-tuple weight constant on
  diagonal orbits, has the same proof and gives `|T| ≥ ¼(∑_c w_c/δ_c)^{-k}|V|`. It is written out
  below but not formalised.
* **The sampling half breaks the `poly(L)` budget.** To control the `|A_c|²`-weighted error over
  all heavy cosets with one shift, every heavy coset must receive about `p/ε²` samples:
  * sampling from the mixture needs `k ≳ N_eff·p/ε²` samples in total, where
    `N_eff ≈ 1/min w_c ≤ 4K·p^{r₀}` (`K = E_V`, `r₀ = codim V`);
  * sampling every coset separately puts the exponent `k·#H` into the orbit count.

  In both cases the codimension of `V'` is about `#(heavy cosets)·poly(L)`. This is the **same
  cost as intersecting the per-coset subgroups**, which is now a proved Lean lemma
  (`relative_step_of_cover`).
* **Consequence.** The relative step is proved, modulo per-coset Kelley–Meka, at codimension
  `#H·poly(L)`. That is enough while `#H ≤ poly(L)`, i.e. for the first `O(1)` steps or when `A`
  sits on few cosets. It is **not** enough for the full iteration, because after one step
  `#H` can be `p^{poly(L)}`. The full `𝔽_pⁿ` corrected-target theorem is **not** assembled. I call
  this a blocker after the 12 angles in §7.4.
* **Scope correction.** In `𝔽_pⁿ`, 3AP-freeness already forces `n < 5·10¹⁹ (L+1)⁵`
  (`kelley_meka_zmod_5`, in this repo). So "codimension `poly(L)`" with degree `≥ 5` is
  trivially met by `V = {0}` (`E = 1/α`). The meaningful target caps the codimension at the
  per-round budget (`≲ L⁴`, or `o(n)`). §6's "if it holds" claim should be read with that cap,
  and the cap is where the blocker bites.
* **Theta-Bohr criterion (priority 2) is formalised** on the Fourier side: `le_conv`,
  `conv_zero_eq`, `mul_sum_le_sum_conv`, `div_one_add_le`. The normalised energy drops by at most
  `1 + D`, with `D = ∑_{η≠0} ĝ(−η)ŵ(η)/(ŵ(0)ĝ(0))`.
  * Not formalised: the dictionary "pointwise product ↔ convolution of transforms" and the
    positivity of the theta coefficients. Both are standard (Fourier inversion and Poisson
    summation).

### 7.1 New Lean: `Erdos142Lean/CapSet/BigJumpMixture.lean` (7 theorems, axiom-clean)

| name | statement (plain) |
|---|---|
| `card_mul_card_le_card_mul_card_periods` | `X ⊆ Y`, `Y + V = Y` ⟹ `|V|·|X| ≤ |Y|·#{t ∈ V | ∃x∈X, x+t ∈ X}` (any finite abelian `H`; use `H = G^k` with diagonal `V`) |
| `local_gain_mono` | for `V' ≤ W ≤ V`, local energy `≥ 1+ε` of `A ∩ (g+V)` at `W` ⟹ the same at `V'` |
| `relative_step_of_cover` | heavy cosets with their own `W_g ≤ V` (local gain `1+ε`), and `V' ≤ V` contained in all `W_g` ⟹ `E_{V'} ≥ (1+ε/2)E_V` |
| `conv`, `le_conv` | `ŵ(0)ĝ(ξ) ≤ (ĝ⋆ŵ)(ξ)` for `ĝ, ŵ ≥ 0` |
| `conv_zero_eq` | `(ĝ⋆ŵ)(0) = ŵ(0)ĝ(0) + ∑_{η≠0} ĝ(−η)ŵ(η)` |
| `mul_sum_le_sum_conv` | `ŵ(0)∑ P ĝ ≤ ∑ P (ĝ⋆ŵ)` for `P ≥ 0` |
| `div_one_add_le` | normalised: `(∑Pĝ/ĝ(0))/(1+D) ≤ ∑P(ĝ⋆ŵ)/(ĝ⋆ŵ)(0)` |

### 7.2 The mixture lemma written out

**Setting.** `G = 𝔽_pⁿ`, `V ≤ G`, heavy cosets `H`, weights `w_c ∝ |A_c|²` on `H`. For each `c`
there are sets `A¹_c, A²_c ⊆ c+V` of relative densities `δ¹_c, δ²_c` and `S_c ⊆ V`. The quantity is
`Q = ∑_c w_c E_{a₁∈A¹_c, a₂∈A²_c} 1_{S_c}(a₁ − a₂)`, and we want `V' ≤ V` with
`Q' := ∑_c w_c ⟨μ_{A¹_c}∘μ_{A²_c} * μ_{V'}, 1_{S_c}⟩ ≥ Q − 3ε`.

**(a) One function, one measure.** Put `ν = ∑_c w_c μ_{A¹_c}` and `η = ∑_c w_c μ_{A²_c}`, both
probability measures on `G`. Put `f(x) = E_{a∼ν_{c(x)}} 1_{S_{c(x)}}(x − a)`, where `c(x)` is the
coset of `x`. Then `Q = ⟨f, η⟩` (with `ν_c = μ_{A¹_c}`). Shifts `t ∈ V` preserve cosets, so the
`V`-almost-periods of `f` in `L^p(η)` are what is needed. Steps (b)–(e) are the Bloom–Sisask
route.

**(b) Sampling.**
* *Per-coset sampling:* draw `k` samples from every `A¹_c`. The Marcinkiewicz–Zygmund inequality
  at each `x` gives `E‖f_{a⃗} − f‖^p_{L^p(η)} ≤ (Cp/k)^{p/2}`, uniformly, because each coset's error
  is weighted by `w_c` and controlled by its own `k` samples.
* *Mixture sampling:* `k` draws from `ν` in total. Coset `c` gets about `k·w_c` samples, so the
  bound becomes `(Cp/k)^{p/2} ∑_c w_c^{1−p/2}`, dominated by the smallest weights.

**(c) Counting (rigorous; unweighted case in Lean).**
* *Per-coset sampling:* `X` = good tuples `⊆ Y = ∏_c (c+V)^k`, so
  `|T| ≥ ½ ∏_c (δ¹_c)^k |V| = ½ exp(−k ∑_c log(1/δ¹_c)) |V|`.
* *Mixture sampling:* the weighted orbit count (ν^k is constant on each diagonal class, and
  `∑_t ν^k(X ∩ (X−t)) = ∑_C ν^k(X∩C)²/u_C`, then Cauchy–Schwarz over classes) gives
  `|T| ≥ ¼ (∑_c w_c/δ¹_c)^{−k} |V| ≥ ¼ (δ¹_min)^k |V|`. But by (b), `k` must exceed about
  `p ε^{−2}/min w_c`.

**(d) Chang / Bogolyubov.** In `𝔽_pⁿ` this gives `V' ≤ V` with
`codim_V V' ≲ m²·log(|V|/|T|)`, `m = O(log 1/δ)` (Bloom–Sisask). In both variants
`log(|V|/|T|) ≳ #H · k · L`. A non-uniform `w` does not help: heavy cosets have
`w_c ≥ 1/(4K·[G:V])`, and the sum is dominated by the many cosets with smallest weight.

**(e) Verdict.** `codim_V V' ≳ #H·poly(L)`, the same order as intersecting per-coset
subgroups. The round-13 sketch treated the mixture as one convolution and missed that each
coset needs its own samples. **Blocked** for `#H ≫ poly(L)`.

### 7.3 Numerics: is there coherence across cosets?

`bigjump_coherence.py`, `𝔽₃ⁿ`, `V` = codimension 2 (top two frequencies), all codimension-1
`V' ≤ V`. "common" is the best single `V'` (`max E_{V'}/E_V`); "cover" is the `|A_c|²`-weighted
average of the per-coset best.

| `n` | family | `|A|` | `E_V` | common | cover |
|---|---|---|---|---|---|
| 8 | greedy 3AP-free | 257–261 | 1.18–1.23 | 1.15–1.16 | 1.29–1.35 |
| 8 | random | 257–261 | 1.13–1.17 | 1.12–1.14 | 1.34–1.41 |
| 9 | greedy 3AP-free | 480 | 1.12–1.14 | 1.09 | 1.20–1.25 |
| 9 | random | 480 | 1.08–1.09 | 1.08–1.09 | 1.23–1.24 |

The common/cover ratio is `0.86–0.90` for greedy and `0.80–0.83` for random at `n = 8`, and the
same within noise at `n = 9`. This is the statistical limit again: the per-coset best is mostly
noise (`[V:V']/|A_c| ≈ 0.1`). The numerics neither break the step nor confirm it.

### 7.4 Angles (12) on the common-subgroup problem

1. **Single variable-kernel convolution `ν * H`** (the round-13 sketch). Per-coset error scales
   like `(k w_c)^{−1/2}`. *Fails* (§7.2b).
2. **Per-coset sampling with one shift.** The orbit exponent is `k·#H`. *Fails* (§7.2c).
3. **Importance weighting** (rescale samples by `1/w_c`). Same variance. *Fails.*
4. **Small `p` (`p = 2`).** Error `≈ #H/k`. *Fails.*
5. **Brute intersection** (Lean: `relative_step_of_cover`). Codimension `#H·d`. *Works iff
   `#H ≤ poly(L)`.*
6. **Few heavy cosets when the coset support is 3AP-free.** If the heavy cosets `C ⊆ G/V` form a
   3AP-free set, then `E_V ≥ 1/dens(C)`. Real cap-set densities `e^{−Θ(r₀)}` with `E_V < L^δ`
   force `r₀ = O(δ log L)` and `#H ≤ L^{O(δ)}`, so angle 5 applies. *The independent-cosets
   obstruction is affordable.*
7. **Coherence from cross-coset 3APs.** If `C` has many 3APs, 3AP-freeness of `A` forces
   `T(A_c, A_{c+e}, A_{c+2e}) = 0`. The model case is the "sheared product"
   `{(x, y) : y ∈ Q + ψ(x)}`, where one sheared `V'` serves all cosets. A trilinear,
   asymmetric Kelley–Meka across cosets might turn this into a common `V'`. *Open; the natural
   next attack.*
8. **Global Kelley–Meka on `A` plus intersection** (`V' = V ∩ V''`). It gives `E_{V''} ≥ 1+c`
   absolutely, not relative to `E_V`, and energy is not supermultiplicative under intersection
   (aligned structure gives `E_{V∩W} = E_V`). *Fails.*
9. **Labelled disjoint union** `Ã = ∪_c (A_c − c) × {ℓ_c}` in `V × ℤ_M`, with `ℓ_c` 3AP-free
   labels. `Ã` is 3AP-free, but its baseline energy is the label structure, so Kelley–Meka on
   `Ã` returns the same relative problem. *Circular.*
10. **Random-shift superposition of the `A_c` inside `V`.** Cross terms wash out the deficiency
    (`r₃ ≈ 1`). *Fails.*
11. **Pass to the dense dichotomy.** Either `#H ≤ poly(L)` (angle 5) or `C` is dense in `G/V`
    with many 3APs (angle 7). A quantitative split is open.
12. **Scope check** (`kelley_meka_zmod_5`). The unrestricted target is trivial, and the real
    target caps the codimension at `≲ L⁴` per round. *Done; it sharpens what must be proved.*

### 7.5 Status

* **Proved (Lean, axiom-clean):**
  * the counting core of Croot–Sisask;
  * the relative step by covering;
  * the abstract theta-Bohr criterion;
  * all §1 and §6 bookkeeping.
* **Rigorous on paper:** the weighted orbit count (§7.2c).
* **Blocked:** a common `V'` at codimension `poly(L)` when there are `p^{poly(L)}` heavy cosets.
  The best lead is angle 7 (trilinear cross-coset Kelley–Meka).
* **`ℤ/N` (gap 3):** the criterion is ready. Bounding `D(γ')` for Kelley–Meka frequencies and
  running sifting and almost-periodicity with theta measures remain open.

## 8. Round 15: coherence across heavy cosets on 3APs (2026-12-01)

**Question.** In the hard case of §7 there are many heavy cosets of `V`. Does 3AP-freeness force
their pieces `A_c = A ∩ (c+V)` to share structure, so that one `V' ≤ V` of codimension `≲ L⁴`
gives a relative step for all of them at once?

**Short answer.**
* At the level of **single frequencies, yes**, with polynomial losses. This is rigorous on paper
  and its combinatorial core is in Lean. The strength matches Meshulam's argument, not
  Kelley–Meka's.
* At **Kelley–Meka strength, still open.** The obstruction is now sharply located (angle 7).
* The **dichotomy with the affordable case** is rigorous on paper and uses no removal lemma.
  Either `|G/V| ≤ poly(E_V)` (brute intersection is cheap), or the heavy cosets contain
  `≥ poly(1/E_V)·|G/V|²` coset 3APs.

### 8.1 New Lean: `Erdos142Lean/CapSet/BigJumpCoherence.lean` (7 theorems, axiom-clean)

| Theorem | Content |
|---|---|
| `card_add_card_le_of_noMidpoint` | If `X ⊆ c+V`, `Y ⊆ c+e+V`, `Z ⊆ c+2e+V` and no `x+z = 2y`, then `|X+Z| + |Y| ≤ |V|` (doubling injective). |
| `card_add_card_le_of_threeAPFree` | The same for the three pieces of a 3AP-free `A` on a coset 3AP with `e ∉ V`. |
| `selfOverlap_image_add` | Translation invariance of the self-overlap. |
| `relative_step_of_translates` | If every heavy piece is a translate of one `Q`, then a step for `Q` on `V'` is a relative step for `A` on `V'`. |
| `threeAPFree_shear` | `{(u,y) : y − φ(u) ∈ Q}` is 3AP-free if `Q` is, and no translates `Q+φ(u)`, `Q+φ(u+e)`, `Q+φ(u+2e)` with `e ≠ 0` contain a 3AP. |
| `exists_shared_of_pairs` | Pigeonhole: if every pair in `P` has `S_i ∩ S_j ≠ ∅` and `|S_i| ≤ s`, then one element lies in at least `|P|/(|ι|·s)` of the sets `S_i`. |
| `card_filter_mem_sub` | A helper (coset cardinality). |

### 8.2 The model: quadratic shears

Take `G = 𝔽_p² × 𝔽_p^{n−2}` and `V = 0 × 𝔽_p^{n−2}`. Let `q(u) = u₁² − s·u₂²`, with `s` a
non-square, so `q` is anisotropic. Let `Q ⊆ {y₁ = 0}` be 3AP-free, and set
`A = {(u,y) : y − q(u)e₁ ∈ Q}`.

The second difference `q(u)+q(u+2e)−2q(u+e) = 2q(e)` is nonzero in the `e₁` direction, while
`2Q−Q−Q ⊆ {y₁ = 0}`. So `threeAPFree_shear` applies, and `A` is 3AP-free. This was also checked
by brute force for `p = 3, 5` at `n ≤ 9` (§8.4).

So **every** coset is heavy, the coset support is all of `G/V` (full of 3APs), and every piece is
a translate of `Q`. `relative_step_of_translates` then gives one common `V'` for free. A plain
shear (`q` linear) is not 3AP-free once its coset support has a 3AP. That is why the curvature
of `q` is essential here.

### 8.3 Angles (12)

1. **Quadratic-shear model** (Lean, §8.2). This regime (many heavy cosets, coset support full of
   3APs) exists, and in it coherence is exact. *Done.*
2. **Translates give a common step** (Lean: `relative_step_of_translates`). *Done.*
3. **Midpoint avoidance** (Lean). `|A_c + A_{c+2e}| + |A_{c+e}| ≤ |V|`. For small relative
   densities this is weak on its own: Kneser's theorem only gives a shared stabiliser when the
   three densities sum to more than 1. Its Fourier form is angle 4. *Done; dense regime only.*
4. **Shared-frequency lemma** (paper, rigorous). Translate the three pieces of a coset 3AP
   `(c, c+e, c+2e)`, `e ∉ V`, into `V`, giving `X, Y, Z` of relative densities
   `α_X, α_Y, α_Z`. 3AP-freeness gives `T(X,Y,Z) = 0`, so
   `Σ_{ξ≠0} X̂(ξ) Ŷ(−2ξ) Ẑ(ξ) = −α_X α_Y α_Z`.
   Hölder with exponents `(4,4,2)` and Parseval (`Σ|X̂|² = α_X`) give
   `α_Xα_Yα_Z ≤ max_{ξ≠0}|X̂(ξ)Ẑ(ξ)|^{1/2} · α_X^{1/4} α_Z^{1/4} α_Y^{1/2}`.
   Hence some `ξ ≠ 0` satisfies
   `|X̂(ξ)|/α_X · |Ẑ(ξ)|/α_Z ≥ (α_Xα_Z)^{1/2} α_Y`.
   This is **one frequency at which the two outer pieces are both biased**, with each bias at
   least `α²/8` when all three cosets are heavy (`α_• ≥ α/2`). The phases from the choice of
   coset representatives do not affect `|·|`. *Rigorous.*
5. **Shared-frequency pigeonhole** (Lean: `exists_shared_of_pairs`). Let
   `S_c = {ξ ≠ 0 : |Â_c(ξ)| ≥ (α²/8)α_c}`. By Parseval, `|S_c| ≤ 64α^{-4}/α_c ≤ 128α^{-5}`.
   Let `P` be the set of pairs `(c, c+2e)` of heavy cosets whose midpoint is also heavy. Then a
   single `ξ*` lies in `S_c` for `≥ |P|·α⁵/(128·#H)` heavy cosets, **independently of `#H`**.
   Refining `V` by `ker ξ*` (codimension +1) raises each of those local energies by at least
   `α⁴/64`. *Rigorous, given angle 6 for `|P|`.*
6. **Dichotomy with the affordable case** (paper, rigorous; no removal lemma needed).
   * Cauchy–Schwarz: the heavy cosets (`α_c ≥ α/2`) number at least `|G/V|/(4E_V)`.
   * Varnavides with the Ellenberg–Gijswijt bound `r₃(𝔽_p^d) ≤ p^{(1−c_p)d}`: average over
     random affine `d`-flats of `G/V` with `p^{c_p d} ≈ 8E_V`.
   * Result: if `dim G/V ≥ d`, the heavy set contains `≥ (8E_V)^{−1−2/c_p}·|G/V|²` nontrivial
     3APs.
   * Otherwise `|G/V| ≤ (8E_V)^{1/c_p}`. During the iteration `E_V < L^δ`, so `|G/V|` is
     `poly(L)`, and brute intersection (`relative_step_of_cover`) costs `poly(L)·L⁴`.
   * For `p = 3`, `c_3 ≈ 0.078`, so the exponents are large but fixed.
   * *Rigorous on paper; not in Lean.* **Caveat (§9, angle 10):** this uses the polynomial method,
     which has no `ℤ/N` analogue; the transferable form is quasi-polynomial (`dim_lt_of_heavy_threeAPFree`).
7. **Trilinear Kelley–Meka per coset triple** (paper). The three-set form of the Kelley–Meka
   argument applied to `(X,Y,Z)` gives a subspace of codimension `poly(L)` with a density
   increment for one of the three pieces.
   * *Where it stops:* the subspace depends on the triple. Kelley–Meka gains come from
     `~L⁴` frequencies jointly, each with a tiny individual bias.
   * So the frequency-level pigeonhole (angle 5) does not apply. A pigeonhole over subspaces
     faces `p^{d·dim V}` candidates.
   * *Blocked; this is the remaining gap.*
8. **Spectral-coherence numerics** (§8.4). *Done; inconclusive for greedy sets, see below.*
9. **Chang-span pigeonhole.** Each `S_c` spans a space of dimension `≲ α^{-4}L` (Chang). A
   common span would need the spans to sit inside one ambient space of dimension `poly(L)`. No
   mechanism forces that. *Open.*
10. **Dependent random choice on almost-period sets.** Let `T_c ⊆ V` be Croot–Sisask almost
    periods of `A_c` (density `σ ≥ exp(−O(L²))`). Intersecting `k` random `T_c` keeps a set
    whose points serve a `σ/2` fraction of cosets, not most of them: the bad points survive
    with probability `(1−ε)^k ≫ σ^k`. *Blocked: the step is weighted by `σ`.*
11. **Kneser stabiliser of `A_c + A_{c+2e}`.** This is a shared subgroup for the pair, but it is
    nontrivial only in the dense regime. *Closed for small `α`.*
12. **Coset-triple decomposition** `T(A) = Σ_{c,e} T(A_c, A_{c+e}, A_{c+2e})`. This is the
    bookkeeping behind angles 4–7. *Done (trivial).*

**Combined status of angles 4–6.** For a 3AP-free `A` and any `V`, one of two things holds:
* `|G/V| ≤ poly(E_V)` (affordable case); or
* a single extra linear condition raises the energy by a factor `1 + α^{O(1)}·poly(1/E_V)`
  for all heavy cosets jointly.

Iterating gives codimension `α^{−O(1)}` per energy doubling. That is Meshulam strength, which is
weaker than the `L⁴` target. So it shows the *coherence* obstruction is absent at single-frequency
strength. It does not improve any bound.

### 8.4 Numerics: `docs/experiments/bigjump_spectral_coherence.py`

**Setup.** `V = {x₁ = x₂ = 0}`. For each coset with `|A_c| ≥` half the mean, take the profile
`|Â_c(ξ)|²/|A_c|²` over `ξ ∉ V^⊥`. Report the mean Pearson correlation over pairs of such cosets.

| `p, n` | greedy 3AP-free | random (same size) | quadratic shear |
|---|---|---|---|
| 3, 6 (2 seeds) | 0.11–0.14 | −0.05–0.04 | 1.000 |
| 3, 8 (4 seeds) | 0.03–0.05 | −0.02–0.01 | 1.000 |
| 3, 9 (3 seeds) | 0.03–0.04 | 0.00–0.01 | 1.000 |
| 5, 5 (4 seeds) | 0.00–0.01 | −0.01–0.00 | 1.000 |
| 5, 6 (3 seeds) | −0.00–0.01 | 0.00 | 1.000 |

* All the shears passed the brute-force 3AP-freeness check.
* Greedy sets show a weak positive correlation in `𝔽₃ⁿ`, shrinking with `n`, and none in `𝔽₅ⁿ`.
* At these sizes greedy sets have small local gains, so the prediction (coherence where the gains
  are large) is not really tested. **Inconclusive, not evidence against.**
* The quadratic shears are 3AP-free and larger than the greedy sets of the same `n`.

### 8.5 Status

* **Proved (Lean, axiom-clean):** midpoint avoidance, the step from translates, the quadratic-shear
  construction, and the shared-element pigeonhole.
* **Rigorous on paper:** the shared-frequency lemma (angle 4) and the dichotomy (angle 6). Together
  they give a common `V'` for all heavy cosets at Meshulam strength, independent of `#H`.
* **Remaining gap:** Kelley–Meka strength for a common `V'` (angle 7), i.e. sharing
  structure that is spread over `~L⁴` weak frequencies rather than one strong one.

## 9. Round 16: towards Kelley–Meka strength for the common step (2026-12-01)

**Question.** Can the common `V'` of §8 (one frequency, Meshulam strength) be upgraded to
codimension `≲ L⁴` with a `(1+ε)` relative energy gain, when there are many heavy cosets?

**Short answer.**
* **Not yet.** All five suggested routes reduce to the same obstruction. The obstruction is now
  stated precisely (angles 4–6, 13).
* **Scope correction (angle 10).** In `𝔽_pⁿ`, Ellenberg–Gijswijt already forces `n = O_p(L)`
  for 3AP-free sets. So *every* `𝔽_pⁿ` target is trivial (take `V' = {0}`), and formalizing
  Ellenberg–Gijswijt would unlock nothing that transfers to `ℤ/N`. The model is meaningful only
  for Fourier-analytic arguments. The transferable form of the §8 dichotomy is
  quasi-polynomial, and it is now in Lean.
* **New rigorous structure:**
  * a reduction of the common step to one spectral measure (angle 1);
  * a Chang bound for that measure with no `#H` loss (angle 2);
  * the "label" mechanism (Lean). This shows that fully incoherent pieces do occur, but only
    when the heavy cosets themselves are 3AP-free, which is the affordable case (angles 7–8).

### 9.1 New Lean: `Erdos142Lean/CapSet/BigJumpLabel.lean` (4 theorems, axiom-clean)

| Theorem | Content |
|---|---|
| `threeAPFree_of_fibres` | If `π(A)` is 3AP-free (`π` additive) and every fibre of `A` is 3AP-free, then `A` is 3AP-free. The fibres may be unrelated. |
| `threeAPFree_graph` | `{(u, q u)}` is 3AP-free if `q u + q(u+2e) ≠ 2 q(u+e)` for all `e ≠ 0`. |
| `sq_sum_le_four_mul_card_heavy` | Cauchy–Schwarz: the indices with `f ≥ (Σf)/(2|s|)` number at least `(Σf)²/(4Σf²)`. |
| `dim_lt_of_heavy_threeAPFree` | **Affordable case, transferable form.** If the heavy cosets of a weight on `(ZMod p)^m` with energy `≤ 2^ℓ/4` are 3AP-free, then `m < 5·10¹⁹(ℓ+1)⁵`. Uses the repository's Kelley–Meka bound `dim_lt_of_threeAPFree_zmod`. |

### 9.2 Angles (13)

1. **The common step is a global spectral question** (rigorous; Pythagoras, §1).
   * For `V' ≤ V`, the weighted relative gain equals `Σ_{ξ̄ ∈ Λ∖0} ν(ξ̄)`.
     Here `Λ = (V')^⊥/V^⊥` and `ν(ξ̄) = Σ_c |Â_c(ξ̄)|² / Σ_c |A_c|²`.
   * Equivalently, it is the global increment `E_{V'}/E_V − 1`.
   * So the "spectral cloud" is the single measure `ν`, and the question is whether `ν` has
     mass `≥ ε` on a subspace of dimension `≲ L⁴`. *Done.*
2. **Averaged Chang bound** (paper, rigorous).
   * Chang's inequality is linear in the weights. For each coset and each dissociated `Δ`,
     `Σ_{ξ∈Δ} |Â_c(ξ)/|A_c||² ≤ C log(1/α_c)`.
   * Weighting by `|A_c|²` and using Jensen (`Σ w_c log(1/α_c) ≤ log(1/(αE_V)) ≤ L`) gives
     `dim span{ν ≥ η²} ≤ C η^{-2} L`, **with no dependence on `#H`**.
   * So a common `V'` of codimension `η^{-2}L` captures all of `ν`'s large spectrum. *Proved.*
   * *Limitation:* Kelley–Meka gains live in many small coefficients (mass `~p^{-d}` each on a
     `d`-dimensional `Λ`), which this bound cannot see.
3. **Amortising the one-frequency step (spectral boosting).**
   * Each step of §8 gains `α^{O(1)}ρ`. Amortising would need `ν`-coefficients
     `≥ L^{-O(1)}`, but the shared-frequency lemma only guarantees `α²`.
   * Bloom–Sisask boosting works with coefficients that are large *relative to a sifted set*,
     which leads to angle 4. *Blocked there.*
4. **Global sifting** (dependent random choice on `A`).
   * The sifted set `A_s = A ∩ ⋂(A+s_i)` is global. Its pieces
     `A_c ∩ ⋂(A_{c−s̄_i}+s_i)` mix cosets in a coherent way, and sifting costs nothing in `#H`.
   * But the next step, Croot–Sisask in `L^p`, has absolute error `ε μ(S)^{1/p}`, against a
     relative target of size `μ(S) ≈ 1/|G/V|`. So it needs `ε ≲ |G/V|^{-(1−1/p)}`.
   * *Blocked: cost `|G/V|²`.*
5. **Global Croot–Sisask with `p ≈ log|G/V|`.** Restricting an `L^p(G)` bound to `V` loses
   only `|G/V|^{1/p} = O(1)`. But the normalisation loss of angle 4 remains, because
   estimating a mass `μ(S)` by sampling needs `≳ 1/μ(S)` samples. *Blocked (same obstruction).*
6. **Almost periods shared via dependent random choice** (round-16 suggestion).
   * Per-coset Croot–Sisask sets have density `σ ≥ exp(−O(L²))`.
   * Intersecting random choices keeps points that serve a `σ/2` fraction of cosets, so the
     step gain is weighted by `σ`.
   * The `L²` version (`σ = poly(α)`) is again Meshulam strength. *Blocked.*
7. **Label mechanism** (Lean: `threeAPFree_of_fibres`, `threeAPFree_graph`).
   * Take `A = {(c, q(c), w) : w ∈ M_c Q}` with `q` anisotropic, `Q` 3AP-free, and `M_c`
     **arbitrary** linear maps. This set is 3AP-free, so fully incoherent pieces exist.
   * But then the heavy cosets over `V = 0×0×W` form the graph of `q`, which is 3AP-free. That
     is the affordable case, and the label subgroup `W` is itself a common `V'` with energy jump
     `p^r`.
   * So incoherence is possible exactly through labels. *Done.*
8. **Labels are expensive** (Chevalley–Warning, rigorous).
   * An anisotropic quadratic map `𝔽_p^m → 𝔽_p^r` needs `m ≤ 2r`. Norm forms attain `m = 2r`.
   * So `#H = p^m ≤ (p^r)² = E_V²`, consistent with the affordable bound.
9. **Incoherence-cost numerics** (`docs/experiments/bigjump_incoherence_cost.py`).
   * Setup: `G/V = 𝔽_p²`. Each coset's allowed set is a codimension-`r` subspace, either the
     same for all cosets ("coherent") or independent random ones ("incoherent"). Then fill
     greedily with a 3AP-free set.
   * Mean `|A|`:

     | `p, k, r` | coherent | incoherent | unrestricted |
     |---|---|---|---|
     | 3, 6, 1 | 137 | 210 | 259 |
     | 3, 7, 2 | 141 | 275 | 479 |
     | 5, 4, 1 | 108 | 206 | 262 |

   * Incoherent supports allow *larger* 3AP-free sets, because they have a factor `p^{-r}` fewer
     cross-coset 3APs.
   * So 3AP-freeness alone does not push the supports towards coherence. Any coherence must come
     from density-level (Fourier) constraints, which are Meshulam strength (§8 angle 4).
   * *Done; this is evidence against a naive "3AP-free ⇒ coherent" principle.*
10. **Scope correction: Ellenberg–Gijswijt trivialises the `𝔽_pⁿ` model.**
    * A 3AP-free `A ⊆ 𝔽₃ⁿ` of density `α` has `α ≤ 0.919ⁿ`, so `n ≤ 11.8 L` (and
      `n = O_p(L)` for every `p`). Then `V' = {0}` has codimension `O(L)` and energy `1/α`.
    * Hence: (a) formalizing Ellenberg–Gijswijt is feasible in principle (roughly 1–2k lines:
      a slice-rank or Croot–Lev–Pach argument plus a monomial count) but **not recommended**;
      (b) the `poly(E_V)` dichotomy of §8 is `𝔽_p`-specific.
    * The transferable dichotomy uses the Kelley–Meka bound (Lean:
      `dim_lt_of_heavy_threeAPFree`). Either `codim V ≤ C(log E_V)^5`, so brute intersection
      costs `p^{C(log L)^5}·L⁴`, which is quasi-polynomial in `L`; or the heavy cosets are
      3AP-rich.
11. **Arithmetic regularity on the coset-3AP hypergraph.**
    * Green's arithmetic regularity has tower-type bounds.
    * The polynomial Fox–Lovász removal bounds come from the polynomial method, so they do not
      transfer.
    * *Closed for the `L⁴` target.*
12. **Conjecture C16 (labels or a cloud).**
    * Statement: for 3AP-free `A` whose heavy cosets are 3AP-rich, either there is a common
      label subgroup `W ≤ V` with `E_W ≥ 2E_V` and codimension `≲ L`, or `ν` has mass
      `≥ L^{-O(1)}` on a subspace of dimension `≲ L⁴`.
    * The §8 shared-frequency lemma is the Meshulam-strength case: a label is a frequency with
      bias 1.
    * The quadratic shears (§8) and twisted shears (angle 7) satisfy C16. *Open.*
13. **Why per-triple Kelley–Meka does not share** (rigorous).
    * By Hölder on the Fourier side,
      `‖μ_X*μ_Z − 1‖_{2m}^{2m} ≤ ‖μ_X∘μ_X − 1‖_{2m}^m · ‖μ_Z∘μ_Z − 1‖_{2m}^m`.
    * So the Kelley–Meka lifting from `T(X,Y,Z) = 0` yields "`X` **or** `Z`" has a large
      moment, never a joint one.
    * The only joint quantity it produces is `⟨μ_X∘μ_X, μ_Z∘μ_Z⟩` (the `m = 1` level), which is
      Meshulam strength.
    * *This pins down the gap:* a joint higher-moment inequality across coset triples is what
      is missing.

### 9.3 Status

* **Proved (Lean, axiom-clean):** the label mechanism, 3AP-freeness of graphs, the heavy-index
  count, and the transferable affordable case.
* **Rigorous on paper:** the common step as a single spectral measure, the averaged Chang bound
  without `#H` loss, Chevalley–Warning for labels, and the "or, not and" inequality.
* **Remaining gap (sharper than §8):** a *joint* higher-moment (Kelley–Meka) inequality for
  pieces on coset 3APs, or Conjecture C16.
* **Not recommended:** formalizing Ellenberg–Gijswijt, because it trivialises the `𝔽_pⁿ` model.

## 10. Round 17: the integer setting (`ℤ/N`, Bohr and theta-Bohr measures) (2026-12-01)

**Question.** Attack Conjecture C16 in a form that transfers to `ℤ/N`. Also check whether the
quasi-polynomial affordable case is enough to remove the `log log`.

**Short answer.**
* **The quasi-polynomial affordable case is not enough** (angle 1). The paid-step accounting
  needs `poly(u)` new frequencies per step. A quasi-polynomial count gives a far weaker
  bound than the current one.
* **Chaining ordinary relative steps cannot remove the `log log` in `ℤ/N`** (angle 2, Lean). So
  the integer version of this track needs two things:
  * (i) C16, a common step; and
  * (ii) refinements that lose no radius.
* **New rigorous handles:**
  * for (ii), a lossless-refinement inequality (Lean). The loss of theta-Bohr refinements is
    exactly a theta series of the *relation lattice* of the frequencies, which is where the
    `log log` now sits (angle 3);
  * for (i), the *pair lift* (Lean). It turns C16 into "Kelley–Meka for one 3AP-free set,
    with the subgroup constrained to contain the diagonal" (angle 4).
* **C16 itself: still open.** The obstruction is stated precisely as "collision dilution"
  (angle 7) and the "localisation leak" (angle 4).

### 10.1 New Lean: `Erdos142Lean/CapSet/BigJumpBohr.lean` (7 theorems, axiom-clean)

Every theorem holds in any finite abelian group, so in particular in `ℤ/N`.

| Theorem | Content |
|---|---|
| `sum_selfCorr_mul_eq` | `Σ_x (g∘g)(x)(τ∘τ)(x−s) = Σ_d H(d) H(d−s)`, with `H(d) = Σ_y g(y) τ(y+d)`. |
| `sum_selfCorr_mul_shift_le` | Pairing `g∘g` with a translate of `τ∘τ` never beats the untranslated pairing. |
| `sum_selfCorr_mul_smooth_le` | **Lossless refinement.** If `ν = σ * (τ∘τ)` with `σ` a probability, then `⟨g∘g, ν⟩ ≤ ⟨g∘g, τ∘τ⟩`. |
| `threeAPFree_pairSet` | `P = {(x,y) ∈ A×A : x−y ∈ V}` is 3AP-free. |
| `card_pairDomain` | `Δ_V = {(x,y) : x−y ∈ V}` has `|G|·|V|` elements. |
| `selfOverlap_div_eq` | The density of `P` in `Δ_V` is `α² E_V`. |
| `paid_chain_le` | If each of `s` steps has radius ratio `≤ 1/u` and the chain is paid, `λ₀ ∏ g_i^{−C₀} ≤ ∏ λ_i`, then `λ₀ u^s ≤ (∏ g_i)^{C₀}`. |

### 10.2 Angles (14)

1. **Is the quasi-polynomial affordable case enough? No** (paper, precise).
   * The paid-step bound `km_card_lt_exp_of_paid_supply` allows `M ≤ 10¹⁶ u^a` new frequencies
     per step and gives `log|G| < 10⁶⁰(a+1)(1+log(1/λ₀)+C₀) u^{a+2}`. The exponent of `u`
     grows linearly with the frequency budget's exponent, and `log|G|` grows linearly with
     `M`.
   * Brute intersection in the affordable case costs `M ≈ #H·L⁴` with
     `#H ≤ p^{C(log E)^5} = exp(C'(log u)^5)` (`dim_lt_of_heavy_threeAPFree`, §9).
   * Then `log N ≲ exp(C''(log u)^5)`, i.e. `u ≳ exp(c(log log N)^{1/5})`. That is far weaker
     than the existing `N exp(−c(log N)^{1/9})`.
   * Removing the `log log` needs `M = poly(u)`. **So the reduction does not go through, and
     there is nothing to formalize on that route.** Its useful byproduct is angle 2.
2. **Chains of radius-losing relative steps are never paid** (Lean: `paid_chain_le`).
   * In `ℤ/N` every refinement shrinks a Bohr radius. The repo's Kelley–Meka steps have ratio
     `λ ≤ 1/u` (`kmLamSix_le`).
   * Reaching `E ≥ L^δ` by `(1+ε)` relative steps takes `s ≈ δ log L/ε` steps. Being paid
     forces `s(log u − C₀ log(1+ε)) ≤ log(1/λ₀)`, i.e. `s = O(1)` as `u → ∞`.
   * So the `𝔽_pⁿ` energy chain (rounds 12–16) transfers only if each relative refinement loses
     at most a constant factor of radius. `𝔽_pⁿ` hid this because it has no radius. *Proved.*
3. **Lossless refinement; the relation lattice** (Lean `sum_selfCorr_mul_smooth_le`; the rest
   rigorous on paper).
   * *Exact factorisation is lossless.* If `ν = σ * (τ∘τ)`, refining from `ν` to `τ∘τ` never
     loses energy. Example: binomial GAP measures `τ = law(Σ b_i g_i)` with widths shrunk
     factor by factor.
   * *Theta-Bohr measures.* Let `ν_{Γ,ρ} ∝ ∏_{γ∈Γ} θ_ρ(γ·x)`. Its Fourier transform is
     `S^Γ_ρ(ξ)/S^Γ_ρ(0)`, with `S^Γ_ρ(ξ) = Σ_{k∈ℤ^Γ, Σk_γγ=ξ} ∏ θ̂_ρ(k_γ) ≥ 0`.
   * Since `θ̂_ρ ≤ θ̂_{ρ'}` for `ρ' ≤ ρ`, and `S(0) ≥ 1`, comparing term by term gives
     `ν̂_{Γ,ρ}(ξ) ≤ S^{Γ∪Γ'}_{ρ'}(0) · ν̂_{Γ∪Γ',ρ'}(ξ)`.
   * Hence `E_{ν_{Γ,ρ}} ≤ S^{Γ∪Γ'}_{ρ'}(0) · E_{ν_{Γ∪Γ',ρ'}}`, for **any** `ρ' ≤ ρ`: there is no
     regularity condition and no `1/d` ratio.
   * The loss is `S'(0) = Σ_{k∈R'} e^{−πρ'²|k|²}`, the theta series of the relation lattice
     `R' = {k : Σ k_γ γ = 0}`. It is `≤ 2` when `ρ'` exceeds the smoothing parameter of `R'`,
     which is about `√(log d)/λ₁(R')`.
   * **Where the `log log` sits now.** Kelley–Meka frequencies can have short relations, and
     standard lattice reduction or Minkowski conversions cost `d^{O(d)}`. That is the
     `d log d` term again.
   * A frequency choice that keeps `λ₁(R')` within `poly(d)` of Minkowski's bound would make
     the chain lossless up to `√(log d)` factors. *Rigorous reduction; the frequency control
     is open.*
4. **Pair lift** (Lean: `threeAPFree_pairSet`, `card_pairDomain`, `selfOverlap_div_eq`).
   * The set `P = (A×A) ∩ Δ_V` is 3AP-free, with density `β = α²E_V` in `Δ_V ≅ G×V`.
   * Its density on the subgroup `Δ_{V'}` is `α²E_{V'}`. So **a relative step is exactly a
     `(1+ε)` density increment of `P` on a subgroup that contains the diagonal**.
   * Running Kelley–Meka on `P` (which transfers to Bohr sets in `G×G`) gives an increment on a
     coset of some `W` of codimension `poly(L)`, since `log(1/β) ≤ 2L`.
   * Goursat (angle 13) lets us take `W = U×V'`. Cauchy–Schwarz over `V'`-cosets then gives
     `(1+ε)α²E_V ≤ √(α_g² E^U_{V'∩U}(A_g) · α² E_{V'})`, localised to a `U`-coset.
   * *The localisation leak:* if `U = G`, this is exactly C16's common step. If `U ≠ G`, the
     gain may come from `A`'s density on a `U`-coset (an ordinary Kelley–Meka step, with a
     radius loss).
   * So C16 becomes **"Kelley–Meka for `P` with the subgroup forced to contain the diagonal"**,
     and `β = α²E` is a single potential covering both kinds of step. *Reformulation proved;
     the constrained version is open.*
5. **Averaged Chang in `ℤ/N`.** The §9 angle-2 argument uses only Chang's inequality and
   dissociativity, both of which hold in any finite abelian group. So
   `rank Spec_η(ν) ≤ Cη^{-2}L` with no dependence on `#H`. *Transfers.*
6. **Joint Hölder lifting with a product measure over coset triples** (rigorous).
   * Hölder on (triples × `V`) gives `E_t ‖μ_{X_t}*μ_{Z_t} − 1‖_{2m}^{2m} ≥ 2^{−2m}`.
   * The "or" inequality (§9 angle 13) plus AM–GM turns this into averaged *per-piece*
     moments.
   * The mixture moment expands as `‖Σ_c w_c g_c‖_{2m}^{2m} = Σ_{c₁…c_{2m}} ∏ w_{c_i} E_x ∏ g_{c_i}(x)`.
     The joint terms are high-order correlations between different pieces' difference
     functions, and the diagonal carries only `Σ w^{2m}`.
   * *Blocked: the lifting never produces the joint terms.*
7. **Almost periodicity for the weighted sum of convolutions** (rigorous).
   * With an exact subgroup, the cross terms vanish: `⟨μ_mix, μ_mix * 1_S⟩` with
     `μ_mix = Σ w_c μ_{A_c}` and `S ⊆ V` equals `Σ_c w_c² ⟨μ_{A_c}, μ_{A_c}*1_S⟩`. So it is a
     single convolution, and Croot–Sisask sampling from `μ_mix` costs nothing in `#H`.
   * But the main term is the coset collision probability `Σ w_c² = E_V/|G/V|`, while the
     errors are absolute. So the cost is `≈ (|G/V|/E_V)²`.
   * In `ℤ/N`, `|G/V|` becomes `1/μ(B) ≈ ρ^{−d}`. **This "collision dilution" is the common
     obstruction** behind §7, §8 angle 10 and §9 angles 4–6. *Blocked.*
8. **Sanders-style spectral-to-Bohr with averaged measures.** Converting almost periods to
   spectrum uses `Spec(μ_{T_c}^{(k)})` per piece, and the sets `T_c` differ. Averaged Chang
   (angle 5) controls only the large coefficients of `ν`. *Blocked at the same point as §9
   angle 2.*
9. **Entropy and density increments on pairs.** This is angle 4: `β = α²E` is the pair
   density, and increments of `P` are the natural combined potential. *Partial (angle 4).*
10. **Bloom–Sisask spectral boosting with dependent random choice on the mixture.** The sifted
    mixture sets inherit the collision dilution of angle 7. *Blocked.*
11. **Smoothing `P` along the diagonal.** Averaging `P` over diagonal translates gives the
    difference function `1_A∘1_A` restricted to `V`. That is a function, not a 3AP-free set, so
    Kelley–Meka has nothing to grip. *Closed.*
12. **Gaussian lattice measures** (heuristic). Discrete Gaussians on the relation lattice above
    its smoothing parameter factorise up to `ε`. This *suggests* the per-step loss could
    drop from `d^{O(d)}` to `(log d)^{O(d)}`, i.e. `log log log N` in place of `log log N`.
    *Not rigorous; recorded as a lead.*
13. **Goursat reduction** (rigorous). Every `W ≤ G×V` contains `U×V'` with
    `codim(U×V') ≤ 2 codim W`, and some sub-coset keeps the density. In Bohr form, each
    frequency `(γ,η)` splits into `γ` and `η` at half radius: the rank at most doubles and the
    radius ratio is constant. *Done (paper).*
14. **Energy iteration with quasi-polynomial cost.** See angle 1: any per-step budget beyond
    `poly(u)` frequencies loses more than the `log log`. *Closed.*

### 10.3 Status

* **Proved (Lean, axiom-clean):** lossless refinement along exact factorisations, the pair lift
  (3AP-free, ambient size, density `α²E_V`), and the paid-chain accounting.
* **Rigorous on paper:**
  * the quasi-polynomial check (negative);
  * theta-Bohr refinement loss equals the relation-lattice theta series;
  * the averaged Chang bound in `ℤ/N`;
  * collision dilution;
  * the Goursat reduction.
* **Precise remaining gap.** Two things are needed, and both are open:
  * (i) **Constrained Kelley–Meka:** for the 3AP-free pair lift `P ⊆ Δ_V`, a `(1+ε)` increment
    on a subgroup (Bohr set) *containing the diagonal*, at `poly(L)` rank. This is C16's
    common step.
  * (ii) **Relation control:** Kelley–Meka frequencies whose relation lattice has no short
    vectors at scale `1/ρ'`, so that the theta series `S'(0) = O(1)` and refinements lose only
    a constant factor.

## 11. Round 18: gap 1, constrained Kelley–Meka for the pair lift (2026-12-01)

*Owner: general-set track. Lean: `Erdos142Lean/CapSet/BigJumpPair.lean`. Gap 2 (relation
control) is handled in a separate section by another worker and is not touched here.*

**Question.** For 3AP-free `A` and a subgroup (Bohr set) `V`, run Kelley–Meka on the 3AP-free
pair lift `P = (A×A) ∩ Δ_V` (§10 angle 4). We want a `(1+ε)` increment on a subgroup that
contains the diagonal `D`, at `poly(L)` rank, without localising to a coset of a smaller `U`.

**Short answer.**
* **The unconditional statement is false** (angle 7, rigorous). Random-dilation twisted shears
  admit no constrained step at all when `E_V` is large. Any true version must use the stopping
  rule `E_V < L^δ`.
* **Under the stopping rule, that family is excluded** (angle 8).
* **What Kelley–Meka on `P` does give** (angles 2, 4, 9; Lean for the key inequality) is a
  `(1+c)` increment of the *pair density* `β = α²E`. The only remaining leak is localisation
  of `A` to one coset of a subgroup `U`. Off-diagonal localisation is dominated by diagonal
  localisation (Lean: `crossOverlap_sq_le`).
* **Gap 1 is not closed.** It is now: *steer the `U`-component to contain `V`* (angle 10),
  in the case where the heavy cosets are 3AP-rich.

### 11.1 New Lean: `Erdos142Lean/CapSet/BigJumpPair.lean` (5 theorems, axiom-clean)

| Theorem | Content |
|---|---|
| `sum_cosetCount_mul` | `Σ_g |X∩(g+V)|·|Y∩(g+V)| = |V|·cross_V(X,Y)`, where `cross_V(X,Y) = #{(x,y) ∈ X×Y : x−y ∈ V}`. |
| `crossOverlap_sq_le` | `cross_V(X,Y)² ≤ count_V(X)·count_V(Y)`. |
| `selfOverlap_eq_sum_fibre` | `count_V(A) = Σ_u #{(x,y) ∈ A² : x−y ∈ V, x+y = u}`. |
| `threeAPFree_diffFibre` | `R_u = {x−y : x,y ∈ A, x+y = u}` is 3AP-free (doubling injective). |
| `neg_mem_diffFibre` | `R_u = −R_u`. |

### 11.2 Angles (12)

1. **Every reformulation is the same statement** (rigorous; Poisson).
   * The subgroups of `Δ_V` that contain `D` are exactly `Δ_{V'}`, `V' ≤ V`.
   * Their annihilators are anti-diagonal frequency sets `{(ξ,−ξ)}`.
   * `P̂(ξ,−ξ) = f̂(ξ)`, where `f = 1_A∘1_A` on `V`, and `f̂` is the pushforward of the global
     spectral measure `|Â|²` under the restriction map `Ĝ → V̂`. That is the measure `ν` of
     §9 angle 1.
   * So constrained Kelley–Meka ⇔ relative step ⇔ `ν` has mass `≥ εE_V` off `0` on a subspace
     of dimension `poly(L)`.
2. **The endgame needs no coset** (rigorous; Lean `translateOverlap_le_selfOverlap` applied in
   the group `Δ_V`).
   * `μ_P∘μ_P` is positive definite on `Δ_V`. So the Kelley–Meka endgame's point with
     `μ_P∘μ_P*μ_W ≥ 1+ε/2` can be moved to the origin.
   * Result: an energy increment `E_W(P) ≥ 1+ε/2` on a subgroup `W` through `0`. The only
     "localisation" left is the `x`-component of `W`.
3. **Symmetrising `x ↔ y`.**
   * `P` is swap-invariant, so one may replace `W` by `W ∩ swap(W)`. Swap-invariant subgroups
     include `U×U`-type ones, so this does not force `D`.
   * Whenever `A` has a density increment on a coset `g+U`, `P` has one on `(g+U)×(g+U)`. By
     Kelley–Meka such increments always exist.
   * *So localisation cannot be ruled out a priori; it can only be steered.* Rigorous.
4. **Off-diagonal localisation is dominated** (Lean: `crossOverlap_sq_le`).
   * Goursat (§10 angle 13) gives `W ⊇ U×V'`. A coset `(g₁+U)×(g₂+U)` pairs pieces `A_{g₁}`
     and `A_{g₂}`, and its count is `cross_{V'}(A_{g₁}, A_{g₂})`.
   * This is at most `√(count_{V'}(A_{g₁})·count_{V'}(A_{g₂}))`, so it is dominated by the
     diagonal cosets.
   * WLOG the leak is "restrict `A` to one `U`-coset, then take a relative step inside it."
5. **Sifting restricted to diagonal-containing sets** (rigorous identity, then blocked).
   * Kelley–Meka sifting of `P` gives `P ∩ ⋂(P − (s_i,t_i)) = (A_S × A_T) ∩ Δ_V`, with
     `A_S = A ∩ ⋂(A − s_i)` and `A_T = A ∩ ⋂(A − t_i)`.
   * Demanding almost periods only in anti-diagonal directions means pushing forward along
     `x − y`, which samples the mixture of §10 angle 7.
   * *Blocked by collision dilution.*
6. **`u`-fibres** (Lean: `selfOverlap_eq_sum_fibre`, `threeAPFree_diffFibre`,
   `neg_mem_diffFibre`).
   * `f(v) = Σ_u 1_{R_u}(v)` is a sum of indicators of **symmetric 3AP-free** sets `R_u ⊆ V`.
   * A relative step is an average density increment of the family `{R_u}` on a subgroup
     through `0`. Since `f` is positive definite, a family-wide increment on any coset `v₀+V'`
     moves to `V'` itself for free.
   * The family is coherent: `R_u = V ∩ (S−u) ∩ (u−S)` with `S = 2·A`, so every `R_u` is cut
     from translates of the single set `S`.
   * Kelley–Meka per `R_u` still gives a `u`-dependent `V'_u`. *Partial: the sharing problem
     moves to a family of translates of one set.*
7. **3AP-freeness alone cannot forbid localisation: an exact computation** (rigorous).
   * Take `G = 𝔽_p^m × 𝔽_p^r × ℤ/M` (`M` prime) and `A = {(c, q(c), w) : w ∈ t_c Q}`, with `q`
     anisotropic, `Q` 3AP-free of density `β`, and `t_c` uniformly random units. Then `A` is
     3AP-free (`threeAPFree_of_fibres`) and `E_V = p^r` for `V = 0×0×ℤ/M`.
   * For any positive-definite `V`-measure `ν'` (for example a Bohr set `B'`), averaging over
     `t` gives exactly
     `E_t Σ_{ξ≠0} ν̂'(ξ)|Q̂(tξ)|²/|Q|² = (Mν'(0) − 1)(M/|Q| − 1)/(M − 1) ≈ 1/(β|B'|)`.
   * A `(1+ε)` step needs `|B'| ≲ 1/(εβ)`. The Kelley–Meka framework requires
     `|B'| ≥ 16/α² ≥ 16/β²`.
   * With `p^m ≳ D log M/(εβ)²` cosets, concentration and a union bound over rank-`D` Bohr
     sets rule out every admissible constrained step.
   * This needs `E_V = p^r ≥ p^{m/2} ≳ 1/(εβ)`, which is far above `L^δ`. So **constrained
     Kelley–Meka is false without the stopping rule**, and every correct version must use
     `E_V < L^δ`.
8. **Under the stopping rule, label-type obstructions disappear** (rigorous).
   * The obstruction in angle 7 needs `#H ≳ β^{-2} ≥ e^{2L'}` heavy cosets carrying unrelated
     pieces.
   * But labels make the heavy set 3AP-free, and the transferable affordable bound
     (`dim_lt_of_heavy_threeAPFree`, §9) gives `#H ≤ exp(C(log E_V)^5) ≤ exp(C(δ log L)^5)`.
   * So under `E_V < L^δ`, any obstruction must come from 3AP-*rich* heavy sets. There the
     §8 shared-frequency lemma applies.
9. **Energy increments over both coordinates: a theorem for the potential `β`** (rigorous,
   modulo the standard Kelley–Meka theorem applied to `P`).
   * From angle 2, `E_{U×V'}(P) ≥ 1+ε/2`. The count on the `W`-coset indexed by
     `(a, b) ∈ G/U × V/V'` is `cross_{V'}(A_a, A+b)`.
   * Cauchy–Schwarz over `V'`-cosets (angle 4) gives
     `Σ_b cross(…)² ≤ count_{V'}(A_a)·count_{V'}(A_{a+U+V})`, hence
     `Σ_a count_{V'}(A_a)·count_{V'}(A_{a+U+V}) ≥ (1+ε/2)·(baseline)`.
   * If `V ⊆ U`, this is `Σ_a count(A_a)² ≤ max_a count(A_a)·Σ_a count(A_a)`, so some `U`-coset
     `a` satisfies `β(A_a; a+U, V') ≥ (1+ε/2)·β(A; G, V)`. In general the same holds for the
     pair `(A_a, A_{a+U+V})`, at the cost of the index factor in angle 10.
   * So **the pair density `α²E` gains `(1+c)` per step at `poly(L)` rank, localised to one
     coset.** If `U = G`, that is exactly the relative step.
10. **Localising only to `U ⊇ V`** (partial).
    * In the Bohr accounting, restricting to a translate of a *coarser* set `U ⊇ V` costs no
      new narrowing.
    * Replacing `U` by `U+V` in angle 9 loses the factor `[V : V∩U]` in the increment. That is
      harmless if `V ⊆ U` and fatal otherwise.
    * *Precise remaining step:* make Kelley–Meka on `P` return `W` whose `x`-component
      contains `V`. Equivalently, sift and take almost periods only in the coordinates
      `(x mod V, v)`.
11. **Pre-uniformisation.** We could first iterate ordinary Kelley–Meka until `A` has no
    density increment on any `U`-coset. But that never ends for 3AP-free `A`. A weaker
    "energy-uniform" condition runs into the same problem. *Blocked.*
12. **Tensor powers** `A^k ⊆ G^k`. Here `E_{V^k} = E_V^k` and `log(1/α^k) = kL`, so the
    increments and localisations factor and nothing changes. *Closed.*

### 11.3 Status

* **Proved (Lean, axiom-clean):**
  * the cross-overlap Cauchy–Schwarz inequality (off-diagonal localisation is dominated);
  * the fibre decomposition of the energy along `x+y`;
  * 3AP-freeness and symmetry of the difference fibres `R_u`.
* **Rigorous on paper:**
  * all formulations of gap 1 coincide;
  * the endgame needs no coset;
  * the potential `β = α²E` gains `(1+c)` per Kelley–Meka step on `P`, up to one-coset
    localisation;
  * random-dilation twisted shears refute constrained Kelley–Meka without the stopping rule;
  * under `E_V < L^δ`, label-type obstructions are excluded.
* **Remaining gap (sharpened).** Assume `E_V < L^δ` and the heavy cosets are 3AP-rich.
  Show that Kelley–Meka on the pair lift can be run with its `x`-component containing `V`.
  Equivalently: sifting and almost periodicity carried out in the coordinates
  `(x mod V, x−y)` must avoid collision dilution.

## 12. Round 19: gap 2, relation control (2026-12-01)

**Question.** §10 (angle 3) showed that refining a theta-Bohr measure loses the theta series
`S'(0) = Σ_{k ∈ R'} e^{−πρ'²|k|²}` of the relation lattice `R'` of the frequencies. Kelley–Meka
frequencies can have short relations. Can they be chosen, perturbed or re-measured so that each
refinement loses only a constant? And what per-step loss exactly removes the `log log`, given
`rothNumberNat_le_of_logLogFreePaidStep`? Gap 1 (constrained Kelley–Meka, §11) belongs to a
parallel worker and is not touched here.

**Short answer.**
* **Exact criterion** (Lean: `km_card_lt_exp_of_paid_supply_polylog`, `chain_cost_le`,
  `chain_cost_shrink_eq`).
  * A per-step radius ratio of `(1 + log u)^{−c}` turns the `log log` into
    `c·log(1 + log u)`. This is a `(log d)^{O(d)}` measure loss per step.
  * That gives `r₃(N) ≤ N exp(−c(log N/log log log N)^{1/6})`, which is *not* `log log`-free.
  * To remove the `log log`, every *surviving* frequency must shrink by at most a constant
    factor per step.
  * *One-time* costs are free. A new frequency may be born at width `u^{−O(1)}`, and a
    frequency may be removed at cost `D^{O(1)}`. Each such event happens once per frequency,
    so in total they add `O(D log u) = O(u⁵ log u) = o(u⁶)`.
* **Relation control: done on paper, rigorously, by quotienting rather than perturbing**
  (Theorem Q, §12.2).
  * With Gaussian (theta) Bohr measures on general quadratic forms, we quotient out the span of
    the short relations instead of trying to avoid them.
  * Each refinement then loses at most `(1+ε)²` in energy, and the new measure is again smooth.
  * The size cost is at most `T^r` with `T = O(√(D + log 1/ε))`, where `r` is the number of
    quotiented dimensions. That is a one-time `O(log u)` per frequency.
  * So the theta-series loss of §10 is **not** where the `log log` lives.
* **Where it does live: per-step shrinking of old widths.**
  * In the repo's step, `λ = r/(65536·J⁴·12·J₀)` (`kmLamW7`). Here `J ∝ D` is the Bohr
    regularity scale and `J₀` comes from almost periodicity; both act on *all* old frequencies.
  * In Raghavan's Prop. 4.2 (arXiv:2603.27045) the ratio is `(c/(2dL))^{O(log σ)}`, so both
    the `d` part and the `L` part must go. Relation control cannot touch either.
  * The energy chain needs no translates and keeps old widths: §10's comparison holds for
    `ρ' = ρ`. With Theorem Q, the integer bookkeeping then matches `𝔽_qⁿ`. *Conditional on a
    width-preserving common step (gap 1)*, it gives `log N ≲ u⁵ log u`. This is consistent
    with the `𝔽_qⁿ` exponent `1/5` (Raghavan, Thm 1.5); it is a consistency check, not a claim.

### 12.1 New Lean: `Erdos142Lean/CapSet/RelationControl.lean` (11 results, axiom-clean)

| Theorem | Content |
|---|---|
| `exp_tail_le_halving` | `Σ_{k≠o} e^{−q(k)} ≤ e^{−T²/2} Σ_k e^{−q(k)/2}` if `q ≥ T²` off `o` (halving trick). |
| `sum_exp_pos_le` | `Σ_{n∈S, n≥1} e^{−a n²} ≤ e^{−a}/(1−e^{−a})`. |
| `sum_exp_neg_sq_int_le` | For any finite `S ⊆ ℤ`: `Σ_{m∈S} e^{−a m²} ≤ 1 + 2r/(1−r)`, `r = e^{−a}`. |
| `sum_piFinset_exp_eq_prod` | Box sums of a diagonal Gaussian factor into a product of 1-D sums. |
| `theta_tail_le` | **Smoothing bound.** If every nonzero `k ∈ S ⊆ ℤⁿ` has `Σ aᵢkᵢ² ≥ T²`, then `Σ_{k≠0} e^{−Σaᵢkᵢ²} ≤ e^{−T²/2} ∏ᵢ(1 + 2rᵢ/(1−rᵢ))`, `rᵢ = e^{−aᵢ/2}`. No lattice reduction is needed. |
| `relation_dilate_iff` | Relations `Σ kᵢγᵢ = 0` are unchanged when all `γᵢ` are multiplied by a unit, so random dilations cannot help. |
| `selfCorr_indicator` | `1_H ∘ 1_H = |H| · 1_H` for a subgroup `H`. |
| `sum_coset_selfCorr_le` | Coset sums of an autocorrelation are largest on the subgroup: the finite form of `θ_L(y) ≤ θ_L(0)`, used in the fibre bound. |
| `chain_cost_le` | Log-size bookkeeping: one-time costs are linear in `Σ M`, uniform shrinking is `≤ κ s Σ M`. |
| `chain_cost_shrink_eq` | Uniform shrinking costs exactly `κ M s(s−1)/2`, quadratic in the number of steps. |
| `km_card_lt_exp_of_paid_supply_polylog` | With `λ₀ = (1+log u)^{−c}`, the paid iteration gives `|G| < exp(10⁶⁰(a+1)(1 + c log(1+log u) + C₀) u^{a+2})`. |

### 12.2 Theorem Q (quotient smoothing)

**Setup.**
* Frequencies `γ₁,…,γ_n ∈ ℤ/N`, with `φ(k) = Σ kᵢγᵢ` and relation lattice `L = ker φ ⊆ ℤⁿ`.
* `W` is a positive definite form on `ℝⁿ`. `W = ρ²I` is §10's theta-Bohr measure of width `ρ`.
* `S` is a subspace spanned by vectors of `L`, `π` is the `W`-orthogonal projection onto `S^⊥`,
  and `θ_{πL}(y) = Σ_{v∈πL} e^{−π|v+y|²_W}`.
* The **Gaussian quotient measure** `ν_{W,S}` is defined by `ν̂(ξ) = θ_{πL}(πε)/θ_{πL}(0)` for
  any `ε` with `φ(ε) = ξ`, and `ν̂(ξ) = 0` off `φ(ℤⁿ)`. For `S = 0` it is §10's measure.

**Basic facts.**
* **Positivity.** `ν_{W,S}` is a probability measure with `ν̂ ≥ 0`. It is the limit of the
  measures `ν_{W_β,0}`, where `W_β` scales `W` by `1/β` on `S`, as `β → ∞`. Each fibre sum
  over `L∩S` becomes `β^{r/2}/covol(L∩S)`, uniformly in the shift.
* **Fibre bound.** `θ_L(y) ≤ θ_{L∩S}(0) θ_{πL}(πy)` and `θ_L(0) ≥ θ_{L∩S}(0)`. A shifted
  Gaussian lattice sum is at most the unshifted one (Poisson; finite form
  `sum_coset_selfCorr_le`).
* **Smoothing.**
  * Packing bound: if `λ₁(πL) ≥ T`, then `θ_{πL}(0) ≤ 1 + Σ_{j≥1}(2j+3)^n e^{−πT²j²} ≤ 1+ε`
    once `T² ≥ (n ln 5 + ln(4/ε))/π`.
  * Lattice-free variant (Lean `theta_tail_le`): `T² ≳ 2(Σ log θ₁ + log 1/ε)`, which costs only
    an extra `log(1/width)` inside `T²`.
* **Construction.** Start from the current `S`. While `πL` has a vector `v` with `|v|_W < T`,
  add a lattice lift of `v` to `S`; this takes at most `n` rounds. Afterwards `λ₁(πL) ≥ T`.
  The Gram–Schmidt norms of the added lifts (relative to the old `S`) are the projected vectors,
  each `< T`, so `covol_W(L∩S_new) ≤ covol_W(L∩S_old) · T^{r'}`.

**Theorem Q (one refinement).**
* *Hypotheses.*
  * `(W, S)` is smooth: `θ_{πL}(0) ≤ 1+ε`.
  * Add `M` new frequencies with widths `β_γ`: `W' = W ⊕ diag(β²)`, old block unchanged.
  * Run the construction on `L'` starting from `S ⊕ 0`, giving `S'` with `r' = dim S' − dim S`.
* *Conclusions.*
  * (i) **Energy:** `ν̂_{W,S} ≤ (1+ε)² ν̂_{W',S'}` pointwise. Hence
    `E_{ν'}(A) ≥ E_ν(A)/(1+ε)²` for every `A`, where `E_ν(A) = Σ_ξ |μ̂_A(ξ)|² ν̂(ξ)`.
  * (ii) **Spectral capture:** if `ξ = φ(k)` with `|k|_{W'} ≤ 1`, then `ν̂'(ξ) ≥ e^{−π}/(1+ε)`.
  * (iii) **Smoothness persists:** `θ_{π'L'}(0) ≤ 1+ε`.
  * (iv) **Size:** with `Q(W,S) := N det(W)^{1/2}/covol_W(L∩S)`:
    * `Q' ≥ Q · ∏β_γ · T^{−r'}`;
    * `1/max ν_{W,S} ≥ Q/θ_D`, where `θ_D ≤ ∏ᵢ(1 + 2r/(1−r))` with `r = e^{−π/ρ_max²}`, and
      `θ_D ≤ 2` once all widths are `≤ c/√(log n)` (Lean: `sum_exp_neg_sq_int_le` and
      `sum_piFinset_exp_eq_prod`).

*Proof sketch.*
* (i) `ν̂ ≤ θ_{πL}(πε)`, since `θ(0) ≥ 1`. Factor `π' = π'' ∘ (π ⊕ id)`: this works because
  `W'` is block diagonal and `S' ⊇ S⊕0`. Group the points `v ∈ πL + πε` by `w = π''(v,0)`.
  * Each fibre is a coset of the sublattice `πL ∩ {u : (u,0) ∈ S'}`, and the Gaussian weight
    splits orthogonally.
  * By the fibre bound, each fibre contributes at most `θ_{πL}(0) ≤ 1+ε` times `e^{−π|w|²}`.
  * The `w` are distinct points of `π'((ε,0) + L')`.
  * So `ν̂ ≤ (1+ε) θ_{π'L'}(π'ε) ≤ (1+ε)² ν̂'`.
* (ii) Keep only the term `π'k`, and use `|π'k| ≤ |k|`.
* (iv) Use `L' ∩ (S⊕0) = (L∩S)⊕0` and the construction bound. The size formula is
  `1/max ν = N θ_{πL}(0)/(I · Θ(πℤⁿ))`. Here `I·covol(ℤⁿ∩S) = covol(L∩S)`,
  `Θ(πℤⁿ) = θ_{(πℤⁿ)^*}(0)/covol(πℤⁿ)` (Poisson), and `(πℤⁿ)^*` consists of integer vectors
  measured in `W^{−1}`. ∎

**Chain corollary (bookkeeping only).** Start from the uniform measure, so `Q = N`. Run a chain
with:
* `D ≤ u⁵` frequencies in total, born at widths `≥ u^{−b}`;
* no shrinking of old widths;
* `h` halvings `W → W/2`, used to write `ν ≈ τ∘τ` before a big-jump conversion;
* `ε = 1/(4s)`, where `s` is the number of refinements.

Then:
* the total energy loss is at most `(1+ε)^{2s} ≤ 2`;
* `log(N/Q_final) ≤ D(b log u + log T) + h(D/2) log 2` with `log T = O(log u)`. Every term is
  `O(u⁵ log u)` or `O(u⁶/log u)` (since `h ≤ L/(δ log L)`).

So relation control adds no `log log`. *Rigorous as bookkeeping. It needs a width-preserving
step from gap 1, which is open.*

### 12.3 Angles (12)

1. **Exact loss criterion** (Lean, rigorous).
   * The paid bound has `B = 1 + log(1/λ₀) + C₀`. `λ₀` may depend on `u`, and
     `km_card_lt_exp_of_paid_supply_polylog` makes `λ₀ = (1+log u)^{−c}` explicit:
     `(log d)^{O(d)}` per step leaves `log log log N`.
   * Multi-width bookkeeping (`chain_cost_le`, `chain_cost_shrink_eq`): only the per-step
     shrinking of survivors is fatal, and it is quadratic in `s`. *Closed.*
2. **Random dilations** (Lean `relation_dilate_iff`). The relation lattice is invariant under
   dilating by units. *Closed (useless).*
3. **Dissociativity via Chang.**
   * Dissociated means `R ∩ {−1,0,1}ⁿ = {0}`, but short relations remain: `{ξ, 2ξ}` is
     dissociated with relation `(2,−1)`.
   * A Bohr set in direction `ξ` has spectrum `{jξ}`, and its greedy dissociated basis
     `{ξ, 2ξ, 4ξ, …}` has a rank-`(M−1)` lattice of relations of length `√5`.
   * *Dissociativity does not control relations.*
4. **LLL / Minkowski successive minima.**
   * `λ₁(R) ≤ √n N^{1/n}`. Near-Minkowski (generic) lattices are smooth until the measure size
     drops to about `e^{O(n)}`, i.e. essentially to the end of the iteration.
   * Adversarial `A` forces short relations (angle 3). Re-reducing all of `R` at every step costs
     `2^{O(n)}` per step, which is fatal.
   * Used only for the one-time quotient (angle 6). *Partial.*
5. **Smoothing parameter / Banaszczyk.**
   * Packing gives smoothing at `λ₁ ≥ C√(n + log 1/ε)`; Lean `theta_tail_le` gives a
     lattice-free variant.
   * The `√log n` version (Micciancio–Regev type) needs `λ_n` of the *dual* lattice to be small,
     which is not available here. *Done (√n version suffices).*
6. **Quotient smoothing (Theorem Q).** Lossless up to `(1+ε)²` in energy, with a one-time size
   cost `T^r`. *Rigorous (paper).*
7. **Siegel-lemma frequency replacement.** Replacing frequencies by a small-height basis of
   `S^⊥ ∩ ℤⁿ` is what box-shaped (sharp) Bohr sets would need, and it brings back
   `d^{O(d)}`-type distortion. Gaussian forms are basis-free, so Theorem Q needs no basis.
   *Superseded by 6.*
8. **Discrete Gaussians on lattices.** This is the measure family of Theorem Q. When smooth, the
   semigroup `ν_W·ν_{W'} ≈ ν_{W+W'}` holds on the Fourier side up to `(1+ε)²`. That gives the
   `ν = τ∘τ` split at constant cost (halving). *Done.*
9. **Bohr-set regularity replaced by lattice smoothing.**
   * For steps that *use translates* (density increments on `x + B'`), comparing a set's density
     at fixed centre across scales `1` and `1+t` in dimension `d` is intrinsically `d`-sensitive.
   * Example: the Gaussian shell `{|x| ∈ ρ√d ± ρ}`.
     * At the base scale it has constant density and very few 3APs.
     * Narrower or translated Gaussians of width `≥ ρ/C` have tiny density, and an increment
       needs width `≈ ρ d^{−1/4}`.
     * An anisotropic measure (one narrowed direction) does capture it at constant cost.
   * So smoothing cannot replace regularity for translate-based steps. Only translation-free
     (energy) steps avoid it. *Rigorous example; closes this route for density-increment steps.*
10. **Per-frequency widths.**
    * Birth widths `u^{−O(1)}` are free. In `kmLamW7`, the factor `r = 1/(1600M)` (Chang radius)
      could be a birth width, but `J⁴` (regularity) and `J₀` (almost periodicity) act on old
      frequencies.
    * Even perfect relation control leaves `λ = u^{−O(1)}` on survivors in the existing step.
      *Identifies the real target.*
11. **𝔽_qⁿ sanity check.** With no widths, rank `≈ u⁵` gives exponent `1/5` (Raghavan, Thm 1.5).
    The Gaussian bookkeeping with width-preserving steps reproduces `u⁵ log u`. The integer-specific
    loss is entirely per-step shrinking of old widths. *Consistency check.*
12. **Numerics (e23).** See §12.4. *Done.*

### 12.4 Numerics: `docs/experiments/e23_relation_lattice.py`

Setup: `N ≈ 2²⁰` and `2²²` (prime), large spectrum at `η = 0.25`, greedy dissociated basis
(`M ≤ 10`), relation lattice reduced by LLL, widths `ρ ∈ {2·10⁻², 2·10⁻³, 2·10⁻⁴}`.

* **`bohr1`** (`{x : ‖ξx/N‖ ≤ 0.02}`):
  * `M = 5`, `λ₁ = 2.2`, against a Minkowski bound of `36–47`.
  * §10's loss `S'(0) ≥ 22, 224, 2180` at the three widths.
  * Theorem Q quotients `r = 4` of 5 dimensions, and the size *increases*
    (`log covol = −12.7…−31.2`).
  * The quotient measure has log-size `7.0, 4.7, 2.4`: a rank-1 measure, as it should be.
* **`bohrm`** (rank-3 Bohr set, random frequencies):
  * `λ₁ ≈ 87–90`, near Minkowski (`176–279`).
  * At `ρ = 0.02` there is no loss (`S'(0) = 1.00`, `r = 0`).
  * At smaller `ρ` (below `N^{−1/M}`, past the end of any iteration) everything is quotiented and
    the measure becomes the point mass (log-size `0`), consistent with the size formula.
* **`random`:** no large spectrum.

### 12.5 Status

* **Proved (Lean, axiom-clean):**
  * the smoothing bound for theta series of relations;
  * the 1-D and box theta bounds;
  * dilation invariance of relations;
  * the coset-peak inequality;
  * the chain bookkeeping;
  * the exact effect of a `(1+log u)^{−c}` per-step loss on the paid bound.
* **Rigorous on paper:**
  * Theorem Q: quotient smoothing, with energy loss `(1+ε)²`, smoothness persisting, and size
    cost `T^{r'}` once per quotiented dimension;
  * the chain corollary;
  * the dimension-sensitivity example for translate-based steps.
* **Remaining gap (sharpened).** Relation control is not an obstruction. The `log log` is removed
  as soon as each step keeps the widths of existing frequencies up to a constant factor. New
  frequencies may be born at `u^{−O(1)}`, and relations are handled by Theorem Q. The energy
  chain does keep widths. So everything reduces to gap 1 in its width-preserving form: a
  translation-free common step for the pair lift, giving `E_{ν'} ≥ (1+c)E_ν` with `poly(u)` new
  frequencies, as in §11. Density-increment steps that pass to translates of narrower Bohr sets
  cannot be repaired by relation control (angle 9).

## 13. Round 19: the confined case of gap 1 (2026-12-01)

*Owner: general-set track. Lean: `Erdos142Lean/CapSet/BigJumpConfine.lean`. §12 (relation
control) belongs to another worker and is not touched here.*

**Question.** Kelley–Meka on the pair lift returns `W ⊇ U×V'`. When `E_V < L^δ` and the heavy
`V`-cosets are 3AP-rich, can we force `U ⊇ V`, or show that confinement to one `U`-coset is
paid anyway?

**Short answer.**
* **Confinement is not paid in general** (angle 1, rigorous; uses Lean `paid_chain_le`). A
  confinement is a plain Kelley–Meka step. The paid criterion allows only `O(C₀·δ)` of them per
  big-jump epoch, and `O(C₀ L/log L)` over the whole run. The energy recursion (b) needs
  `Θ(δ log L/ε)` per epoch.
* **The unconfined case is a relative step** (angle 4, Lean `sum_sq_translateOverlap_le`).
* **The confined case, with `V` chosen adaptively, is the round 15–16 problem** (angle 9).
  Cross-coset coherence at Kelley–Meka strength for 3AP-rich heavy families is still open.
  Gap 1 is not closed.

### 13.1 New Lean: `Erdos142Lean/CapSet/BigJumpConfine.lean` (5 theorems, axiom-clean)

| Theorem | Content |
|---|---|
| `half_nsmul_double` | In a group of odd order, `((|G|+1)/2)·(y+y) = y`. |
| `card_inter_add_card_sub_le` | `R = −R` 3AP-free, `2x ∉ H`, `X = R ∩ (x+H)`: `|R ∩ H| + |X − X| ≤ |H|`. |
| `card_inter_add_card_coset_le` | The same with `|X|` in place of `|X − X|`. |
| `sum_translateOverlap_eq` | `V' ≤ V`: `Σ_{x∈V} t(x) = |V'|·count_V(A)`, `t(x) = #{a−b ∈ x+V'}`. |
| `sum_sq_translateOverlap_le` | `V' ≤ V`: `Σ_{x∈V} t(x)² ≤ |V'|·count_V(A)·count_{V'}(A)`. |

### 13.2 Angles (12)

1. **Does "confinement ⇒ paid A-increment" suffice for
   `rothNumberNat_le_of_logLogFreePaidStep`?** (rigorous; answer: no, with an exact budget).
   * `KmStepSupplyPaid` asks for every step to satisfy `ρ' ≥ λ₀ (α/α')^{C₀} ρ` with `C₀`, `λ₀`
     fixed. A confinement moves the ambient Bohr set to a translate of `U`, so it pays the
     ambient regularity shrink `ρ'/ρ ≤ 1/u` (Bohr regularity at rank `poly(u)`), for a gain of
     only `1+c`.
   * As a single step it is paid only with `C₀ ≈ log u/log(1+c)`. That is the statement of
     `kmStepSupplyPaid_of_supply_pow`, and it brings back the `log log`.
   * As part of a macro-step (an epoch ending in a big jump of total gain `Γ`), `paid_chain_le`
     gives `λ₀ u^j ≤ Γ^{C₀}` for `j` shrinking steps. With `u ≈ L` and `Γ = L^{δ/2}·(1+c)^j`, this
     forces `j ≤ C₀δ/2 + o(1)` confinements per epoch. Over the whole run, with total gain
     `≤ 2^L`, it forces `j ≲ C₀ L/log L`.
   * **So confinement suffices iff confinements are rare** (`O(1)` per epoch), **or each one gains a
     factor `≥ u^{1/C₀}`.** A `(1+c)` confinement does not suffice.
2. **(b) Recurse inside the coset with an energy potential** (rigorous negative).
   * The potential `Φ = log(α²E)` gains `log(1+ε/2)` per step (§11 angle 9). Reaching a big jump
     needs `Θ(δ log L/ε)` steps, and in the confined branch each step is a confinement. That is
     more than the `C₀δ/2` allowed by angle 1.
   * In `𝔽_pⁿ` this cannot be seen: subspace confinements are free, and iterated Kelley–Meka
     already gives a jump `L^δ` at codimension `poly(L) log L` with no energy at all. **The
     confined case is purely an ambient-regularity cost**, which only exists in the Bohr setting.
3. **Absorb the confinement into `V` (take `V'' = V' ∩ U`, keep the ambient)** (rigorous
   negative).
   * Energy is monotone under refinement (`E_W = Σ_{ξ∈W^⊥} |Â(ξ)|²/|A|²`), so the ambient never
     has to move.
   * But `E_{V'∩U}(A) = E_U(A) · Σ_a w_a E_a(V')`, with `w_a ∝ |A ∩ (a+U)|²` (localisation identity
     `card_mul_selfOverlap_eq_sum`, round 13). A gain on one coset enters with weight `w_a`, which
     is about `1/[G:U]`. *Diluted.*
4. **The unconfined case is a relative step** (Lean: `sum_translateOverlap_eq`,
   `sum_sq_translateOverlap_le`).
   * When the `U`-component is everything, the pair-lift energy at `W` is the second moment
     `Σ_{x∈V} t(x)²` of `1_A∘1_A` over the `V'`-cosets of `V`.
   * The Lean inequality turns a gain `Σ t² ≥ (1+ε)|V'|²·count_V²/|V|` (the uniform value times
     `1+ε`) into
     `|V|·count_{V'} ≥ (1+ε)|V'|·count_V`, that is `E_{V'} ≥ (1+ε)E_V`.
   * So the only leak is a proper `U`, as stated in §11.
5. **(c) Kelley–Meka on the fibres `R_u` directly** (Lean: `card_inter_add_card_sub_le`;
   partial negative).
   * Each `R_u` is symmetric and 3AP-free (§11). If `R_u` has mass `X` on `x + H` with `2x ∉ H`,
     then by symmetry it has mass `−X` on `−x + H`. All midpoints `½(X − X)` lie in `H` and avoid
     `R_u`.
   * So a per-fibre increment sits on the pair `±x + H` and leaves a hole of size `|X − X|` at
     `H`. Sifting outputs have `|X − X|` close to `|H|`, so the hole is most of `H`.
   * The relative step needs an *average* increment of `{R_u}` at `H` itself. That can only come
     from interference between fibres, which per-fibre Kelley–Meka does not see. *Closed as a
     per-fibre route.*
6. **(a) 3APs across coset triples** (identity rigorous; reduction).
   * `T(A) = Σ_{a,t} T(A_a, A_{a+t}, A_{a+2t})` over `U`-cosets, and 3AP-freeness kills every term.
   * Around a confined coset `a` with 3AP-rich heavy neighbours, three-set Kelley–Meka gives an
     increment for one piece of each triple `(a−t, a, a+t)`. The three-set sifting form
     `μ_{A₁}∘μ_{A₂}` is not positive definite, so the endgame gives *translates* (new
     confinements), not energy.
   * Removal lemmas in abelian groups have tower-type bounds, which are useless at `poly(L)`
     rank. *Reduces to sharing (angle 9).*
7. **(d) Mixed dichotomy** (rigorous but not sufficient).
   * Each step on `P` is either unconfined, which is a relative step by angle 4, or confined,
     which gives an `A`-increment `(1+c)` on a `U`-coset.
   * The dichotomy holds, but the confined branch is a plain Kelley–Meka step. By angle 1 it is
     affordable only `O(C₀δ)` times per epoch. *Not enough without a bound on how often the
     confined branch occurs.*
8. **(e) Varnavides averaging over translates and dilations** (negative).
   * Averaging the cross lifts `(A × (A+t)) ∩ Δ_V` over `t` removes the constraint `x − y ∈ V` and
     returns plain Kelley–Meka for `A`, so `V` is lost.
   * Averaging over dilations moves `U` around without creating a common structure.
9. **(f) Choose `V` adaptively** (rigorous reformulation; this is the main reduction).
   * Take `V*` maximising `E_V` among Bohr sets of rank `≤ r`, or with a penalty on rank. Then
     no rank-`(r+m)` refinement gains `(1+ε)`. That is, `ν*` has mass `< εE` on every
     `m`-dimensional subspace off `0` (*`ν`-uniform*). By angle 4, Kelley–Meka on `P` must then
     confine.
   * Inside a heavy coset `c`, `A_c` is 3AP-free, and one-set Kelley–Meka gives a *positive
     definite* local energy step at `V''_c` (no confinement). `ν`-uniformity says exactly that
     the `V''_c` do not share a common `V''` carrying `ε` of the weight `Σ|A_c|²`.
   * So, under adaptive choice, the remaining case is: **3AP-rich heavy families whose local
     Kelley–Meka steps are incoherent.** That is the Kelley–Meka-strength coherence problem of
     §8–§9 (rounds 15–16), where coherence was only proved at Meshulam (one-frequency) strength.
10. **Amplify confinements to a gain `u^{1/C₀}` inside one regularity scale** (negative).
    * Nesting `k` Kelley–Meka steps inside one regular Bohr set needs a fresh `1/rank` shrink
      at each level, which is the standard source of the `log log`.
    * If gap 2 (§12) made the *ambient* chain lossless as well, confinements would be free. But
      then every Kelley–Meka step would be lossless and `LogLogFreeStep` would follow directly,
      making the energy route unnecessary. *So this direction is at least as hard as the
      original problem.*
11. **Large-increment Kelley–Meka.** For a 3AP-free set (maximal deficiency), ask for density
    `L^κ α` on a Bohr set of rank `poly(L)` and ratio `u^{-O(1)}`. That is a paid step with
    `C₀ = O(1/κ)`, i.e. the target itself. *Circular.*
12. **Stopping-rule shortcut.** If a confinement also lifts the local energy to `≥ L^δ`, one
    confinement per epoch is affordable (angle 1). This needs a single confinement with
    `β`-gain `L^{Ω(δ)}`, which is angle 11 again. *Circular.*

No new numerics this round. The statements above are exact identities, Lean, or budget
arithmetic.

### 13.3 Status

* **Proved (Lean, axiom-clean):**
  * an unconfined pair-lift energy gain is a relative step (`sum_sq_translateOverlap_le`);
  * symmetric 3AP-free fibres are depleted at the origin coset by `|X − X|`
    (`card_inter_add_card_sub_le`).
* **Rigorous on paper:**
  * the paid budget for confinements: `≤ C₀δ/2 + o(1)` per epoch, `≲ C₀L/log L` overall, so
    "confinement ⇒ `(1+c)` `A`-increment" does **not** suffice for
    `rothNumberNat_le_of_logLogFreePaidStep`;
  * recursion inside cosets exceeds that budget by a factor `≈ log L`;
  * absorbing a confinement into `V` is diluted by `1/[G:U]`;
  * in `𝔽_pⁿ` the confined case costs nothing, so the obstruction is the Bohr ambient
    regularity.
* **Remaining gap (restated).** Choose `V*` adaptively, so that `ν` is uniform. Show that a
  3AP-rich heavy family has coherent local Kelley–Meka steps, meaning a common `V''` of rank
  `poly(L)` carrying `ε` of the weight `Σ|A_c|²`. Equivalently, the Kelley–Meka-strength form of
  the §8 shared-frequency lemma. Alternatively, bound the confined branch by `O(1)` per epoch.

## 14. Round 20: a width-preserving step with Gaussian measures (2026-12-01)

*Owner: general-set track. Lean: `Erdos142Lean/CapSet/GaussianWidth.lean`. Numerics:
`docs/experiments/e24_gaussian_width.py`. §12 belongs to another worker and is not touched.*

**Question.** §12 places the `log log` in per-step shrinking of *old* widths. Can a Kelley–Meka
type step for 3AP-free `A`, relative to a Gaussian (theta) measure, add new frequencies while
keeping old widths fixed (or losing a bounded total)?

**Short answer.**
* **Regularity is not needed** (angle 2, Lean). Exact Gaussian divisibility replaces it at a
  constant shrink, with no `c/d` or `α/d` factor.
* **A strictly width-preserving step does not exist in general** (angles 6–7; exact computation
  plus numerics). Shell/Behrend-type sets carry all their structure in old directions. But they
  admit **paid** steps: shrink `c`, gain `≈ 0.7/c`, independent of `d` (`C₀ = 1`).
* **What still forces the `log log` is the almost-periodicity translate set** (angles 4–5). For
  isotropic Gaussian translates of relative width `x`, the shift costs `KL = π d x²`. A
  dimension-free Gaussian Croot–Sisask is false (the ambient itself is a counterexample). So the
  standard argument pays `log(1/x) = Θ(log u)` on every old width at every step.
* **So the right target is a paid step, not a width-preserving one.** A large shrink must come with
  a proportional gain. That gain is not proved for general `A`.

### 14.1 New Lean: `Erdos142Lean/CapSet/GaussianWidth.lean` (7 theorems, axiom-clean)

| Theorem | Content |
|---|---|
| `gaussianReal_conv_list` | `N(0,v₁) ∗ … ∗ N(0,v_s) ∗ N(0,v₀) = N(0, v₀ + Σvᵢ)`: widths add in quadrature (Mathlib `gaussianReal_conv_gaussianReal`). |
| `gaussianReal_eq_conv_of_le` | Exact divisibility `N(0,v) = N(0,v−w) ∗ N(0,w)` for `w ≤ v`. |
| `sum_mul_conv_eq` | On a finite abelian group, `⟨f, τ∗σ⟩ = Σ_x τ(x)⟨f, σ(·−x)⟩`. |
| `exists_translate_ge` | For a probability `τ`, some `x` with `τ(x) > 0` has `⟨f, σ(·−x)⟩ ≥ ⟨f, τ∗σ⟩`: no regularity error term. |
| `sum_inv_sq_le` | `Σ_{k<s} 1/(k+1)² ≤ 2 − 2/(s+1)`. |
| `prod_one_add_inv_sq_le` | `∏_{k<s}(1 + 1/(k+1)²) ≤ e²` for every `s`: per-step factors `1+1/k²` have bounded total. |
| `sq_add_sum_sq_div_le` | `ρ² + Σ_{k<s}(ρ/(k+1))² ≤ 3ρ²`: widths `ρ/k` added in quadrature stay below `√3 ρ`. |

### 14.2 Numerics: `e24_gaussian_width.py`

* **(A) Thin Gaussian shell** `{||x| − ρ√d| ≤ 0.05ρ}` under `N(0,ρ²I)`, with `α = 0.056`. Exact
  noncentral `χ²` computation of the best translate `x₀ + N(0,(cρ)²I)`:

  | `c` | best/`α`, `d=10²` | `d=10³` | `d=10⁴` | fixed centre/`α` |
  |---|---|---|---|---|
  | 0.7 | 1.16 | 1.16 | 1.16 | `< 10⁻⁷` |
  | 0.5 | 1.51 | 1.51 | 1.48 | 0 |
  | 0.3 | 2.41 | 2.39 | 2.29 | 0 |
  | 0.1 | 6.82 | 6.81 | 6.81 | 0 |

  The gain is `≈ 0.7/c` and does not depend on `d`, so the step is paid with `C₀ = 1`,
  `λ₀ ≈ 0.7`. At a fixed centre the density collapses, which matches §12 angle 9. The increment
  needs a *moved* centre, not a narrower width.
* **(B) Exact sphere** `{x ∈ {0..7}^{20} : |x|² = R²}` (a 3AP-free digit set):
  * The best single linear form mod `q` (that is, one new frequency with old widths unchanged)
    gains `2.00`. This is the digit-sum parity forced by `Σxᵢ² ≡ Σxᵢ (mod 2)`. Random forms gain
    nothing.
  * Pair energy with a Gaussian old-width kernel of relative width `c = 1, 0.5, 0.35, 0.25`
    gains only `1.02, 1.08, 1.06, 1.00`.
  * So width-preserving gains are one-off and arithmetic, and pair-energy steps see the sphere only
    weakly. The structure is reached by translate steps with a moved centre, as in (A).

### 14.3 Angles (12)

1. **Loss inventory** (Raghavan Prop. 4.2, arXiv:2603.27045; the repo's `kmLamW7`).
   * Regularity sub-scales: `B¹ ⊆_{c/d} B`, `B² ⊆_{c/2d} B¹`, and Lemma 4.4's `B' ⊆ B_{c/d}`.
   * Chang (Lemma 4.10): radius `ρν/(d² L(ξ))`.
   * Croot–Sisask (Theorem 4.9): `|X| ≥ exp(−O(k²ε⁻² L(η) log 2K))|S|`. It needs `|A+S| ≤ K|A|`,
     which is why `S` sits inside `B_{c/d}`.
   * `k`-fold almost periods.
   * All of these act on every old frequency.
2. **Regularity → exact divisibility** (Lean: `gaussianReal_eq_conv_of_le`, `sum_mul_conv_eq`,
   `exists_translate_ge`; rigorous on `ℝ^d`).
   * Write the ambient as `ν_ρ = ν_{ρ√(1−c²)} ∗ ν_{cρ}`. Then the ambient density is *exactly* the
     average of densities on translates of `ν_{cρ}`, so the comparison at fixed centre that
     regularity provides is never used. The shrink is the constant `c`, with no `1/d` and no `α`.
   * On `ℤ/N`, the theta measures satisfy the semigroup law up to the theta tail of the relation
     lattice at the narrower width (Poisson). That is the same smoothing condition as Theorem Q.
     *Sketch: the `L¹` form is not written out.*
3. **Counting without regularity** (identities rigorous; dichotomy standard).
   * With `a, c ~ ν_ρ` independent, the midpoint `(a+c)/2 ~ ν_{ρ/√2}` exactly, and
     `ν_ρ = ν_{ρ/√2} ∗ ν_{ρ/√2}`. So the three marginals of the 3AP count are tied by exact
     convolution identities.
   * "Many 3APs or an increment on a translate of `ν_{ρ/√2}`" then loses only the constant `√2`.
     *Partial: the Hölder-lifting and sifting steps are Fourier and `L^p` arguments and do not see
     widths.*
4. **Chang with Gaussians** (partly rigorous: Theorem Q(ii) gives dimension-free capture).
   * `ν̂_σ(γ) = e^{−πσ²|γ|²_{W⁻¹}}` depends only on the dual norm, not on `d`.
   * The `d²` in Lemma 4.10 comes from box-shaped Bohr sets. With quadratic forms, narrowing in a
     few directions is a *new frequency*, a one-time birth cost (§12), not a shrink of every width.
   * *Open:* a Gaussian local Chang (**GLC**) statement. If `μ_X ≤ ν_W/ξ`, then
     `Δ_{1/2}(X) ⊆ span_{±1}(Λ) + {|γ|_{W⁻¹} ≤ C}` with `|Λ| = O(L(ξ))` and `C` free of both `ξ`
     and `d`.
   * Consistent examples: thin slabs (dyadic multiples enter `Λ`), random subsets, and shells (the
     sphere's characteristic function is about the ambient Gaussian, so `Λ = ∅`).
5. **Croot–Sisask translates: a KL obstruction** (rigorous computation, plus one counterexample).
   * Shifting `N(0,ρ²I)` by `t` costs `KL = π|t|²/ρ²` (Cameron–Martin), and `E|t|² = d x²ρ²` for
     isotropic `t` of relative width `x`. The sampling proof pays `exp(−k·πd x²)`.
   * Chang then adds `O(k²ε⁻² L·d x²)` new frequencies. Keeping `m` new frequencies per step needs
     `x² ≲ m/(k²ε⁻² L d)`. With `d ≈ s·m` this gives `x ≈ (k² L s/ε²)^{−1/2}`, so
     `log(1/x) = Θ(log u)` on all old widths at every step: the `log log` again. The Gaussian
     form only improves the constant (it is quadratic in `x`, where boxes give `(1+x)^d`).
   * **Counterexample to a dimension-free isotropic Gaussian Croot–Sisask:** take `A` equal to the
     ambient. Then `μ_A ∗ μ_M ∗ 1_L` is a Gaussian of width `≈ ρ√2`, and an isotropic translate
     of relative width `x` moves it by total variation `≈ x√(d/2)`. The `ε`-almost periods are
     `{|t|_W ≲ ε}`, of relative mass `e^{−Θ(d)}`, so Chang returns `Θ(d)` frequencies.
6. **Is a width-preserving step true at all?** (No; continuous model rigorous, `ℤ/N` numerics.)
   * In the shell model (A) every structure lies in old directions: there are no new
     frequencies, so any step must change old widths.
   * In `ℤ/N` (B), the exact Behrend sphere gains `2` from one linear form (digit parity) and
     nothing from random forms. *The literal target fails for shell/sphere sets once their rank
     exceeds `poly(L)`.*
7. **But shells are paid** (exact computation, A).
   * With a moved centre at radius `R√(1−c²)`, the radial spread of `x₀ + N(0,(cρ)²I)` is `≈ cρ`,
     against `ρ/√2` for the ambient. The gain is `≈ 0.7/c` for every `d`.
   * This is the "sphere-like states" shape in `LogLogPaid.lean` (narrowing by `t` gains `≳ 1/t`),
     and it fits `KmStepSupplyPaid` with `C₀ = 1`.
8. **Quadrature width accounting** (Lean: `prod_one_add_inv_sq_le`, `sq_add_sum_sq_div_le`).
   * If step `k` shrinks old widths by `1 + O(1/k²)`, or convolves with width `ρ/k`, the total is
     bounded (`e²`, `√3`). That would give `log N ≲ u⁵ log u` (§12).
   * A constant factor per step gives exponent `1/6` with no `log log` (§12). *Bookkeeping only:
     no step with `x_k → 1` is known.*
9. **Translate only in new directions (product structure)** (negative).
   * Translates are elements of `ℤ/N`, and each has an old-phase component.
   * Restricting `S` to `{|φ_old(t)|_W ≤ ε}` makes `K = O(1/α)`, but then the almost periods `X`
     are narrow in old directions, and `Δ_{1/2}(X)` covers old frequencies up to `|γ| ≈ √d/ρ`.
   * Invariance then needs `B'` equally narrow, unless `f̂` has no mass there; and that is GLC
     applied to `A₁, A₂`. *Reduces to angle 4.*
10. **Bloom–Sisask spectral boosting and Kelley–Lovett–Meka spectral positivity** (no help here).
    * Spectral positivity (`E∏fᵢ ≥ ∏Efᵢ` for `f̂ᵢ ≥ 0`) controls products of self-convolutions.
      It does not give translation invariance.
    * The KLM structure step uses Sanders' invariance lemma (Croot–Sisask plus Chang), so it
      meets angle 5.
11. **Ambient-relative almost periodicity** (the open target).
    * The counterexample in angle 5 is the ambient's own non-invariance. Measuring `f` relative
      to `ν∘ν` (`h = f/(ν∘ν)`, which is constant when `A` is the ambient) removes it.
    * The sampling proof does not apply to `h`, and the covariant Gaussian moves (Mehler
      rotations `a ↦ √(1−c²)a + ct`) are not affine maps of `ℤ/N`. *Open.*
12. **§13 link.** §13 noted that a lossless ambient chain would make confinement free. Angle 2
    removes the regularity part of the ambient loss, but angle 5's translate cost remains. So
    confinement is *not* yet free, and §13's budget (`O(C₀δ)` confinements per epoch) still
    applies.

### 14.4 Status

* **Proved (Lean, axiom-clean):**
  * Gaussian widths add in quadrature, and Gaussians split exactly;
  * the ambient density is the exact average over translates, so some translate does as well;
  * per-step factors `1 + 1/k²`, and quadrature sums of widths `ρ/k`, have bounded total.
* **Rigorous on paper or by exact computation:**
  * regularity can be replaced by divisibility on `ℝ^d` (on `ℤ/N`, a sketch);
  * the Croot–Sisask translate cost is `KL = π d x²`, and a dimension-free isotropic Gaussian
    Croot–Sisask is false;
  * shells admit paid steps with gain `≈ 0.7/c` for every `d`, but no width-preserving step.
* **Remaining gap.** Since a width-preserving step is false in general, the target becomes
  `KmStepSupplyPaid` with bounded `C₀`: every shrink of old widths by `x` must earn a gain
  `≥ x^{−1/C₀}`. Two ingredients are missing:
  * GLC (angle 4);
  * an almost-periodicity lemma whose translate cost is measured relative to the ambient
    (angle 11), so that plain `(1+c)` steps keep old widths up to a constant.

## 15. Round 21: missing lemma 1, a Gaussian local Chang bound (2026-12-01)

*Owner: general-set track. Lean: `Erdos142Lean/CapSet/GaussianChang.lean`. Numerics:
`docs/experiments/e25_gaussian_chang.py`. Missing lemma 2 (ambient-relative almost
periodicity, §16) belongs to another worker and is not touched here.*

**Question (GLC, §14 angle 4).** Let `X` have `μ_X ≤ ν_W/ξ` for a Gaussian (theta) measure `ν_W`.
Is the large spectrum `Δ_η(X)` captured by `O_η(L(ξ))` new frequencies plus a dual ball whose
radius depends on neither `d` nor `ξ`? That is what a paid step with bounded `C₀` needs from
Chang.

**Short answer.**
* **Containment form, by the classical proof** (Rudin/Riesz products; angle 3). It gives
  `|Λ| = O(η⁻²L(ξ))`, independent of `d`, but a dual ball of radius `≍ √L(ξ)`. That is
  `log log`-type (`λ ≈ L^{−1/2}`). Half-spaces show the `√L` is real for this form.
* **The `√L` is all level-1/level-2 structure, and it is paid** (angles 5–6; Lean). The finite
  Donsker–Varadhan inequality gives `|m_X|² ≤ 2 log(1/ξ)` and `Σ(λᵢ − 1 − log λᵢ) ≤ 2 log(1/ξ)`.
  Refitting the ambient to `N(m_X, Σ_X)` gains `≥ e^{KL} ≥ 1` with no shrink of the wide
  directions. In the numerics the spectral radius drops from `√(2L)` (or `1/w`) to `≈ 1.1–1.65`.
* **Density-increment form of GLC** (angle 8; sketch, dimension-free). Iterating "large
  spectral point outside the current dual ball ⇒ refine by that frequency at a *constant* birth
  width and take the best phase" ends after `O(η⁻²L(ξ))` steps. At the end, a piece `X' ⊆ X` of
  relative density `≥ ξ` has `Δ_η(X') ⊆ {ν̂_fin ≥ η/2}`, a dual ball of radius `O(√log(1/η))` in
  the final quadratic form. Then `B' = ν_fin` shrunk by a constant `c(η,ν)` satisfies the Chang
  conclusion. **No `d`, no `ξ` and no `L` reaches the old widths.**
* **Does level 1 suffice?** No. Level 1 handles the barycentre (translate steps, gain
  `e^{|m|²/2}`, zero shrink). The rest is level-2 refitting (anisotropic, a birth cost) and
  lattice-type far spectrum (combs, two-sided tails), which needs the angle 8 iteration.

### 15.1 New Lean: `Erdos142Lean/CapSet/GaussianChang.lean` (5 theorems, axiom-clean)

| Theorem | Content |
|---|---|
| `sum_sum_mul_kernel_le` | Collision bound: `ξμ ≤ ν`, `K ≥ 0` ⟹ `ξ Σ_{x,y} μ(x)μ(y)K(x−y) ≤ (Σμ)·sup_y Σ_x ν(x)K(x−y)`. |
| `card_weight_le_of_sum` | Weighted Markov: `t·Σ_{F≥t} w ≤ Σ wF`. |
| `exp_avg_le_avg_exp` | Jensen: `Z·exp(avg_X h) ≤ Σ_X ν e^h`, where `Z = ν(X)`. |
| `avg_le_log_sum_exp_add` | Finite Donsker–Varadhan: `E_{ν|X} h ≤ log Σ_s ν e^h + log(1/ν(X))` for any `h`. |
| `card_narrow_le` | `#{i : λᵢ ≤ e⁻²} ≤ Σᵢ(λᵢ − 1 − log λᵢ)`. |

### 15.2 Numerics: `e25_gaussian_chang.py` (1-D projections, relative to `N(0,1)`)

| set | `log(1/ξ)` | `KL` | refit gain (`≥ e^{KL}`) | radius of `Δ_{1/2}` before → after refit | far spectrum |
|---|---|---|---|---|---|
| half-space `T = 1, 2, 3, 4` | 1.8, 3.8, 6.6, 10.4 | 1.6, 3.5, 6.3, 10.0 | 5.6, 38, 634, 26882 | 3.2, 4.5, 6.0, 7.6 → 1.4–1.65 | no |
| slab `w = 0.5, 0.1, 0.02` | 1.0, 2.5, 4.1 | 0.8, 2.4, 4.0 | 2.4, 11.5, 57 | 3.9, 19, ≥60 → 1.10 | no |
| two tails `T = 2, 3` | 3.1, 5.9 | 1.5, 3.7 | 8.9, 134 | 0.45, 0.35 → 1.1 | yes |
| comb, density 0.2 | 1.6 | 0 | 1.0 | 1.2 → 1.2 | yes |

* `KL ≤ log(1/ξ)` (Donsker–Varadhan) and gain `≥ e^{KL}` (Jensen) hold in every row.
* The radius that grows with `L` (half-space `≈ √(2L)`, slab `≈ 1/w`) is entirely removed by the
  refit.
* What remains is lattice-type spectrum (combs, two-sided tails), which is a genuine new
  frequency for `Λ`.

### 15.3 Angles (12)

1. **Second-moment "fat spectrum" bound** (rigorous; Lean `sum_sum_mul_kernel_le`,
   `card_weight_le_of_sum`, plus one Gaussian integral).
   * For `θ ~ N(0,R²I_V)` on any `k`-dimensional `V`:
     `E|μ̂_X(θ)|² = E_{x,x'∼X} e^{−R²|P_V(x−x')|²/2} ≤ ξ⁻¹ sup_y E_γ e^{−R²|P_V x − y|²/2}
     = ξ⁻¹(1+R²)^{−k/2}`.
   * So `P_θ(θ ∈ Δ_η) ≤ η⁻²ξ⁻¹(1+R²)^{−k/2}`. A ball of radius `2R√k` inside `Δ_η` forces
     `k ≤ 2 log(2/(η²ξ))/log(1+R²)`.
   * *Dimension-free.* Large spectrum cannot be fat in many directions.
2. **Bessel bound for separated spectral points** (rigorous). If `θ₁,…,θ_n ∈ Δ_η` are
   `2C`-separated, then `|⟨e_{θ_j}, e_{θ_k}⟩_γ| = e^{−|θ_j−θ_k|²/2} ≤ e^{−2C²}`. Bessel with
   `‖dμ_X/dγ‖₂² ≤ 1/ξ` gives `nη² ≤ ξ⁻¹(1 + n e^{−2C²})`, so `n ≤ 2/(η²ξ)` once
   `C ≥ √(½ log(2/(η²ξ)))`. *A covering number of `e^{O(L)}`, but only at scale `√L`.*
3. **Classical Chang with Gaussian Riesz products** (sketch).
   * A maximal `R`-dissociated `Λ ⊆ Δ_η` gives `Δ_η ⊆ span_{±1}(Λ) + B(0,R)`.
   * The Riesz product `∏(1 + Re(aⱼe_{θⱼ}))` has `γ`-mean `1 + O(e^{−R²/2}(3/2)^{|Λ|})`, so Rudin
     holds once `R² ≳ |Λ|`. That gives `|Λ| = O(η⁻²L(ξ))`, `R ≍ √(L(ξ))/η`, with no `d`.
   * *Not enough:* the old shrink would be `≈ 1/√L` per step.
4. **The `√L` is forced in containment form** (exact). For a half-space at distance
   `T = √(2L)`, `|μ̂_X(ru)| ≈ e^{−r²/(2T²)}`, so the segment `[−T,T]u` lies in `Δ_{1/2}`
   (numerics: radius `3.2 → 7.6` as `L` grows). Containment with `C = O(1)` needs dyadic
   multiples of `u` in `Λ`, which the Riesz-product proof cannot supply.
5. **Level 1 (Talagrand type) from finite Donsker–Varadhan** (Lean `avg_le_log_sum_exp_add`;
   rigorous).
   * With `h = ⟨b,x⟩` and `log E_γ e^h = |b|²/2`, take `b = m_X` to get `|m_X|² ≤ 2 log(1/ξ)`.
   * The same inequality on `ℤ/N` holds for any theta measure and any `h`.
   * **Paid step from level 1:** moving the ambient to `γ_{m}` gives
     `γ_m(X) ≥ ξ e^{|m|²/2}` (Jensen, Lean `exp_avg_le_avg_exp`). This is a translate with **no**
     shrink, so it is paid for any `C₀`.
6. **Level 2 / Gaussian refit** (Lean `card_narrow_le`; rigorous).
   * Quadratic `h` gives `Σᵢ(λᵢ − 1 − log λᵢ) ≤ 2 log(1/ξ) − |m|²` for the eigenvalues `λᵢ` of
     `Σ_X`. So at most `2 log(1/ξ)` directions have `λᵢ ≤ e⁻²`, independent of `d`.
   * `N(m_X,Σ_X)(X) ≥ ξ·e^{KL}`, `KL = (|m|² + Σ(λ−1−log λ))/2` (numerics: always above).
   * Narrowing happens only in the `O(L)` narrow directions, a birth cost (§12), so the step is
     paid.
7. **Hypercontractivity / log-Sobolev instead of Rudin** (negative for characters).
   * `e^{iθ·x}` spreads over Hermite levels `k ≈ |θ|²`, so Ornstein–Uhlenbeck hypercontractivity
     gives nothing at large `|θ|`.
   * The dimension-free level-`k` inequality `‖f^{≤k}‖² ≤ (CL/k)^k ξ²` reproduces only the radius
     `√L`, which is the level-1 obstruction of angle 4.
8. **Density-increment GLC** (the main construction; sketch, dimension-free).
   * State: a quadratic form `W` (old plus born frequencies) and a piece `X_j` of relative
     density `ξ_j ≥ ξ` on a shifted theta measure `ν_j`.
   * If some `θ` has `|μ̂_{X_j}(θ)| ≥ η` but `ν̂_j(θ) ≤ η/2`, refine `ν_j` by the periodic bump
     `ψ(θ·x − a)` of *constant* width `β`. Averaging over `a` is exact (`∫ψ(·−a)da = 1`; Lean
     `sum_mul_conv_eq` in spirit). The `L²` gap `|ψ̂(1)|²ξ²η²/4` gives some phase `a` with
     `ξ_{j+1} ≥ (1 + cη²)ξ_j`.
   * Old widths are untouched (block form `W ⊕ β²`, Theorem Q). Since `ξ_j ≤ 1`, there are at most
     `O(η⁻²L(ξ))` steps.
   * At the end, `Δ_η(X') ⊆ {ν̂_fin ≥ η/2}`, a ball of radius `O(√log(1/η))` in the final form. So
     `B' = ν_fin` shrunk by `c ≍ √(ν/log(1/η))` in *all* directions has `ν̂_{B'} ≥ 1 − ν` on
     `Δ_η(X')`.
   * *Gaps:* on `ℤ/N` the phase shift `a` must be realised by a near-translate (Kronecker
     under Theorem Q smoothness), and the wrap-around terms `ν̂_j(kθ)` need the same smoothing.
     *Sketch, not formalised.*
9. **Is the restricted form enough for Kelley–Meka?** Yes, if the almost periods are per
   element. Raghavan's Lemma 4.10 is applied to the almost-period set `X`. Per-element
   Croot–Sisask (`‖F(·+t) − F‖ ≤ ε` for `t ∈ X`) passes to subsets, so `X' ⊆ X` still consists of
   almost periods. With angle 8 the Chang step then shrinks every width by a constant
   `c(η, ν)`, and §12 says that removes the `log log` (exponent `1/6`). *Conditional on missing
   lemma 2 (§16) producing per-element almost periods in an ambient-shaped set with
   `L(ξ) = poly(L)`.* Bloom–Sisask's averaged form `μ_X^{(k)}` does not pass to subsets directly.
10. **Bloom–Sisask spectral boosting with Gaussian weights** (reformulation). Boosting is a
    density increment on spectral level sets. With Gaussian weights it is the angle 8 iteration
    run on `|μ̂|²`-weighted mass, with the same count. *No new content.*
11. **Random projection / dimension reduction** (limited). `μ̂_{P_V X}(θ) = μ̂_X(θ)` for
    `θ ∈ V`, so a random `k`-dimensional `V` only tests the spectrum inside `V`, while GLC is about
    all of `Ĝ`. It is useful only to *test* angle 1 numerically. *Not a proof route.*
12. **Borell isoperimetry** (heuristic). `γ⊗γ` weighted by `e^{−R²|x−y|²/2}` is a correlated
    Gaussian pair, and half-spaces maximise such collisions. A Borell-sharp angle 1 would replace
    `ξ⁻¹` by `ξ^{−o(1)}`. The marginals here are not `γ`, so this is *not proved*. It is not
    needed for angle 8.

### 15.4 Status

* **Proved (Lean, axiom-clean):** the collision bound and weighted Markov behind the
  dimension-free fat-spectrum bound; Jensen; finite Donsker–Varadhan (which gives the
  level-1 and level-2 inequalities for any measure on a finite group); the narrow-direction
  count.
* **Rigorous on paper:**
  * the fat-spectrum bound `η⁻²ξ⁻¹(1+R²)^{−k/2}`;
  * the Bessel covering at scale `√L`;
  * the half-space lower bound for containment form;
  * level-1 and level-2 paid refit steps (translate gain `e^{|m|²/2}`, anisotropic narrowing).
* **Sketch:**
  * Riesz-product Chang (radius `√L`);
  * density-increment GLC: dimension-free, `ξ`-free radius, constant birth widths, constant
    shrink.
* **Remaining gap.** Write angle 8 rigorously on `ℤ/N`: the Kronecker near-translate for phase
  shifts and the wrap-around terms, both under Theorem Q smoothness. Then combine it with
  missing lemma 2 (§16) in its per-element form. Together these would give a step that shrinks
  every width by a constant. That is a paid step with `C₀ = 0` and `λ₀ = c(η,ν)`, which §12 says
  removes the `log log`.

## 16. Round 21: missing lemma 2, almost periodicity relative to the ambient (2026-12-01)

*Owner: general-set track (second worker). Lean: `Erdos142Lean/CapSet/AmbientPeriods.lean`.
Numerics: `docs/experiments/e26_ambient_periods.py`. §15 (Gaussian local Chang) belongs to another
worker and is only cited.*

**Question.** Is there an almost-periodicity lemma whose translate cost is measured relative to
the ambient (theta/Gaussian) measure, so that an ordinary `(1+c)` step keeps old widths up to a
constant, or shrinks them by `x` only while gaining `x^{−1/C₀}`?

**Short answer.**
* **Exact requirement** (Lean). A shrink `x` with gain `g` is paid iff `g^{C₀} ≥ λ₀/x`.
  Amortised, the old-width shrinks must multiply to `≥ λ₀^K Γ^{−C₀}`. Equivalently,
  `Σ log(1/x_j) = O(u)` over the `K ≍ u` steps; `O(u/B)` steps of cost `B` are affordable.
* **Every translation route found here shrinks by `d^{−1/4}` per step for Gaussian ambients**
  (`d^{−1}` for Bohr boxes). Three separate costs land on the same exponent:
  * the 3AP counting measure;
  * the Hölder normalisation of a non-flat ambient;
  * the posterior width of a common-shift Croot–Sisask.

  So `log(1/x) ≍ ¼ log d = Θ(log u)` per step, which is the `log log` again. Gaussians improve
  only the constant.
* **The obstruction is the radial (quadratic) direction, and its structure is paid.**
  * Ambient-relative invariance under translates fails at `x ≈ d^{−1/4}` only through the drift
    `|t|² = x²ρ²d`.
  * Covariant (Mehler) moves `z ↦ √(1−x²) z + x g` show no `d`-dependence (e26 A).
  * Radial structure has paid moved-centre increments (e24).
* **What is missing.** Either a *covariant* almost-periodicity lemma on `ℤ/N`, or translate-type
  steps that are big jumps (`gain ≥ u^{Ω(1)}`). The first would give constant-shrink steps
  together with §15 angle 8.

### 16.1 New Lean: `Erdos142Lean/CapSet/AmbientPeriods.lean` (8 theorems, axiom-clean)

| Theorem | Content |
|---|---|
| `overlap_le_of_shift` | If `w` has variance `≤ σ²` along `φ` and `w'` is centred `D` further along, then `Σ min(w,w') ≤ 4σ²/D²`. For any ambient with per-direction spread `ρ`, an isotropic translate of relative width `x` in rank `d` overlaps it by `≤ 4/(x²d)`. |
| `exists_ratio_ge_of_le` | Averaging: `0 ≤ P ≤ Q` ⟹ some `a` has `Q a > 0` and `(ΣP)·Q a ≤ (ΣQ)·P a`. |
| `sum_shift_eq` | A common shift `y ↦ y − (s,…,s)` permutes `G^k`. |
| `exists_shift_posterior_ge` | **Weighted Croot–Sisask pigeonhole.** Some `y ∈ G^k` has posterior `s ↦ τ(s)∏ν(yᵢ−s)` giving the good shifts mass `≥ ν^k(Gd)`. No `|A+S| ≤ K|A|` hypothesis is used. |
| `paid_iff` | `λ(1/g)^{C₀} ≤ x ⟺ λ/x ≤ g^{C₀}`. |
| `paid_posterior_iff` | For `x = (k+1)^{−1/2}`: paid ⟺ `λ√(k+1) ≤ g^{C₀}`. |
| `prod_shrink_ge_of_paid` | Paid steps with total gain `≤ Γ` keep `∏x_j ≥ λ^K Γ^{−C₀}`. |
| `prod_shrink_ge_sparse` | Shrinks `≥ λ` except on `J`, where they are `≥ e^{−B}` ⟹ `∏x_j ≥ λ^K e^{−|J|B}`. |

### 16.2 Numerics: `e26_ambient_periods.py` (`ρ = 1`, ambient `N(0,I_d)`, `w = N(0,2I_d)`)

* **(A) Thin shell, `h = (μ_A∗μ_A)/w`.** The table gives `E_w|h(move z) − h(z)|` as
  translate | Mehler.

  | `d` | `x=0.02` | `0.05` | `0.1` | `0.2` | `0.4` |
  |---|---|---|---|---|---|
  | `10²` | 0.01 \| 0.01 | 0.02 \| 0.03 | 0.05 \| 0.06 | 0.11 \| 0.13 | 0.32 \| 0.24 |
  | `10³` | 0.01 \| 0.01 | 0.03 \| 0.03 | 0.07 \| 0.06 | 0.25 \| 0.13 | 0.78 \| 0.24 |
  | `10⁴` | 0.01 \| 0.01 | 0.05 \| 0.03 | 0.20 \| 0.06 | 0.68 \| 0.13 | 1.00 \| 0.24 |

  Translates break down at `x ≈ d^{−1/4}`. The Mehler column is the same for every `d`.
* **(B) Counting barrier.** `A` = the radial bulk window `||z| − √d| ≤ √2` of the ambient
  (ambient density `≈ 0.95`). The table gives the fraction of 3APs `(x, x+e, x+2e)` with
  `x ∈ A` and `e ~ N(0,s²I)` that stay in `A`, as Gaussian window | radially flat annulus
  (`|x|²` uniform on `[d/2, 3d/2]`).

  | `d` | `s=0.05` | `0.1` | `0.2` | `0.3` | `0.5` |
  |---|---|---|---|---|---|
  | `10²` | 0.99 \| 0.98 | 0.97 \| 0.95 | 0.82 \| 0.84 | 0.39 \| 0.65 | 0.00 \| 0.09 |
  | `10³` | 0.98 \| 0.99 | 0.88 \| 0.96 | 0.07 \| 0.84 | 0.00 \| 0.64 | 0.00 \| 0.03 |
  | `10⁴` | 0.92 \| 0.99 | 0.20 \| 0.96 | 0.00 \| 0.84 | 0.00 \| 0.64 | 0.00 \| 0.01 |

### 16.3 Angles (13)

1. **Exact gain law** (Lean, `paid_iff` and the three lemmas after it).
   * `log g ≥ (log(1/x) − log(1/λ₀))/C₀`: gain must be polynomial in `1/x`.
   * For `x = d^{−1/4}` this means `g ≥ d^{1/(4C₀)} = u^{Ω(1/C₀)}`, so each such step must be a
     big jump (§6 sense).
   * Alternatively, by `prod_shrink_ge_sparse`, only `O(u/log u)` steps may pay `Θ(log u)`.
2. **Changing the ambient cannot make translates cheap** (Lean `overlap_le_of_shift`).
   * Box, ball, Gaussian, annulus or any measure with spread `ρ` along `t̂` has
     `TV(μ, μ+t) ≥ 1 − 4/(x²d)`. This is the measure-free form of §14 angle 5.
   * *Translates inside the ambient's support* (the KL `|t|²/ρ²` budget) are the case `x²d ≲ 1`.
3. **Anisotropic translates aligned with `A`'s spectrum** (negative).
   * The same bound holds direction by direction, so `Σ_j x_j² ≲ 1`: translates can be wide in
     only `O(1)` directions at relative width `Θ(1)`.
   * Widening along spectral directions is §15's level-2 refit, which is a birth cost. In silent
     directions nothing is gained.
4. **Weighted Croot–Sisask by conditioning on the common shift** (Lean
   `exists_shift_posterior_ge`; Gaussian computation on paper).
   * Sample `a₁..a_k ~ ν_A`, shift by `s ~ ν_S = N(0,x²ρ²)`, and pigeonhole against the law
     `Q_k` of `(aᵢ + s)`, not against `(A+S)^k`. The `K` of `|A+S| ≤ K|A|` disappears (it is
     effectively `1/α`).
   * For Gaussians the posterior is `N(m(y), ρ²/(k + x^{−2}))`, `m(y) = x²Σyᵢ/(1+kx²)`: a moved
     centre at relative width `≤ k^{−1/2}`, free of `d`. In Bohr boxes the posterior box has width
     `≍ ρ/k`.
   * This supplies §15 angle 9's input: per-element almost periods in an ambient-shaped set with
     `L(ξ) = k log(2/α)`. But the set is shrunk by `k^{−1/2}`, and the norm must be
     translation-invariant (angle 5).
5. **Croot–Sisask in `L^p(μ_ambient)`, `p ≍ log(1/α)`** (computation).
   * Posterior-scale translates move the weight: overlap `≤ 4k/d` by angle 2. So weighted norms
     do not survive, and the proof must use uniform `L^p(G)`.
   * Then Hölder against the ambient costs `|F|^{1/p}‖ν‖_{p'}/ν(F)`. For a Gaussian and a
     typical-set `F` this is `exp(d/(4p²))` (exact Gaussian `L^q` norms). That forces `p ≳ √d`,
     hence `k ≳ √d`, and the posterior width becomes `d^{−1/4}`.
   * For boxes the factor is `1`, but the counting needs width `1/d` (angle 6).
6. **3AP counting measure** (rigorous computation; e26 B).
   * Jointly Gaussian `x, y, z` with `x + z = 2y` and equal marginals forces `x = z`.
   * With difference width `s` the marginals sit on shells `s²√d/2` radial s.d. apart. The radial
     window set `A` has ambient density `≈ α`, no paid increment (it *is* the ambient's bulk), and
     its 3AP fraction drops to `0` once `s ≫ d^{−1/4}`.
   * *Caveat for §14 angle 3:* the midpoint law `ν_{ρ/√2}` lives on a shell disjoint from the
     ambient's bulk, so the `√2` dichotomy needs a radially aware count.
   * A radially flat ambient removes the barrier (e26 B, right columns, `d`-free). But its density
     `∝ r^{2−d}` is `e^{Θ(d)}`-non-flat, so angle 5's Hölder cost becomes `e^{Θ(d/p)}`. This is a
     flatness versus smoothness trade-off.
7. **Ambient-relative invariance of `h = f/(ν∗ν)`** (e26 A).
   * For radial structure, translates fail at `x ≈ d^{−1/4}`, because `|z+t|² − |z|²` has the
     deterministic part `x²ρ²d`.
   * Along a 3AP, `Q(x) − 2Q(y) + Q(z) = 2Q(e)` for `Q = |φ|²`. The same Behrend convexity is
     behind angle 6.
   * Shell structure is paid (e24: gain `≈ 0.7/c`).
8. **Covariant (Mehler) moves** (sketch of the reduction; e26 A).
   * Let `K` be the Mehler operator, reversible for `w`. If `‖Kψ − ψ‖_{L^p(w)} ≤ ε` for
     `ψ = μ_{−A₁}∗1_F`, then reversibility gives
     `⟨μ_{A₂}, ψ⟩ ≈ ⟨K*μ_{A₂}, ψ⟩`.
   * So `A₂` gains on some `K(z,·)`, a moved-centre copy of `ν_{cρ}`, which *is* a group
     translate. That is a paid step with `C₀ = 0` at constant `c`.
   * *Missing:* proving the invariance. The sampling proof needs one common shift, and Mehler
     moves are `z`-dependent. `ℤ/N` has no contraction `z ↦ √(1−c²)z` (unit dilations expand
     phases).
9. **Schoen–Sisask `L^∞` almost periodicity** (no change). It uses the same pigeonhole and Chang,
   so it inherits angles 4–5.
10. **Dichotomy "almost periods at ambient width or a paid increment"** (partial).
    * True for radial structure (angles 6–7 with e24).
    * True for level-1/2 structure (§15 refits).
    * Open in general. The radial window set shows the count itself must be radially aware.
11. **Gaussian-weighted dependent random choice / sifting** (no loss, no help). These are Hölder
    arguments that never see widths.
12. **Moved-centre translates as a guide** (link). The posterior centres `m(y)` are moved centres
    like the shell increments and §15's level-1 translate (gain `e^{|m|²/2}`, zero shrink). But
    by §15's Donsker–Varadhan count, isotropic narrowing in all `d` directions occurs only at
    prior density `e^{−Θ(d)}`. The `k^{−1/2}` is intrinsic to common-shift sampling.
13. **Big jumps** (bookkeeping, Lean `prod_shrink_ge_sparse`).
    * A translate step costing `¼ log d` is affordable if it gains `u^{Ω(1)}`, or if at most
      `O(u/log u)` steps use it.
    * So the §6 big-jump target and the paid target coincide here.

### 16.4 Status

* **Proved (Lean, axiom-clean):**
  * the translate overlap bound for every ambient;
  * the weighted (posterior) Croot–Sisask pigeonhole;
  * the exact paid gain law, with its amortised and sparse forms.
* **Rigorous computation / numerics:**
  * the Gaussian posterior width `(k + x^{−2})^{−1/2}`;
  * the Gaussian Hölder factor `exp(d/(4p²))`;
  * the 3AP counting barrier `d^{−1/4}` with the radial window set;
  * translates versus Mehler moves for `h`.
* **Remaining gap.** One of the following:
  * (a) a covariant almost-periodicity lemma on `ℤ/N`: `‖Kψ − ψ‖_{L^p(w)} ≤ ε` for a Mehler-type
    `K` at constant `c`, modulo `poly(L)` new frequencies (with §15 angle 8 this gives
    `C₀ = 0`);
  * (b) translate-type steps that gain `u^{Ω(1)}` each.

  Plain translation-based almost periodicity, whatever the ambient, loses `Θ(log u)` per step.

## 17. Round 22: the density-increment Gaussian local Chang on `ℤ/N` (2026-12-01)

*Owner: general-set track (§15 worker). Lean: `Erdos142Lean/CapSet/GaussianChangIter.lean`.
Numerics: `docs/experiments/e27_gaussian_chang_iter.py`. §16 (ambient-relative almost
periodicity) belongs to another worker. Here it is only cited, and the interface §17 needs from
it is stated in §17.4.*

**Short answer.**
* §15 angle 8 is now a theorem on `ℤ/N` (Theorem GLC below). Its proof uses Theorem Q (§12) and
  one new averaging fact, the quotient mixture lemma (§17.2).
* **Kronecker translates are not needed.** The phases never have to be group translates,
  because the output is a probability measure on `X`, not a Bohr set. Per-element almost periods
  pass to any such measure (Lean `avg_period_le`).
* **Wrap-around terms help the increment.** In the increment they enter `Σ_s f(s)²` as
  non-negative aliasing terms. They matter only for normalisation and for the final radius, and
  smoothness (`theta_tail_le`, Theorem Q) controls both.
* **The output.**
  * At most `m ≤ 2 log(1/ξ)/(κ₀η²)` refinements, with `κ₀ = e^{−2π}/(4θ₁²) ≈ 3.96·10⁻⁴`, where
    `θ₁ = Σ_m e^{−πm²}`.
  * Old widths are untouched during the iteration.
  * The final Bohr measure shrinks every width (old and new) by
    `c = √(ν/(4 log(4/η)))` (for `ε ≤ 1/3`).
  * Nothing depends on `d`, `ξ` or `L` except the number of refinements.

### 17.1 Setup and statement

* `G = ℤ/N`, `N ≥ 3`, `e(t) = e^{2πit}`. Fourier convention: `f̂(φ) = Σ_x f(x) e(φx/N)`.
* A **datum** is `(γ, W, S, a)`:
  * frequencies `γ ∈ Gⁿ`, with relation lattice `L = {k ∈ ℤⁿ : Σ kᵢγᵢ = 0}`;
  * a positive definite form `W` on `ℝⁿ` (width `ρ` ⟺ `W = ρ²`, so shrinking widths by `c` is
    `W ↦ c²W`);
  * `S` spanned by vectors of `L`, with `π` the `W`-orthogonal projection onto `S^⊥`;
  * a phase `a ∈ ℝⁿ` with `ℓ·a ∈ ℤ` for `ℓ ∈ L∩S`.
* Its **phase-shifted theta-Bohr measure** is
  `ν_{W,S,a}(x) ∝ Σ_{[k] ∈ ℤⁿ/(L∩S)} e^{−π|πk|²_W} e(k·(γx/N − a))`.
  * It is well defined and `≥ 0`: it is the `β → ∞` limit of the `S = 0` measures with `W`
    scaled by `1/β` on `S` (§12.2), and for `S = 0` it is the theta function
    `Θ_W(γx/N − a) > 0`.
  * For `a = 0` it is §12's `ν_{W,S}`.
* **Smoothness.** The datum is `ε`-smooth at `W` if `Σ_{v ∈ πL, v≠0} e^{−π|v|²_W} ≤ ε`. Then
  for *every* phase the normaliser satisfies `Z_a/N ∈ [1−ε, 1+ε]`, where
  `Z_a = N Σ_{k∈L/(L∩S)} e^{−π|πk|²}e(−k·a)`. The map `L/(L∩S) → πL` is injective.

**Theorem GLC.** Fix `0 < η ≤ 1`, `0 < ν ≤ 1`, `0 < ε ≤ min(ν/2, 1/3)`. Let `ν₀ = ν_{W,S,0}` with
`X ⊆ G` and `ν₀(X) ≥ ξ > 0`. Run the refinements of §17.2, each followed by Theorem Q at
threshold `T = T(n, ε, c)`. They stop after
`m ≤ 2 log(1/ξ)/(κ₀η²)` refinements, at a datum `(γ⁺, W⁺, S⁺, a⁺)` with the following
properties.
1. `γ⁺ = (γ, θ₁, …, θ_m)` and `W⁺ = W ⊕ I_m`: old block unchanged, births at width `1`.
2. `S⁺ ⊇ S ⊕ 0`, and the datum is `ε`-smooth at `W⁺`, at `W⁺/2` and at `c²W⁺`.
3. With `ν⁺ = ν_{W⁺,S⁺,a⁺}` and `μ' = 1_X ν⁺/ν⁺(X)` (a probability measure on `X`):
   `ν⁺(X) ≥ ξ(1 + κ₀η²)^m` and `{φ : |μ̂'(φ)| ≥ η} ⊆ {φ : |ν̂⁺(φ)| ≥ η/2}`.
4. Let `R² = (2/π) log(2(1+ε)/((1−ε)η))`, `c² = ν/(2πR²)`, and `B' = ν_{c²W⁺, S_B, 0}` with
   `S_B ⊇ S⁺` from Theorem Q at `c²W⁺`. Then every `φ` with `|μ̂'(φ)| ≥ η` has
   `ν̂_{B'}(φ) ≥ 1 − ν`.
   * Since `R² ≤ (2/π) log(4/η)` for `ε ≤ 1/3`, we get `c ≥ √(ν/(4 log(4/η)))`.

*Size (one-time).* By Theorem Q(iv), `Q(B') ≥ Q(ν₀) · c^{n+m} · T^{−r}`, where `r` is the number
of quotiented dimensions. The `c^{n+m}` is the constant shrink of every width. The `T^{−r}` and
the births are the one-time costs of §12.

### 17.2 Proof

**(a) Refinement step.**
* State: a datum `D_j` that is `ε`-smooth at `c²W_j` (hence at `W_j` and `W_j/2`; §19 E5).
  Write `ν_j = ν_{D_j}` normalised, `ξ_j = ν_j(X)` and `μ_j = 1_Xν_j/ξ_j`.
* If some `θ` has `|μ̂_j(θ)| ≥ η` and `|ν̂_j(θ)| < η/2`, define for each `s ∈ ℤ/N`:
  * `ψ_N(y) = Σ_m w_m e(my/N)`, with `w_m = e^{−πm²}`;
  * `Z(s) = Σ_x ν_j(x) ψ_N(θx − s)` and `U(s) = Σ_{x∈X} ν_j(x) ψ_N(θx − s)`.
* Then `ν_j(x)ψ_N(θx − s)/Z(s)` is the normalised measure of the datum `(γ‖θ, W_j ⊕ 1,
  S_j ⊕ 0, (a_j, s/N))`. This holds because `L' ∩ (S_j⊕0) = (L∩S_j)⊕0`.
* **Gain.** Put `f = U − ξ_jZ` and `c_j = ξ_j(μ_j − ν_j)`, which is real with `ĉ_j(0) = 0`.
  * Grouping `m` by residue mod `N` gives `f(s) = Σ_ζ e(−ζs/N) ĉ_j(ζθ) Ψ(ζ)`, where
    `Ψ(ζ) = Σ_{m≡ζ} w_m ≥ 0`. So `Σ_s f = 0`, i.e. `Σ U = ξ_j Σ Z`.
  * Parseval on `ℤ/N`: `Σ_s f(s)² = N Σ_ζ |ĉ_j(ζθ)|²Ψ(ζ)²`. Keeping only `ζ = ±1` gives
    `Σ_s f(s)² ≥ 2N w₁² ξ_j²(η/2)²`.
  * The other residues are the **wrap-around terms**, and they are `≥ 0`.
  * Also `0 ≤ U ≤ Z ≤ sup ψ ≤ θ₁` (Lean `sum_exp_neg_sq_int_le`) and `Σ Z = NΨ(0) ≤ Nθ₁`.
  * Lean `exists_phase_gain` with `s = κ₀η²` then gives a phase with (strictness from
    `Ψ(0) < θ₁`, §19 E3; the whole step is Lean `exists_phase_increment_zmod`)
    `U(s)/Z(s) ≥ ξ_j(1 + κ₀η²)`.
  * There is no factor `ξ`: since `U ≥ 0` we have `|U − ξZ| ≤ ξZ`, so the `L²` defect is
    bounded by `ξ·M·Σ|f|` rather than by `M·Σ|f|`.
* **No Kronecker step.** The phase `s/N` is a datum parameter, not a translate. A translate by
  `y` moves *all* phases at once, by `γy/N` and `θy/N`. Even when `θ` is a unit, matching the new
  phase while keeping the old ones fixed is the Kronecker problem. It is not needed.
  *(Corrected in §19, E1.)*

**(b) Quotient mixture lemma** (re-smoothing without losing density).
* Statement: for `S' ⊇ S` spanned by vectors of `L`, `ν_{W,S,a}` is a countable non-negative
  mixture `Σ_λ c_λ ν_{W,S',b_λ}` of phase-shifted measures with the same form.
* *Proof.* Split `|k|²_W = |π'k|² + |k_{S'}|²` (`W`-orthogonal) and sum over classes
  `k + (L∩S')`.
  * The fibre factor is `g(k) = Σ_{ℓ∈L∩S'/(L∩S)} e^{−π|(k+ℓ)_{S'}|²} e(−ℓ·a)`, summed in the
    `S`-quotient sense.
  * Poisson summation over `L∩S'` writes `g(k) = Σ_{λ} ĝ_λ e(k·b'_λ)`, with
    `ĝ_λ = covol⁻¹·e^{−π|λ+a'|²_{W^{-1}}} ≥ 0`. Here `a'` is the functional `ℓ ↦ ℓ·a`.
  * The phases `b_λ = a − b'_λ` satisfy `ℓ·b_λ ∈ ℤ` on `L∩S'`, because `⟨λ, ℓ⟩ ∈ ℤ`. ∎
* Since `ν(X)/ν(G)` of a mixture is an average of the component ratios, some component keeps
  `ν(X) ≥ ξ_j(1+κ₀η²)`. This is Lean `exists_ratio_ge_of_le` (§16), extended to countable sums
  by truncation.
* Theorem Q then supplies `S_{j+1}` with `ε`-smoothness at all three forms (thresholds
  `T`, `√2 T`, `T/c`). Old directions keep their form.

**(c) Termination.** The potential `ν_j(X) ≤ 1` grows by `1 + κ₀η²` per refinement. Lean
`exists_terminal_reachIn` and `iter_count_le` give a non-refinable state after
`m ≤ 2 log(1/ξ)/(κ₀η²)` refinements. That is claim 3.

**(d) Final radius** (claim 4).
* Fix `φ` with `|μ̂'(φ)| ≥ η`. Then `|ν̂⁺(φ)| ≥ η/2`.
* Write `F = π(k₀ + L)` for a lift `k₀` of `−φ`. Then
  `|ν̂⁺(φ)| ≤ (N/Z_a) Σ_{v∈F} e^{−π|v|²} ≤ (1−ε)⁻¹ Σ_F e^{−π|v|²}`, so
  `Σ_F e^{−π|v|²} ≥ (1−ε)η/2`.
* The half weights satisfy `Σ_F e^{−π|v|²/2} ≤ θ_{πL}^{W/2}(0) ≤ 1+ε`. This uses the fibre bound
  (shifted ≤ unshifted, `sum_coset_selfCorr_le`) and smoothness at `W/2`.
* Lean `exists_short_of_mass` then gives `v ∈ F` with `π|v|² ≤ πR²`.
* For `B'`: `|π_B k|_{c²W⁺} ≤ c|v|`, and smoothness at `c²W⁺` gives
  `ν̂_{B'}(φ) ≥ e^{−πc²R²}/(1+ε)`.
* Lean `one_sub_le_exp_neg` gives `e^{−πc²R²} ≥ 1 − ν/2`, so
  `ν̂_{B'}(φ) ≥ (1 − ν/2)(1 − ε) ≥ 1 − ν`. ∎

**(e) Use inside Kelley–Meka.** `μ'` is a probability measure on `X`.
* If `X` consists of per-element almost periods (§17.4), so do the `k`-fold sums of `μ'`
  (`avg_period_le`).
* So `μ'^{(k)} ∗ F ≈ F`, and `|μ̂'|^k ≤ η^k` off the large spectrum, which lies inside the
  set where `ν̂_{B'} ≥ 1−ν`. This is the usual Chang conclusion, with `B'` in place of
  `Bohr(Λ, ρ/(d²L))`.
* The shrink of old widths per Kelley–Meka step is `c` (once). By Lean `prod_const_shrink_ge`
  the total over `K` steps is `≥ c^K`, a paid step with `C₀ = 0`, `λ₀ = c`.

### 17.3 Lean: `Erdos142Lean/CapSet/GaussianChangIter.lean` (9 results, axiom-clean)

| Result | Content |
|---|---|
| `ReachIn`, `exists_terminal_reachIn` | Iteration skeleton: potential `≤ 1` growing by `1+κ` per refinement reaches a non-refinable state in `m < n` steps once `(1+κ)^n ξ > 1`, with potential `≥ ξ(1+κ)^m`. |
| `iter_count_le` | `ξ(1+κ)^m ≤ 1` ⟹ `m log(1+κ) ≤ log(1/ξ)` and `m ≤ 2 log(1/ξ)/κ` (`κ ≤ 1`). |
| `exists_phase_gain` | Best phase: `0 ≤ U ≤ Z ≤ M`, `ΣU = ξΣZ`, `Σ(U−ξZ)² > 2ξ²MsΣZ` ⟹ some phase has `U > ξ(1+s)Z`. |
| `exists_short_of_mass` | Coset mass `≥ τ` with half-weight mass `≤ Θ` ⟹ a point with `q ≤ 2 log(Θ/τ)`. |
| `one_sub_le_exp_neg` | `c²R² ≤ ν` ⟹ `e^{−c²R²} ≥ 1 − ν`. |
| `IsPeriodSet`, `isPeriodSet_mono` | Per-element `(ε,p)`-almost periods in `L^p(w)`; closed under subsets. |
| `avg_period_le` | Any probability on per-element periods averages to an `(ε,p)` period (Jensen); covers `μ^{(k)}`. |
| `card_good_ge` | Markov: an averaged defect `Σ ν d ≤ δ` gives the per-element set `{d ≤ 2δ/ν₀}` mass `≥ Σν − ν₀/2`. |
| `prod_const_shrink_ge` | Shrink `≥ c` per step ⟹ total `≥ c^K`. |

Not formalised:
* Parseval on `ℤ/N` (17.2(a));
* the Poisson step of the mixture lemma;
* Theorem Q itself (§12, on paper).

### 17.4 The interface §17 needs from §16 (Lean-ready)

**Why per element, and why `k`-fold.**
* The output `μ'` is a reweighting of `ν₀` on `X` whose density `dν⁺/dν₀` has no useful bound.
  Each birth contributes a factor up to `θ₁/min Z ≤ 1.19`, and each quotient-mixture component
  can be more concentrated still (by up to `T^{r'}`). Averaged almost periodicity would need an
  `ε` that is smaller by that density, which is unaffordable. Per-element periods survive any
  reweighting. *(Corrected in §19, E2.)*
* With a non-uniform weight `w`, `‖g(·+t)‖_{L^p(w)} ≠ ‖g‖`, so telescoping `t₁+…+t_k` is not
  free. The `k`-fold sums must be periods themselves.
* An averaged statement (`Σ_t ν₀(t)·defect(t) ≤ δ`, e.g. §16's posterior pigeonhole
  `exists_shift_posterior_ge`) is enough, because Markov (`card_good_ge`) converts it at cost 2.

```lean
/-- Missing lemma 2 in the form consumed by §17 (statement only; to be supplied by §16). -/
structure PerElementSupply {G : Type*} [AddCommGroup G] [Fintype G]
    (w F ν : G → ℝ) (p k : ℕ) (ε ξ : ℝ) where
  X : Finset G
  per : ∀ t : Fin k → G, (∀ i, t i ∈ X) →
    ∑ x, w x * |F (x + ∑ i, t i) - F x| ^ p ≤ ε ^ p
  dense : ξ ≤ ∑ x ∈ X, ν x

/-- Required: for the Kelley–Meka data at a smooth datum `(W, S)` (with `w` the ambient,
`F = μ_{A₁} ∗ 1_{A₂}` relative to it, and `p, k = O(L)`), a supply exists with
`ν = ν_{c₁²W, S, 0}` for an absolute constant `c₁ > 0` and
`log(1/ξ) ≤ C · L^{a} · ε^{-2}`, where `C, a` are absolute and there is no `d`.
This is `AmbientPeriodsPerElement`; it is documentation only and not in the build. -/
```

The quantifiers of `AmbientPeriodsPerElement`:
* `∀` KM data `(A₁, A₂, W, S)` with `A ⊆` the ambient, `L = log(1/α)`;
* `∃ PerElementSupply w F ν_{c₁²W,S,0} p k ε ξ` with `log(1/ξ) ≤ C L^a ε^{−2}`.

With it, §17 gives the shrink `c·c₁` per step and
`m = O(η⁻² L^a ε^{−2})` births per step.

### 17.5 Numerics: `e27_gaussian_chang_iter.py` (`N = 10007`, `η = 0.3`, birth width 1)

The iteration as in 17.2(a), without the Theorem Q quotient. `max q` is
`max_{φ∈Δ_η(μ')} min_{fibre} π|k|²_W`. `bound` is `2 log(2Θ/((1−ε)η))` with the measured `Θ`
and `ε` (the realised off-zero relation mass).

| set | `ξ₀` | refinements | `ξ_fin` | min gain (bound `1+3.6·10⁻⁵`) | `|Δ_η|` | `max q` | `ε` |
|---|---|---|---|---|---|---|---|
| Bohr, 2 frequencies | 0.030 | 59 | 0.51 | 1.013 | 163 | 6.28 | 0.77 |
| Bohr in a Bohr ambient | 0.043 | 54 | 0.51 | 1.013 | 125 | 6.28 | 0.68 |
| random 5% | 0.051 | 0 | 0.051 | — | 1 | 0 | 0 |
| Bohr ∩ random half | 0.041 | 31 | 0.21 | 1.016 | 29 | 3.14 | 0.28 |
| interval of length 150 | 0.015 | 58 | 0.47 | 1.014 | 175 | 6.28 | 0.77 |
| two-sided tails | 0.060 | 50 | 0.52 | 1.014 | 99 | 6.28 | 0.60 |

* Every run terminates. Actual gains are far above the proved `κ₀η²`.
* The final large spectrum lies within `π|k|² ≤ 2π` (two unit coordinates) in every case, a
  constant radius.
* The measured `ε` is large (`0.28–0.77`): the chosen frequencies do carry short relations.
  So the Theorem Q quotient inside the loop (17.2(b)) is needed for the *proved* radius, not
  an artefact of the proof.

### 17.6 Obstacles and angles (13)

1. **Phase shifts via Kronecker near-translates.** Not needed. The phase is a datum
   parameter (17.2(a)), and the output only needs to be a measure on `X`.
2. **Phases discretised to `ℤ/N`.** Exact. Aliasing groups `m` by residue, and `Ψ(±1) ≥ w₁`.
3. **Wrap-around in the increment.** Non-negative terms of Parseval, so they only help.
4. **Wrap-around in the normaliser.** For every phase, `|Z_a/N − 1| ≤ ε` by smoothness
   (`theta_tail_le` / Theorem Q). Phases cannot create cancellation beyond `ε`.
5. **Loss of a factor `ξ` in `L^∞ → L¹`.** Avoided because `U ≥ 0` (`exists_phase_gain`); the
   increment is `1 + κ₀η²` with no `ξ`.
6. **Re-smoothing after each birth.** Theorem Q's quotient is not a translate. The mixture lemma
   (17.2(b)) writes the old measure as a positive mixture of quotient measures, so some
   component keeps the density.
7. **Does quotienting shrink old widths?** No. The form on `S^⊥` is unchanged. Theorem Q(i)
   gives the energy comparison, and the size cost `T^{−r}` is one-time.
8. **Final radius from `|ν̂⁺| ≥ η/2`.** Halving trick plus the fibre bound
   (`exists_short_of_mass`), giving `R² = O(log 1/η)`.
9. **Smoothness at `c²W⁺`.** Theorem Q at threshold `T/c`. This is a one-time `log(1/c)` per
   frequency, inside §12's budget.
10. **The output is a measure, not a subset.** Per-element periods make this harmless
    (`avg_period_le`). A subset version would also work: `X' = {x : ν⁺(x) ≥ …}` loses only a
    constant by Markov. It is not needed.
11. **Averaged versus per-element periods.** Markov conversion (`card_good_ge`) costs a factor
    2 in `ε` and `1/2` in mass.
12. **Number of births.** `O(η⁻²L(ξ))` per KM step, which is `O(L^{a}ε^{−2})` with §17.4.
    Over `≍ u` steps the total is `D = O(u^{1+a})`. §12's bookkeeping needs `D log u = o(u⁶)`,
    i.e. `a < 5`.
13. **`d`-dependence.** None: `d` never enters the counting, the gain or the radius. It enters
    only through `T = T(n, ε, c)` in the one-time size cost `T^{−r}` (Theorem Q), as in §12.

### 17.7 Status

* **Proved (Lean, axiom-clean, 9 results):**
  * the termination skeleton and step count;
  * the best-phase increment without loss in `ξ`;
  * the final-radius lemma;
  * the per-element interface, with closure under subsets, averaging and Markov;
  * constant-shrink bookkeeping.
* **Rigorous on paper:** Theorem GLC on `ℤ/N` (17.1–17.2), given Theorem Q (§12.2). The only
  new analytic input is the quotient mixture lemma, a Poisson computation.
* **Remaining gap.** Missing lemma 2 in the form `AmbientPeriodsPerElement` (§17.4): per-element
  `k`-fold almost periods in `L^p(w)`, dense in the ambient at a constant shrink `c₁`, with
  `log(1/ξ) ≤ C L^a ε^{−2}` (`a < 5`) and no `d`.
  * §16 reports that translation-based constructions give shrink `d^{−1/4}` instead of `c₁`.
  * With the interface, §17 plus §12 gives a step with `C₀ = 0`, `λ₀ = c·c₁`, which by §12
    removes the `log log`.

## 18. Round 22: covariant almost periodicity at the level of measures (2026-12-01)

*Owner: general-set track (second worker). Lean: `Erdos142Lean/CapSet/CovariantPeriods.lean`.
Numerics: `docs/experiments/e29_covariant_pieces.py`. §17 belongs to another worker; only its
interface (§17.4) is checked here.*

**Question.** §16 gap (a): a covariant (Mehler-type) almost-periodicity lemma on `ℤ/N` at
constant width with `poly(L)` new frequencies. Suggested route: move the Mehler operator from
points to measures, using `ν_ρ = ν_{sρ} ∗ ν_{xρ}` (`s² + x² = 1`), so that no contraction of `ℤ/N`
is needed.

**Short answer.**
* **The measure-level reduction is exact and contraction-free** (Lean).
  * Couple the ambient with itself by a *shared centre* `t ~ ν_{xρ}` and independent offsets
    `a, a' ~ ν_{sρ}`. For Gaussians this is the Mehler coupling with correlation `x²`.
  * The ambient pairing then splits as between-piece plus within-piece covariance.
  * If the within-piece covariance of `(1_A/α, ψ)` is at most `ε` of the baseline, `A` gains on a
    single piece `t + ν_{sρ}`. That is a constant shrink `s`, so `C₀ = 0`.
* **It does avoid the radial drift.** Pieces resolve a radial (`|z|²`) structure up to the
  within-piece share `1 − x⁴`, and a linear one up to `s²`, with no `d` (e29 A). So radial
  structure needs only constant `s`, not `d^{−1/4}`.
* **It does not fix the counting, and Croot–Sisask does not supply it.**
  * The 3AP barrier is a parallelogram identity valid about *any* centre (Lean), so midpoint shells
    do not line up under re-centring (e29 C). The count must still be local (`|e| ≲ d^{1/4}ρ`).
  * Each piece is again a `d`-dimensional Gaussian, so the Hölder factor `exp(d/4p²)` is
    unchanged.
  * Sampling yields translation invariance, not within-piece constancy. The Mehler move commutes
    with `ψ = μ_{A₂} ∗ 1_F` only when `μ_{A₂}` is itself Mehler-stable.
* **The §17.4 interface, as a translation statement, fails on thin shells** (angle 8). I propose
  the measure-level interface `PieceSupply` instead; `exists_piece_increment` consumes it directly.

### 18.1 New Lean: `Erdos142Lean/CapSet/CovariantPeriods.lean` (7 results, axiom-clean)

| Result | Content |
|---|---|
| `sum_conv_mul_eq` | `Σ_z (τ∗σ)(z) f(z) = Σ_t τ(t) Σ_a σ(a) f(t+a)`: the ambient pairing is the average of piece pairings (no error term). |
| `piece_mean_mul_add_cov` | On a piece with `Σσ = 1`: `⟨φψ⟩_t = ⟨φ⟩_t⟨ψ⟩_t + Cov_t(φ,ψ)`. |
| `exists_piece_mean_ge` | `Σ τ mφ mψ ≥ c Σ τ mψ`, `mψ ≥ 0` ⟹ some `t` with `τ t > 0` has `mφ t ≥ c`. |
| `exists_piece_increment` | **Reduction.** An ambient gain `(1+2ε)M` against `ψ ≥ 0`, plus averaged within-piece covariance `≤ εM·baseline`, gives `⟨φ⟩_{t+σ} ≥ (1+ε)M` on one piece. |
| `PieceSupply`, `PieceSupply.exists_increment` | The covariance hypothesis as an interface structure, and its consumer. |
| `mehler_exponent_symm` | `s²+x² = 1` ⟹ `x²‖v‖² + ‖v'−sv‖² = ‖v‖² + ‖v'‖² − 2s⟨v,v'⟩`, symmetric: the discrete Mehler kernel is reversible up to its theta normaliser. |
| `sq_sub_le_of_shell` | `x+z = 2y`, `‖x−c‖²,‖z−c‖² ≤ R+δ`, `‖y−c‖² ≥ R−δ` ⟹ `‖z−x‖² ≤ 8δ`, for every centre `c`. |

### 18.2 Numerics: `e29_covariant_pieces.py` (`ρ = 1`)

* **(A) Within-piece share** (MC | formula), pieces `t + N(0,s²I)`, `t ~ N(0,x²I)`:

  | `d` | radial, `x=0.5` | `x=0.8` | `x=0.95` | linear, `x=0.5` | `x=0.8` | `x=0.95` |
  |---|---|---|---|---|---|---|
  | `10²` | 0.93 \| 0.94 | 0.54 \| 0.59 | 0.17 \| 0.19 | 0.75 \| 0.75 | 0.34 \| 0.36 | 0.08 \| 0.10 |
  | `10³` | 0.93 \| 0.94 | 0.58 \| 0.59 | 0.18 \| 0.19 | 0.71 \| 0.75 | 0.39 \| 0.36 | 0.11 \| 0.10 |
  | `10⁴` | 0.93 \| 0.94 | 0.55 \| 0.59 | 0.17 \| 0.19 | 0.75 \| 0.75 | 0.37 \| 0.36 | 0.08 \| 0.10 |

  The radial formula is `1 − x⁴` and the linear one is `s²`. There is no `d`-dependence.
* **(B) Discrete Mehler on `hℤ`** (`s = 0.6`, `x = 0.8`). The worst detailed-balance error is
  `0.17, 1.3·10⁻⁵, 3·10⁻⁸` at `h/x = 1, 0.5, 0.25`; the floor `10⁻⁷` is truncation.
  Reversibility holds once the lattice is smooth at the noise width.
* **(C) Re-centring and counting.** The fraction of shared-centre triples `x, z ∈ t + ν_s` with
  all of `x, (x+z)/2, z` in the bulk window:

  | `d` | `x=0.5` | `x=0.8` | `x=0.95` |
  |---|---|---|---|
  | `10²` | 0.41 | 0.94 | 0.99 |
  | `10³` | 0.00 | 0.06 | 0.96 |
  | `10⁴` | 0.00 | 0.00 | 0.24 |

  The fraction survives only when `s ≲ d^{−1/4}`, as `sq_sub_le_of_shell` predicts.

### 18.3 Angles (12)

1. **Measure-level Mehler** (Lean, `exists_piece_increment`).
   * `⟨φ, K_{x²}ψ⟩_ν = E_t ⟨φ⟩_t⟨ψ⟩_t` with pieces `t + ν_{sρ}`, `t ~ ν_{xρ}`.
   * Gain on the ambient minus within-piece covariance is between-piece gain, and that gives an
     increment on a piece (`exists_translate_ge` in covariance form).
   * Pieces may carry §17's births: take `σ = B'`.
2. **Gaussian couplings** (exact).
   * Every self-coupling of `N(0,I)` with correlation `r` is a shared-centre coupling with
     `Var t = r`, so the measure-level form loses nothing against pointwise Mehler.
   * On Hermite level `k` the piece operator has eigenvalue `r^k`. So the within-piece share of a
     level-`k` component is `1 − r^k`: radial `k = 2` gives `1 − x⁴`, linear gives `s²`.
   * This is `d`-free (e29 A). Radial drift is avoided because a piece is never compared with its
     translate.
3. **Counting with re-centred pieces** (Lean `sq_sub_le_of_shell`, e29 C; negative).
   * The parallelogram law about any centre forces `|e|² ≤ 2δ ≍ ρ²√d` when all three points are
     ambient-typical.
   * §16's radial window set has no paid increment, and its 3APs live only there. A local count is
     unavoidable.
4. **Hölder per piece** (negative). The factor `exp(d/4p²)` is invariant under scale and centre, so
   applying Hölder piece by piece changes nothing. `k ≳ p ≳ √d` remains for any uniform-norm
   sampling.
5. **Croot–Sisask sampling versus within-piece constancy** (computation; negative).
   * `μ_{A₂} ∗ K1_F = K[(K*μ_{A₂}) ∗ 1_F]`: Mehler passes through the convolution only if
     `μ_{A₂}` is Mehler-stable.
   * Translation invariance at width `w` gives piece constancy only at width `w`, by the quadratic
     heat law `ε·(W/w)²` of §16.
6. **Ornstein–Uhlenbeck on the lattice quotient / Bohr set as a lattice image** (Lean
   `mehler_exponent_symm`, e29 B; positive).
   * Lift `ℤ/N` to `Λ̃ = φ(ℤ/N) + ℤ^d`, whose dual is the relation lattice.
   * `K(z,·) = D_{Λ̃, xW, s·v(z)}` mod `ℤ^d` (with `v` the short lift) is reversible for `ν_W`, up
     to the normaliser `Z(sv)/Z(0) ∈ [1−ε, 1+ε]`, given Theorem Q smoothness at `xW`.
   * Real phase centres are admissible ambients: theta measures with centres add under
     convolution, consistent with §17 angle 1. So §16's "no contraction on `ℤ/N`" objection goes.
     The analytic statement (angle 5) does not.
7. **Integer dilations near `√(1−x²)m`** (negative). Unit dilations expand phases. The Gaussian
   self-couplings realisable by group-linear maps with equal marginals are shared-centre couplings
   (angle 2), so this adds nothing.
8. **The §17.4 interface** (`AmbientPeriodsPerElement`; counterexample).
   * Take a thin shell (`A = S ∩ R`, radial width `≪ ρ`). Then `h = F/(ambient)` is radial at
     scale `ρ`.
   * A translate `t` of relative width `c₁` shifts `|z|²` by `c₁²ρ²d ± O(c₁ρ²√d)`, so
     `|h(z+t) − h(z)| = Θ(1)` unless `|t|² ≲ ρ²√d`.
   * Hence every per-element period set has `ν_{c₁}`-mass `≤ P(χ²_d ≤ C√d/c₁²) = e^{−Θ(d)}`.
     For raw `F`, §14 angle 5 already kills it at `A =` ambient.
   * Thin shells are paid (e24, angle 9), so the correct interface is a dichotomy. I propose
     `PieceSupply` on §17 pieces `σ = B'`, consumed by `PieceSupply.exists_increment`. It needs no
     per-element periods and no Chang on `X`.
9. **Dichotomy for radial structure** (computation). The between-piece share `x⁴` of a radial
   component turns into a piece increment at constant `s`. Thin shells give gain `≈ 0.7/c` at
   shrink `c`, i.e. `C₀ = 1`, even at `c = d^{−1/4}`.
10. **(b) Translate steps gaining `u^{Ω(1)}`** (partial).
    * At the local width `d^{−1/4}`, radial structure gains `≍ d^{1/4}`, which is paid by
      `paid_iff` with `C₀ = 1`.
    * Random-like sets count fine.
    * For non-radial structure at local scale, Kelley–Meka gains only a constant. *No mechanism
      found.*
11. **Posterior Croot–Sisask inside pieces** (negative). §16's pigeonhole run inside a piece gives
    posterior width `s·k^{−1/2}`, the same `k^{−1/2}`.
12. **`L²` / spectral route to `PieceSupply`** (negative quantitatively). Hermite-low plus `Λ`
    capture in `L²` controls the covariance, but at `poly(1/α)` frequencies (Roth-type). The
    `L^p`, `p ≍ L`, normalisation of Kelley–Meka is needed.

### 18.4 Status

* **Proved (Lean, axiom-clean):**
  * the shared-centre pairing identity and the measure-level Mehler reduction to a piece
    increment, packaged as `PieceSupply`;
  * discrete Mehler symmetry;
  * the parallelogram counting barrier about any centre.
* **Computation / numerics:**
  * within-piece shares `1 − x⁴` (radial) and `s²` (linear), `d`-free;
  * discrete Mehler reversibility under smoothness;
  * re-centring does not move the counting barrier;
  * the §17.4 translation interface fails on thin shells.
* **Remaining gap.** An `L^p` (`p ≍ L`) lemma supplying `PieceSupply`. Given Kelley–Meka spread
  for data from a *local* count (`A₂` at width `≲ d^{−1/4}`, forced by angle 3), it must show one
  of two things:
  * the within-piece covariance of `(1_{A₁}/α, μ_{A₂} ∗ 1_F)` on §17 pieces (constant shrink,
    `poly(L)` births) is `≤ ε·baseline`;
  * or there is a paid increment.

  The missing ingredient is an `L^p` tool whose output is Hermite-low capture (piece constancy)
  rather than translation invariance.

## 19. Round 23: audit of Theorem GLC (§17) and Theorem Q (§12), Fourier content (2026-12-01)

*Owner: general-set track (§15/§17 worker). Lean: `Erdos142Lean/CapSet/FourierIncrement.lean`.
Numerics: `docs/experiments/e28_glc_audit.py`. §18 (covariant almost periodicity) belongs to
another worker and is not touched.*

**Short answer.**
* The audit found **no mathematical error** in the main line of Theorem GLC or Theorem Q.
* It found **two wrong statements in §17**, both now corrected in place (E1, E2). Neither is
  used by the proof.
* It also found one unstated strictness step (E3) and one simplification (E5).
* Every check that could fail numerically passed, including an exact test of the quotient
  mixture lemma (relative error `1.4·10⁻¹⁴`).
* **Lean.** The per-step increment of §17.2(a) is now a theorem on `ZMod N`, *with* the
  aliasing terms (`exists_phase_increment_zmod`), via Parseval for a primitive character. The
  finite form of the mixture lemma and the phase-uniform normaliser bound are also in Lean.

### 19.1 Audit findings

| # | Where | Finding | Status |
|---|---|---|---|
| E1 | §17.2(a), "No Kronecker step" | Said that when `θ` is not a unit or `s ∉ θℤ/N`, no translate realises the phase. Wrong as worded: a translate by `y` shifts *every* phase (`γy/N`, `θy/N`), and for a unit `θ` the new phase alone *is* reachable. The correct point is that matching it while keeping the old phases fixed is the Kronecker problem, which the proof avoids. | **Error, fixed** (wording only; the proof never used a translate). |
| E2 | §17.4, first bullet | Said `dμ'/dν₀ ≤ θ₁^m`. Wrong. Each birth contributes up to `θ₁/min Z ≤ 1.19` (`ψ ≥ 1 − 2Σ_{m≥1}e^{−πm²} ≈ 0.914`), and quotient-mixture components may be more concentrated by up to `T^{r'}`, so there is no bound in terms of `m`. | **Error, fixed.** The conclusion (per-element periods needed) only gets stronger. |
| E3 | §17.2(a) | `exists_phase_gain` needs a *strict* inequality. It holds because `Ψ(0) = Σ_{m≡0 (N)} e^{−πm²} < θ₁` for `N ≥ 3` and `‖ĉ(θ)‖ ≥ ξη/2`. | Gap closed (stated; Lean takes it as the hypothesis `hκ`). |
| E4 | `κ₀` | `κ₀ = e^{−2π}/(4θ₁²) = 3.955·10⁻⁴` is correct. The proof gives the sharper `κ = w²‖ĉ‖²/(ξ² M Ψ(0))` (Lean form). In e28 A the realised gain is `≥ 4.0×` this bound over 4000 adversarial trials (`N = 3…12`, aliasing-heavy `ψ`). | Correct. |
| E5 | §17.1 item 2, §17.2(a) | Smoothness at `W`, `W/2` and `c²W` is redundant: `c² ≤ 1/(4 log 4) < 1/2`, and smoothness is monotone in the form, so `c²W` implies the other two. | Simplified. |
| E6 | `c` | `c² = ν/(2πR²)`, `R² = (2/π)log(2(1+ε)/((1−ε)η)) ≤ (2/π)log(4/η)` for `ε ≤ 1/3`, so `c ≥ √(ν/(4 log(4/η)))`. In e28 D the conclusion `ν̂_{B'} ≥ 1−ν` holds with margin `0.021` over 196 smooth random data. The constant is close to tight, not loose. | Correct. |
| E7 | "old widths unchanged" | Checked: `ν_j(x) ψ_N(θx − s)` expands to the datum `(γ‖θ, W_j ⊕ 1, S_j ⊕ 0, (a_j, s/N))`, because `L' ∩ (S_j⊕0) = (L∩S_j)⊕0`. Quotient steps keep the form on `S^⊥` (§12 (i)), and mixture components have the same `W`. The only shrink is the final `c`. | Correct. |
| E8 | aliasing signs | Grouping `m` by residue gives `Σ_s f² = N Σ_ζ Ψ(ζ)² ‖ĉ(ζθ)‖²`: every term is `≥ 0` (Lean `sum_norm_sq_charSum`). `Ψ(±1) ≥ e^{−π}` because all `w_m > 0`. | Correct (Lean). |
| E9 | mixture lemma | Poisson over `L∩S'` with the twist `e(−ℓ·a)` gives coefficients `ĝ(λ+α) ≥ 0`, and phases `b_λ` obeying the phase condition `ℓ·b_λ ∈ ℤ`. e28 B checks the identity `Θ_W(γx/N − a) = Σ_j ĝ(j+α) ν_{W,S',a−b'_j}(x)` exactly. | Correct. Max relative error `1.4·10⁻¹⁴` over 30 data; quotient measures `≥ −1.3·10⁻¹⁴·max`. |
| E10 | normalisers | `|Z_a/N − 1| ≤` off-origin theta mass for every phase (Lean `normaliser_sub_one_le_theta`). e28 C: violation `≤ 4.7·10⁻¹⁵` (rounding). | Correct (Lean). |
| E11 | hidden `d` | None in `κ₀`, `c`, `R`, the step count, the normaliser, or the theta values (`θ₁` is absolute). `d` enters only via Theorem Q's threshold. Packing gives `T² ≥ (n ln 5 + ln(4/ε))/π`, i.e. `T ≍ √(n + log 1/ν)`, which affects only the one-time size factor `T^{−r}` (at most one quotient per dimension in total, since `S` only grows). The lattice-free variant has `T² ≥ 2(Σᵢ log θ₁(aᵢ/2) + log 1/ε)`, which can be smaller. | Correct, as already stated in §17.6 #13. |
| E12 | births at width 1 | `ψ(t) = Σ e^{−πm²} e(mt) ∈ [0.914, 1.086]` is nearly flat, so a birth localises very little. That is why `κ₀` is small. The real localisation comes only in `B'` (width `c`). It is consistent, but the actual new-frequency width is `c`, not `1`. | Clarification. |
| E13 | Theorem Q (§12) | Rechecked: the packing count `(2j+3)^n`; the threshold `T² ≥ (n ln 5 + ln(4/ε))/π` (the `j = 1` term is `≤ ε/4`, `j ≥ 2` negligible); the fibre bound; (i) energy; (ii) capture `e^{−π|π'k|²}/(1+ε)`; (iii) persistence; the covolume bound by Gram–Schmidt norms `< T`. The convention matches §17 (`W = ρ²`; shrink ⟺ `W ↦ c²W`; the quotient is the `W|_S → 0` limit). | No error found. |
| E14 | measure, not subset, downstream | Kelley–Meka uses the Chang output only through Fourier: `‖(μ_{B'} − δ₀) ∗ μ'^{(k)} ∗ F‖_∞ ≤ Σ_φ |1 − ν̂_{B'}| |μ̂'|^k |F̂| ≤ (ν + η^k) Σ_φ |F̂|`, as in Bloom–Sisask. The 3AP count never sees `μ'`; only `B'` (centred) becomes the next ambient. `k`-fold sums of `μ'` are periods (`avg_period_le`, given §17.4). | No break. The `η^k Σ|F̂|` term needs `k ≳ L/log(1/η)`, which is standard and already inside §17.4's `k = O(L)`. |

**Not checked.** No numerical test was run of the full iteration *with* quotient steps (e27 runs
without them). The pieces were tested separately (e28 B, C, D).

### 19.2 Lean: `Erdos142Lean/CapSet/FourierIncrement.lean` (12 results, axiom-clean)

| Result | Content |
|---|---|
| `sum_char_mulShift`, `sum_char_mul` | Orthogonality for a primitive `ψ : AddChar R ℂ`: `Σ_y ψ(ζy) = |R|·[ζ = 0]`. |
| `sum_sub_shift` | `Σ_s g(a − s) = Σ_y g(y)`. |
| `sum_norm_sq_charSum` | **Parseval:** `Σ_s ‖Σ_ζ A(ζ)ψ(ζs)‖² = |R| Σ_ζ ‖A(ζ)‖²`. |
| `sum_norm_sq_charSum_ge` | Keeping `ζ = ±1`: the aliasing terms are non-negative. |
| `exists_phase_increment` | **§17.2(a) in full.** `g = Σ Ψ(ζ)ψ(ζ·) ≥ 0`, `Ψ ≥ 0`, `Ψ(±1) ≥ w`, `g ≤ M`, `ν` a probability with `ν(X) = ξ`, and `ξ²MκΨ(0) < w²‖Σ_x (1_X−ξ)ν(x) ψ(θx)‖²` ⟹ some phase `s` has `ξ(1+κ)Z(s) < U(s)`. |
| `one_ne_neg_one_zmod`, `exists_phase_increment_zmod` | The case `R = ZMod N` (`N ≥ 3`), `ψ = ZMod.stdAddChar`. |
| `sum_subgroup_char` | A character sums over a subgroup to `0` or `|H|`. |
| `twisted_periodization_pos` | **Finite mixture lemma:** if `f = Σ F(ζ)ψ(ζ·)` with `F ≥ 0`, then `y ↦ Σ_{ℓ∈H} f(y+ℓ)ψ(−aℓ)` has coefficients `≥ 0`. This is the finite analogue of §17.2(b): twisted periodization of a positive-definite function is positive-definite. |
| `normaliser_sub_one_le` | `‖Σ_{k∈S} e^{−q(k)}χ(k) − 1‖ ≤ Σ_{k≠0} e^{−q(k)}` for unimodular `χ`. |
| `normaliser_sub_one_le_theta` | The same bound, combined with `theta_tail_le`: the normaliser of a phase-shifted theta-Bohr measure is within `e^{−T²/2}∏(1 + 2rᵢ/(1−rᵢ))` of `1`, uniformly in the phases (the smoothing side of Theorem Q). |

Together with `GaussianChangIter.lean`, the following are now in Lean:
* the increment;
* termination;
* the mixture-ratio step (`exists_ratio_ge_of_le`, §16);
* the final-radius inequality;
* the normaliser.

**Still on paper:**
* the real-variable Poisson step (Gaussian Fourier transform on a lattice), for which
  `twisted_periodization_pos` is the finite analogue;
* the packing count in Theorem Q;
* the bookkeeping that ties the pieces into one statement about theta-Bohr data (those are
  defined on `ℤⁿ`-indexed infinite sums, which the repo does not formalise).

### 19.3 Status and remaining gap

* **Theorem GLC (§17) survives the audit.** E1 and E2 were wrong statements outside the proof
  and are corrected. E3 and E5 tighten the write-up.
* **Theorem Q (§12): no error found.**
* **Remaining gap** (unchanged): missing lemma 2 in the per-element form of §17.4. §18 belongs
  to the other worker.
* **Formalisation gap:** a Lean definition of phase-shifted theta-Bohr data, so that the
  finite pieces above can be assembled into Theorem GLC as one statement.

## 20. Round 24: route (b), paying the `d^{−1/4}` translate shrink (2026-12-01)

*Owner: this section's worker. Lean: `Erdos142Lean/CapSet/RouteB.lean`. Numerics:
`docs/experiments/e30_route_b.py`. §16 and §18 belong to the other worker; route (a)
(covariant/Mehler) is not repeated here.*

**Question.** §16 route (b): a translate-type step shrinks the width by `d^{−1/4}`. Is it paid,
either because each such step gains `u^{Ω(1)}` (a big jump), or because such steps occur only
`O(u/log u)` times (`prod_shrink_ge_sparse`)?

**Short answer.**
* **Radial obstructions are paid.** A radial-window step gains `g(x) ≈ 0.7/x` at shrink `x`, with
  no `d` dependence (e30 B). At `x = d^{−1/4}` this is `≈ 0.7 d^{1/4} = u^{Ω(1)}`.
* **Generic translate steps are not paid by any of the 10 angles below.** The `d^{−1/4}` is fixed
  by an `ℓ⁴` regularity budget (Lean scalar bounds), and by the 3AP shell bound (§18 Lean,
  `sq_sub_le_of_shell`). Both act before any spectral localisation.
* **Amortisation is exact but conditional** (Lean `card_late_le`). Costly steps are affordable if
  they happen only at density `≥ u^{−c}`, since there are `O(log u)` of those. The open statement
  is the dichotomy (D) below.

### 20.1 Lean (`RouteB.lean`, axiom-clean, `--wfail`)

| result | statement |
|---|---|
| `sub_log_one_add_le_sq` | `λ − log(1+λ) ≤ λ²` for `λ ≥ 0` |
| `sq_div_le_sub_log_one_add` | `λ²/(2(1+λ)) ≤ λ − log(1+λ)` for `λ ≥ 0` |
| `card_late_le` | growth `≥ 1+κ` per step, `α ≤ 1` ⇒ `#{j : α_j ≥ α*} ≤ log(1/α*)/log(1+κ) + 1` |

With `KL(N(0,W+Σ) ‖ N(0,W)) = ½ Σ(λᵢ − log(1+λᵢ))`, `λᵢ = sᵢ²`, the first two give
`KL ≍ Σ sᵢ⁴` for bounded `sᵢ`. Approximate invariance under a spread `(sᵢ)` holds iff
`Σ sᵢ⁴ = O(1)`.

### 20.2 Numerics (e30)

* **A.** `TV(N(0,I), N(0,(1+s²)I))` reaches `1/2` at `d^{1/4}s = 1.45, 1.40, 1.39, 1.38`
  (`d = 10², 10³, 10⁴, 10⁵`).
* **B.** Radial window (mass `α`), best moved-centre Gaussian at shrink `x`. `g(x) | g·x` at
  `x = 0.02, 0.05, 0.1, 0.2, 0.4` is the same for `d = 10²..10⁴`:
  * `α = 0.05`: `19.5|0.39, 12.5|0.63, 6.9|0.69, 3.5|0.71, 1.8|0.74`;
  * `α = 0.01`: `34.2|0.68, 14.1|0.70, 7.1|0.71, 3.6|0.71, 1.8|0.74`.
* **D.** Scale mixture `log t ~ N(0, 0.3²)`. `TV(ν ∗ N(0,s²), ν)` for `s = 0.05..0.5` is
  `0.010, 0.012, 0.032, 0.071, 0.19` for every `d`.
* **C.** The minimal per-step log-size loss under `Σ sᵢ⁴ ≤ 1` is `(d/4) log d`
  (`115, 1727, 23026` at `d = 10², 10³, 10⁴`).

### 20.3 Angles

1. **`ℓ⁴` budget.** By 20.1, approximate invariance needs `Σ sᵢ⁴ = O(1)`. The isotropic optimum
   is `sᵢ ≍ d^{−1/4}`, costing `(d/4) log d` per step (e30 A, C). The same exponent holds for any
   product-smooth ambient, since the correction is second order.
2. **3AP shell.** `‖x‖² − 2‖x+e‖² + ‖x+2e‖² = 2‖e‖²`, so a 3AP inside the shell `r₀ ± w` has
   `‖e‖² ≤ 2w` (§18 Lean, any centre). For the typical Gaussian shell this means per-coordinate
   `|eᵢ| ≲ d^{−1/4}ρ`. The barrier belongs to the ambient: equal-marginal Gaussian 3AP measures
   are degenerate.
3. **Radial structure is paid** (e30 B). `g·x → ≈ 0.71` with no `d` dependence. A radial
   obstruction met at shrink `d^{−1/4}` is a big jump.
4. **Scale mixtures** `ν = ∫ N(0, t²ρ²I) dπ(t)`. Convolving with `ν_{sρ}` maps `t ↦ √(t²+s²)`. The
   TV is `d`-free (e30 D), so the counting has radial room. But per-element translates move weight
   at `ℓ²` cost `d^{−1/2}`. Making it uniform costs either `τ(X)^{−1/p} = e^{Θ(kL/p)}` (weight
   averaging) or Hölder `e^{Θ(dτ/p)}`. The trade-off: Gaussian (Hölder `d/p²`, regularity
   `d^{−1/4}`); mixture of thickness `τ` (needs `p ≳ dτ`, births `∝ p`); box (Hölder 1, regularity
   `1/d`).
5. **GLC's spectral ball** (radius `O(√log 1/η)`). The `d^{−1/4}` arises from regularity and
   counting (angles 1, 2) before Chang is applied, so the ball does not shrink the `ℓ⁴` budget.
6. **Translates in `O(1)` cheap directions.** With zero spread elsewhere, the increment lives on
   fibres, and the silent directions must shrink to `0`. Not a step.
7. **Amortisation** (`card_late_le`). Costly steps are affordable when density `≥ u^{−c}`
   (`O(log u)` steps at `O(log u)` each). Nothing forces them to cluster there: generic data
   costs a translate step at every density.
8. **Pair structure (§11/§13).** It constrains the set, not the ambient regularity of angles 1–2.
9. **Counting only on `B′`.** The final measure inherits the product of all earlier shrinks, so
   the compounded loss is not avoided.
10. **"Behrend at every scale."** The obstruction left after angles 3 and 4 is isotropic structure
    at scale `d^{−1/4}ρ` with no radial component. Excluding it needs non-local input.

### 20.4 Status

* **Proved (Lean):** the two-sided scalar KL bounds behind the `ℓ⁴` law; the amortisation count.
* **Numerics:** the `d^{−1/4}` law with constant `≈ 1.38`; the `d`-free paid radial step
  (`g·x ≈ 0.71`); the `d`-free scale-mixture TV.
* **Remaining gap (route (b)).** Generic route (b) is blocked by the `ℓ⁴` budget together with
  per-element weight translation (`ℓ²`). What is open is the **big-jump dichotomy (D):** every
  translate step at density `≤ u^{−c}` is either a constant shrink or gains `d^{Ω(1)}`. The radial
  case satisfies (D). Isotropic small-scale structure is the case left open.

## 21. Round 25: an `L^p` source for `PieceSupply` on the `B′` copies (2026-12-01)

*Owner: this section's worker. Lean: `Erdos142Lean/CapSet/PieceSpectral.lean`. Numerics:
`docs/experiments/e31_piece_spectral.py`. Builds on §17 (GLC) and §18 (`PieceSupply`).*

**Question.** On the §17 copies `t + σ` (`σ` a Gaussian of constant relative width `s` on `B′`),
is the within-copy covariance of `(φ, ψ) = (1_{A₁}/α₁, μ_{A₂} ∗ 1_F)` at most `ε` times the baseline,
or else is there a paid increment?

**Short answer.**
* **Exact reduction (Lean).** With uniform centres, within-copy covariance `= ⟨φ, (δ − σ∗σ̃)ψ⟩`. On
  `ZMod N` this is `(1/N) Σ_ξ φ̂ ψ̂̄ (1 − |σ̂|²)`, the spectral mass where `σ̂` is not `≈ 1` (e31 A
  checks it to 10 digits). For `φ = ψ` it is `≥ 0`.
* **The `L²` route keeps a `poly(1/α)` frequency cost.** GLC bounds the off-ball coefficients by
  `η`. A sparse set keeps an `L²` mass `≈ 1/α` off any small spectral ball, so `η ≲ ε√α` is needed
  and GLC's count `O(η⁻² log 1/ξ)` becomes `poly(1/α)`.
* **`k`-fold powers remove that cost (Lean `sum_spectral_tail_le`).** If the pairing involves
  `(μ_X ∘ μ_X)^{∗k}` for a GLC-captured `X`, the off-ball part is `≤ η^{2k}·ℓ¹`. So `η` can be
  constant once `k ≳ log(1/α)/log(1/η)`, with `poly(L)` new frequencies (e31 B). The missing input is
  the `k`-fold stability of the pairing. Without Croot–Sisask this stability is exactly an `L^p`
  piece-constancy statement.
* **Interface.** The thin-shell obstruction (e31 C) has within-copy share `≥ 0.96` at constant `s`
  for every `d`, so `PieceSupply` fails there. The final interface is therefore the dichotomy
  `PieceOrPaid` (Lean): `PieceSupply`, or a step paid with `C₀ = 1`. Both branches are `C₀ = 1`
  paid (`PieceOrPaid.exists_paid`), and the shell lands in the second (e30 B, `g·x ≈ 0.7`).

### 21.1 Lean (`PieceSpectral.lean`, axiom-clean, `--wfail`)

| result | statement |
|---|---|
| `sum_piece_mean_eq` | `Σ_t Σ_a σ a f(t+a) = Σ_z f z` when `Σσ = 1` |
| `sum_piece_means_eq_kernel` | `Σ_t m_φ(t) m_ψ(t) = ⟨φ, Kψ⟩`, `K(w) = Σ_a σ a σ(a+w)` |
| `sum_within_cov_eq_kernel` | `Σ_t Cov_t(φ,ψ) = ⟨φ, ψ − Kψ⟩` |
| `sum_within_cov_self_nonneg` | `Σ_t Cov_t(φ,φ) ≥ 0` |
| `abs_sum_wmul_le`, `abs_sum_within_cov_le` | weighted Cauchy–Schwarz; `|Σ τ Cov| ≤ √(Σ τ Var φ) √(Σ τ Var ψ)` |
| `sum_spectral_tail_le` | `b ≤ η²` where `w > ν` ⇒ `Σ a bᵏ w ≤ ν Σ a bᵏ + η^{2k} Σ a` |
| `PieceOrPaid`, `PieceOrPaid.exists_paid` | dichotomy interface; both branches give `λ ≤ c·g` |

### 21.2 Numerics (e31)

* **A.** Real-space within-covariance `= −1.0346695033 =` spectral formula (`N = 211`).
* **B.** `N = 20011`, Fejér piece of half-width 40, `X = A` random of density `α`, `g = 1_A ∘ 1_A`.
  Within share of `⟨(μ_X∘μ_X)^{∗k}, g⟩` for `k = 1, 2, 4, 8`:
  * `α = 0.2`: `1.7e−3, 1.0e−6, 8.8e−13, 4e−16`;
  * `α = 0.05`: `3.5e−2, 1.0e−4, 1.9e−9, 4e−16`;
  * `α = 0.01`: `0.44, 1.1e−2, 4.3e−6, 4.1e−12`.

  The `k = 1` share grows as `α` falls; each extra power multiplies it by about `η²`. (`X` random
  makes the stability trivial here; the test is only of the spectral tail.)
* **C.** Thin shell of mass `α`, Mehler pieces `s² + x² = 1`. Within share of `Var φ` for
  `s = 0.1, 0.3, 0.5` is `0.80, 0.96, 0.99` (`α = 0.05`) and `0.96, 0.99, 1.00` (`α = 0.01`). The
  values are identical for `d = 10², 10³, 10⁴`.

### 21.3 Angles

1. **GLC on the KM output or on the DRC sets.** Off-ball `≤ η‖φ‖₂‖ψ‖₂/(baseline) ≈ η/√(α₁ f)`.
   This needs `η ≲ ε√(α₁ f)`. On the DRC sets (`ξ = α^{O(p)}`) the count `O(η⁻² p L)` would be
   `poly(L)` at constant `η`, but `η` must be `α^{O(1)}`. **The `poly(1/α)` cost does not disappear**:
   it is the `η⁻²` factor, not the `log(1/ξ)` factor.
2. **Spectral positivity (Bloom–Sisask).** For `h = μ_A ∘ μ_A`, `‖h‖_p^p = ⟨h^{p−1}, h⟩` and both
   factors are positive definite. So within `≥ 0`, and between `≤ E_σ ‖h‖_{p−1}^{p−1}` with
   `E_σ = ⟨h, σ⟩ = max_t ⟨h, t+σ⟩`. Hence small within gives `E_σ ≥ (1−δ)‖h‖_p ≥ (1−δ)(1+ε)`, an
   energy increment, which gives a density increment on a translate of `σ′` (`σ = σ′∘σ̃′`), with
   `C₀ = 0` and uniform ambient. **Large within** needs the off-ball part of `\widehat{h^{p−1}}`.
   Its `ℓ¹` mass is `h(0)^{p−1} = α^{1−p}`. As a `(p−1)`-fold convolution of a ball-concentrated
   `ĥ`, its support spreads to radius `(p−1)R`, so copies of shrink `≍ 1/p` are needed. That costs
   `log(1/c) ≍ log L` per step, which is not paid.
3. **Martingale / Doob.** Mehler copies overlap, so there is no filtration. The dyadic chain
   `K_{r_j}` is an Ornstein–Uhlenbeck semigroup with dimension-free `L^p` square functions. These
   turn piece constancy into a gradient bound: Pisier-type `‖ψ − K_rψ‖_p ≲ √(1−r) ‖∇ψ‖_p`. The
   gradient of `μ_{A₂} ∗ 1_F` is set by the width of `A₂`'s ambient. Counting (§16, §18
   `sq_sub_le_of_shell`, §20 angle 2) fixes that width at `d^{−1/4}`, so this recovers the
   `d^{−1/4}` law and gives no constant shrink.
4. **Dichotomy by energy increment.** `abs_sum_within_cov_le` (Lean): within `≥ εM·base` forces
   `Σ τ Var_t φ ≥ ε²M²base²/Σ τ Var_t ψ`, so `φ` varies inside copies. At GLC termination every
   off-ball coefficient is `≤ η`, so this variance is spread over `≳ ε²/η²` frequencies (and over
   `≈ 1/α` frequencies for sparse sets). A one-frequency refinement gains only `η²`, so there is no
   `C₀ = 0` sub-copy increment from `L²` energy alone.
5. **Hypercontractivity inside copies.** It controls low Hermite levels (the between part).
   The within part is weight `1 − r^k` on level `k` (§18) and lives at high levels, where
   hypercontractivity gives nothing. Negative.
6. **`k`-fold powers** (Lean `sum_spectral_tail_le`, e31 B). With `a = ĝ ≥ 0`, `b = |μ̂_X|²`,
   `w = 1 − |σ̂|²`: within `≤ ν·total + η^{2k} g(0)`, so `k ≍ log(1/α)/log(1/η)` makes the error
   `≤ ε`. This reduces `PieceSupply` to **(S) `k`-fold stability:**
   `⟨(μ_X∘μ_X)^{∗k}, g⟩ ≥ (1−ε)⟨μ_X∘μ_X, g⟩`. (S) is a pairing statement, weaker than the §17.4
   per-element translation interface (no per-element weights, so no thin-shell `e^{−Θ(d)}` loss).
7. **Jensen lower bound for (S).** Spectrally, `⟨(μ_X∘μ_X)^{∗k}, g⟩ = Σ|μ̂_X|^{2k}ĝ` is
   decreasing in `k`, and Jensen gives only `T^k/g(0)^{k−1} ≈ α^{k−1}`. (S) therefore needs
   structure: it is equivalent to `L^p` almost periodicity of `g` along `X` (Croot–Sisask). That is
   the step whose ambient cost §16 measured.
8. **Iterated sifting (Raghavan; repo `IteratedSift`, `RadiusControl`).** This is why the repo's
   `L^∞` step does not carry `α` in the Chang radius: `kmR6 = 1/(1600M)` in Polylog6, versus
   `kmR7 ∝ 2^{−ℓ}` in Polylog7. So the §19 E14 term `ν Σ|F̂|` need not force `ν ≲ α`. Sifting makes
   the pairing flat (`⟨μ_X∘μ_X, g⟩ ≤ 4θ`) but not the spectrum: `ĝ` keeps off-ball mass
   `≈ g(0) = 1/α`. It does not rescue angle 1.
9. **`L^p` boundedness of the multiplier `1 − |σ̂|²`.** `‖(δ − σ∗σ̃)ψ‖_p ≤ 2‖ψ‖_p` but gives no
   smallness. Smallness of `‖ψ − Kψ‖_p` *is* piece constancy, so this is circular.
10. **Thin shells (e31 C).** The within share is `≥ 0.96` once `s ≳ 3α`, for every `d`. No
    `PieceSupply` holds at constant `s`. Moved centres gain `≈ 0.7/x` (e30 B), so this is paid with
    `C₀ = 1`. Hence the interface `PieceOrPaid`, whose two branches are both `C₀ = 1` paid
    (`PieceOrPaid.exists_paid`, needing `λ ≤ s`).
11. **Non-uniform centres.** For `τ ≠` uniform, within `= Σ_z (τ∗σ)(z)φψ − Σ_t τ m_φ m_ψ`, and the
    spectral form couples `τ̂` with `σ̂`. The GLC centres are themselves a Gaussian on `B′`, so
    `τ̂ ≈ 1` on the ball and the same tail bound applies up to the `ν` term.
12. **`ν` budget.** Angle 6 needs `ν ≤ ε` only (the `ν·total` term), so GLC's `c ≍ √(ν/log 1/η)`
    is a constant shrink. The `α`-dependence sits entirely in (S).

### 21.4 Status

* **Proved (Lean):**
  * the kernel and spectral form of the within-copy covariance, and its positivity;
  * weighted Cauchy–Schwarz for averaged covariances;
  * the `k`-fold spectral tail bound;
  * the `PieceOrPaid` dichotomy, both branches `C₀ = 1` paid.
* **Numerics:** the identity; the `η^{2k}` decay; `d`-free thin-shell failure of `PieceSupply`.
* **Remaining gap.** `PieceSupply` on the `B′` copies follows from GLC plus **(S)**. (S) has no proof
  here without translation almost periodicity, which brings back the §16/§20 `d^{−1/4}` cost. The
  `L²` route alone costs `poly(1/α)` frequencies (angle 1). Spectral positivity alone costs shrink
  `1/p` (angle 2).

## 22. Round 25: dichotomy (D) in the isotropic small-scale case (2026-12-01)

*Owner: this section's worker. Lean: `Erdos142Lean/CapSet/DichotomyD.lean`. Numerics:
`docs/experiments/e32_dichotomy_d.py`. §21 belongs to the other worker and is not touched.*

**Question.** §20 left the big-jump dichotomy (D) open for isotropic structure at scale
`d^{−1/4}ρ` with no radial part ("Behrend at every scale"). Do strong candidates violate (D)?
Can (D) be proved in that case?

**Short answer.**
* **No candidate violates (D)** (e32, `d = 64, 256, 1024`). Every 3AP-poor candidate has a radial
  part and admits both a constant-shrink step and a growing gain at shrink `d^{−1/4}`. Every
  candidate with no radial part is 3AP-normal at the local count (`r ≈ 1`), so no step is needed.
* **Mechanism.** By Cameron–Martin the mean second-difference bias of a potential under the local
  count equals a pairing with a radial kernel (22.3). On a finite group the bias is exactly `0`
  (Lean). A window at the mean of a CLT-type potential has `r ≥ 1` in the limit (Lean
  determinant bound). So for CLT-type sets, 3AP-poorness comes only from the radial part, which is
  paid.
* **Not proved in general.** For arbitrary zero-bias sets, (D) reduces to a fine-scale counting
  statement (Z) (22.5). This is a Roth-type statement at scale `σ`, and it may need an ingredient
  not used so far.

### 22.1 Lean (`DichotomyD.lean`, axiom-clean, `--wfail`)

| result | statement |
|---|---|
| `sum_second_diff_eq_zero` | finite abelian `G`: `∑ₓ (F x − 2F(x+e) + F(x+2e)) = 0` |
| `exists_second_diff_nonpos` | hence some second difference is `≤ 0` |
| `sum_mul_invariant_eq_avg` | `H`-invariant `R`: `∑ F R = ∑ (orbit average of F) R` |
| `corr_det_le_one` | `|c| ≤ 1` ⇒ `1 + 2abc − a² − b² − c² ≤ 1` |
| `exists_piece_mul_sub_ge` | weights `w`, mean `α`, variance `≥ V` ⇒ some `aᵢ(aᵢ − α) ≥ V` |
| `exists_piece_ge_add` | and if `0 ≤ a ≤ 1`, `V > 0`: some `aᵢ ≥ α + V` |
| `card_energy_ge_mul_le` | energies `≥ 0` with total `≤ B` ⇒ `#{E ≥ η}·η ≤ B` |

In normalised form `exists_piece_mul_sub_ge` reads `g(g − 1) ≥ V/α²` for the best piece gain
`g = aᵢ/α`.

### 22.2 Numerics (e32)

Ambient `N(0, I_d)`. Each candidate is a window `{|F − m| ≤ w s}` of a potential `F`, with
`α ≈ 0.1` unless noted.
* **Local 3AP ratio:** `r = P(x+e, x+2e ∈ A | x ∈ A)/α²` with `e ~ N(0, σ²I)`, `σ = d^{−1/4}`.
* **Pieces:** `N(t, X²I)` with `t ~ N(0, (1−X²)I)`, an exact mixture of the ambient. Lattice
  candidates also use lattice-point centres.
* **Energy and gain:** `V` is the noise-corrected variance of piece densities over `α²`. `g` is the
  top-5% piece density over `α`, minus the binomial-noise value, plus 1.

| candidate | `r` (d = 64 / 256 / 1024) | `V`, `g` at `X = 1/2` | `g` at `X = d^{−1/4}` |
|---|---|---|---|
| C1 radial shell `‖x‖²` | 0 / 0 / 0 | 0.20, 1.40–1.44 | 1.89 / 2.66 / 3.62 |
| C3 C1 ∩ cubic shells (sphere of spheres) | 0 / 0 / 0 | 0.17, 1.36–1.43 | 1.89 / 2.48 / 3.31 |
| C8 four block shells (`α ≈ 0.02`) | 0 / 0 / 0 | 0.84–1.01, 2.76–3.37 | 6.46 / 9.32 / 17.8 |
| C7 zero-radial quartic | 1.6 / 4.3 / 10.3 | 0.07–0.15, 1.25–1.70 | 1.94 / 2.18 / 2.81 |
| C2a cubic lattice shells, `h = 1` | 0.96 / 0.90 / 1.33 | 0.00, 1.00–1.09 | 1.00 / 0.99 / 1.11 |
| C2b cubic shells, `h = d^{−1/4}` | 0.94 / 0.93 / 1.02 | 0.00, 0.97–1.17 | 1.00 / 1.03 / 1.08 |
| C4 rotated 8-dim Behrend blocks | 0.99 / 0.91 / 1.22 | 0.00, 0.95–1.03 | 0.98 / 1.03 / 1.09 |
| C5a `D_d` lattice shells, `h = 1` | 0.94 / 1.14 / 1.44 | 0.00, 0.94–1.02 | 0.99 / 1.00 / 1.11 |
| C5b `D_d` shells, `h = d^{−1/4}` | 0.98 / 1.06 / 1.01 | 0.00, 0.99–1.04 | 1.00 / 1.01 / 0.97 |
| C6 cubic, `h = 1, 1/3, 1/9` | 1.02 / 1.01 / 1.01 | 0.00, 0.97–1.03 | 1.02 / 1.02 / 1.03 |

* **Thin windows** (`α ≈ 0.01`, 34–53 hits each). `r` lies in `0.85–1.42` for C2a, C2b, C4, C5a,
  C5b and C6 at every `d`. None is 3AP-poor.
* **Bias** (mean / spread of the second difference, in window units, `d = 256 / 1024`):
  * C1: `11.3 / 1.0` and `11.4 / 0.5`;
  * all others: `|mean| ≤ 0.32`, spread `1.3–20` (thin C2a: `|mean| ≤ 0.86`, spread `117–157`).
* **Kernel check:** `E[‖x‖² K_σ] = 2dσ²` to 6 digits (`d = 16, 64, 256`).
* **Disjoint local shells** (spheres that avoid lattice kinks) lie in disjoint balls. Their density
  is at most a packing density, `2^{−0.599d}` (Kabatiansky–Levenshtein): `2^{−38}` at `d = 64`,
  `2^{−613}` at `d = 1024`. This is out of Monte Carlo range.
* **Growth.** C1's gain at `X = d^{−1/4}` grows like `d^{0.24}`.
* **Density at the costly step.** Every 3AP-poor candidate already has a constant-shrink step
  (`V ≥ 0.17` at `X = 1/2`) at `α ≈ 0.02–0.1`, so no `d^{−1/4}` step is forced there.

**Verdict.** No (D)-violation was found. Caveats:
* the model is Gaussian, not theta-Bohr on `ℤ/N`;
* candidates are level sets of potentials;
* pieces are isotropic Gaussians (plus lattice centres);
* `d ≤ 1024`;
* the disjoint-shell regime is not sampled.

### 22.3 The radial bias identity

Let `x ~ γ = N(0, I_d)` and `e ~ N(0, σ²I)`. By Cameron–Martin,
`E F(x + je) = E[F(x) exp(j⟨x,e⟩ − j²‖e‖²/2)]`. Averaging over `e`:

`E_{x,e}[F(x) − 2F(x+e) + F(x+2e)] = E_γ[F(x) K_σ(‖x‖)]`, where

`K_σ(r) = 1 − 2(1+σ²)^{−d/2} e^{σ²r²/(2(1+σ²))} + (1+4σ²)^{−d/2} e^{2σ²r²/(1+4σ²)}`.

`K_σ` is radial, so the mean bias sees only `E[F | ‖x‖]`, the radial part of `F` (finite analogue:
`sum_mul_invariant_eq_avg`). On a finite abelian group the bias vanishes identically
(`sum_second_diff_eq_zero`).

For a potential that is a sum of many weakly dependent terms, `(F(x), F(x+e), F(x+2e))` is close
to a Gaussian triple. With equal means (zero bias) and the window at the mean,
`r → det(C)^{−1/2} ≥ 1` by `corr_det_le_one`. A 3AP deficit then requires a mean shift, that is, a
radial part. The joint CLT is used, not proved.

### 22.4 Angles

1. **Radial bias identity** (22.3). The bias is a pairing with a radial kernel: this is the
   non-local input asked for in §20. Zero radial part gives zero bias. Checked numerically.
2. **Sphere of spheres with kinks** (C2a, C5a, C6). Periodic potentials have zero mean second
   difference (Lean). The kinks cancel `2‖e‖²` exactly, and the sets are 3AP-normal (`r ≈ 1`).
3. **Disjoint local shells.** Without kinks the density is at most `2^{−0.599d}`, so this case
   needs `d ≤ 1.67 log₂(1/α)`. There a `d^{−1/4}` shrink costs `(d/4) log d = O(L log L)`, the
   order of one standard step at rank `O(L)`. This is heuristic: it needs a Gaussian-weighted
   (spherical-code) version of the packing bound for radii `≲ d^{1/4}`.
4. **Local radiality about moved centres.** By linearity, local radial pieces add to the bias only
   through the origin-radial kernel `K_σ`. Where they are present (C3, C8) they are paid both ways.
5. **Energy increment** (`exists_piece_mul_sub_ge`). `g(g − 1) ≥ V/α²`. The 3AP-poor candidates
   have constant-shrink energy `0.17–1.0`; the others have `0`.
6. **Multi-scale energy** (`card_energy_ge_mul_le`). Martingale energies across scales sum to
   `≤ 1/α`, so few scales carry energy `≥ η`. C6 (three scales) carries none and is 3AP-normal.
7. **High-`|θ|` spectrum and GLC refit.** Isotropic lattice structure spreads over `d` directions
   with `η ≍ d^{−1/2}`, so GLC would need `≍ d` births per constant gain. Not needed, because these
   sets are 3AP-normal.
8. **Structure in `k` directions (Bourgain-style).** A set that is 3AP-poor through `k`
   coordinate-type conditions has `α ≤ α_B^k`. Narrowing those `k` directions is `k ≤ L/log(1/α_B)`
   births at constant shrink, which is cheap.
9. **Dilation decomposition.** The three local-count marginals are `N(0, I)`, `N(0, (1+σ²)I)` and
   `N(0, (1+4σ²)I)`: they differ only by a radial dilation. With a flat radial profile, what is
   left is an invariant counting problem at scale `σ`, which is statement (Z) below.
10. **Hypercontractivity / noise stability.** These give pair bounds at correlation
    `1 − O(d^{−1/2})` but no triple or midpoint bound. A Borell-type midpoint inequality would
    imply Roth at scale `σ`. Blocked.
11. **Second-order (CLT) fluctuations** (`corr_det_le_one`). Zero-bias CLT-type sets have
    `r ≥ 1 − o(1)`, which matches all non-radial rows above.
12. **Thin windows** (`α ≈ 0.01`). Thinning does not create 3AP-poorness without bias: the spread of
    the second difference grows like `1/w`.

### 22.5 Status

* **Proved (Lean):**
  * zero mean second difference on finite groups;
  * the invariant-weight averaging identity;
  * the correlation-determinant bound;
  * energy ⇒ increment, in two forms;
  * multi-scale energy counting.
* **Paper:**
  * the radial bias identity (22.3), checked numerically;
  * the CLT-case reduction (conditional on a joint CLT).
* **Numerics:** 10 candidates plus thin windows, `d ≤ 1024`. No (D)-violation.
* **Remaining gap.** (D) for arbitrary zero-bias sets is equivalent to the following statement.
  **(Z):** if `E[1_A | ‖x‖] ≈ α` (flat radial profile), then either the local count at
  `σ = d^{−1/4}` is `≥ (1 − o(1))α³`, or a constant-shrink or `O(L)`-rank step gains
  `1 + Ω(1)`. (Z) holds for CLT-type sets. In general it is a Roth-type statement at the finer
  scale `σ`, and is not proved here. Proving it may need an ingredient beyond those of
  §15–§21, for example an induction on scales that feeds (Z) back into the main iteration.

## 23. Round 26: `k`-fold stability (S) from Kelley–Meka machinery (2026-12-01)

*Owner: this section's worker. Lean: `Erdos142Lean/CapSet/KFoldStability.lean`. Numerics:
`docs/experiments/e33_kfold_stability.py`. §22 (isotropic small-scale case) is the other worker's.*

**Question.** For `T_j = ⟨(μ_X∘μ_X)^{∗j}, g⟩`, does (S) `T_{k+1} ≥ (1−ε)T₁` hold with
`k ≳ log(1/α)/log(1/η)`, or else is there a paid increment, without translation almost
periodicity?

**Short answer.**
* **(S) is spectral invariance (Lean).** With `ĝ ≥ 0`, `T_j = Σ a bʲ` with `a = ĝ` and
  `b = |μ̂_X|² ∈ [0,1]`. Up to constants in `ε`, (S) holds iff the `b`-weighted spectral mass sits
  where `|μ̂_X|² ≥ 1 − O(ε/k)` (`sum_low_mul_le_drop`, `sum_high_mul_le_pow`).
* **Correction to §21 angle 6.** Taking `β = η²` in `sum_low_mul_le_drop`, (S) implies that the
  off-ball part of `T₁` is at most `≈ ε T₁`. That is the `k = 1` (`L²`) piece condition of §21
  angle 1. So (S) is **not weaker** than the `L²` route; it is stronger, since it also needs
  invariance at level `ε/k` on the ball. The `k`-fold device moves the difficulty into (S) and does
  not remove it.
* **Dichotomy (Lean `single_step_drop`).** By log-convexity, if (S) fails then
  `T₂ ≤ (1 − ε/k) T₁`. For `g = μ_{A₂}∘μ_{A₂}` this first-step drop is the within-`X` variance of
  `f = μ_{A₂} ∗ μ_X` (§21 `sum_within_cov_eq_kernel` with `φ = ψ = f`). That is an `L²` energy
  increment of relative size `ε/k`. Energy is bounded by `‖μ_{A₂}‖² = 1/α₂`, so the count is
  `poly(1/α)·k/ε`. **Not paid.**
* **Shrink law (e33 B).** For a Gaussian `X` of relative width `c`, `T_{k+1}/T₁` depends on `kc²`.
  So (S) at `k ≍ L/log(1/η)` costs `log(1/x) ≥ ½ log k` per step. That is the `log log` loss, unless
  `η = e^{−Θ(L/k)}`, which costs `η⁻² = e^{Θ(L/k)}` births.

### 23.1 Lean (`KFoldStability.lean`, axiom-clean, `--wfail`)

| result | statement |
|---|---|
| `sq_sum_wmul_le` | `(Σ w v)² ≤ (Σ w)(Σ w v²)`, `w ≥ 0` |
| `moment_sq_le` | `T_{j+1}² ≤ T_j T_{j+2}` for `T_j = Σ a bʲ`, `a, b ≥ 0` (log-convexity) |
| `ratio_chain` | positive log-convex `T`: `T_j T₁ ≤ T_{j+1} T₀` |
| `pow_ratio_le` | `T₀ T₁ᵏ ≤ T₀ᵏ T_k` |
| `single_step_drop` | `T_k ≤ (1−ε)T₀`, `ε ≤ 1`, `k > 0` ⇒ `T₁ ≤ (1 − ε/k)T₀` |
| `sum_low_mul_le_drop` | `0 ≤ b ≤ 1` ⇒ `(1−βᵏ) Σ_{b≤β} a b ≤ Σ a b − Σ a b^{k+1}` |
| `sum_high_mul_le_pow` | `(1−δ)ᵏ Σ_{b≥1−δ} a b ≤ Σ a b^{k+1}` |

(`single_step_drop` is applied to the shifted sequence `T_{j+1}`.)

### 23.2 Numerics (e33)

* **A.** Over 2000 random nonnegative spectra, `max(T_{j+1}² − T_jT_{j+2}) = −1e−31` and
  `max(T₁ − (1−ε/k)T₀) = 9e−16`. Both are `≤ 0` up to rounding.
* **B.** `A` an interval of length `αN` (`N = 40009`, `α = 0.05`), `g = μ_A∘μ_A`, `X` a Gaussian of
  width `c|A|`. `T_{k+1}/T₁` for `k = 1, 4, 16, 64`:
  * `c = 0.2`: `0.88, 0.68, 0.42, 0.22`;
  * `c = 0.1`: `0.95, 0.84, 0.63, 0.37`;
  * `c = 0.05`: `0.98, 0.93, 0.81, 0.60`;
  * `c = 0.025`: `0.99, 0.96, 0.91, 0.80`.

  At `kc² = 0.16` the ratio is `0.68, 0.63, 0.60` along the diagonal, so it depends on `kc²`.
* **C.** `A` random, `X = A` (flat spectrum off `0`, as for a GLC-captured set). `T_{k+1}/T₁` is
  constant in `k ≥ 1` and equals the `ξ = 0` share of `T₁`: `0.999, 0.981, 0.700` for
  `α = 0.2, 0.05, 0.01`. (S) fails exactly by the off-zero mass, which grows as `α` falls.

### 23.3 Angles

1. **Sifting / dependent random choice (KM spread).** The spread condition bounds the moments of
   the *values* of `μ_A∘μ_A`. It says nothing about the spectrum of `X = A_s`. The only general
   inequality relating the `T_j` is log-convexity. Lyapunov gives `T_{k+1} ≥ T₁ (T₁/T₀)^k` with
   `T₀ = g(0) ≈ 1/α`, which is useless. Sifted sets are again `α^{O(p)}`-dense with flat spectrum,
   as in e33 C, and (S) fails for them by the off-zero mass. **No.**
2. **Dichotomy via positivity.** With `ĝ ≥ 0` the `T_j` are log-convex (Lean), so a drop over `k`
   steps forces a first-step drop `≥ ε/k` (Lean). For `g = μ_{A₂}∘μ_{A₂}` the drop is the within-`X`
   variance of `μ_{A₂} ∗ μ_X`, an `L²` energy gain at a finer scale. Its size is `ε/k ≈ 1/L`. It
   converts to density gain `1 + O(1/L)` per step on a copy narrower by `k^{−1/2}`, so it is paid
   only if `C₀ ≳ k log k`. With constant shrink it costs `≈ L²` steps (an extra `u` in the
   exponent). **Not paid.**
3. **`X` = GLC output `μ′`.** `|μ̂′| ≤ η` off the ball, so (S) forces `Σ_off a b ≤ ε T₁/(1−η^{2k})`
   (Lean, `β = η²`): the `L²` condition of §21 angle 1. On the ball GLC gives only `|μ̂′| ≥ η`,
   whereas (S) needs `|μ̂′|² ≥ 1 − ε/k`. **(S) is stronger than the `k = 1` piece condition.**
4. **Log-convexity / Hölder in `j`.** Log-convexity is the whole constraint: any positive measure
   on `[0,1]` gives a moment sequence. It yields the single-step reduction but no lower bound,
   since the moments of `δ_{1−ε/k}`-type measures realise every admissible drop.
5. **Bohr- or Gaussian-smoothed `X`.** For `X = ν_c`, `1 − |ν̂_c|² ≈ c²|ξ|²`, so (S) needs
   `c ≲ √(ε/k)` relative to the `g`-spectrum (e33 B, collapse in `kc²`). **Trade-off:** taking
   `η = e^{−L/k}` in GLC costs births `η⁻² = e^{2L/k}` and shrink `½ log k`. No `k` makes both
   `O(1)` and `poly(L)`. `k ≍ L/log L` gives `poly(L)` births and `½ log L` shrink, the `log log`
   loss.
6. **Croot–Sisask inside the measure.** The sampling half (`m = O(p/ε²)` samples approximate
   `μ_{A₁} ∗ 1_F` in `L^p(μ_{A₂})`) is translation-free. It is what DRC already provides. The
   almost-period half pigeonholes good tuples under the diagonal action `a ↦ a + t`. A Mehler
   (shared-centre) coupling is not a group action on tuples, so that pigeonhole has no analogue.
   **No (S) from sampling alone.**
7. **Positivity in the actual pairing.** `⟨1_{A₁}/α, μ_{A₂} ∗ 1_F⟩ = Σ μ̂_{A₁} μ̂_{A₂}^* F̂^*` is
   not positive. Cauchy–Schwarz symmetrisation bounds it from above only. Positivity holds in the
   symmetric form `A₁ = A₂ = A_s` (DRC sets `A ∩ ⋂(A + sᵢ)`) with `g = h^q`, `h = μ_A∘μ_A`, since
   then `ĝ ≥ 0`. It fails for KM's indicator `g = 1_S` of the large-value set. So the
   log-convexity of angles 2–4 applies only after this Bloom–Sisask-type symmetrisation.
8. **Smoothing `g` instead of `X`.** `⟨μ_X∘μ_X, g ∗ σ^{∗m}⟩` has a small off-ball part for
   `m ≳ L/ν`, but stability now needs `g` smooth at the wider scale `s√m`. That is the wrong
   direction.
9. **Dyadic iteration** `k = 2^m`, asking `T_{2j} ≥ (1 − ε/m) T_j`. Log-convexity gives
   `T_{2j}/T_j ≥ (T₂/T₁)^j`, the same first-step condition. No gain.
10. **Paid increment from the annulus.** If (S) fails, Lean `sum_low_mul_le_drop` puts `b·a` mass
    `≳ ε T₁` where `1 − b ≥ ε/k`, i.e. at frequencies between radius `√(ε/k)·R` and `R`. Turning
    this into density gives `1 + O(ε/k)` at shrink `√(ε/k)`. That is the angle-2 accounting:
    paid only with `C₀ ≍ k log k`. **No.**
11. **High-spectrum branch.** If instead the mass sits at `1 − b ≤ ε/k`, Lean
    `sum_high_mul_le_pow` gives (S) and §21 angle 6 gives `PieceSupply`. The dichotomy is exact
    (both directions in Lean). The open case is the annulus of angle 10.
12. **`L²` obstruction (e33 C).** For a flat-spectrum `X`, (S) holds iff the off-zero part of `T₁`
    is `≤ ε T₁`. For random sparse `A` that part is `0.3 T₁` at `α = 0.01`, so this is the same
    `poly(1/α)` cost as §21 angle 1.

### 23.4 Status

* **Proved (Lean):**
  * log-convexity of spectral moments, and monotone ratios;
  * the single-step drop lemma;
  * the two-sided characterisation of (S) as spectral invariance at level `ε/k`.
* **Numerics:** log-convexity and drop checks; the `kc²` shrink law; the flat-spectrum failure of
  (S).
* **Correction:** (S) implies the `k = 1` (`L²`) piece condition and is strictly stronger, so §21's
  reduction "PieceSupply ⇐ GLC + (S)" holds but is not progress over the `L²` route.
* **Remaining gap.** The annulus case: `g`-spectral mass at relative radius between `√(ε/k)` and
  `1` of the GLC ball. KM's machinery gives there either an `L²` energy gain of size `ε/k` (not
  paid) or, through translation almost periods, the §16/§20 `d^{−1/4}` cost. A paid step needs an
  `L^p` (not `L²`) gain from annulus mass. No such step was found here.

## 24. Round 26: statement (Z) for radially flat sets (2026-12-01)

*Owner: this section's worker. Lean: `Erdos142Lean/CapSet/StatementZ.lean`. Numerics:
`docs/experiments/e34_statement_z.py`. §23 belongs to the other worker and is not touched.*

**Question.** (Z) from §22: if `A` is radially flat, then either the local count at
`σ = d^{−1/4}` is `≥ (1 − o(1))α³`, or a constant-shrink / low-rank step gains `1 + Ω(1)`. What
rank is allowed exactly? Do local Kelley–Meka, piece averaging, Cameron–Martin or copy-Fourier
arguments prove (Z)?

**Short answer.**
* **Allowed rank (exact, read off the Lean statements).**
  * `LogLogFreePaidStep` asks, per step, for:
    * `M ≤ 10¹⁶ u⁴` new frequencies, with `u = ℓ + 1` and `α ≥ 2^{−ℓ}`;
    * total rank `D = (2000u + 1)M`;
    * regularity `J ≤ 72002 D`;
    * gain `≥ 1 + 1/2000`;
    * radius `ρ′ ≥ λ₀ (α/α′)^{C₀} ρ`, with `λ₀` and `C₀` constant.
  * This gives `r₃(N) ≤ 12N exp(−c (log N)^{1/6})` (`rothNumberNat_le_of_logLogFreePaidStep`).
  * For `M ≤ 10¹⁶ u^a`, `km_card_lt_exp_of_paid_supply` gives exponent `1/(a + 2)`.
  * So `poly(L)` rank suffices for the paid criterion at every degree `a`. Degree `≤ 4` is needed
    for the `1/6` statement, and `≤ 6` to improve on `1/9`. `O(L)` rank (`a = 1`) is well inside.
* **Log-volume form.** The iteration only uses Bohr-set volume. A step may lose
  `O(D (1 + C₀ log g))` in log-volume (Lean `sum_loss_le_of_paid` is the bookkeeping):
  * isotropic `d^{−1/4}` on `D` directions loses `(D/4) log D`, over budget by `(log D)/4`;
  * the same shrink on `k` directions loses `(k/4) log k`, affordable iff `k log k = O(D)`.

  Using anisotropic shrinks needs theta-Bohr widths (§17) in the iteration. The Lean KM iteration
  has a single radius.
* **(Z) is not proved.**
  * Piece averaging gives an exact dichotomy at constant shrink (Lean): **dilation mismatch**
    (radial structure about a piece centre, paid) **or a deficit inside a piece**.
  * Iterating this into pieces is cost-neutral: it re-creates exactly the `d^{−1/4}` loss.
  * Radial flatness alone does not give the count. A rank-1 Salem–Spencer set is radially flat
    and 3AP-poor, and is handled by a rank-1 step (e34 B).

### 24.1 Lean (`StatementZ.lean`, axiom-clean, `--wfail`)

| result | statement |
|---|---|
| `sum_cube_ge_add_var` | `∑ w a³ ≥ α³ + 2α ∑ w (a − α)²` (probability `w`, `a ≥ 0`) |
| `exists_piece_local_deficit` | `∑ w T < (1 − ε)α³` ⇒ some `Tᵢ < (1 − ε) aᵢ³` |
| `exists_piece_local_deficit3` | `b,c ≥ (1−δ)a`, `∑wT < (1−ε)(1−δ)²α³` ⇒ some `Tᵢ < (1−ε)aᵢbᵢcᵢ` |
| `sum_loss_le_of_paid` | `ℓᵢ ≤ D(c + C₀ log gᵢ)` ⇒ `∑ ℓᵢ ≤ D(cK + C₀ ∑ log gᵢ)` |

### 24.2 Exact piece mixture

Write `x = t + Xz` with `t ~ N(0, (1 − X²)I)` and `z ~ N(0, I)`. The local count
`T = E 1_A(x)1_A(x+e)1_A(x+2e)` is exactly `E_t T_t`, where `T_t` is the count with `x ~ N(t, X²I)`
(total expectation, no error term).

Inside a piece the three points have laws `N(t, X²)`, `N(t, X² + σ²)` and `N(t, X² + 4σ²)`
(per coordinate). These are dilations about `t`, with `KL ≈ dσ⁴/(4X⁴) = 1/(4X⁴)`. So the normal
value of `T_t` is `a_t b_t c_t` (the three dilated densities), not `a_t³`.

### 24.3 Numerics (e34)

* **A** (radial shell, `d = 64`, `X = 1/2`): `T = E_t T_t = 4.2·10⁻⁴`.
  * The Jensen gap `E a³ − α³ − 2αV = 4.0·10⁻³ ≥ 0`.
  * `T/α³ = 0.014`, and `99%` of pieces have `T_t < a_t³/2`.
* **C** (`d = 256`, `X = 1/2`, `a³`-weighted relative mismatch):

  | candidate | mismatch `b` / `c` | `E abc/α³` | `T/α³` |
  |---|---|---|---|
  | radial shell | 0.39 / 0.98 | 0.04 | 0.00 |
  | lattice shells `h = d^{−1/4}` | 0.05 / 0.05 | 1.01 | 1.01 |

  The radial deficit is entirely dilation mismatch; the radially flat set has neither.
* **B** (rank-1 Salem–Spencer set). `A = {x₁ ∈ B}`, where `B` is a union of intervals of width
  `0.45u` at `−4 + u n`, `n < 3²²` with base-3 digits in `{0, 1}` (3AP-free).
  * Every 3AP of `A` lies in one interval. The count is computed in closed form.
  * At `d = 256 / 4096`: `β = 7.3·10⁻⁵`, `T/β³ = 0.017 / 0.034` (3AP-poor), radial
    correlation `≤ 2.3·10⁻⁴` (flat).
  * A rank-1 window (narrowing `x₁` only) of width `y = 0.5, 0.1, 0.0025` gains
    `3.3, 4.4, 20.6`. The log-volume cost is `log(1/y)`, against `d log(1/y)` for an isotropic
    shrink.
  * Much of the gain at `y = 0.5` comes from large-scale inhomogeneity of `B`.

### 24.4 Angles

1. **Local Kelley–Meka in a `σ`-copy.**
   * The copy already shrinks every old width by `σ`, and KM inside it adds its own `u^{−38}`. So
     the composite shrink on old widths is `σ u^{−38}`, not constant.
   * It would lift to a global step only if the copy-local increments were phase-coherent
     (common new frequencies and phases on a positive fraction of copies). Then the union is a
     Bohr set with old widths kept.
   * Generic phases vary with `t`, and pigeonholing over them loses the phase count.
   * `exists_piece_ge_add` needs global piece variance, which incoherent local increments do not
     create (C2b-type sets: `V = 0`). **Blocked**, except in the coherent case.
2. **Averaging the deficit over copies** (Lean). The proposed direction is reversed:
   * variance across pieces *raises* the normal value (`sum_cube_ge_add_var`);
   * so a deficit is never explained by energy. Either dilation mismatch occurs
     (`b < (1 − δ)a` or `c < (1 − δ)a` in some piece), or a piece has a local deficit
     (`exists_piece_local_deficit3`);
   * radial flatness removes only the global mismatch, not mismatch about piece centres.
3. **Mismatch is paid** (paper, numerics C). Mismatch in piece `t` means radial structure about
   `t` of relative size `δ`. The moved-centre radial step (§20 angle 3, e30 B, `d`-free) gains
   `1 + Ω(δ)` at constant shrink `X·x`.
   * Caveat: a mismatch piece needs density `≳ α` for this to be a global increment, which the
     `a³` weighting supplies only on average.
4. **Recursion is cost-neutral.**
   * In the other branch the deficit sits in a piece, where the relative count scale is `σ/X`.
   * Recursing `k` times costs `k D log(1/X)` and stops when `σ/X^k ≍ 1`, i.e. after
     `k* = log(1/σ)/log(1/X)` levels.
   * The total is `(D/4) log d`: exactly the §20 `d^{−1/4}` loss. Recursion moves the cost; it
     does not remove it.
5. **Cameron–Martin beyond CLT.** The identity of §22.3 is exact for every `A`, but only for
   linear functionals (the bias). The count is trilinear: its second-order part sees gradients
   and perimeter, not just the radial profile. Radial flatness does not control it, by the rank-1
   example (B).
6. **Rank-1 / low-rank structure.** `A = {Pₖx ∈ B}` is radially flat, and 3AP-poor when `B` is.
   * The step narrows only the `k` structured directions: log-volume `k log(1/y)`, in budget for
     `k log k = O(D)`.
   * For `k = 1` it is just KM in dimension 1, where `d^{−1/4} = 1`.
   * So (Z) holds for structure of dimension `k ≲ D/log D`, given KM in dimension `k` and
     anisotropic widths.
7. **Roth in the copy via Fourier.**
   * A copy deficit gives a copy-relative Fourier coefficient `η ≳ α` (Meshulam-type), so the
     GLC gain is `1 + κ₀η² ≈ 1 + 4·10⁻⁴α²`. That is not `1 + Ω(1)`.
   * Constant gain needs Chang plus almost periodicity, which is the costly part.
   * Globally, the copy coefficients add with `t`-dependent phases (same coherence obstacle as
     angle 1).
8. **Exact allowed rank** (summary above). `M ≤ 10¹⁶u⁴`, `D ≈ 2·10³ u M`. The criterion is on
   radius; in log-volume form the loss per step is `O(D(1 + C₀ log g))`.
9. **Anisotropic budget.** Shrinking `k` directions by `k^{−1/4}` costs `(k/4) log k`. The
   obstruction to (Z) must therefore be genuinely `≳ D/log D`-dimensional. Lower-dimensional
   structure fits the budget, given theta-Bohr widths.
10. **Dilation-invariant normalisation.** Replace `α³` by the product of the three dilated
    densities. For radially flat `A` they agree globally (`α`), so (Z) is equivalent to a lower
    bound for `E_t T_t` against `E_t a_t b_t c_t`. By angles 2 and 4 this is (Z) at relative scale
    `σ/X` in each piece.
11. **Pitt / positive association.** For monotone sets in positively correlated Gaussians the
    triple count is `≥` the product, which handles half-space-like pieces. Spheres, slabs and
    Behrend-type sets are not monotone. **Partial.**
12. **Hypercontractivity at the bottom level** (`X ≍ σ`). The three laws have correlations
    `1/√2, 1/√5, 3/√10`. Pair bounds `E f(u)f(v) ≥ α²` hold (Hermite positivity), but there is no
    triple lower bound for non-monotone `f`. A triple bound of this kind would itself be a
    Roth-type statement. **Blocked.**

### 24.5 Status

* **Proved (Lean):**
  * variance raises the normal value;
  * deficit ⇒ local deficit, also with dilated marginals;
  * log-volume bookkeeping.
* **Determined:** the exact rank budget, `M ≤ 10¹⁶u⁴` per step for `1/6` and degree `≤ 6` to beat
  `1/9`, and its log-volume form.
* **Numerics:**
  * the exact mixture;
  * the radial deficit equals dilation mismatch;
  * radially flat lattice shells are 3AP-normal;
  * a radially flat 3AP-poor rank-1 set, handled by a rank-1 step.
* **Remaining gap.** (Z) reduces to the following.
  **(Z′):** a set with no dilation mismatch about any piece centre at any depth, and no
  structure of dimension `≲ D/log D`, has local count `≥ (1 − o(1))α³`.
  * Piece recursion re-creates the `d^{−1/4}` cost (angle 4).
  * Local KM and copy-Fourier fail on phase coherence (angles 1 and 7).
  * (Z′) is a high-dimensional Roth-type statement at scale `σ`. It is not proved here. A proof
    needs either a phase-coherence principle across copies, or a triple (midpoint) inequality for
    Gaussian-correlated non-monotone sets.

## 25. Round 27: the annulus case (O1) and anisotropic shrinks (2026-12-01)

*Owner: this section's worker. Lean: `Erdos142Lean/CapSet/AnnulusCost.lean`. Numerics:
`docs/experiments/e35_annulus_cost.py`. Notation of §21, §23 and `docs/LOGLOG.md` §0.4 (O1). Nothing
in R1–R29 of `LOGLOG.md` §0.3 is retried. Where an angle meets one of them, this is said.*

**Question.** (O1): if at least `εT₁` of the `a·b` mass sits where `1 − b ≥ ε/k`, is there a paid
step (`C₀ ≤ 1`, constant `λ₀`, `≤ 10¹⁶u⁴` new frequencies)? First check: §24 allows anisotropic
shrinks counted in log-volume. Does shrinking only the annulus directions make the step
affordable?

**Short answer.**
* **Anisotropic check: yes for coherent annulus mass, no for diffuse mass.**
  * The per-step log-volume budget is `O(D)` (§24). Moving annulus mass to the high branch needs
    a shrink to `√(ε/k)` in the directions carrying it, at cost `(r/2) log(k/ε)` for `r`
    directions.
  * **Coherent part:** mass on frequencies with `ĝ(ξ) ≥ θ ĝ(0)`. By Chang's lemma it spans
    `r ≲ θ⁻² log(‖g‖_∞/‖g‖₁) ≲ θ⁻² qL` directions. This is affordable when `r log(k/ε) ≲ D`, i.e.
    `θ ≳ θ* ≍ √(qL log(k/ε)/D)`, about `u^{−3/2}` for `q = O(L)` and `D ≍ 10¹⁹u⁵`.
    * After the shrink that part satisfies (S), and §21/§18 give the `C₀ = 0` piece gain.
    * This needs theta-Bohr widths (§17 uses a quadratic form `W`, so they are native there). The
      Lean KM iteration has a single radius.
  * **Diffuse part:** mass spread as a tight frame over the `d` directions. Every `S` with
    `⟪u, Su⟫ ≤ τ` on the frame has `tr S ≤ dτ`, so the cost is `≥ (d/2) log(1/τ)` (Lean). This is
    exactly R3 (AM–GM), now forced by the frame. Capturing a fraction `φ` needs `r ≥ φ(1 − δ)d`
    directions (Lean).
* **O1 is not closed.** It reduces to **(O1′), the diffuse annulus case**: `≥ (ε/2)T₁` of the
  annulus mass lies on frequencies with `ĝ < θ*ĝ(0)`, with effective dimension `≳ D/log(k/ε)`.
  No paid step was found there. It is the isotropic intermediate-scale regime of (O2)/(O3).

### 25.1 Lean (`AnnulusCost.lean`, axiom-clean, `--wfail`, in `scripts/AxiomCheck.lean`)

| result | statement |
|---|---|
| `sum_frame_quad_eq` | tight frame `∑ w u(i)u(i′) = c[i = i′]` ⇒ `∑ w ⟪u, Su⟫ = c·tr S` (any `S`) |
| `captured_weight_le` | `q ≥ 0`, `∑ w q = ρW` ⇒ weight with `q ≥ 1 − δ` is `≤ ρW/(1 − δ)` |
| `trace_le_of_frame` | frame, `∑ w = cd`, all `⟪u, Su⟫ ≤ τ` ⇒ `tr S ≤ dτ` |
| `sum_log_inv_diag_ge_of_frame` | and `Sᵢᵢ > 0` ⇒ `∑ log(1/Sᵢᵢ) ≥ d log(1/τ)` |
| `exists_shell_mass_ge` | `∑_{j<J} m_j ≥ M` ⇒ some `m_j ≥ M/J` |

With Hadamard's inequality (`det S ≤ ∏ Sᵢᵢ`, paper), the diagonal bound also bounds
`−log det S`, the log-volume cost.

### 25.2 Numerics (e35)

Least log-volume cost to move a fraction `φ` of annulus mass (at `c²|ξ|² = t = 1`,
`k/ε = 1000`) to the high branch, divided by the isotropic cost `(d/2) log(tk/ε)`:

| mass model | `φ = ½` (`d = 64 / 256 / 1024`) | `φ = 0.9` |
|---|---|---|
| rank-5 subspace (coherent) | 0.079 / 0.020 / 0.005 | 0.079 / 0.020 / 0.005 |
| axis frame (lattice shells) | 0.508 / 0.508 / 0.509 | 0.920 / 0.916 / 0.917 |
| isotropic | 1.015 / 1.015 / 1.015 | 1.015 / 1.015 / 1.015 |
| half rank-5, half isotropic | 0.086 / 0.020 / 0.005 | 1.015 / 1.015 / 1.015 |

The coherent cost is `≈ (5/d)`× isotropic. Frames cost `≈ φ`× isotropic (`captured_weight_le`).
A mixture costs the coherent price only while the diffuse part can be left behind.

### 25.3 Angles

1. **Anisotropic shrink (the check).** Coherent part: paid with `C₀ = 0` (via (S) and §21/§18),
   given theta-Bohr widths. Diffuse part: R3, as above.
2. **Partial capture.** Capturing only part of the mass needs proportionally many directions for
   a frame (`captured_weight_le`, e35). There is no cheap fractional capture.
3. **GLC refit at intermediate width.** A birth at frequency `ξ` gains at most
   `1 + a(ξ)(1 − b(ξ))`. Diffuse mass has `a < θ*ĝ(0)` per frequency, so births are useful only in
   groups, and a group of `r` births in independent directions is angle 1's shrink. Outer shells
   (`1 − b ≍ 1`) are captured by the constant shrink already in the step. Inner shells carry
   energy only `(1 − b)·mass`.
4. **Hölder lifting of the band-passed function.** `⟨g, μ_X∘μ_X⟩` restricted to the annulus is a
   band-pass `ν̂_a − ν̂_b`. With `ĝ ≥ 0` it is an `L²` energy difference between two scales (R24).
   Turning an `L^p` gain into a Bohr-set increment needs translation almost periods (R16, R29).
   Diffuse isotropic sets show no `L^∞`-type piece gain at any tested shrink (§22 e32: C2b, C5b,
   top-5% gain `≈ 1`). **No.**
5. **Dyadic pigeonhole on `1 − b`** (`exists_shell_mass_ge`, `J = log₂(k/ε)`). Some shell
   `t = 2^{−j}` carries `≥ εT₁/J`.
   * Isotropically: shrink `2^{−j/2}` (log-volume `(d/2) j log 2`) for energy `2^{−j}εT₁/J`. Paid
     only for `j = O(1)`.
   * The hoped-for "`O(1/t)·poly(L)` directions at scale `t`" holds for the coherent part, whose
     Chang dimension does not depend on `t`. It fails for diffuse mass: the axis frame puts
     shell mass on all `d` axes at every `t` (e35).
6. **Symmetrised `g = h^q`.** `q ↦ ⟨h^q, μ_X∘μ_X⟩` is log-convex: §23 `moment_sq_le` with `b = h`.
   Larger `q` sharpens `g` and moves spectral mass outward, the wrong direction. `q` is fixed by the
   spread. **No.**
7. **Chang threshold.** With `log(‖g‖_∞/‖g‖₁) ≤ q log(1/α)` (since `h ≤ 1/α`), the coherent
   dimension at threshold `θ` is `≲ θ⁻² qL`. The affordable threshold is `θ* ≍ √(qL log(k/ε)/D)`,
   so a larger rank budget `D` widens the coherent part. With `M ≤ 10¹⁶u⁴`, `θ* ≍ u^{−3/2}`
   (constants rough).
8. **Amortisation.** A diffuse-annulus step costs an extra `≈ (d/2) log(k/ε) ≤ (D/2) log L`. This
   is affordable if it happens `O(u/log L)` times (`sum_loss_le_of_paid`,
   `prod_shrink_ge_sparse`). After the capture the gain is the ordinary `1 + ε`, so there is
   nothing extra to amortise against. No potential bounding the number of such steps was found.
9. **Anisotropic pieces.** `PieceSupply`'s pieces must be narrowed in the same directions. That is
   included in the cost above (relative width `s` on top). No extra loss, and no saving.
10. **Mixed mass** (e35, last row). Coherent plus diffuse costs the coherent price while the
    diffuse part is below threshold. So (O1′) can take threshold `ε/2`, at the price of
    constants in (S).
11. **Relation to (O2)/(O3).** Diffuse annulus mass is isotropic structure at scales between
    `c√(ε/k)` and `c` relative to `B′`. That is the regime of (D) and (Z′). The diffuse
    lattice-shell sets of §22 are 3AP-normal with no piece gain. Whether they can trigger (O1′)
    inside a Kelley–Meka step is not decided here.
12. **Outer vs inner annulus.** With `1 − b ≥ t₀` (constant), the constant shrink of the step
    already captures the mass, so it is paid. The open part is `ε/k ≤ 1 − b ≪ 1`, where the
    energy is `(1 − b)·mass`.

### 25.4 Status

* **Proved (Lean):**
  * the frame identity;
  * partial-capture (Markov) bound;
  * the trace bound and the diagonal log-volume bound, from which R3 follows for frames;
  * the dyadic pigeonhole.
* **Paper:** the coherent annulus case is paid with `C₀ = 0` given theta-Bohr widths. The
  threshold is `θ* ≍ √(qL log(k/ε)/D)`.
* **Numerics (e35):** coherent mass costs `≈ r/d` of isotropic; frames cost `≈ φ`; isotropic
  costs `1`.
* **Remaining gap (O1′).** The diffuse annulus: `≥ (ε/2)T₁` of the `a·b` mass at
  `ε/k ≤ 1 − b ≪ 1` on frequencies with `ĝ < θ*ĝ(0)`, with effective dimension
  `≳ D/log(k/ε)`. A paid step there needs either:
  * an energy potential that bounds how often this case occurs (`O(u/log L)` times); or
  * a gain larger than the `L²` energy `(1 − b)·mass` from diffuse isotropic structure.

  Neither was found.

## 26. Round 27: Theorem GLC as one Lean statement, and the iteration with quotient steps (2026-12-01)

*Owner: this section's worker. Lean: `Erdos142Lean/CapSet/ThetaBohrGLC.lean`. Numerics:
`docs/experiments/e38_glc_quotient.py`. Statement and notation of §17.1; audit of §19. §25 (O1)
belongs to another worker.*

**Short answer.**
* **Lean.** Theorem GLC (§17.1, items 1–4) is now one statement, `glc_assembled`. It depends on
  the existing pieces (`exists_phase_increment_zmod`, `exists_terminal_reachIn`,
  `iter_count_le`, `exists_short_of_mass`, `exists_ratio_ge_of_le`) and on two named input
  structures. It uses no `sorry`, no axiom and no `native_decide`.
  * **Unconditional (proved):**
    * the one-dimensional theta-Bohr factor `g_w` on `ZMod N`;
    * its Fourier identity, positivity (via the one-dimensional Poisson formula
      `Complex.tsum_exp_neg_quadratic`) and bounds;
    * phase-shifted data with frequencies, per-frequency widths and phases, together with the
      birth identity;
    * the refinement step with `κ₀ = e^{−2π}/(4θ₁²)`;
    * the iteration, the step count, and spectral containment;
    * the mixture choice;
    * the final-radius arithmetic.
  * **Named hypotheses (structure fields, not axioms):**
    * Theorem Q's decomposition: each datum is a non-negative combination of smooth data
      (`GLCQuotient.decomp`, `comp_smooth`), or, in the simpler `GLCSystem` interface,
      `requot_smooth` and `ratio_requot`;
    * the lattice Poisson representation of a smooth datum (`GLCSpectral.poisson`, `half`,
      `capture`), i.e. §17.2(d)'s (P1)–(P3) for `S ≠ 0`.
* **Numerics (e38).** This is the full iteration *with* re-smoothing, the case §19 left
  untested. It was run on `N = 2003, 4001, 10007` with six set families (`η = 0.3`,
  `ε = 1/3`).
  * Every run terminates after 14–23 births.
  * Each birth gains at least `1.0138`, against the proved `1 + 3.6·10⁻⁵`.
  * The mixture identity holds to `≤ 1.6·10⁻¹²`, and the chosen component never lowers `ν(X)`.
  * Smoothness is restored after every step.
  * The large spectrum ends inside `q ≤ 2.15`, against the proved radius `≈ 4.2`.

### 26.1 Lean (`ThetaBohrGLC.lean`, axiom-clean, `--wfail`, 36 results in `scripts/AxiomCheck.lean`)

| result | statement |
|---|---|
| `summable_tbGw`, `one_le_tbTheta` | `m ↦ e^{−πwm²}` is summable over `ℤ`; `θ(w) ≥ 1` |
| `tbPsi_nonneg`, `exp_le_tbPsi_one`, `exp_le_tbPsi_neg_one`, `tbPsi_neg` | `Ψ_w(ζ) = Σ_{m≡ζ} e^{−πwm²} ≥ 0`; `Ψ_w(±1) ≥ e^{−πw}`; `Ψ_w(−ζ) = Ψ_w(ζ)` |
| `sum_tsum_residue`, `sum_tbPsi`, `tbPsi_zero_lt` | regrouping `ℤ` by residues; `Σ_ζ Ψ_w = θ(w)`; `Ψ_w(0) < θ(w)` (`N ≥ 2`) |
| `stdAddChar_intCast_mul`, `tbFacC_eq_tsum` | `g_w(y) = Σ_m e^{−πwm²} e(m·y.val/N)` |
| `summable_shifted_gauss`, `tbFacC_poisson` | Poisson: `g_w(y) = w^{−1/2} Σ_n e^{−π(n − y.val/N)²/w}` |
| `ofReal_tbFac`, `tbFac_fourier` | `g_w` is real; the Fourier identity in the form `exists_phase_increment_zmod` uses |
| `tbFac_pos`, `tbFac_le` | `0 < g_w ≤ θ(w)` |
| `ThetaData.wt_pos`, `sum_wt_pos`, `wt_birth` | weight `∏ᵢ g_{wᵢ}(γᵢx − aᵢ) > 0`; a birth multiplies it by `g₁(θx − s)` (old block unchanged, width `1`) |
| `glcKappa0_pos`, `glcKappa0_le_one`, `relRatio_le_one` | constants; `ν(X) ≤ 1` |
| `centred_sum_eq` | `Σ_x (1_X − ξ)ν(x)e(θx) = ξ(μ̂′(θ) − ν̂(θ))` |
| `glc_step` | §17.2(a): if `|μ̂′(θ)| ≥ η` and `|ν̂(θ)| < η/2`, a birth at `θ` with some phase has `ν(X)` larger by `1 + κ₀η²` |
| `GLCSystem.reachIn_smooth`, `step_gain`, `glc_iterate` | §17.1 items 1–3: `m ≤ 2 log(1/ξ)/(κ₀η²)`, `ν(X) ≥ ξ(1+κ₀η²)^m`, `Δ_η(μ′) ⊆ {|ν̂| ≥ η/2}`, smoothness kept |
| `glc_final_radius` | §17.2(d): from (P1)–(P3), `ε ≤ ν/2` and `c²·2 log(2(1+ε)/((1−ε)η)) ≤ ν/2`, `|ν̂(φ)| ≥ η/2 ⇒ Re ν̂_{B′}(φ) ≥ 1 − ν` |
| `glc_assembled` | **Theorem GLC, items 1–4**, conditional only on `GLCSystem` and `GLCSpectral` |
| `exists_relRatio_ge_of_mixture`, `GLCQuotient.exists_good_comp` | §17.2(b): some component of a non-negative mixture has `ν_j(X) ≥ ν(X)`; `GLCQuotient.toGLCSystem` discharges `ratio_requot` |

* **Definitions.**
  * `tbFac N w y` is `g_w`.
  * `ThetaData N` holds frequencies `γ`, widths `w > 0` and phases `a`. It is the `S = 0` datum
    with diagonal `W`; `ThetaData.toGLCSystem` fills every field except re-smoothing.
  * `nrmHat`, `relHat` and `relRatio` are `ν̂`, `μ̂′` and `ν(X)`.
* **What the hypotheses carry.**
  * *Theorem Q (§12) plus the quotient mixture.* For a general datum `(γ, W, S, a)`, Theorem Q
    returns `S′ ⊇ S` such that `ν_{W,S,a} = Σ_j p_j ν_{W,S′,a_j}` with `p_j ≥ 0` and smooth
    components. The identity is §19 E9, checked exactly in e28 B and again in e38. The packing
    count only fixes the threshold `T` and the one-time size factor `T^{−r}`, and GLC's
    conclusions do not use that factor. So the packing count is not among the inputs.
  * *Lattice Poisson representation.* For a smooth datum, (P1) `|ν̂(φ)| ≤ (1−ε)⁻¹ Σ_{F} e^{−π|v|²}`
    over `F = π(k₀ + L)`, (P2) smoothness at `W/2`, and (P3) capture by `B′`. Only the
    one-dimensional, `S = 0` case of the Poisson step is formalised (`tbFacC_poisson`). The
    `n`-dimensional quotient form with `S ≠ 0` would need Poisson summation over a lattice in
    `ℝⁿ/S`, which Mathlib does not provide in this form.
* **Not formalised:** the general datum `(γ, W, S, a)` with non-diagonal `W` and `S ≠ 0` as a
  concrete type, and the size bound of Theorem Q(iv).

### 26.2 Numerics: `e38_glc_quotient.py` (`η = 0.3`, `ε = 1/3`, births at width `1`)

**Datum.** The datum is `(γ, diag(w), S, a)`. Coordinates outside `J = supp S` factor as
one-dimensional thetas. The block on `J` is summed exactly over the classes `ℤ^J/(S∩ℤ^J)`
(Fincke–Pohst on the projected form; dropped terms are `≤ e^{−12π}`).

**Re-smoothing (greedy form of Theorem Q).** While `max(ε(W), ε(W/2)) > 1/3`, where
`ε = Z₀/N − 1`:
* take the shortest projected relation `ℓ`, found by LLL on `L`;
* replace the measure by the exact mixture
  `U_S = Σ_m σ⁻¹ e^{−π(m+α)²/σ²} U_{S+ℓ, a−(m+α)Wu/σ²}`, where `u = πℓ`, `σ = |u|` and
  `α = ℓ·a`;
* keep the component with the largest `ν(X)`.

**Columns.**
* "gain" is the minimum per-step ratio, after the birth / after re-smoothing; the bound is
  `1 + κ₀η² = 1 + 3.6·10⁻⁵`.
* `n − r` is the effective rank.
* "mix err" is the maximum relative error of the mixture identity.
* `max q` is `max_{φ∈Δ_η(μ′)} min_{fibre} π|πk|²`. The bound is `2 log(2Θ/((1−ε)η))`, with the
  measured `ε` and `Θ = 1 + ε(W/2)`.

| set (`N = 10007`) | `ξ₀` | births | `ξ_fin` | gain | quotients | `n − r` | `ε(W)`, `ε(W/2)` | mix err | `|Δ_η|` | `max q` / bound |
|---|---|---|---|---|---|---|---|---|---|---|
| Bohr, 2 frequencies | 0.030 | 20 | 0.75 | 1.020 / 1.051 | 17 | 3 | 0.019, 0.19 | 6·10⁻¹⁴ | 93 | 2.15 / 4.19 |
| Bohr in a Bohr ambient | 0.043 | 19 | 0.85 | 1.016 / 1.026 | 17 | 3 | 0.019, 0.19 | 1·10⁻¹³ | 81 | 1.89 / 4.19 |
| random 5% | 0.051 | 0 | 0.051 | — | 0 | 0 | 0, 0 | — | 1 | 0 / 3.79 |
| Bohr ∩ random half | 0.041 | 14 | 0.44 | 1.019 / 1.059 | 12 | 2 | 0.019, 0.19 | 2·10⁻¹⁴ | 23 | 1.86 / 4.18 |
| interval of length 150 | 0.015 | 23 | 0.90 | 1.014 / 1.078 | 21 | 2 | 0.019, 0.20 | 5·10⁻¹³ | 129 | 1.79 / 4.19 |
| two-sided tails | 0.060 | 15 | 0.83 | 1.025 / 1.067 | 13 | 2 | 0.020, 0.20 | 2·10⁻¹⁴ | 29 | 2.03 / 4.19 |

`N = 2003` and `N = 4001` agree to within one birth and give the same qualitative picture
(maximum mixture error `1.6·10⁻¹²`, `max q ≤ 2.06`, `ε(W/2) ≤ 0.23`).

* **Termination.** Every run terminates, after 14–23 births. The proved bound
  `2 log(1/ξ₀)/(κ₀η²)` is `1.6–2.4·10⁵`.
  * Without quotients (§17.5, e27) the same sets needed 31–59 births.
  * Merging repeated or related frequencies sharpens the measure, so each birth is more
    effective.
* **Gains.** The smallest birth gain is `1.0138`, far above the proved `1 + κ₀η²`. Re-smoothing
  never lowered `ν(X)` (mixture lemma). The smallest per-step gain measured after
  re-smoothing (`1.026–1.078`) is above the smallest birth gain.
* **The quotient step behaves as §17.2(b) says.**
  * The mixture identity is exact to rounding. Components are non-negative.
  * Smoothness is restored after every step: `ε(W) ≤ 0.026` and `ε(W/2) ≤ 0.23` at the end
    (target `1/3`).
  * The quotiented relations have `π|πℓ|² ∈ [4π/3, 2π]`. Classified at `N = 2003`, they are:
    * repeated births of one frequency (`eᵢ − eⱼ`);
    * conjugate pairs (`θ + θ′ ≡ 0`);
    * harmonics and sums (`2θ ≡ θ″`, `θ − θ′ + θ″ ≡ 0`).

    The effective rank `n − r` ends at 2–3, about the number of generating frequencies of the
    set.
* **Final radius.**
  * Every `φ` in the final `Δ_η(μ′)` has `|ν̂(φ)| ≥ η/2`.
  * It has a fibre point with `π|πk|² ≤ 2.15`, below the proved `≈ 4.2`.
  * §17.5 noted that `ε` was large (`0.28–0.77`) without quotients. With quotients it is
    `≤ 0.03`, as §17.2(b) intends.
* **Caveats.**
  * The greedy rule quotients only what smoothness at `W` and `W/2` needs. Theorem Q at its
    packing threshold (`T² ≈ (n ln 5 + ln(4/ε))/π ≈ 11` for `n = 20`) would quotient more,
    lowering `n − r` further at a one-time size cost.
  * Smoothness at `c²W⁺` for `B′` was not enforced.
  * `N` is prime, so `S∩ℤ^J ⊆ L` held throughout. The code checks saturation and stops if it
    fails.

### 26.3 Status

* **Lean:** Theorem GLC is one statement (`glc_assembled`).
  * Unconditional: everything except Theorem Q's decomposition and the `S ≠ 0` lattice
    Poisson representation.
  * Those two inputs are structure fields (`GLCQuotient` / `GLCSystem`, `GLCSpectral`).
  * The `S = 0` one-dimensional Poisson step and the mixture choice are discharged.
* **Numerics:** the full iteration with quotient steps, the case §19 left untested, behaves as
  the proof says on all 18 runs.
* **Remaining for a fully unconditional GLC:**
  * a concrete general datum type with `S ≠ 0` and non-diagonal `W`;
  * Poisson summation over `πℤⁿ` for it, giving (P1)–(P3);
  * Theorem Q's decomposition as a theorem about that type.
## 27. Round 28: amortising the diffuse annulus case (O1′) (2026-12-01)

*Owner: this section's worker (§26 belongs to the other worker). Lean:
`Erdos142Lean/CapSet/DiffuseAmortise.lean`. Numerics: `docs/experiments/e36_diffuse_amortise.py`.
Notation of §23, §25 and `docs/LOGLOG.md` §0.4. Nothing in R1–R32 is retried.*

**Question.** A diffuse annulus event (O1′) costs an extra log-volume `≈ (d/2) log(k/ε)`, up to
`(D/2) log L`. It is affordable if it happens `O(u/log L)` times (`sum_loss_le_of_paid`,
`prod_shrink_ge_sparse`, `card_late_le`). Is there a potential that bounds the count?

**Short answer: no potential found, and a model shows why the natural ones cannot work.**
* A potential argument needs a quantity with total budget `O(u)` that drops by `Ω(log L)` at each
  diffuse event (`card_mul_le_of_potential`, Lean).
* `L²` energy, its logarithm, KL divergence and spectral entropy drop by only `O(ε/k)` per event,
  or reset when the set is restricted. The best count they give is `≲ kL/ε` (Lean:
  `card_mul_log_le_of_growth`, `sum_kl_le_chi_sq`).
* Rank, Bessel and "directions spent" potentials count `(direction, scale)` pairs. Their total is
  the log-volume itself, so they are circular.
* **Model (e36 C).** A scale-invariant set with isotropic structure of energy `2ε` at every scale
  stays within the KL budget `L`. Yet every step is a diffuse event, and the log-volume overhead
  grows like `½ log(k/ε)/log(1/c)`, about `log L`.
* So amortising (O1′) needs an input that excludes such sets in the Kelley–Meka regime. That is
  a 3AP-count statement of the (O3)/(Z′) type. Recorded as (O1″) in 27.4.

### 27.1 Lean (`DiffuseAmortise.lean`, axiom-clean, `--wfail`, in `scripts/AxiomCheck.lean`)

| result | statement |
|---|---|
| `card_mul_le_of_potential` | `Φ` decreasing, `Φ 0 ≤ B`, `0 ≤ Φ n`, drop `δ` on `E` ⇒ `#E·δ ≤ B` |
| `card_mul_log_le_of_growth` | `1 ≤ e` grows, `e n ≤ K`, `×(1+γ)` on `E` ⇒ `#E·log(1+γ) ≤ log K` |
| `sum_kl_le_chi_sq` | `∑p = ∑q`, `q > 0`, `p ≥ 0` ⇒ `∑ p log(p/q) ≤ ∑ (p − q)²/q` |
| `log_div_le_of_clear` | `c^{2m} t ≤ τ` ⇒ `log(t/τ) ≤ 2m log(1/c)` (persistence) |
| `card_le_of_cost` | event costs `≥ κ`, total `≤ B` ⇒ `#E ≤ B/κ` |

### 27.2 Numerics (e36)

* **A. Entropy equals energy for diffuse perturbations.** On a `512²` torus, `f = 1 + a·h` with
  `h` band-limited and isotropic. The KL drop between two Gaussian smoothing scales equals half
  the `χ²` drop to 3 digits, for `a ∈ {0.02, 0.1, 0.3}` and two bands (ratio `1.000`).
* **B. Persistence.** Annulus mass at `1 − b = 1` needs `⌈log(k/ε)/(2 log(1/c))⌉` constant
  shrinks to leave the annulus: 10 / 3 / 2 steps at `k/ε = 10⁶` for `c = 0.5 / 0.1 / 0.01`.
* **C. Scale-invariant diffuse profile** (`ε = 1/2000`, `k = L`, `c = 0.1`). Levels sit at scales
  `ρʲ` with energy `2ε` each. A level of scale `s` gives a tilt with `1 − b = (w/s)²` inside an
  ambient of width `w`. The step count is the KL budget `L/log(1+ε)`.

  | `L` | event share, `ρ = c / (ε/k)^{1/4} / (ε/k)^{1/2}` | log-vol. overhead | allowed `1/log L` |
  |---|---|---|---|
  | 50 | 1.000 / 1.000 / 1.000 | 3.50 | 0.26 |
  | 200 | 1.000 / 1.000 / 1.000 | 3.80 | 0.19 |
  | 1000 | 1.000 / 1.000 / 1.000 | 4.15 | 0.14 |

* **D. Counts allowed by each potential** at `L = 10³`: energy `e^{1000}·2·10⁶`, log-energy and
  KL `2·10⁹`, trivial step count `2·10⁶`, target `L/log L ≈ 145`.

### 27.3 Angles

1. **Potential bookkeeping** (`card_mul_le_of_potential`, `card_le_of_cost`). The target count
   `O(u/log L)` needs a budget-`O(u)` potential that drops `Ω(log L)` per event. Every candidate
   below is tested against this.
2. **`L²` energy** (the brief's `k/(εα)`). Energy `≤ 1/α`, gain `≥ ε/k` per event (R24). The count
   is `≤ k/(εα)`, exponential in `L`.
3. **Log-energy.** With `log E ≤ L`: `#events ≤ L/log(1 + ε/k) ≈ kL/ε`
   (`card_mul_log_le_of_growth`). A factor `kε⁻¹ log L` above the target.
4. **KL of `μ_X` against the ambient** (budget `log(1/α)`). By the chain rule over scales, the
   KL drop at an event is the KL between the two smoothings. `sum_kl_le_chi_sq` bounds it by
   `χ²`, which is the energy of angle 2 (e36 A: equality to 3 digits). Same count as angle 3.
5. **Spectral entropy of `b` on the ball.** It is bounded by `log #ball = O(d log(1/c))`. But it
   is not monotone: passing to a piece and re-sifting gives a new `X` whose spectrum relative to
   the new ambient is unrelated. No potential.
6. **Effective dimension of the annulus mass.** It is at most `d ≤ D`, and that does bound the cost
   of one event by `(D/2) log L`. Nothing stops it from being `≈ d` at every step: in e36 C the
   annulus at each step is a fresh isotropic tilt. Bounded rank bounds the cost per event, not
   the number of events.
7. **"Dimension spent."** A direction cleared to `√(ε/k)` can carry new structure at a scale
   `c^m√(ε/k)` later: every step shrinks all directions, and the set is restricted. The resource
   is the set of `(direction, scale)` pairs, and its total is the log-volume. So "directions
   cannot be diffuse twice" holds only per scale band, and the potential is the cost being
   bounded (circular).
8. **Bessel / frame count across steps** (`trace_le_of_frame`). Near-orthogonal annulus vectors
   from different steps live at different scales of the nested ambients. The frame bound
   `#vectors ≲ d` holds within one scale band. Across bands there is no constraint, because
   different scales of one direction are not orthogonal in any fixed form.
9. **Lazy capture.** Clear the annulus by constant shrinks instead of at once. By
   `log_div_le_of_clear` this needs `≥ log(k/ε)/(2 log(1/c))` steps without a gain (e36 B), each
   costing `O(D)`. Same total as the capture.
10. **Batching levels.** Capture all levels in the window `[w, w√(k/ε)]` together. There are
    `≈ log(k/ε)/(2 log(1/ρ))` of them, so the gain is `1 + O(ε log L)`, not `L^{Ω(1)}`. The paid
    criterion needs `log g ≳ log(k/ε)/C₀`. **No.**
11. **Rebalancing `ε`.** Lowering the (S) threshold to `ε/log L` shrinks the per-step gain by the
    same factor, so the step count, and with it the `O(D)`-per-step cost, grows by `log L`. Same
    loss.
12. **3AP-deficit potential.** Kelley–Meka steps are driven by a count deficit. The diffuse levels
    of e36 C are of the §22 lattice-shell type, which are 3AP-normal (§22 e32). They do not use up
    the deficit, so the deficit does not bound their number. Excluding them needs a statement
    that a set with a deficit cannot carry many diffuse levels while the deficit sits elsewhere.
    That is the open (O1″) below, of (Z′) type.

### 27.4 Status

* **Proved (Lean):** the potential and cost counts, the multiplicative-potential bound, KL `≤ χ²`,
  and persistence under constant shrinks.
* **Numerics (e36):** entropy equals energy for diffuse perturbations. A scale-invariant diffuse
  profile within the KL budget makes every step an event, with overhead `≈ log L`.
* **Refuted for (O1′)** (`docs/LOGLOG.md` R33–R35): energy, KL and spectral-entropy potentials;
  rank, Bessel and "dimension spent" counts; lazy capture, batching and rebalancing `ε`.
* **Remaining gap (O1″).** In the Kelley–Meka regime (local 3AP count `≤ (1 − c)α³`), show that the
  sifted set cannot have diffuse annulus mass `≥ (ε/2)T₁` at more than `O(u/log L)` steps. An
  alternative is a gain `L^{Ω(1)}` from diffuse structure at such a step. Either statement
  needs 3AP-count input of the (O3)/(Z′) type; none of the tested energy or entropy potentials
  can supply it.

## 28. Round 29: one counting lemma (K) for (O1″) and (O3) (2026-12-01)

*Owner: this section's worker (§26 belongs to the other worker). Lean:
`Erdos142Lean/CapSet/CountSplit.lean`. Numerics: `docs/experiments/e37_count_split.py`. Notation
of §17, §23–§25, §27 and `docs/LOGLOG.md` §0.4. Nothing in R1–R35 is retried.*

**Question.** (O1″) (§27) and (O3)/(Z′) (§24) both need a 3AP-count input. State one counting
lemma, as weak as possible, that implies both. Then attack it.

### 28.1 Statement (K)

*Setting.*
* `B` is a theta-Bohr measure of rank `d ≤ D` (widths given by a form `W`, §17). `A` has relative
  density `α ≥ 2^{−ℓ}` in `B`, and `L = log(1/α)`.
* The scale is `σ ∈ [d^{−1/4}, 1]`. The local count `Λ_σ(A)` uses the three laws of §24.2.
* `g = (μ_A∘μ_A)^q` with `q ≍ L`. `Γ = {γ : ĝ(γ) ≥ θ*ĝ(0)}`, where `θ* = √(qL log(k/ε)/D)` (§25).
* `B_Γ` is `B` with the span of `Γ` shrunk to relative width `√(ε/k)` and all other directions
  shrunk by a constant `c₀`. By Chang's lemma its log-volume cost is `O(D)` (§25 angle 7).
* For a piece `t` of `B_Γ` (relative width `s`): `a_t` is the density of `A` on it, and `b_t`, `c_t`
  are its densities under the two dilated laws (§24.2).

**(K₀) (weak form).** There are absolute constants `c₁, δ₀ > 0` with the following property.
Suppose:
* (i) **no coherent increment:** `a_t ≤ (1 + c₁)α` for every piece `t` of `B_Γ`;
* (ii) **no dilation mismatch:** `b_t, c_t ≥ (1 − δ₀)a_t` for every piece, also about centres
  measured in any theta-Bohr form of log-volume cost `O(D)` (see 28.3 angle 12).

Then `A` contains a nontrivial 3AP whose common difference lies in the support of the `σ`-law.

**(K) (robust form).** Same hypotheses; conclusion `Λ_σ(A) ≥ κα³` for an absolute `κ > 0`.

(K₀) asks for one 3AP only, and allows both carriers already known to be paid. In this family of
statements it is the weakest form that suffices (28.2).

### 28.2 Implications

Paid inputs used below:
* **(P1)** an increment `1 + c₁` on a piece of `B_Γ` is a paid step with `C₀ = 0` (§25; needs
  theta-Bohr widths in the iteration);
* **(P2)** dilation mismatch `δ₀` is paid by the moved-centre radial step (§24 angle 3; paper and
  numerics, with the density caveat stated there).

1. **(K₀) ⇒ a paid step at every stage of the integer iteration.**
   * Every set in the iteration is `A ∩ (translate of a piece)` with `A ⊆ [N]` 3AP-free, so it is
     3AP-free (heredity).
   * The conclusion of (K₀) therefore fails, so (i) or (ii) fails: (P1) or (P2) gives a paid step.
2. **(K₀) ⇒ (O1″).** By 1 the diffuse annulus never has to be captured, so the number of capture
   events is `0 ≤ O(u/log L)`. More: route (a) needs neither `PieceSupply` nor (S), only (K₀),
   (P1), (P2) and Theorem GLC's quotient control.
3. **(K₀) ⇒ (Z′) in the 3AP-free form used by (D).**
   * (Z′) reads "structure of dimension `≲ D/log D`" as an affordable anisotropic step.
   * (K₀)'s (i) covers every such step built from `Γ` (log-volume `O(D)`), and (ii) is (Z′)'s
     no-mismatch hypothesis.
   * For 3AP-free sets, (Z′)'s conclusion "count `≥ (1 − o(1))α³`" is only used to reach a
     contradiction, and "count `> 0`" does the same. So (D) follows on 3AP-free sets.
4. **(K) ⇒ (Z′_κ)**, the form with count `≥ κα³`. With no mismatch,
   `∑ w a b c ≥ (1 − δ₀)²α³` (Lean `sum_mul_mul_ge_of_no_mismatch`, via `sum_cube_ge_add_var`).
   The full `(1 − o(1))α³` of (Z′) is needed only for 3AP-poor (not free) sets, which do not arise
   in the integer iteration.
5. **How strong (K₀) is.** By 1, (K₀) is equivalent to: "every 3AP-free stage has a coherent
   increment or a mismatch". This is a Roth-type theorem at scale `σ`, with structure restricted
   to log-volume-`O(D)` anisotropic Bohr sets plus radial structure. Any input implying both
   (O1″) and (Z′) through (P1)/(P2) has at least this strength.

### 28.3 Angles on (K)

1. **`L²` frequency split** (Lean `norm_count_sub_le_of_split`, `norm_sum_sq_mul_le`).
   * Diffuse frequencies (`|F(γ)| < θα`) contribute at most `θα·∑‖F‖² = θα²` to `Λ`.
   * This is below a deficit `cα³` iff `θ ≤ cα` (`mul_le_deficit_iff`).
   * The coherent set at threshold `cα` has Chang dimension `≲ c⁻²α⁻²L`: Roth's barrier.
   * At `θ*` the bound is off by `θ*/α ≈ u^{−3/2}/α`. **No.**
2. **`ĝ`-threshold vs coefficient size** (Lean `single_le_sum_conv`).
   * Positivity gives `|μ̂_A(γ)|² ≤ ĝ(γ)/ĝ_{q−1}(0)`. So `ĝ < θ*ĝ(0)` bounds `|μ̂_A(γ)|²` only by
     `θ*·ĝ_q(0)/ĝ_{q−1}(0) ≤ θ*/α`, which is no control.
   * The coherent set `Γ` is defined through `g`, and the count through `F`; they do not match.
3. **Parseval budget** (the brief's check). The diffuse `ℓ²` mass is `≤ 1/α` (normalised `μ_A`).
   Times `θ* ≈ u^{−3/2}` this is `u^{−3/2}/α`, against a relative deficit `c`. **No**, by `α⁻¹`.
4. **Local-count Fourier form.** `Λ_σ = ∑_a ∑_δ F(a)F(a+δ)F(−2a−δ)μ̂_σ(δ)`, a near-diagonal
   bilinear sum. Bounding the diffuse part costs `‖μ̂_σ‖₁ ≍ |B|/|B_σ|`. Smoothing `F` at scale `σ`
   instead costs the off-ball `ℓ²` mass `≈ 1/α` (R19). **No.**
5. **`L^p` upgrade via sifting.**
   * Random-phase diffuse parts satisfy `‖h_Δ‖_p ≈ √p‖h_Δ‖₂`. With `‖h_Δ‖₂² ≤ θ*/α` (from 2),
     `p ≍ L` gives `√(Lθ*/α) ≫ 1`.
   * An upgrade needs diffuse `ℓ²` mass `O(1)`: R19.
   * Kelley–Meka sifting runs from the deficit to the spread, and its output contains the diffuse
     frequencies. Separating them is (O1) again. **No.**
6. **Mismatch as the other carrier** (Lean `deficit_carried`, `exists_piece_local_deficit3`).
   * The piece mixture gives: deficit ⇒ mismatch or a local deficit in a piece.
   * Recursing into the local deficit is R27.
   * So (K) must be proved at one scale: the carriers are (i) and (ii), and what is left is a
     local deficit of a set satisfying both, which is (K) itself.
7. **Borell noise stability.** Half-spaces maximise `E f(X)f(Y)` at fixed measure. That is an
   upper bound for pair correlations; (K) needs a lower bound for a triple. **Wrong direction.**
8. **Rearrangement** (Brascamp–Lieb–Luttinger type, Lebesgue case; Ehrhard symmetrisation). Such
   inequalities bound forms like `x + z = 2y` from above by the symmetric rearrangement. They give
   no lower bound. **Wrong direction.**
9. **Monotone pieces** (§24 angle 11, cited, not retried). Pitt's inequality handles monotone
   pieces. Spheres, slabs and digit sets are not monotone.
10. **3AP-freeness used strongly.**
    * Heredity reduces (K) to (K₀) (28.2). This is the only gain.
    * Count `= 0` does not improve the spectral split: the deficit becomes all of `α³`, and the
      diffuse bound is still `θα²`.
    * Freeness at all scales `σ′ ∈ [σ, 1]` only says the Kelley–Meka regime holds at every
      scale, which is already assumed.
11. **Numerics: where the deficit lives** (e37, 28.4).
    * 3AP-normal diffuse families (random, multiscale diffuse, cosine potential) have no deficit to
      carry.
    * In 3AP-free and 3AP-poor families the diffuse frequencies carry `±O(1)` times the deficit,
      not monotonically in `θ`, because coherent and diffuse parts cancel.
    * The `L²` bound `θ/α` is `2–230` times `α³`.
    * So no coefficient-size split certifies (K). A proof must use the dimension of the coherent
      span (Chang), as `B_Γ` does, not coefficient size.
12. **Behrend-type sets and the form in (ii).**
    * The dense 3AP-free sets known (Behrend and its refinements) are spheres in digit lattices,
      so they are radial in the digit metric (§24: radial deficit = mismatch).
    * On `ℤ/N` the digit metric is a theta-Bohr form of rank `≈ log N/log b`. It need not be the
      current `W`.
    * So (ii) must allow mismatch about centres in any theta-Bohr form of log-volume `O(D)`, as in
      28.1. With `B`'s own form only, these sets would be counterexamples to (K₀).

### 28.4 Numerics (e37)

`ℤ/N`, `N` prime, `F = FFT(1_A)/N`. Frequency `γ ≠ 0` carries `−F(γ)²F(−2γ) + |A|/N³` of the
nontrivial deficit `α³ − Λ′`; the trivial term is spread evenly. "Coherent" means `|F| ≥ θα`.

| family | `α` | `Λ′/α³` | #coh. (`θ = .1`) | diffuse share, `θ = .5 / .2 / .1 / .05` |
|---|---|---|---|---|
| random | 5.0e-2 | 1.000 | 0 | (no deficit) |
| interval | 5.0e-2 | 10.0 | 82 | −0.02 / 0.00 / 0.00 / 0.00 |
| Behrend sphere (`b = 5`, 9 digits) | 4.4e-4 | 0.000 | 26232 | 3.46 / 2.85 / 0.41 / 3.33 |
| thick shell | 1.8e-3 | 0.767 | 6940 | 0.31 / 1.34 / 1.86 / 0.43 |
| cosine potential (diffuse) | 2.5e-2 | 1.230 | 410 | (excess, no deficit) |
| Salem–Spencer `{0,1}₃`, 13 digits | 2.6e-3 | 0.000 | 5076 | 1.64 / −0.12 / 0.58 / 0.03 |
| multiscale diffuse (6 levels) | 4.6e-2 | 1.000 | 0 | (no deficit) |

The 3AP-free families have thousands of coherent frequencies, but they span only the 9–13 digit
directions: coherent in the §25 (dimension) sense. Shares above 1 or below 0 are cancellations.

### 28.5 Status

* **Stated:** (K₀) and (K) (28.1), with the implications of 28.2:
  * (K₀) gives a paid step at every 3AP-free stage, hence (O1″) and (Z′) in its 3AP-free form;
  * (K) gives (Z′_κ).
  * Paid inputs used: (P1) (theta-Bohr widths) and (P2) (moved-centre radial step).
* **Proved (Lean, `CountSplit.lean`):** the frequency split on `ZMod N` and the diffuse bound;
  threshold arithmetic; positivity of convolution powers; carrier arithmetic; and "no mismatch
  gives `(1 − δ)²α³`".
* **Refuted for (K)** (`docs/LOGLOG.md` R36–R38): coefficient-size (`L²`) splits, including at
  `θ*` and with the `ĝ` threshold; `L^p` upgrades via sifting and the local-count Fourier form;
  Borell and rearrangement bounds, which point the wrong way.
* **Remaining gap: (K₀).** A Roth-type statement at scale `σ` whose structure is restricted to
  `O(D)`-log-volume anisotropic Bohr sets and radial (mismatch) structure. Coefficient size cannot
  prove it (angles 1–5, e37). A proof must use the dimension of the coherent span.

## 29. Round 30: the Kelley–Meka spectrum and the coherent span `Γ` (2026-12-01)

*Owner: this section's worker (§26 is reserved for the other worker). Lean:
`Erdos142Lean/CapSet/KmSpectrum.lean`. Numerics: `docs/experiments/e39_km_spectrum.py`. Notation
of §25, §28 and `docs/LOGLOG.md` §0.4. Nothing in R1–R38 is retried.*

**Question.** Kelley–Meka (KM) give a 3AP-free `A` a `(1 + c)` increment on a Bohr set whose new
frequencies come from Chang's lemma. Do those frequencies lie in (or near) `span(Γ)`,
`Γ = {ĝ ≥ θĝ(0)}`, `g = (μ_A∘μ_A)^q`? If so, is the only remaining cost KM's shrink of old
widths, and do theta-Bohr widths or the moved-centre step make that constant?

**Short answer.**
* **Which spectrum (traced in the repo's KM).** Chang (`LocalChangAt`) is applied to the
  `1/2`-spectrum of the local Croot–Sisask set `T` of `L^p` almost periods. `T` lies in the
  ambient `B(Γ₀, ρ)` and is built by sampling the sifted set `A₁`, so it is again a sift.
* **Relation to `Γ`: exact on average.** By dependent random choice in Fourier form (Lean), the
  shift-average of `|1̂_{A_s}(ψ)|²` equals `N ĝ(ψ)` with `q = p`. So `Γ_θ` is the average sifted
  spectrum. A frequency outside `Γ_θ` is in the spectrum of at most a `θ/τ` share of sifts (Lean).
  * e39: for single-structure families, KM-type spectra lie `≥ 91%` in `Γ_{0.02}`.
  * A 16-component union has sift-specific spectra outside `Γ_{0.02}`.
* **Dimension.** `dim span Γ_θ ≲ θ⁻¹ pL` (Chang for mixtures, Lean), so it is `poly(L)` for
  `θ ≥ 1/poly(L)`. KM's own `Λ` has `< M ≲ u⁴` frequencies anyway. **New frequencies were never
  the cost.**
* **Residual: exactly the old-width shrink, and it is R16.**
  * KM's old radius drops to `min(s, r)` with `s = ρ₀/(2J₀)`. This comes from regularity slack,
    the Chang width and the `k`-fold smoothing by `T` at old scale `ρ`.
  * Theta-Bohr widths make the first two constant (§14, §17).
  * The third is translation almost periodicity relative to the ambient: the `d^{−1/4}` law (R16).
  * The moved-centre step (§24) covers radial structure only.
  * Lifting KM's increment to `B_Γ` (old widths constant) needs flat density along old directions
    between scales `λρ` and `ρ`, which is (Z)/(D) again.
* **So the main line reduces (K₀) to (O2), not to something new.** The frequency side is
  settled; the open part is the same old-width cost.

### 29.1 Lean (`KmSpectrum.lean`, axiom-clean, `--wfail`, in `scripts/AxiomCheck.lean`)

| result | statement |
|---|---|
| `sum_pairs_siftSet_weight` | `∑_s ∑_{a,b ∈ A_s} w(b − a) = N ∑_x w(x)(1_A ∘ 1_A)(x)^p` |
| `sum_normSq_siftSet` | `∑_s ‖∑_{x ∈ A_s} ψ(x)‖² = N ∑_x Re ψ(x) (1_A ∘ 1_A)(x)^p` |
| `sum_weight_le_of_markov` | `∑X ≤ θ∑Y`, `X ≥ 0` ⇒ `Y`-weight of `{X ≥ τY}` `≤ (θ/τ)∑Y` |
| `card_mul_le_of_mixture` | `∑_{Δ} x_a ≤ K_a`, `∑_a w_a x_a(γ) ≥ θ` on `Δ` ⇒ `θ‖Δ‖ ≤ ∑ w_a K_a` |
| `sum_mul_mul_le_split` | `c ≤ ε` on `Γ`, `a ≤ θ` off, `c ∈ [0,4]` ⇒ `∑abc ≤ ε∑_Γ ab + 4θ∑_{Γᶜ}b` |

Here `‖Δ‖` is the cardinality.

### 29.2 Numerics (e39)

`ℤ/N`, `N = 1048583`. `Γ_θ` is computed from `ĝ = FFT(r^p)`, `r = 1_A ∘ 1_A`. Sifts use shifts
`sᵢ = x₀ − aᵢ` (`x₀, aᵢ` uniform in `A`), which is the `|A_s|`-weighted law. The table gives the
share of `Spec_{1/2}(A_s) \ {0}` that lies in `Γ_θ`, averaged over sifts with a nonempty
spectrum.

| family | `p` | `α` | sifts with spectrum | `‖Γ_{.1}‖` | in `Γ_θ`, `θ = .5 / .1 / .02 / .005` |
|---|---|---|---|---|---|
| random | 2 | .050 | 0/24 | 0 | — |
| interval | 2 | .050 | 24/24 | 46 | .69 / .93 / 1.00 / 1.00 |
| Bohr set, rank 3 | 2 | .047 | 24/24 | 98 | .23 / .64 / .91 / 1.00 |
| partial Salem–Spencer (6 digits) | 2 | .044 | 24/24 | 418 | .05 / .72 / .96 / .99 |
| cosine potential (diffuse) | 2 | .043 | 24/24 | 94 | .00 / .88 / 1.00 / 1.00 |
| multiscale diffuse | 2 | .047 | 0/24 | 0 | — |
| union of 4 rank-1 Bohr sets | 3 | .119 | 400/400 | 144 | .00 / .90 / .99 / 1.00 |
| union of 16 rank-1 Bohr sets | 3 | .118 | 4/400 | 0 | .00 / .00 / .00 / .84 |

`Γ_{.1} + Γ_{.1}` contains `≥ 91%` of every spectrum except the 16-union (`0%`). In the 16-union
the rare sifts that land in one component see that component's frequencies, which carry only a
small share of `ĝ`.

### 29.3 Angles

1. **Trace of the repo's step** (`kmStepSupply_six`, `FullStep7`, `LocalBohrAlmostPeriods`,
   `LocalInvariance`). The chain is:
   * unbalancing: `‖μ_A∘μ_A‖_p ≥ 9/8`;
   * sifting (`exists_sifted_of_threeAPFree`, relative `exists_relSift`, Raghavan's iterated
     sift), which gives `A₁, A₂`;
   * local Croot–Sisask, which gives `T ⊆ B(Γ₀, ρ)` with `|T| ≥ |B|/(4K^{n+1})`, `K` the
     relative doubling of `A₁`;
   * `LocalChangAt` on `Spec_{1/2}(T)`: `Λ`, `|Λ| < M = kmM7 ℓ`, with
     `B(Γ₀ ∪ Λ, min(s, r)) ⊆ B(Spec, w + |Λ|r)`;
   * local Bohr invariance, which gives a Bohr set of `L^p` almost periods;
   * the dense translate (Hölder, loss `|A₂|^{−1/q}`) and radius control.

   Chang's input is `Spec_{1/2}(T)`.
2. **Dependent random choice in Fourier form** (Lean `sum_normSq_siftSet`). The average sifted
   spectrum is `ĝ` with `q = p`. This is the precise sense in which `Γ` "is" KM's spectrum.
3. **Robust vs sift-specific frequencies** (Lean `sum_weight_le_of_markov`). KM use one sift,
   chosen by averaging. The good sifts may be a small weighted share, so `Spec(T) ⊆ Γ_θ` is not
   guaranteed. It holds for frequencies shared by a `≳ θ` share of sifts.
4. **Numerics** (e39, 29.2). Single-structure families, including the diffuse cosine potential,
   have KM-type spectra inside `Γ_{0.02}` (`≥ 91%`). A 16-component union is decoherent: its
   spectrum is sift-specific.
5. **Dimension of the coherent span** (Lean `card_mul_le_of_mixture`). With Chang's energy bound
   `∑_{γ ∈ Δ} |μ̂_{A_s}(γ)|² ≲ log(1/μ(A_s))` for dissociated `Δ`,
   `dim span Γ_θ ≲ θ⁻¹ E log(1/μ(A_s)) ≈ θ⁻¹ pL`. That is `poly(L)` for `θ ≥ 1/poly(L)`.
   Decoherent `m`-component mixtures need `θ ≈ 1/m`, which is affordable for `m ≤ poly(L)`.
6. **Which `q`.** `T` is an order-`k` sift of `A₁`, which is itself an order-`p` sift of `A`. The
   matching `Γ` is that of `(1_{A₁} ∘ 1_{A₁})^k`, relative to the sifted set. This agrees with
   (O1)'s `X = A_s`. Relative to `A` it is a sift of order `pk` with structured shifts, so `q ≈ p`
   matches only the first sift.
7. **`L²` almost periods on `B(Γ_θ)`** (Lean `sum_mul_mul_le_split`). On average over sifts,
   `B(Γ_θ, r)` consists of `L²` almost periods with relative error `ε + 4θ`. KM need `L^p` with
   `p ≍ L`. Interpolation from `L²` needs `θ ≈ η^p`, which is exponential (R16, R19). So `B(Γ)`
   cannot replace Croot–Sisask.
8. **The residual is the old-width shrink.** In the Lean step the old radius becomes
   `min(s, r)`, `s = ρ₀/(2J₀)`, `J₀ ≥ 4J₁MJ₂`. The sources are:
   * (a) regularity slack;
   * (b) the Chang width `w + |Λ|r`;
   * (c) the `k`-fold smoothing by `T`, which needs translates by `j(S − S)`, `j ≤ k`, to stay in
     the region;
   * (d) radius control.

   Theta-Bohr widths make (a), (b) and (d) constant (§14, §17). (c) is translation almost
   periodicity relative to the ambient: R16.
9. **Moved-centre step** (§24). It pays for radial structure about piece centres. The `k`-fold
   translation cost of (c) is not radial. **Does not apply.**
10. **Lifting KM's increment to `B_Γ`.**
    * KM's increment sits on `B(Γ₀ ∪ Λ)` at old radius `λρ`. (K₀)(i) needs one on `B_Γ`, whose
      old widths are constant.
    * A `B_Γ`-piece density is the average of the densities of the smaller translates inside it,
      so an increment on one small translate does not lift.
    * It lifts iff `A` is flat along old directions between `λρ` and `ρ`, which is (Z)/(D).
      **Circular.**
11. **Frequencies in `span Γ` give a Fourier-side step.** If KM's `Λ ⊆ span Γ`, GLC (§17) captures
    `Γ` at constant shrink. GLC's gain still needs (S)/`PieceSupply`, i.e. (O1), and (O1) was
    reduced to (K₀) in §28. **Circular.**
12. **Decoherent mixtures.** Unions of `m` components have sift-specific spectra (e39).
    * When components are dense, one component already gives a large increment (gain `≈ 1/share`),
      which is paid.
    * Small gains need many overlapping components, and then `Γ_θ` needs `θ ≈ 1/m`.
    * This is a frequency-side issue only; by angle 5 it is affordable for `m ≤ poly(L)`.

### 29.4 Status

* **Proved (Lean):**
  * dependent random choice with weights, and its character form (average sifted spectrum
    `= ĝ`);
  * weighted Markov for robust frequencies;
  * Chang for mixtures (dimension of `span Γ_θ`);
  * the `L²` almost-period split.
* **Traced:** KM's Chang input is `Spec_{1/2}` of a Croot–Sisask set, itself a sift.
* **Numerics (e39):** KM-type spectra lie in `Γ_{0.02}` for single-structure families. A
  16-component union is decoherent.
* **Refuted** (`docs/LOGLOG.md` R39–R41):
  * "KM's frequencies in `span Γ` make the step paid": frequencies were never the cost;
  * "`Γ` equals KM's spectrum": true only on average;
  * "`L²` almost periods on `B(Γ)` replace Croot–Sisask": exponential.
* **Remaining gap.** (K₀) via KM reduces to the old-width shrink of the almost-period step,
  which is R16 and (O2)/(D). The frequency side is `poly(L)` and, on average, inside `span Γ`. A
  proof of (K₀) along this line needs either:
  * a constant-shrink substitute for the `k`-fold smoothing by `T` (excluded in general by R16);
    or
  * flatness of `A` along old directions between KM's radius and the ambient's, i.e. (D).

## 30. Round 31: (D) across the dyadic scales; GLC spectral fields in Lean (2026-12-01)

*Owner: this section's worker. Lean: `Erdos142Lean/CapSet/ThetaBohrSpectral.lean`,
`Erdos142Lean/CapSet/ScaleProfile.lean`. Numerics: `docs/experiments/e40_scale_profile.py`.
Notation of §17, §26, §29 and `docs/LOGLOG.md` §0.4. Nothing in R1–R41 is retried.*

**Question.** §29 isolated (D) in this form. Let `B = B(Γ₀, ρ)` be the ambient and `λρ` KM's old
radius (`λ = u^{−O(1)}`, `J = log₂(1/λ) = O(log u)` dyadic levels). Either `A` is flat along old
directions between `λρ` and `ρ` (so KM's increment lifts to `B_Γ`), or there is a paid increment.
Which non-flat configurations already carry a paid increment, and what is left?

**Short answer.**
* **Lean: the spectral half of Theorem GLC is now proved for theta-Bohr data.** `poisson`, `half`
  and `capture` of `GLCSpectral` are discharged (`thetaGLCSpectral`), with finite residue-class
  sums in place of multi-dimensional Poisson summation. `glc_assembled_theta` is Theorem GLC for
  `ThetaData`, conditional only on the re-smoothing map (Theorem Q).
* **Joint peaks (Riesz products) pay for sparse non-flatness.** If the non-flat part of `μ_A`
  between the two scales has coefficients `c_ξ` on a relatively dissociated set `Δ`, then `|Δ|`
  constant-width births give the gain `1 + κ₁ Σ_Δ |c_ξ|` (first order, Lean
  `one_add_sum_le_prod`). The gain is linear in the coefficients, not quadratic. This covers:
  * the axis-frame diffuse annulus (gain `1 + Θ(√(εd))` at `d` births; e40: `1.50`, `1.75` at
    `d = 4, 8`), which §25/§27 treated through energy gains `1 + O(ε)`;
  * lacunary drift across the dyadic levels (`J` births; e40: gain `2.20`).
* **Dyadic pigeonhole is cost-neutral.** Growth `G` over `J` levels gives a level with ratio
  `≥ G^{1/J}` (Lean `exists_level_ratio_ge`) at shrink `1/2`, and `J` such steps cost what one
  `λ`-shrink costs. A descent along levels is paid exactly when one level carries a constant ratio.
* **Remaining gap (precise).** Non-flatness that is (i) spread over `F ≫ εM²` annulus
  frequencies (so any `M` births capture `Σ|c| ≲ M√(ε/F)`), (ii) without radial bias (§24 pays
  radial), and (iii) drifting by `1 + O(1/J)` per dyadic level. The model is a random blob field
  with contrast `1 + c` at scale `λρ` (e40: Riesz gain `1.13`, peak gain `0.92`). Whether a
  3AP-free set can carry it, at every step of the iteration, is (D) in its sharpest form (D_blob).

### 30.1 Lean

`ThetaBohrSpectral.lean` (axiom-clean, `--wfail`, in `scripts/AxiomCheck.lean`). Notation:
`P_u(ζ) = ∏ᵢ Ψ_{uᵢ}(ζᵢ)` (residue-class Gaussian masses), `Z_φ = {ζ : Σ ζᵢγᵢ + φ = 0}`,
`T_u(φ) = Σ_{Z_φ} P_u` (`tbT`).

| result | statement |
|---|---|
| `sum_wt_char` | `Σ_x wt(x) e(φx/N) = N Σ_{ζ ∈ Z_φ} P_w(ζ) e(−ζ·a/N)` (finite Poisson identity) |
| `tbPsi_rpow_le` | `Ψ_w(ζ)^p ≤ Ψ_{pw}(ζ)` for `0 < p ≤ 1` (also `tbP_rpow_le` for products) |
| `sum_wt_ge` | `Σ_x wt(x) ≥ N (2P_w(0) − T_w(0))`, and `P_w(0) ≥ 1` (`one_le_tbP_zero`) |
| `tbT_le_zero` | `T_u(φ) ≤ T_u(0)` (coset mass at most lattice mass) |
| `norm_nrmHat_wt_le` | `T_w(0) ≤ 1+ε`, `ε < 1` ⇒ `‖ν̂(φ)‖ ≤ (1−ε)⁻¹ T_w(φ)` (field `poisson`) |
| `sum_exp_half_tbQ_le` | `Σ_F e^{−q/2} ≤ T_{w/2}(0)` with `q = −log P_w` (field `half`) |
| `capture_pf` | `Re ν̂_{B′}(φ) ≥ e^{−c²q(ζ)}/(1+ε)`, `B′` phase-free at widths `c²w` (field `capture`) |
| `thetaGLCSpectral` | the `GLCSpectral` structure for `ThetaData` under `tbSmooth` (`0 < c ≤ 1`, `ε < 1`) |
| `glc_assembled_theta` | Theorem GLC for theta-Bohr data, conditional only on `requot` (Theorem Q). *Superseded* by `glc_theta` (§32) and `glc_general` (§34): its ∀-datum hypothesis appears unsatisfiable |

`tbSmooth ε c d` says `T_w(0)`, `T_{w/2}(0)` and `T_{c²w}(0)` are all `≤ 1+ε`, which is §17's
`ε`-smoothness at `W`, `W/2` and `c²W`. The index type of `F` is `ℕ → ZMod N` (`tbEmb` extends
`ζ` by zero), so one type serves every rank.

`ScaleProfile.lean`: `prod_range_ratio` (telescoping), `exists_level_ratio_ge` and
`one_add_sum_le_prod`.

### 30.2 Numerics (e40)

`ℤ/N`, `N = 1048583`. Profile: `f_j = (1_A ∗ β_j)/α`, Gaussian `β_j` of width `N 2^{−j−3}`,
`j ≤ 10`, `L⁸` norms. "total" is `log(‖f_10‖₈/‖f_0‖₈)` and "max level" the largest one-level
log-ratio. Joint peaks: coefficients of `μ_A` above `4/√|A|`, greedily kept dissociated
(`|Δ| ≤ 12`), Riesz product `R = ∏(1 + cos(2πξx/N + arg μ̂(ξ)))`, peak set `P` where every factor
is `≥ 3/2`. "cost" is `log(1/U(P))`, compared with `|Δ| log 3`.

| family | `α` | total | max level | `‖Δ‖` | `S = Σ_Δ‖μ̂‖` | `E_A R` | peak gain | cost / `‖Δ‖ log 3` |
|---|---|---|---|---|---|---|---|---|
| interval | .050 | 1.74 | .59 | 6 | 2.97 | 8.01 | 20.0 | 6.70 / 6.59 |
| Bohr set, rank 3 | .047 | .19 | .08 | 9 | 3.24 | 10.4 | 21.4 | 8.57 / 9.89 |
| partial Salem–Spencer | .044 | .37 | .21 | 8 | 3.55 | 17.5 | 22.8 | 8.79 / 8.79 |
| cosine potential (diffuse) | .043 | 1.93 | .26 | 9 | 3.43 | 12.5 | 23.3 | 9.35 / 9.89 |
| axis frame, `d = 4`, `L²` mass .045 | .300 | .02 | .01 | 4 | .30 | 1.30 | 1.50 | 4.40 / 4.39 |
| axis frame, `d = 8`, `L²` mass .045 | .300 | .02 | .01 | 8 | .42 | 1.43 | 1.75 | 8.69 / 8.79 |
| lacunary drift, 8 levels | .300 | .15 | .03 | 6 | .33 | 1.52 | 2.20 | 5.95 / 6.59 |
| blob field, contrast `1 + c` | .300 | .26 | .08 | 7 | .11 | 1.13 | .92 | 8.70 / 7.69 |
| random | .050 | .12 | .06 | 0 | — | 1.00 | — | — |

Here `‖·‖` is cardinality or modulus. The axis-frame gains match `1 + c√d·E[cos ∣ cos ≥ 1/2]`
(`1.50`, `1.70`) at fixed `L²` mass. The blob field has its profile spread over the levels and no
joint-peak gain.

### 30.3 Angles

1. **Dyadic `L^p` pigeonhole** (Lean `exists_level_ratio_ge`). With `p ≍ u` and `N_j = ‖f_j‖_p`,
   non-flatness means `N_J ≥ G N_0`. Some level has `N_{j+1}/N_j ≥ G^{1/J}`, at shrink `1/2`.
   With `G = 1 + c` this is `1 + c/J` per level. Then `O(uJ/c)` steps of log-volume `d log 2` cost
   `d log(1/λ)` per unit of log-gain, the same as one KM step. **Cost-neutral**; paid exactly
   when one level carries a constant ratio.
2. **Multi-scale `L²` energy.** The Gaussian semigroup makes `‖f_j‖₂²` monotone in `j`, but the
   total budget is `‖f‖₂² ≤ 1/α = e^u` against `J = O(log u)` levels. Pigeonhole gives no
   constant-size level at low density.
3. **Greedy descent.** By `β_{2t} = β_t ∗ β_{√3t}` (exact on `ℝ^d` pieces, up to Theorem Q
   errors on `ℤ/N`), the density on `x + B_{2t}` is an average of densities on finer translates.
   A one-level deviation therefore gives a finer translate denser by the level ratio, relative to
   the local density, at constant shrink. A descent path multiplies the ratios. So (D) holds
   except for *drifting profiles*, where every level contributes `1 + O(1/J)`. A one-level ratio
   is also (K₀)'s dilation-mismatch alternative at ratio `2` (§24, §28).
4. **Theta-Bohr `L^p` almost periods with Gaussian translates.** For `r = 1_A ∘ 1_A`, `r̂ ≥ 0`
   gives `‖r − β_s ∗ r‖_∞ ≤ r(0) − (β_s ∗ r)(0) = |A| − E_{τ∼β_s}|A ∩ (A + τ)|`. Relative error
   `ε` at the typical value `≈ α|A|` needs Gaussian self-overlap `≥ 1 − O(εα)`, i.e. `A` a union
   of `s`-blobs. Interpolating to `L^p` with `p ≍ u` loses only `e^{O(1)}`, but the `L^∞` bound is
   the bottleneck. A random set has overlap `≈ α`. **Fails** (R43).
5. **GLC at each intermediate scale** (Lean `glc_assembled_theta`). One GLC run at the coarsest
   scale captures every `η`-large coefficient of `μ′` in the dual ball of `B′` at constant shrink
   `c`. Nested runs at all `J` levels compound to `c^J = λ^{O(1)}` (cost-neutral), so one run
   suffices. Non-flatness is then carried by coefficients below `η`: the diffuse annulus (O1′).
6. **Bloom–Sisask-type boosting by joint peaks** (best angle; Lean `one_add_sum_le_prod`, e40).
   Let `Δ` be relatively dissociated annulus frequencies with coefficients `c_ξ`. Take the birth
   product `R = ∏_Δ g(ξx − s_ξ)`, `g` a width-1 theta factor and phases matched to `arg c_ξ`
   (each factor is one `birth` of §26). Then
   `⟨μ_A, R⟩/⟨μ_B, R⟩ ≥ 1 + κ₁ Σ_Δ|c_ξ| − E_rel`, where `E_rel` collects `β̂_B` at the nontrivial
   relations `Σ ε_ξ ξ`. Since `β̂_B` is Gaussian in the dual norm, `E_rel ≤ ‖Δ‖ e^{−π/(4t²)}` at
   scale `t`. That is small for `t ≤ c/√log‖Δ‖`; above that, relations are Theorem Q's job.
   * The cost is `‖Δ‖` births of constant width, i.e. `O(1)` log-volume each. The gain is linear
     in the coefficients.
   * With `L²` mass `ε` spread evenly over `F` dissociated frequencies, `M` births capture
     `Σ|c| ≈ M√(ε/F)`. This is paid while `F ≲ κ₁²εM²` (`M ≲ 10¹⁶u⁴`).
   * The axis-frame example of R30/R31 (`F = d` per scale) gains `1 + Θ(√(εd))`.
7. **Lacunary cross-scale products.** A drift along `O(1)` directions has its level-`j` mass at
   frequencies `≈ 2^j ξ₀`, a lacunary (hence dissociated) set. `J = O(log u)` births capture all
   levels at once (e40: gain `2.20` from 8 levels of contrast `1 + 0.1`). Drift over `d` directions
   uses `dJ` births for gain `1 + Θ(c√d)`. In log-volume form (§24) that is within a constant
   factor of the budget once `log d ≍ log u`. Drifts concentrated in few frequencies are paid.
8. **Constant-shrink smoothing for 3AP-free sets (despite R16).** Behrend shells are 3AP-free.
   For `r = 1_S ∘ 1_S` on a shell of radius `R ≈ ρ√d`, a Gaussian translate `τ` of width `sρ` moves
   `‖x‖` by `≈ sρ + ‖τ‖²/(2R) ≈ sρ + s²ρ√d/2`, so `s ≲ d^{−1/4}`. Products of shells are 3AP-free
   and keep the law, and the ambient's own translate cost is `KL = πds²` (R14) whatever `A` is. So
   3AP-freeness does not give constant-shrink smoothing (R44). These barrier instances are radial
   (blockwise for products) and are paid by the moved-centre step (§24).
9. **Potential: log-volume minus `C₀D` times log-density.** This potential is the paid criterion
   itself. It falls under the angle-6 and angle-7 steps and under one-level ratios (angle 3), and
   rises by `d log(1/λ) − C₀D log(1+c)` under a KM step. Any potential additive over
   `(direction, scale)` pairs is cost-neutral by angle 1. The joint-peak gain is not additive in
   `L²` mass (it is `ℓ¹` over `Δ`), which is why angle 6 escapes R33/R34.
10. **Spread diffuse mass.** For `F ≫ M²` frequencies with no radial bias, take a maximal
    dissociated `Δ ⊆ Spec_η`. Then `Spec_η ⊆ span_{±1}Δ` gives `‖Δ‖ ≥ log₃ F`, so the joint-peak
    gain is `≥ 1 + κ₁η log₃F`. That is a constant only for `η ≳ 1/log F`. Below that the mass is
    "spread", and this is the blob-field regime (e40: `S = 0.11`, no peak gain).
11. **Blob-field model of the gap.** `μ′ = 1 + c(φ − 1)`, `φ` a random field of Gaussian blobs of
    width `λρ`. It has:
    * a profile drift of `1 + O(1/J)` per level (angle 1 cost-neutral);
    * no radial bias (§24 silent) and diffuse spectrum (angles 5, 6 silent);
    * KM's increment `1 + c` at scale `λρ`.

    So it is exactly the configuration (D) has to exclude for 3AP-free sets. Restricting a flat
    3AP-free set to the blobs keeps it 3AP-free. The question (D_blob) is whether such a set can
    have *no* paid increment at every one of the `O(u)` steps.

### 30.4 Status

* **Proved (Lean):**
  * the finite Poisson identity for theta-Bohr weights;
  * subadditivity of residue masses;
  * the three spectral fields `poisson`, `half` and `capture`;
  * `thetaGLCSpectral` and `glc_assembled_theta` (Theorem GLC for theta-Bohr data, conditional
    only on Theorem Q);
  * the dyadic pigeonhole and the first-order joint-peak bound.
* **Paper:**
  * joint peaks pay for non-flatness carried by `≲ εM²` relatively dissociated frequencies, which
    includes the axis-frame annulus and lacunary drift;
  * one-level ratios are paid (greedy descent).
* **Numerics (e40):** joint-peak gains `1.50`/`1.75`/`2.20` on axis-frame and lacunary models at
  `L²` mass `0.045`, matching the first-order prediction. The blob field shows no gain.
* **Refuted** (`docs/LOGLOG.md` R42–R44):
  * dyadic multi-scale pigeonhole as a paid step (cost-neutral);
  * Gaussian-translate `L^p` almost periods through `r̂ ≥ 0` (needs self-overlap `1 − O(εα)`);
  * constant-shrink smoothing for 3AP-free sets (Behrend shells).
* **Remaining gap (D_blob).** The steps above pay for non-flat `A` (between `λρ` and `ρ`) unless
  three things hold at once:
  * its non-flat spectral mass is spread over `≫ εM²` frequencies with coefficients
    `≲ 1/log F`;
  * it has no radial bias;
  * its dyadic profile drifts by `1 + O(1/J)` per level.

  (D) reduces to showing that a 3AP-free set cannot be in this blob-field regime at every step,
  or that the regime itself yields a paid increment.

## 31. Round 32: the blob-field regime (D_blob) (2026-12-01)

*Owner: this section's worker (§32 is the other worker's). Lean:
`Erdos142Lean/CapSet/BlobTransfer.lean`. Numerics: `docs/experiments/e41_blob_transfer.py`.
Notation of §29, §30. Nothing in R1–R44 is retried.*

**Question.** (D_blob) from §30.4: `A` is non-flat between KM's radius `λρ` and `ρ`, but its
non-flat mass is spread over `F ≫ εM²` frequencies, with coefficients `≲ 1/log F`, no radial bias,
and drift `1 + O(1/J)` per dyadic level. The model is `μ′ = 1 + cψ`, with `ψ` a field of `K`
Gaussian blobs of width `λρ` at random centres. Find a paid increment, or a contradiction with
3AP-freeness.

**Short answer.**
* **3AP-freeness does not see the blob field.** The field is count-neutral (e41: ratio `1.003`).
  3AP-free blob-modulated sets exist: any subset of a 3AP-free set is one (e41). KM's `L^p`
  unbalancing does not see it either. The 3AP deficit and KM's step are carried by the
  remainder `1_A/ν`, where `ν` is `A`'s own density at scale `λρ`.
* **Best angle: transference with `A`'s own scale-`λρ` density as majorant.** Put
  `ν = (1_A ∗ β_λ)/mean` and `f = 1_A ν ≤ ν`. A dense model `0 ≤ g ≤ 1` on the *unchanged*
  ambient has `Λ(g) ≈ Λ(f) = 0` (trivial terms aside) and density `α E_A ν = α(1 + V)`, with
  `V ≥ 0` the relative variance at scale `λρ` (Lean `sum_mul_selfConv_ge`). This is an increment
  with *no* shrink of old widths. It needs `ν` to be `η`-pseudorandom with `η ≤ α^{O(1)}`, plus a
  restriction estimate. For random blob centres, `max ‖ν̂‖ ≈ 0.29√(log K/K)` (e41), and
  `K ≈ λ^{−d}`. So `η ≤ α^C` once `d log(1/λ) ≳ Cu`, which is the high-rank regime where KM's
  shrink costs the most.
* **Slow drift is amortised in one step.** Tilting the majorant to `ν_θ ∝ D_λ^θ` with
  `θ ≍ J/c²` turns the per-level drift `1 + O(1/J)` into a constant gain. The cost is a
  `u^{O(1/c²)}` factor in the majorant's `L²` norm, which transference absorbs when `η` is
  super-polynomially small.
* **Precise remaining gap (D_mid).** The scale-`λρ` density `ν` of `A` has non-flat Fourier mass
  on coefficients in the middle window `α^{C} ≲ ‖ν̂(ξ)‖ ≲ 1/poly(u)`. Coefficients there are too
  small for births, GLC or joint peaks within `M ≲ u⁴` frequencies, and too large for
  transference. Two technical inputs are also needed: a robust-count (`Λ(g) ≤ κα³`) KM iteration
  for `[0,1]`-valued functions, with transference errors summed over `O(u)` steps, and a
  restriction estimate (`q < 3`) for `ν`.

### 31.1 Lean (`BlobTransfer.lean`, axiom-clean, `--wfail`, in `scripts/AxiomCheck.lean`)

| result | statement |
|---|---|
| `sum_mul_selfConv_eq` | `Σ_{x,y} a(x)a(y) Σ_z k(z−x)k(z−y) = Σ_z (a ∗ k)(z)²` on a finite abelian group |
| `sum_mul_selfConv_ge` | `(Σa)²(Σk)² ≤ ‖G‖ Σ_{x,y} a(x)a(y) Σ_z k(z−x)k(z−y)`, i.e. `E_A ν ≥ 1` for `β = k ∗ k̃` |
| `div_one_add_le_log_one_add` | `a/(1+a) ≤ log(1+a)` for `a ≥ 0` |
| `exp_sum_sub_sq_le_prod` | `exp(Σaᵢ − Σaᵢ²) ≤ ∏(1+aᵢ)` for `aᵢ ≥ 0` |
| `le_or_le_of_mul_ge` | `mH ≥ 1+c`, `0 ≤ c ≤ 1` ⇒ `m ≥ 1+c/3` or `H ≥ 1+c/3` |

### 31.2 Numerics (e41)

* **Sets.** `A₀` is a random-greedy 3AP-free set in `[0, 2¹⁷)` (`‖A₀‖ = 1203`), embedded in
  `ℤ/N`, `N = 262147 > 2n`, so it stays 3AP-free. The blob set has `K = 128` blobs of width `512`
  covering half; it keeps all of `A₀` on the blobs and half of `A₀` off them (contrast `2`).
  `ν = (1_A ∗ β_w)/mean`.

| set | `α` | nontrivial 3APs | `V = E_A ν − 1` | max annulus coefficient of `ν` | `α²/2` |
|---|---|---|---|---|---|
| greedy 3AP-free `A₀` | .0092 | 0 | .162 | .046 | .00004 |
| `A₀` with blob contrast `2` | .0068 | 0 | .242 | .066 | .00002 |
| random, same density | .0089 | 5762 | .088 | .075 | .00004 |
| random with blob contrast `2` | .0066 | 2390 | .181 | .111 | .00002 |

* The blob raises `V` by `≈ 0.08–0.09` for both base sets. At this size the `V` of the plain
  sets is mostly sampling noise (`α w ≈ 5` points per window).
* **Count neutrality.** `Λ(φ)/Λ(1_{[0,n)}) = 1.0034` for the smooth density
  `φ ∝ 1 + 1_U`.
* **Pure blob fields** (`N = 2²⁰ + 7`). The largest nonzero coefficient of `ν`, times
  `√(K/log K)`, is:

  | `K` | 64 | 256 | 1024 | 4096 |
  |---|---|---|---|---|
  | rescaled max coefficient | .292 | .311 | .287 | .243 |

  So `max ‖ν̂‖ ≈ 0.29√(log K/K)`.
* In one dimension `K` is small, so the coefficients stay far above `α²`. In rank `d`,
  `K ≈ λ^{−d}`, and the same law gives `e^{−Ω(d log(1/λ))}`.

### 31.3 Angles

1. **3AP-freeness on the blob field (count).** For `φ = 1 + cψ`, `E_{x,h} φ(x)φ(x+h)φ(x+2h) = 1 +
   O(c²ω)`, with `ω ≈ vol(B_λ)/vol(B)` the share of differences inside one blob. This is the
   only place the blob correlates (e41: `1.0034` in one dimension, and `ω = λ^d` in rank `d`).
   There is no contradiction: subsets of 3AP-free sets are 3AP-free, and e41 builds blob-modulated
   ones. The count deficit `α³` is carried by the remainder `1_A/ν` (R45).
2. **KM sifting of the blob indicator** (second moment and `L^p`). The blob raises
   `(μ_A∘μ_A)(h)` by `1 + Θ(c²)` only for `‖h‖ ≲ λρ`, a set of relative measure `λ^d`. Its share of
   `‖μ_A∘μ_A‖_p^p` is `λ^d(1+Θ(c²))^p`, which is `≪ 1` when `d log(1/λ) ≫ c²p`, and `p ≍ u`. So
   the blob cannot produce KM's `9/8` unbalancing; KM's step is driven by the remainder (R46).
3. **Joint peaks with many weak terms** (Lean `exp_sum_sub_sq_le_prod`). Weak coefficients are
   harmless at second order: `exp(Σa − Σa²)`, with `Σa²` the `L²` mass. Let the factors be
   `1 + aξ cos(·)`, `aξ = 2t‖cξ‖`, over the whole spread spectrum. Then `R ≈ e^{2tcψ}` is an
   exponential tilt by `ψ`, and as `t` grows it becomes restriction to the blob union `U`. That
   step has gain `1 + c` and only `O(1)` volume or Rényi-2 cost, but its ambient is invariant
   only under translates `≲ λρ`. **The binding currency is the ambient's almost-invariance
   radius, not its volume** (R47).
4. **Gaussian chaos and hypercontractivity.** For overlapping blobs `ψ` is close to a Gaussian
   field (degree-1 chaos), so `‖ψ‖_p ≤ √(p−1)‖ψ‖₂`. The blob part of the `L^p` density at
   `p ≍ u` is `e^{O(c²u)}`, against `λ^{−d}` needed to steer KM's step. This is angle 2 in chaos
   form, and agrees with it.
5. **Physical-space location.** With random centres, a Bohr translate `P` of radius
   `≥ const·ρ` holds `K_P ≈ K·vol(P)/vol(B)` blobs, and its density is
   `α(1 + O(c K_P^{−1/2}))`. There is no dense Bohr translate at constant shrink, and the dense sets
   are unions of `λ`-translates. Angle 6 avoids needing one.
6. **Transference with `ν = (1_A ∗ β_λ)/mean` as majorant** (best angle; Lean
   `sum_mul_selfConv_ge`, e41).
   * `f = 1_A ν ≤ ν` trivially, and `Λ(f)` has only trivial terms for 3AP-free `A`.
   * If `‖ν̂ − δ₀‖_∞ ≤ η` and `ν` satisfies a restriction estimate, the Fourier-analytic dense
     model (Green's transference for Roth) gives `0 ≤ g ≤ 1` on the *same* theta-Bohr ambient,
     with `Λ(g) ≤ Λ(f) + O(η^{c′})` and `E g = α E_A ν = α(1 + V)`.
   * `V ≥ 0` always (Lean: `E_A ν ≥ 1`). `V ≥ c₀` exactly when `A` is `L²`-non-flat at scale `λρ`.
   * So the iteration continues with `g` at density `α(1 + V)` and no width change: a paid step
     with `C₀ = 0`, provided `η^{c′} ≪ α³` (robust count).
   * Random blob centres give `η ≈ 0.29√(log K/K)` (e41), with `K = λ^{−d}`.
7. **Amortising the drift across the `J` levels.** For drift `1 + O(1/J)` per level the `L²`
   variance is only `V ≈ c²/J`. Tilting the majorant to `ν_θ = D_λ^θ/E D_λ^θ` with `θ = J/c²` gives
   `E_A ν_θ ≈ e^{θ·c²/J} = e`, a constant gain over all levels in one step. The price is
   `E ν_θ² ≈ e^{θ²c²/J} = e^{J/c²} = u^{O(1/c²)}`, a polynomial loss in the transference constants.
   This is the amortised potential: all `J` levels are paid once.
8. **e41: does a 3AP-free blob field exist?** Yes, trivially (subsets), with contrast `2` and
   zero 3APs. In one dimension its annulus coefficients (`0.066`) are far above `α²/2`, so
   transference does not apply there. In rank `d` the law `√(log K/K)` makes them
   `e^{−Ω(d log 1/λ)}`.
9. **Flatten and transfer** (Lean `le_or_le_of_mul_ge`). Thinning `A` with probability `∝ 1/ν`
   gives a 3AP-free `A′ ⊆ A` that is flat at all scales `≥ λρ`. A paid increment of `A′` on a
   coarse piece `P` reads `m_P H_P ≥ 1 + c`, with `m_P` the density ratio of `A` on `P` and
   `H_P = E_{A∩P}[1/ν]`. So either `A` gains `1 + c/3` on `P` (paid), or `H_P ≥ 1 + c/3`, i.e. the
   law of the fine density varies at coarse scale. For random blobs `H_P → 1` by the law of
   large numbers, which is a second route for the model case. Thinning itself costs `min ν`, so
   this route is used only for transfer and never iterated.
10. **Correction to §30 angle 3.** A one-level ratio is paid only at constant depth. At depth `j`
    the descent costs a shrink `2^{−j}` unless the gain is `≥ 2^{j/C₀}`. §30's "one-level ratios
    are paid" holds for levels at constant depth. Deeper single-level jumps fall under (D_blob)
    and are covered by angles 6 and 9.
11. **What transference needs, as one statement.** Combine angle 6 with GLC (§17, Lean §30) for
    coefficients `≥ 1/poly(u)` and joint peaks (§30) for `≲ εM²` dissociated ones. Then the step
    is paid unless `ν`'s non-flat mass lies in the window `α^C ≲ ‖ν̂‖ ≲ 1/poly(u)`, which is
    (D_mid).

### 31.4 Status

* **Proved (Lean):**
  * the self-correlation identity, and size bias `E_A ν ≥ 1`;
  * the weak-term joint-peak bound `exp(Σa − Σa²) ≤ ∏(1+a)`;
  * the transfer dichotomy.
* **Paper:**
  * the blob field is count-neutral and invisible to KM's `L^p` unbalancing;
  * transference with `A`'s own scale-`λρ` density as majorant gives a paid increment
    `1 + V` at zero shrink when `ν` is `α^{O(1)}`-pseudorandom;
  * the tilted majorant amortises a `1 + O(1/J)` drift at polynomial cost;
  * random-centre blob fields in rank `d` meet the pseudorandomness requirement once
    `d log(1/λ) ≳ Cu`.
* **Numerics (e41):**
  * 3AP-free blob-modulated sets exist;
  * count neutrality `1.0034`;
  * blob coefficient law `≈ 0.29√(log K/K)`;
  * the blob raises `V` by `≈ 0.085`.
* **Refuted** (`docs/LOGLOG.md` R45–R47):
  * a 3AP-count contradiction from a blob field;
  * the blob field as the driver of KM's unbalancing;
  * restriction to the blob union as a cheap step (it loses translation invariance beyond `λρ`).
* **Remaining gap (D_mid):**
  * **Main.** Non-flat mass of the scale-`λρ` density `ν` on coefficients in
    `α^C ≲ ‖ν̂‖ ≲ 1/poly(u)`.
  * **Technical inputs:**
    * a robust-count KM iteration for `[0,1]`-valued functions, with transference errors summed
      over `O(u)` steps;
    * a restriction estimate (`q < 3`) for majorants of the form `ν = (1_A ∗ β_λ)/mean`.

*Amended in §33.* The `α^{O(1)}` requirement above is for the count error. Building the dense
model needs `exp(−Õ(α^{−6}))` (§33.3 angle 3). The restriction estimate holds at `q = 2`. §33
replaces the dense model by a moment condition on `ν` (target (T-rel)).

## 32. Round 33: Theorem Q for theta-Bohr data in Lean (2026-12-01)

*Owner: this section's worker. Lean: `Erdos142Lean/CapSet/ThetaBohrQuotient.lean`. Notation of
§12, §17, §26, §30. §31 belongs to another worker.*

**Question.** `glc_assembled_theta` (§30) is Theorem GLC for `ThetaData`. Its only remaining
input is a re-smoothing map `requot : ThetaData N → ThetaData N` satisfying two conditions:
* `hsm`: the output is `tbSmooth` (smooth at `W`, `W/2` and `c²W`);
* `hratio`: the output's relative mass on `X` is at least the input's.

Can Theorem Q be proved in Lean for this data, giving an unconditional `glc_theta`?

**Short answer.**
* **No unconditional `glc_theta`.** The remaining input is now stated more weakly and precisely
  as one named structure, `ThetaQ`, or in mixture form `ThetaQMix`.
* **Interface note on §30.** `hsm`/`hratio` ask for re-smoothing of *every* datum. That looks
  unsatisfiable inside `ThetaData`; this is not proved in Lean. The evidence uses `X = {0}` and
  one frequency `γ = 1` at width `w = s/N²`:
  * the datum has `ν(0) = θ(N²/s)/(√s·θ(s))`, which tends to `1` as `s → 0`. At `N = 101` it is
    `0.92` at `s = 1` and `0.9999` at `s = 0.3`;
  * smooth data stay well below that. A random search (`N = 101`, `n ≤ 2`, `ε = 1/3`, `c = 1`)
    found `max ν(0) = 0.82` among `tbSmooth` data;
  * so for such `d` no smooth `requot d` can satisfy `hratio`.

  The iteration only re-smooths births of smooth data, and `glc_theta` asks only that.
* **Proved (Lean):**
  * `glc_theta`, Theorem GLC conditional only on `ThetaQ`;
  * the final radius for smooth theta-Bohr data;
  * the mixture lemma in countable form;
  * the real-variable theta `G_w` and its link to `g_w`;
  * the exact rank-one quotient identity: two factors at one frequency merge into a non-negative
    countable mixture at width `w₁w₂/(w₁+w₂)`;
  * phase-independence of smoothness, so all components of a quotient mixture share smoothness.

### 32.1 Lean (`ThetaBohrQuotient.lean`, axiom-clean, `--wfail`, 11 results in `scripts/AxiomCheck.lean`)

| result | statement |
|---|---|
| `final_radius_core` | §17.2(d), unbundled: (P1)–(P3) for an explicit finite `F`, `q`, plus `0 ≤ ε ≤ ν/2` and the `c` condition, give `Re ν̂_{B′}(φ) ≥ 1 − ν` whenever `|ν̂(φ)| ≥ η/2` |
| `theta_final_radius` | the same for `tbSmooth` theta-Bohr data, with `B′ = d.pf c²` (fields from `ThetaBohrSpectral`) |
| `tbSmooth_phase_iff` | smoothness does not depend on the phases |
| `ThetaQ.reachIn_val`, `glc_theta` | **Theorem GLC for `ThetaData`**, conditional only on `ThetaQ`. Conclusions: `m ≤ 2 log(1/ξ)/(κ₀η²)`, `ν(X) ≥ ξ(1+κ₀η²)^m`, the final datum is smooth, `Δ_η(μ′) ⊆ {|ν̂| ≥ η/2}`, and `Re ν̂_{B′} ≥ 1−ν` on `Δ_η(μ′)` |
| `ThetaQMix.exists_good`, `ThetaQMix.toThetaQ` | Theorem Q in mixture form (each birth of a smooth datum is a finite non-negative combination of smooth data) gives `ThetaQ`; the ratio field is proved |
| `exists_relRatio_ge_of_tsum_mixture` | mixture lemma for countable mixtures `f = Σ'_j p_j f_j` |
| `tbG_pos`, `tbFac_eq_tbG` | `G_w(t) = w^{−1/2} Σ_n e^{−π(n−t)²/w} > 0`; `g_w(y) = G_w(y.val/N)` |
| `gauss_mul_gauss`, `tbG_mul_tbG` | completing the square; **rank-one quotient identity** `G_{w₁}(t−a₁)G_{w₂}(t−a₂) = Σ_m (w₁+w₂)^{−1/2} e^{−π(a₁−a₂−m)²/(w₁+w₂)} G_{w′}(t−b_m)`, with `w′ = w₁w₂/(w₁+w₂)` and `b_m = (w₂a₁ + w₁(a₂+m))/(w₁+w₂)` |

**The remaining named input** is `ThetaQ N X ε c`:
* a map `requot d θ s`;
* for every `tbSmooth` datum `d` and every birth `(θ, s)`, the output is `tbSmooth`;
* and `relRatio X (d.birth θ s).wt ≤ relRatio X (requot d θ s).wt`.

`ThetaQMix` is the stronger, Theorem-Q-shaped form: a finite non-negative decomposition of the
birth into smooth data.

### 32.2 Why Theorem Q does not close inside `ThetaData` (angles tried)

1. **Merge equal frequencies.** This is the rank-one case, relation `eᵢ − eⱼ`. It is proved
   exactly (`tbG_mul_tbG`). But the component phases `b_m` are real, not in `(1/N)ℤ`, so the
   components are not `ThetaData` (phases there are in `ZMod N`).
2. **Conjugate frequencies** (`θ′ = −θ`). They reduce to case 1 through `G_w(−t) = G_w(t)`, with
   the same phase obstruction.
3. **Harmonics and sums** (`2θ ≡ θ″`, `θ − θ′ + θ″ ≡ 0`; many of e38's quotients). After
   quotienting, the form `|πk|²_W` is not diagonal, so `S ≠ 0` and `W` is not diagonal. That is
   outside `ThetaData`.
4. **Round the mixture phases to `(1/N)ℤ`.** This keeps the class but loses exactness, so the
   ratio inequality holds only approximately. Rejected, because `ThetaQ` needs it exactly.
5. **Re-express the mixture with `ZMod N` phases at width `w′`.** This needs a non-negative
   deconvolution `f = Σ_j c_j G_{w′}(· − j/N)`. The coefficients `ĉ = f̂/Ψ_{w′}` are generally
   not non-negative.
6. **Translate mixture** `ν ∗ B = Σ_y ν(y) B(· − y)` with `B` smooth. Translates of `ThetaData`
   are `ThetaData` and keep smoothness (`tbSmooth_phase_iff`). But it gives `(ν∗B)(X)`, not
   `ν(X)`. Closing that gap is translation almost-periodicity, which this programme avoids (the `d^{−1/4}` law, §16, §20).
7. **`requot = birth`.** This would need births to keep smoothness. A birth at width `1`
   multiplies the lattice masses by up to `θ(1)`, `θ(1/2)` and `θ(c²)` at `W`, `W/2` and `c²W`,
   so smoothness at fixed `ε` is lost.
8. **Births at an adaptive width `w′ > 1`.** Keeping `ε` over `m` steps needs
   `e^{−πw′} ≲ ε/m`. The gain is then `≍ e^{−2πw′}η² ≲ (ε/m)²η²`, too small for the step count.
9. **Drop the newborn frequency, or project to a sub-datum.** Either one loses the birth gain,
   so the ratio inequality fails.
10. **A Lean no-go for the ∀-datum interface.** This would need the uniform bound "`tbSmooth` ⇒
    `ν(0) ≤ 1 − δ₀`". The natural chains (`wt(0) ≤ Π θ(wᵢ)`, `Σ_x wt ≥ N(1−ε)`,
    `Ψ_w ≤ Ψ_{w/2}²`, Parseval) lose the needed constant when `ε` is close to `1/3`. It needs
    real Gaussian asymptotics. Not done; the numerical evidence is above.
11. **Theorem Q via the finite residue-class sums of §30.** The quotient measure `ν_{W,S,a}`
    with `S ≠ 0` has residue coefficients summed over `ℤⁿ/(L∩S)`. Its smoothness needs the
    projected lattice `πL`, which has no diagonal residue product form, so `tbP`/`tbT` do not
    extend directly.

### 32.3 Status

* **Proved:**
  * Theorem GLC for theta-Bohr data, conditional only on `ThetaQ` (`glc_theta`);
  * the countable mixture lemma;
  * the exact rank-one quotient identity;
  * phase-independence of smoothness.
* **Still assumed:** `ThetaQ`, i.e. Theorem Q on births of smooth data.
* **What closing it needs.** An enlarged data class: real phases, a quotient `S ≠ 0` and
  non-diagonal `W`, i.e. §17.1's datum. On that class:
  * the §30 spectral fields must be reproved for residue sums over `ℤⁿ/(L∩S)`;
  * Theorem Q's decomposition must be proved, generalising `tbG_mul_tbG` from one relation to a
    lattice of relations (Poisson summation over `L∩S`).
* **Interface:** use `glc_theta`, which needs re-smoothing only on reached data, not
  `glc_assembled_theta`, whose ∀-datum hypotheses appear unsatisfiable (32 short answer).

## 33. Round 33: the middle window (D_mid) (2026-12-01)

*Owner: this section's worker (§32 and `ThetaBohrQuotient.lean` belong to the Theorem Q worker).
Lean: `Erdos142Lean/CapSet/MidTransfer.lean`. Numerics: `docs/experiments/e42_mid_window.py`.
Notation of §31: `ν = (1_A ∗ β_λ)/mean = 1 + ψ`, `V = E_A ν − 1`, `f = 1_A ν ≤ ν`,
`u = log(1/α)`, and `p ≍ u`. Nothing in R1–R47 is retried.*

**Question.** (D_mid): `ν`'s non-flat mass sits on coefficients `α^C ≲ ‖ν̂‖ ≲ 1/poly(u)`. Also
state and attempt the two technical inputs of §31: the robust-count iteration for `[0,1]`-valued
functions, and a `q < 3` restriction estimate for majorants `ν`.

**Short answer.**
* **Restriction is settled at `q = 2`.** For `0 ≤ f ≤ ν`, `Σ_ξ ‖f̂(ξ)‖² = E f² ≤ E ν² = 1 + V`
  (Lean `sum_sq_le_of_le_majorant` plus Parseval). Own-density majorants have bounded `L²`
  norm, unlike prime majorants, so no `q > 2` is needed. The count error is then *linear* in the
  Fourier distance: `‖Λ(f) − Λ(g)‖ ≤ 3(1+V)‖f̂ − ĝ‖_∞` (Lean `apCount_sub_eq`; physical form
  `abs_apCount_le`).
* **Correction to §31 (precision).** "`α^{O(1)}`-pseudorandom suffices" holds for the count
  error. Building the dense model `0 ≤ g ≤ 1` is a separate cost.
  * Smoothing `f` by the Bohr set of `Spec_{η′}(f)`, `η′ ≍ α³/(1+V)`, has rank
    `≤ (1+V)α^{−6}`.
  * Keeping `g ≤ 1 + δ` then needs `‖ν̂ − δ₀‖_∞ ≤ exp(−Õ(α^{−6}))`, or `ν`'s `L²` mass on that Bohr
    set's dual `≤ δ²`.
  * For random blob fields in rank `d` this holds once `d log(1/λ) ≳ α^{−6}`, not `≳ Cu`. The
    §31 statements are amended accordingly.
* **Best angle: KM needs a moment condition on `ν`, not sup-norm pseudorandomness.**
  * KM's robust step tests `f` only through `Λ`, Bohr-piece densities and the unbalancing moment
    `E_h(E_x f(x)f(x+h))^p`.
  * For the majorant itself, `E_h(E_x ν(x)ν(x+h))^p = 1 + O(p² max‖ψ̂‖² V + λ^d e^{pV} + m_c)`,
    with `m_c` the coarse spectral mass of `ψ`.
  * So coefficients `‖ψ̂‖ ≲ 1/(u√V)` are harmless. For `V ≤ u` that is the *whole* middle window
    below Chang's threshold `u^{−3/2}`, and the near-diagonal term is small in the high-rank
    regime `d log(1/λ) ≫ uV`.
  * Higher correlations at coarse configurations reduce (Wick-type) to the additive energy of
    `ψ`'s mid spectrum. Low energy satisfies the `2p`-linear-forms condition at a level
    polynomial in `u`. High energy gives a Bogolyubov/BSG Bohr set of rank `poly(u)` carrying the
    mass, which is coherent and paid by GLC or joint peaks (§17, §30).
* **Remaining gap (T-rel).** The paid-step machinery (KM's unbalancing, sifting and lifting,
  plus the transference gain `1 + V`) must run for majorised functions `0 ≤ f ≤ ν`, where `ν`
  satisfies the `(2p, u^{−O(1)})`-linear-forms condition at coarse configurations, keeping old
  widths constant relative to `ν`. This replaces the dense-model step, which is what forces
  `exp(−α^{−O(1)})`.

### 33.1 Lean (`MidTransfer.lean`, axiom-clean, `--wfail`, in `scripts/AxiomCheck.lean`)

`apCount a b c = Σ_{x,h} a(x) b(x+h) c(x+2h)` on a finite abelian group.

| result | statement |
|---|---|
| `apCount_sub_eq` | `Λ(f,f,f) − Λ(g,g,g) = Λ(f−g,f,f) + Λ(g,f−g,f) + Λ(g,g,f−g)` |
| `apCount_eq_sum_sum` | `Λ(a,b,c) = Σ_y b(y) Σ_x a(x) c(2y − x)` |
| `abs_apCount_le` | `‖Λ(a,b,c)‖ ≤ ‖b‖₁ √(‖a‖₂² ‖c‖₂²)` (count stability in `L²`) |
| `sum_sq_le_of_le_majorant` | `0 ≤ f ≤ ν` ⇒ `Σ f² ≤ Σ ν²` (`q = 2` restriction, with Parseval) |
| `sum_mul_conv_eq_sum_sift` | `Σ_x a(x)(a ∗ k)(x) = Σ_h k(h) Σ_x a(x)a(x−h)`: `f` is a `k`-mixture of sifts |

With truncation `g′ = min(g, 1)`, `abs_apCount_le` bounds the count change by
`3 E ν² ‖g − g′‖₂` in normalised form, which is the `L²` route of the correction above.

### 33.2 Numerics (e42)

`ℤ/2²⁰`, `w = 1024`. `V` is split by coefficient size: large `‖ν̂‖ ≥ u^{−3/2}`, mid
`α³ ≤ ‖ν̂‖ < u^{−3/2}`, small `< α³`. Sifts `A_s = A ∩ (A+s)` use 16 shifts `‖s‖ ≤ w`.
`z = max‖μ̂‖ · √(size)` is the peak in noise units over `0 < ‖ξ‖ < 1/w`.

| family | `α` | `V` | large | mid | small | `z(A)` | median `z(A_s)` |
|---|---|---|---|---|---|---|---|
| random | .020 | .020 | 0 | .020 | 0 | 2.4 | 2.7 |
| random, blob contrast 2 | .015 | .073 | 0 | .073 | 0 | 4.1 | 2.7 |
| cosine potential (diffuse) | .043 | 2.30 | 1.33 | .97 | 0 | 99.2 | 45.2 |
| multiscale diffuse (6 levels) | .047 | .153 | 0 | .153 | 0 | 21.9 | 7.7 |
| greedy 3AP-free (`2¹⁷` in `2²⁰`) | .0012 | 10.3 | 8.0 | 2.3 | 0 | 33.9 | 3.5 |

* The blob and multiscale families sit entirely in the middle window.
* Single-shift sifts *lower* the noise-normalised peak in every structured family. KM's
  amplification needs order-`p` sifts after dependent random choice (§29), at density
  `α^{O(p)}`, and that is where the almost-period cost enters.

### 33.3 Angles

1. **`q = 2` restriction for own-density majorants** (Lean `sum_sq_le_of_le_majorant`).
   `Σ‖f̂‖² ≤ 1 + V`, so the `Spec_η(f)` count is `≤ (1+V)η^{−2}` and Green's `q < 3` input holds at
   `q = 2`. Technical input (ii) of §31 is settled.
2. **Linear count error** (Lean `apCount_sub_eq`, `abs_apCount_le`). By the telescoping identity
   and Hölder on the Fourier side, `‖Λ(f) − Λ(g)‖ ≤ 3(1+V)‖f̂ − ĝ‖_∞`. So a count tolerance `κα³`
   needs only `‖f̂ − ĝ‖_∞ ≤ κα³/(3(1+V))`, which is polynomial.
3. **Dense-model cost** (correction to §31). The standard construction `g = f ∗ μ_{B*}` with
   `B* = B(Spec_{η′}(f) ∪ Γ₀, ε₀)` has rank `(1+V)α^{−6}`. Then `g ≤ ν ∗ μ_{B*}`, which is
   `≤ 1 + η/μ(B*)` in sup norm, or `1 + O(‖ν ∗ μ_{B*} − 1‖₂)` after truncation. Either way `ν`
   must be uncorrelated with a Bohr set of rank `α^{−6}`. That is `exp(−Õ(α^{−6}))` for
   sup-norm pseudorandomness, beyond the KM regime (R48).
4. **Partial transference** (remove large coefficients first). The large part of `ν` (Chang
   dimension `≤ u⁴`) is captured by GLC births, and on pieces `ν ≈ const · ν_rest`. This cleans
   `ν`, but the dense-model rank in angle 3 comes from `f`'s spectrum, not `ν`'s. So it reduces
   (D_mid) to `ν` with no large coefficients and changes nothing else.
5. **Bohr-local dense model.** The test class can be cut down to what KM uses: the count,
   Bohr-piece densities of the next ambient (rank `d + O(u⁴)`) and the unbalancing moment. The
   count and the moment are polynomial forms in `f`. Testing them directly (angle 7) is cheaper
   than a dense model that fools every Bohr set of rank `α^{−6}`.
6. **Adaptive threshold over the `O(u)` steps.** Robust iteration on `g_k` with densities
   `α_k ↑` needs `Σ_k e_k/α_k³ ≤ κ/2`. Later steps tolerate `e_k ≤ κα_k³/(2u)`, which is larger,
   but the first step still needs `e_0 ≲ κα_0³/u`. Amortisation lowers the total but not the
   first-step requirement.
   * **Statement (RKM).** For `g : B → [0,1]` with `E_B g = α` and `Λ_B(g) ≤ (1 − κ)α³`, KM's
     step gives `B′` of rank `d + O(u⁴)`, old widths `× λ`, with `E_{B′} g ≥ (1 + c(κ))α`.
   * KM's proof (Hölder unbalancing, weighted sifting, dependent random choice, Chang,
     Croot–Sisask) uses only `0 ≤ g ≤ 1` and the count, so (RKM) holds as stated. The summed
     condition is `Σ_k e_k ≤ (κ/2)α_0³`.
7. **The unbalancing moment as the test** (best angle). Write `κ_ν(h) = E_x ν(x)ν(x+h) − 1 =
   Σ_ξ ‖ψ̂(ξ)‖² e(ξh)`. Over a coarse `h`, the mean of `κ_ν` is the coarse mass `m_c` and
   `Var_h κ_ν ≲ max‖ψ̂‖² V`. Near `h = 0` (`‖h‖ ≲ λρ`, measure `λ^d`) we have `κ_ν ≤ V`. Hence
   `E_h(1 + κ_ν)^p ≤ exp(p m_c + O(p² max‖ψ̂‖² V)) + λ^d e^{pV}`.
   * With `p ≍ u` the majorant passes KM's moment test whenever `max‖ψ̂‖ ≲ 1/(u√V)`, i.e.
     throughout the middle window for `V ≤ u`, in the high-rank regime.
8. **KM sifting as an `L^p` boost** (Lean `sum_mul_conv_eq_sum_sift`, e42). `f` is a
   `β_λ`-mixture of sifts. Single-shift sifts do not amplify mid coefficients (e42: noise-units
   peak `21.9 → 7.7`, `4.1 → 2.7`). Amplification to Chang's `1/2` needs order-`p` sifts, whose
   almost periods cost R16 (R49).
9. **Spectral-energy increments through `Σ‖c‖²`.** Transference converts the scale-`λ` energy
   `V = Σ‖c‖²/β̂` into density `α(1 + V)` at zero shrink. Without a dense model, energy converts
   to density only at scale `λ` (R33). So energy pays exactly when a model `g` (or a relative
   iteration, angle 11) is available.
10. **Bohr-set Chang for the mid spectrum.** Mid frequencies lie in the dual ball of `B_λ`, i.e.
    old directions at fine resolution. Local Chang gives dimension `≤ min(d, η^{−2}u)`, which is
    `d` throughout the window, so capture means a full anisotropic shrink (R30). The middle
    window is exactly where Chang is unaffordable, which is why angle 7 avoids capture
    altogether.
11. **Higher correlations and additive energy.** The `2p`-linear-forms condition for `ν` at
    coarse configurations expands into sums of `∏ ψ̂(ξ_i)` over `Σξ_i = 0` and `Σℓ_iξ_i ∈` coarse
    dual.
    * Pair terms vanish (they need coarse frequencies).
    * Triple terms are `≤ max‖ψ̂‖ · V`.
    * Non-pairing quadruples and higher are additive-energy sums of the mid spectrum.
    * Gaussian-like (Wick) fields, such as random blobs, have only pairings.
    * High additive energy gives, by BSG and Bogolyubov–Chang, a Bohr set of rank `poly(u)`
      carrying `≳ energy` of the mass, which is coherent and paid by §17 or §30.

    So (D_mid) splits: high energy is paid, and low energy leads to the moment condition, hence
    to (T-rel).

### 33.4 Status

* **Proved (Lean):**
  * the telescoping count identity and `L²` count stability;
  * `q = 2` restriction for majorants;
  * the mixture-of-sifts identity.
* **Paper:**
  * technical input (ii) of §31 is settled at `q = 2`;
  * the count error is linear in `‖f̂ − ĝ‖_∞`;
  * (RKM) is stated, with its summed error budget;
  * the dense-model cost is identified, as a correction to §31;
  * KM's moment test is passed by the whole middle window when `V ≤ u` (high rank);
  * (D_mid) splits by additive energy: high energy is coherent and paid.
* **Numerics (e42):** the blob and multiscale families are entirely mid-window. Single-shift
  sifts do not boost.
* **Refuted** (`docs/LOGLOG.md` R48–R50):
  * a generic dense model at `α^{O(1)}` pseudorandomness;
  * single-shift sifting as a mid-coefficient boost;
  * an adaptive threshold relaxing the first step.
* **Remaining gap (T-rel).** The paid-step machinery has to run for majorised `0 ≤ f ≤ ν`, with
  `ν` satisfying the `(2p, u^{−O(1)})`-linear-forms condition at coarse configurations, keeping
  old widths constant relative to `ν`. This consists of:
  * relative unbalancing (angle 7 gives the majorant side);
  * relative sifting and dependent random choice;
  * relative Croot–Sisask with constant old-width shrink;
  * the lift of §29.

  With (T-rel), low-energy (D_mid) is paid, and high-energy (D_mid) is paid by §17 or §30.

## 34. Round 35: general theta-Bohr data in Lean; Theorem Q needs a size field (2026-12-01)

**Question.** Introduce the general §17.1 datum in Lean (real phases, quotient directions, widths
from a positive semidefinite form). Reprove the spectral facts for it. Extend `tbG_mul_tbG` to a
lattice of relations, so that `ThetaQ` is discharged and `glc_theta` becomes unconditional.

**Short answer.** The datum and its spectral facts are in Lean (`ThetaBohrGeneral.lean`), along
with `glc_general` (GLC on the general type, conditional only on `GQ`) and a merge identity for
any finite family of equal frequencies.

`GQ` turns out to be dischargeable for a trivial reason. Point masses `N·1_{x₀}` (`x₀ ∈ X`) are
smooth general data with relative mass `1`, so `gqPoint` is a valid re-smoothing and
`glc_general_point` is unconditional. This exposes a gap in the GLC statement (§26, §32): it
carries no size conclusion. The content of Theorem Q is its size bound, §12(iv). That bound is
now the single remaining field, `GQSized` (`size : K · gColl d ≤ gColl (requot d θ s)`), and
`glc_general_sized` propagates it as `K^m · gColl d₀ ≤ gColl d`. `GQSized` is not discharged.

### 34.1 What is in Lean (`Erdos142Lean/CapSet/ThetaBohrGeneral.lean`, all in `AxiomCheck`)

| result | content |
|---|---|
| `GData` | Datum `wt(x) = Σ_ζ c(ζ) e(ζ·γx)` over residue classes, with phase-free masses `P t ζ` and weights `pfwt t`. Invariants: `wt, pfwt ≥ 0`, `P > 0`, `‖c‖ ≤ P₁`, `Re c(0) ≥ 2 − P₁(0)`, `P₁^t ≤ P_t` (`t ≤ 1`). Real phases and non-diagonal forms enter only through `c` and `P` |
| `sum_char_of_expansion`, `GData.sum_wt_char`, `sum_wt_ge`, `gT_le_zero`, `nrmHat_pfwt` | Fourier expansion to coset sums; denominator `Σ wt ≥ N(2 − T₁(0))`; coset mass ≤ lattice mass |
| `GData.norm_nrmHat_wt_le`, `sum_exp_half_gQ_le`, `capture`, `final_radius` | Poisson, half and capture fields, and the final radius, for general data |
| `gSmooth`, `GQ`, `glc_general` | GLC on `GData`, conditional only on `GQ` (re-smoothing of births of smooth data) |
| `GData.ofTheta`, `ofTheta_smooth_iff`, `ThetaData.wt_expand` | `ThetaData` is a `GData` with the same weight and the same smoothness |
| `gPoint`, `gPoint_smooth`, `relRatio_gPoint`, `gqPoint`, `glc_general_point` | Point masses are smooth `GData`, and `GQ` is discharged by them |
| `gColl`, `gColl_gPoint`, `GQSized`, `GQSized.reachIn_size`, `glc_general_sized` | Effective support `(Σwt)²/(NΣwt²)` (`= 1/N` at a point mass), the size field, and its propagation along the run |
| `summable_tbG_merge`, `tbG_prod_mixture` | `∏_{i≤k} G_{wᵢ}(t−aᵢ) = Σ'_j p_j G_W(t−b_j)`, with `p ≥ 0`, real `b`, `W⁻¹ = Σ wᵢ⁻¹`, summable. This is the merge for the relation lattice spanned by `eᵢ − eⱼ` |

### 34.2 Assumed or open

* The `GData` invariants for genuine §17.1 data (non-diagonal form, `S ≠ 0`) need
  multi-dimensional Gaussian Poisson summation for `wt ≥ 0` and for the coefficient formula.
  Mathlib has only the 1-D statement. Lean proves the invariants for `ThetaData` and for point
  masses.
* `GQSized` with a useful `K` (§12(iv): `c^{n+m} T^{-r}`). Two pieces are not formalised:
  * the general lattice merge (relations other than duplicates);
  * the packing count that restores smoothness after a merge narrows the widths (`W < min wᵢ`
    raises `T_W(0)`).

### 34.3 Angles tried

1. **Fourier-majorant datum** (`GData`, adopted). The spectral facts need only the invariants, so
   the §30 proofs carry over verbatim.
2. **`x`-space periodised Gaussian with a positive semidefinite form `A`.** Positivity is free,
   but the coefficients `c`, `P` need n-dimensional Poisson summation (not in Mathlib).
3. **Iterated 1-D Poisson, one coordinate at a time.** Each step leaves a Gaussian with a complex
   linear term in the remaining variables, so the induction needs complex quadratic forms. Deferred.
4. **Cholesky or diagonalisation of `A`.** The ℤⁿ-periodisation does not factor unless `A` is
   diagonal in a lattice basis. Rejected.
5. **Diagonal data with real phases.** Positivity follows from `tbG_pos`, and the class is closed
   under births and duplicate merges. Relations such as `eᵢ − 2eⱼ` or three-term relations
   produce non-diagonal forms, so the class is not closed under Theorem Q.
6. **Duplicate-relation lattice.** `tbG_prod_mixture`, by induction on `tbG_mul_tbG` with a
   product-summability argument (`summable_prod_of_nonneg`). Proved.
7. **General relation lattice.** Fibre decomposition of `Σ_{m∈ℤⁿ}` by `Bm = j`, Hermite normal
   form parametrisation of fibres, and completing the square on affine sublattices. This needs
   the n-dimensional machinery of angles 2–3. Not done.
8. **Point masses** (`gqPoint`). Discharges `GQ` outright, which shows `GQ` alone is not the
   content of Theorem Q.
9. **Excluding point masses qualitatively** (`S = 0`, saturated quotients only, `P_t(0)` bounds).
   Any exclusion that blocks angle 8 is quantitative, so a size field is needed. `gColl` was chosen
   because it is phase-free and computable from `wt`.
10. **Mixture route** (`ThetaQMix` for `GData`). The ratio is the mixture lemma, and component
    smoothness is phase-free. What remains is the same as in `GQSized`: smoothness after
    narrowing, and size.
11. **Re-widening after a merge.** Dropping the merged frequency or widening it back to `1` keeps
    `gSmooth` but changes `wt`. The resulting ratio loss is controlled by the packing count,
    which is not formalised.
12. **The ∀-datum hypothesis of `glc_assembled_theta`.** Marked superseded by `glc_theta` and
    `glc_general` in its docstring (§30 table).

### 34.4 Plain summary

The general datum, the three spectral facts and GLC for it are machine-checked. GLC as stated
can be satisfied trivially by collapsing onto a single point of `X`. A meaningful Theorem Q must
therefore say that re-smoothing keeps the measure spread out. That statement is the one
remaining named field, `GQSized`. Its proof needs multi-dimensional Poisson summation, the
general lattice merge and a packing count. Of these, only the duplicate-frequency merge is done.

## 35. Round 34: the relative paid step (T-rel) (2026-12-01)

*Setting (§33.4).* `f = 1_A ν ≤ ν`, `ν = (1_A ∗ β_λ)/mean = 1 + ψ`, `V = E_A ν − 1`, total rank
`D = (2000u + 1)M`. An old-width shrink `λ = u^{−O(1)}` over `d ≤ D` directions costs
`D log(1/λ)` log-volume, against the per-step budget `O(D)`, so "paid" means old widths shrink
by a constant factor. (T-rel) asks for a paid step for `f` under a `(2p, u^{−O(1)})`
linear-forms condition on `ν` (the low-energy branch of §33 angle 11).

### 35.1 Lean (`RelativeStep.lean`, axiom-clean, `--wfail`, in `scripts/AxiomCheck.lean`)

| theorem | content |
|---|---|
| `sum_pow_le_of_le_majorant` | `0 ≤ f ≤ ν` ⇒ `Σ fⁿ ≤ Σ νⁿ` for every `n` |
| `sum_mul_le_of_le_majorant` | `f ≤ ν`, `F ≥ 0` ⇒ `Σ f F ≤ Σ ν F` (sampling from `f` is dominated by `ν`) |
| `sum_pow_four_le_sq_mul` | `‖c i‖ ≤ m` ⇒ `Σ c⁴ ≤ m² Σ c²` (`U²` excess of `ν` `≤ max‖ψ̂‖² V`) |
| `sum_sum_pow_eq` | weighted DRC: `Σ_x (Σ_s w(s) g(s,x))^k = Σ_p (∏ w(p i)) Σ_x ∏ g(p i, x)` |
| `sum_mul_sub_sq_eq` | `Σ w = 1` ⇒ `Σ w (F − m)² = Σ w F² − m²` (sampling variance under `ν/Σν`) |
| `exists_lt_of_lt_sum_mul` | a probability-weighted average above `t` has a term above `t` |

### 35.2 Numerics (e43, `docs/experiments/e43_relative_step.py`)

`Z/N`, `N = 2²⁰`, Gaussian `β_w`, `w = 1024`. `η = max_{ξ≠0} ‖ν̂(ξ)‖`, threshold `1/(u√V)` from
§33 angle 7, `E4 = Σ_{ξ≠0} ‖ν̂‖⁴`, `mom = (1/p) log E_h (ν∘ν)(h)^p` at `p = ⌈u⌉`. `err(F, t) =
‖F(·+t) − F‖₂/‖F‖₂` at `t = 1` (sampling floor), `w/4`, `w`.

| family | `η` | threshold | `E4/(η²V)` | `mom` | `err(ν∗ν)` at `w/4`, `w` | `err(f∗f)` at `1`, `w/4`, `w` |
|---|---|---|---|---|---|---|
| random 0.02 | .014 | 1.94 | .20 | .000 | .000, .000 | .097, .097, .097 |
| blob contrast 2 | .040 | .87 | .16 | .000 | .000, .002 | .130, .130, .131 |
| multiscale diffuse | .029 | .81 | .13 | .000 | .001, .004 | .027, .074, .091 |
| cosine potential | .43 | .21 | .43 | .236 | .027, .106 | .278, .553, .631 |
| greedy 3AP-free | .97 | .046 | .40 | 1.58 | .003, .010 | .745, .738, .748 |

* The mid-window families (§33.2: blob, multiscale) meet the moment threshold with a margin of
  `22–28×`, and their `U²` excess is `≤ 0.2 η²V`.
* The two families that miss it are the ones with large-band mass (§33.2), i.e. the coherent
  branch paid by §17/§30.
* `f ∗ f` is almost periodic at shifts up to `w`, ν's own scale, at the sampling floor.

### 35.3 Angles (new; not R1–R50)

1. **Relative DRC = ν-weighted moments.** By `sum_sum_pow_eq` with `g(s,x) = f(x + s)`, the
   `k`-fold sift moments of `f` are `Σ_p ∏ w · Σ_x ∏ f(x + p_i)`. The normaliser (the same sum
   for `ν`) is a `k`-point linear form of `ν`, so the `(2p, η)` condition gives it `1 + O(η)`.
   This is the function-weight form of `KelleyMeka/RelativeSifting.lean` (set weights
   `1_X ∘ 1_X`). **Ports.**
2. **Croot–Sisask sampled from `f`.** By `sum_mul_le_of_le_majorant`,
   `E_{x∼f} F ≤ (Σν/Σf) E_{x∼ν} F`. The `L^p` sampling error is the absolute one with `α`
   replaced by the relative density `δ = Σf/Σν`, and the sample count `p ε^{−2}`
   (`RelativeAlmostPeriodicMoment.lean`) is unchanged. **Ports.**
3. **Sampling variance under `ν`.** `sum_mul_sub_sq_eq` with `w = ν/Σν` and the `q = 2`
   restriction (`Σ f² ≤ Σ ν²`) bound the per-point variance by `(1 + V)` times the absolute one,
   a sample-count factor `1 + V`. This is `O(1)` on the mid families (`V ≤ 0.17`). **Ports**
   for `V = O(1)`.
4. **Weight positivity.** KM's unbalancing and Hölder lift use a weight with `ŵ ≥ 0`. The
   relative weight `ν ∘ ν` has transform `‖ν̂‖² ≥ 0`, so `RelativeHolder.lean` /
   `RelativeUnbalancing.lean` apply once restated for function weights. With §33 angle 7 the
   majorant side of unbalancing is `1 + o(1)` (e43 `mom = 0.000` on the mid families). **Ports.**
5. **Is the `(2p, u^{−O(1)})` condition met in the mid window?** The pair terms vanish. The
   quadruple terms are `≤ η²V` (`sum_pow_four_le_sq_mul`), and `η < u^{−3/2}` in the window, so
   they are `≤ u^{−3}V`. Order-`2p` non-pairing terms are additive-energy sums. Below the energy
   threshold of §33 angle 11 they are `≤ η^{2p−4} E4`. **Met** for `V ≤ u` (e43: margin
   `22–28×`).
6. **Almost-period width.** `RelativeAlmostPeriodic.lean` puts the periods in `X − X` with
   `X ⊆ S` for an arbitrary `S`, `‖X‖ ≥ ‖S‖/(2K^{n+1})`. Sampling therefore costs density, not
   width. e43 confirms that `f ∗ f` is periodic up to shift `w` (ν's own scale) at the floor.
   **No width loss from sampling.**
7. **Relative doubling `K = ‖A + S‖/‖A‖`.** For `S` inside ν's scale and `α‖S‖ ≫ 1`, `A + S`
   fills the support of `ν`, so `K ≈ 1/α`, as in the absolute case. The majorant neither gains
   nor loses here (R53).
8. **Where the old-width loss sits.** After angles 1–7, the only width losses in the step are:
   (i) Bohr regularity at the sampling scale (`c/d`), and (ii) the Chang–Bogolyubov conversion
   of `X ⊆ S` (density `σ = K^{−O(pε^{−2})}`) into a Bohr set. Both are identical in the relative
   and absolute settings. So (T-rel) costs exactly the absolute step at ν's scale; the majorant
   adds no shrink (R51).
9. **The §29 lift in the low-energy branch.** The coarse linear forms of `ν` give
   `E_{cell} ν = 1 + O(η)` on every coarse cell, so `A` has density `α(1 + O(η))` on every
   `B_Γ`-translate. No `B_Γ` increment exists to lift to (R52). The low-energy step's increment
   is therefore fine-scale, and it is paid exactly when (ii) of angle 8 runs at constant
   old-width shrink.
10. **ν-relative to absolute increment.** An increment of `f` relative to `ν` on `x + B′`
    (`E f ≥ (1+c)α E ν`) becomes an increment of `A` once `ν` is flat on `x + B′` to within
    `1 + c/2`. Regularity of `β_λ` gives this for `B′ ⊆ B_{cαλ/d}`. That is a second `λ`-type
    shrink, so the step should be kept in ν-relative form: by `exists_lt_of_lt_sum_mul`, a
    ν-weighted increment on `B′` gives an unweighted increment on some sift translate (with
    `sum_mul_conv_eq_sum_sift`, §33).
11. **Smooth sampling scale.** Take the CS sampling set `S` to be ν's own Gaussian
    (`β_{λ/2}`) instead of a Bohr set. Regularity (i) of angle 8 is then the Gaussian's
    translation ratio `exp(O(‖t‖ ‖x‖/λ²))`, which is constant for `t` of width `cλ` along
    `O(1)` directions at a time. The loss (i) is constant along new directions, and along old
    ones whenever the increment frequencies are `O(1)`-sparse in old coordinates. This leaves
    (ii).

### 35.4 Status

* **Proved (Lean):**
  * majorised moments and majorised sampling;
  * the weighted DRC expansion;
  * the sampling-variance identity;
  * the `U²`-excess bound;
  * the averaging pigeonhole.
* **Paper:**
  * relative DRC, relative Croot–Sisask sampling, sampling variance (for `V = O(1)`) and weight
    positivity port to `f ≤ ν` at the absolute cost (angles 1–4);
  * the `(2p, u^{−O(1)})` condition holds in the mid window for `V ≤ u` (angle 5);
  * sampling has no width loss (angle 6);
  * in the low-energy branch, `A` is coarse-flat and the step is fine-scale (angle 9).
* **Numerics (e43):**
  * the mid families meet the threshold `22–28×`;
  * `U²` excess `≤ 0.2 η²V`;
  * `f ∗ f` is periodic to ν's scale.
* **Refuted** (`docs/LOGLOG.md` R51–R53):
  * relative sampling as a source or cure of the width loss;
  * the `B_Γ` lift in the low-energy branch;
  * a relative-doubling gain from the majorant.
* **Remaining gap (C).** (T-rel) reduces to one item: Chang–Bogolyubov at constant old-width
  shrink for a set `X ⊆ S` of density `σ = K^{−O(pε^{−2})}` in ν's smooth sampling measure,
  under the low-energy hypothesis that the `2p`-energy of `ν`'s mid spectrum is below the §33
  threshold.
  * Angle 11 handles the regularity part along new and sparse old directions.
  * The Lean step is the function-weight form of `RelativeSifting` / `RelativeHolder` /
    `RelativeAlmostPeriodic` (angles 1, 2 and 4).

## 36. Round 35: constant-shrink Chang–Bogolyubov (C) (2026-12-01)

*Setting (§35.4).* `X` is KM's almost-period set, of density `σ = K^{−O(pε^{−2})}` in ν's smooth
sampling measure `γ` (Gaussian, width `λ` along old coordinates, §35 angle 11). Write
`μ = 1_X γ/Σ1_Xγ` and `F = μ ∗ μ ∗ μ̃ ∗ μ̃`, so that `F̂ = ‖μ̂‖⁴ ≥ 0` and `supp F = 2X − 2X`.
Paid means: old widths shrink by a constant factor and the new rank is `≤ M ≤ 10¹⁶u⁴`.

### 36.1 Lean (`WeightedSifting.lean`, axiom-clean, `--wfail`, in `scripts/AxiomCheck.lean`)

Function-weight versions of `KelleyMeka/RelativeSifting.lean` (dependent random choice) and of
the moment cores of `RelativeHolder` / `RelativeAlmostPeriodic`, for `w = ν`, `f ≤ ν`:

| theorem | content |
|---|---|
| `sum_wSift` | `Σ_s Σ_x w(x) ∏ᵢ f(x − sᵢ) = (Σw)(Σf)^p` |
| `sum_pairs_wSift` | `Σ_s Σ_{a,b} wSift(a) wSift(b) k(b−a) = Σ_x (w∘w)(x) k(x) ((f∘f)(x))^p` |
| `exists_wSift` | weighted DRC: if `k ≥ 0` carries `≤ η` of `Q`, some sift has mass `> Q/(4(Σf)^pΣw)` and `k`-pair mass `< 4η m²` |
| `sum_wAc_mul_pow_eq`, `_nonneg` | `Σ_x (w∘w)(x)((g∘g)(x))^p = Σ_t (Σ_y w(y)∏ᵢ g(y+tᵢ))² ≥ 0` for every `p` (weight positivity, no Fourier) |
| `sum_pi_prod_mul_apply`, `sum_pi_prod_mul_mul_apply` | one- and two-coordinate marginals of a product weight `∏ π(aⱼ)` |
| `sum_pi_prod_sq_sum_eq` | `Σπ = 1`, `Σπh = 0` ⇒ `Σ_a ∏π(aⱼ) (Σⱼ h(aⱼ))² = n Σ π h²` (`L²` sampling error from `π = f/Σf`) |
| `sum_mul_cos_ge` | `c ≥ 0` ⇒ `Σ c cos θ ≥ Σ_P c(1 − θ²/2) − Σ_{¬P} c` (Bogolyubov positivity split) |

### 36.2 Numerics (e44, `docs/experiments/e44_gauss_bogolyubov.py`)

`Z/N`, `N = 2²⁰`, `γ` Gaussian of width `λ` at a random centre. Ball: `‖ξ‖ ≤ K/(2πλ)`, `K = 3`.
`E_lo`/`E_hi`: 4-energy of `μ` inside/outside the ball. `E_hi′`: the same after removing the
`n_new` outside frequencies with `‖μ̂‖ ≥ 0.1 μ̂(0)`. `cov(c) = (F/F(0))/(F_amb/F_amb(0))` at
`t = cλ`. `r = σ²M` (sampling-noise share `≈ 1/r`). `L` is a level set
`{x : ‖A ∩ [x, x+w)‖ ≥ αw}` (a proxy for KM's level sets).

| family, `λ` | `r` | `A`: `E_hi/E_lo`, `n_new`, `E_hi′/E_lo`, `cov(¼)` | random, same `σ`: `E_hi/E_lo`, `cov(¼)` | `L`: `E_hi/E_lo`, `E_hi′/E_lo`, `cov(¼)` |
|---|---|---|---|---|
| random 0.02, `16w` | 16 | .120, 28, .119, .89 | .117, .89 | .028, .002, .97 |
| blob contrast 2, `4w` | 2.5 | .80, 107748, .31, .56 | .83, .56 | .137, .001, .85 |
| blob contrast 2, `16w` | 8.5 | .229, 242, .227, .81 | .206, .83 | .062, .002, .93 |
| multiscale, `4w` | 32 | .170, 11198, .049, .84 | .053, .95 | .035, .000, .95 |
| multiscale, `16w` | 85 | .106, 1160, .040, .93 | .020, .98 | .066, .002, .98 |
| greedy 3AP-free, `16w` (`w = 128`) | 0.3 | 6.5, 586343, .131, .11 | 5.6, .18 | .361, .005, .67 |

* Once `r ≫ 1`, the blob family's `E_hi` equals the random baseline (no excess 4-energy), and
  `cov(¼) ≈ 0.8–0.9`.
* The multiscale family has excess 4-energy, which is carried by its large new frequencies;
  after removing them `E_hi′` is near the baseline.
* KM-type level sets have `E_hi′/E_lo ≤ 0.005` and `cov(¼) = 0.85–0.98`.
* The greedy set at `r < 1` is below the sampling regime (noise-dominated); it is shown for
  completeness.

### 36.3 Angles (new; not R1–R53)

1. **Bogolyubov in the Gaussian measure** (best angle). `F(t) = Σ_ξ ‖μ̂(ξ)‖⁴ cos 2πξ·t`. Let `P`
   be the ambient ball plus the new spectrum `Spec_new = {ξ ∉ ball : ‖μ̂(ξ)‖ ≥ η}`. Then
   `sum_mul_cos_ge` gives `F(t) ≥ (1 − θ_max²/2)E_P − E_rest`.
   * On the ball, `|θ| = 2π|ξ·t| ≤ Kc` for `‖t‖_old ≤ cλ`, by Cauchy–Schwarz in the
     quadratic-form (theta-Bohr) norm. This is dimension-free.
   * On `Spec_new`, we impose `‖ξ·t‖ ≤ c`.
   * So `2X − 2X ⊇ B′ = {‖t‖_old ≤ cλ} ∩ Bohr(Spec_new, c)` as soon as
     `E_rest ≤ ¼ E_P` and `Kc ≤ 1`.
   * Old widths shrink by the constant `c = 1/K`, and only the new frequencies get widths.
   * The same split with `‖e(θ) − 1‖ ≤ ‖θ‖` gives `‖F(· + t) − F‖_∞ ≤ Kc E_P + 2E_rest`, so `B′`
     is also an almost-period set of `F`, the form KM uses.
2. **Target norm.** With an `ℓ^∞` Bohr set as target, the ball phase bound is `Σᵢ‖ξᵢtᵢ‖`, which
   loses `√d` (R56). The target must be theta-Bohr (quadratic form), which matches the project's
   theta-Bohr data (§15/§17).
3. **Old directions need no Chang** (Sanders-style). The ambient frequencies enter only through
   `E_P`'s ball part. Chang is applied to `Spec_new` alone:
   `dim span Spec_new = O(η^{−2} log(1/σ))`. With `log(1/σ) = O(pε^{−2} log K) = O(u²)`, this is
   `≤ M` for `η ≥ 10^{−8}/u`. **Rank is affordable.**
4. **The condition is a 4-energy condition.** `E_rest` is the 4-energy of `μ` at coefficients
   below `η`, outside the ball. The generic bound `E_rest ≤ η² Σ‖μ̂‖² ≈ η²/(σM)` against
   `E_P ≳ 1/M` needs `η² ≲ σ`. That is classical Bogolyubov, with rank `σ^{−1}`. The
   low-energy route bounds `E_rest` directly.
5. **Noise share.** For `X` random in `γ`, `E_hi/E_lo ≈ C/r` with `r = σ²M`. Since
   `log M ≫ 2 log(1/σ)` for the Bohr sets of the iteration, noise is negligible. e44 confirms
   the `1/r` scaling (random `X`: `r = 4.3 → .39`, `r = 16 → .12`).
6. **ν's mid spectrum is inside the ball.** With `γ = β_{λ/2}`, ν's whole spectrum (in the dual
   ball of `β_λ`) lies in `γ`'s ball for `K ≥ 2`. So ν's mid window enters only `E_lo` and is
   harmless for (C). What (C) needs is low sub-`η` energy of `X` at frequencies finer than ν's
   resolution.
7. **Quotient first (Theorem Q).** Quotienting the old directions (§32 `glc_theta`) turns the
   ball into the zero frequency of the quotient. Angle 1 then becomes ordinary finite-group
   Bogolyubov with zero mode `E_lo`. This is the same statement, and it gives a Lean route
   through the existing quotient interface.
8. **`kX − kX` unconditionally.** `Σ_tail ‖μ̂‖^{2k} ≤ η^{2k−2} Σ‖μ̂‖²` removes the energy hypothesis
   once `k ≈ log(1/σ)/log(1/η) = poly(u)`. But `k`-fold almost periods compound the error to
   `kε`, so samples grow `×k²` and `σ` with them (R55).
9. **Schoen–Sisask.** Their Bohr sets in `3X` carry a radius factor `log^{−O(1)}(1/σ)` from the
   Chang step at `η = 1/polylog`, which is not constant (R54). Angle 1 avoids this by keeping
   the ambient part Gaussian.
10. **Where `X`'s energy sits** (e44). For blob and random families, `X = A` has no excess
    4-energy beyond `γ`'s ball once `r ≫ 1`. Multiscale excess is carried by its large new
    frequencies (`E_hi′` near the baseline after removing them). KM-type level sets are in the
    low-energy branch (`E_hi′/E_lo ≤ 0.005`, `cov(¼) ≥ 0.85`).
11. **High-energy branch of `X`.** `E_rest > ¼E_P` means `X` has excess additive energy below
    `η` at scales finer than ν's. That is structure of `A` at the next finer dyadic level. BSG
    gives a structured piece there, which is the §30 scale-profile situation, paid at constant
    depth (§30, as corrected in §31).
12. **Adaptive `η`.** Choose the largest `η ≥ 10^{−8}/u` with `E_rest(η) ≤ ¼E_P`. The rank cost
    is `O(η^{−2}u²) ≤ M`. Failure at `η = 10^{−8}/u` means sub-`1/u` coefficients of `X` carry
    a `≥ ¼` share of the 4-energy.

### 36.4 Status

* **Proved (Lean):**
  * function-weight sifting and the averaging identities;
  * weighted dependent random choice;
  * weight positivity for every `p` as a sum of squares;
  * product-weight marginals and the `L²` sampling error;
  * the Bogolyubov positivity split.
* **Paper:**
  * Gaussian-measure Bogolyubov at constant old-width shrink, dimension-free in the theta-Bohr
    norm, with only new frequencies getting widths (angles 1–3);
  * the rank fits in `M` for `η ≥ 10^{−8}/u`;
  * ν's mid window is harmless for (C) (angle 6);
  * the condition is a sub-`η` 4-energy bound on `X` (angle 4).
* **Numerics (e44):**
  * the blob family has no excess energy;
  * the multiscale excess sits in large new frequencies;
  * KM-type level sets are in the low-energy branch, with `cov(¼) ≥ 0.85`.
* **Refuted** (`docs/LOGLOG.md` R54–R56):
  * Schoen–Sisask radius at constant shrink;
  * unconditional `kX − kX`;
  * `ℓ^∞` Bohr targets.
* **Remaining gap (C″).** For KM's almost-period set `X`, the 4-energy of `μ = 1_Xγ` on
  coefficients below `η = 10^{−8}/u`, outside `γ`'s ball, must be at most `¼` of the energy
  on the ball plus the new spectrum. Equivalently, `X` has no excess additive energy at
  sub-`1/u` coefficients on scales finer than ν's.
  * The high-energy alternative is finer-scale structure (angle 11). It is paid at constant
    depth, and it is open when the excess is spread over `ω(1)` dyadic levels.

*Analysed in §38.* The spread case is isolated as (D_fine): old-direction sub-`η` energy of `X`.

## 37. Round 38: multi-dimensional Poisson and general §17.1 data in Lean (2026-12-03)

**Question.** Prove a finite multi-dimensional Poisson summation formula for Gaussian/theta
weights with non-diagonal width forms on `ZMod N`. Discharge the `GData` fields for genuine
§17.1 data, and the general-lattice merge plus packing count, so that `GQSized` has a useful
`K`. If it is not fully closed, leave a single precisely named remaining field.

**Short answer.** Multi-dimensional Poisson positivity and the finite residue expansion on
`ZMod N` are in Lean (`ThetaBohrForm.lean`), and so are the `GData` fields for the `S = 0`
§17.1 datum in `U D Uᵀ` coordinates (`FormData`, `GData.ofForm`). A tail bound
`form_tail_le` (the analytic half of the packing estimate) is proved. `GQSized` with a useful
`K` is not discharged: the remaining field is `FormCoordQ` (Theorem Q in coordinates).

### 37.1 What is in Lean (`Erdos142Lean/CapSet/ThetaBohrForm.lean`, all in `AxiomCheck`)

| result | content |
|---|---|
| `gauss_poisson_cos` | 1-D Poisson summation with a real shift, frequency and phase (cosine form of `Complex.tsum_exp_neg_quadratic`) |
| `gq`, `summable_gq`, `tsum_gq_cos_nonneg` | A positive-definite form in `U D Uᵀ` coordinates; the theta series is summable, and `Σ_k e^{-πq(k)} cos 2π(k·u) ≥ 0` for every real `u` (Poisson in the first coordinate, then induction on the Schur complement) |
| `formTheta`, `formTheta_expansion` | Finite multi-dimensional Poisson on `ZMod N`: the periodised form theta equals `Σ_ζ c(ζ) e((ζ·γ)x/N)`, with `c(ζ)` the residue-class tsum |
| `formP`, `formP_pos`, `formP_rpow_le`, `formCoeff`, `norm_formCoeff_le`, `re_formCoeff_zero` | Residue masses, the power-mean `P_1^t ≤ P_t` (`t ≤ 1`), and the coefficient bounds needed by `GData` |
| `FormData`, `GData.ofForm` | The §17.1 datum with `S = 0`, real phases, and a non-diagonal width form; all `GData` fields are proved, so Poisson, half, capture and `glc_general` apply |
| `form_tail_le` | If `π q(k) ≥ T²` for `k ≠ 0`, the off-origin mass is `≤ e^{-T²/2}` times the half-width theta |
| `FormCoordQ` | The remaining field: a size-controlled re-smoothing of births of smooth `FormData` |

The first milestone was the Poisson positivity (`c0c9a8d`); the second was `FormData` as `GData`
and the finite expansion (`f5b2670`).

### 37.2 Assumed or open

* `FormCoordQ`, with a useful `K` (Theorem Q(iv): `Q' ≥ Q · ∏β · T^{-r}`). The intended
  construction is: complete short primitive relations to a unimodular basis, re-factor the
  form in `U D Uᵀ` coordinates, sum out the relation coordinates by `gauss_poisson_cos` (fibre
  merge), and restore smoothness by `form_tail_le` at threshold `T`. What is not formalised is
  the unimodular completion (and the transport of Mathlib's `LDL` decomposition into `gq`)
  together with a packing count that produces a useful `K` rather than an abstract tail.
* The `S ≠ 0` datum, as the `β → ∞` limit of `S = 0` measures with `W` scaled by `1/β` on `S`.
* An explicit dual form `q*` (the full Poisson identity, not just positivity).

### 37.3 Angles tried

1. **Fourier-majorant `GData` (§34).** The spectral facts need only the invariants; adopted as
   the interface for §17.1 data.
2. **`x`-space periodised Gaussian with a positive-definite form `A`.** Positivity is free, but
   the coefficients need n-dimensional Poisson summation. Deferred in favour of angle 3.
3. **Iterated 1-D Poisson on a `U D Uᵀ` form (adopted).** The first coordinate appears in only
   one square; `gauss_poisson_cos` plus induction on the Schur complement gives
   `tsum_gq_cos_nonneg`.
4. **Mathlib `LDL` / Cholesky.** Every positive-definite matrix has an LDL factorisation
   (`Matrix.PosDef`, `LDL.lower_conj_diag`). The transport of that factorisation into `gq` is
   not written, so `FormData` is the §17.1 datum *in coordinates*.
5. **Diagonal data with real phases only.** Positivity is `tbG_pos`, but the class is not
   closed under relations other than equal frequencies.
6. **Full n-dimensional Poisson identity** (an explicit dual form `q*`). The 1-D cosine identity
   and n-D positivity are proved; the dual form is not assembled.
7. **Residue regrouping as finite Poisson on `ZMod N` (adopted).** `formTheta_expansion` is the
   Fourier expansion used by `GData.wt_eq`.
8. **Point masses (`gqPoint`, §34).** `GQ` alone is vacuous; the content is a size field.
9. **Duplicate-frequency merge (`tbG_prod_mixture`, §34).** The lattice spanned by `eᵢ − eⱼ`
   only.
10. **Fibre merge after a relation is placed in the first coordinate.** 1-D Poisson is ready;
    a primitive vector must still be completed to a basis of `ℤⁿ`.
11. **Packing count `(2j+3)^n`.** `form_tail_le` is the analytic half; the packing number that
    turns `λ₁ ≥ T` into a useful `K` (e.g. `T^{-r}`) is not formalised.
12. **Lattice-free tail (`theta_tail_le` style).** `form_tail_le` is the form-valued analogue of
    `exp_tail_le_halving`; converting the half-width theta into a product bound is the same
    extra `log(1/width)` cost as in §12.
13. **`S ≠ 0` as a `β → ∞` limit.** Not formalised. Point masses arise from non-saturated full
    quotients; excluding them is a size statement (`FormCoordQ`).
14. **Re-widening after a merge.** Keeps smoothness but costs relative mass, again by the
    packing count.

### 37.4 Plain summary

The general §17.1 datum with a non-diagonal width form and real phases, in `U D Uᵀ`
coordinates and with `S = 0`, is now a machine-checked `GData`. Its spectral facts and the
finite Poisson expansion on `ℤ/N` are proved, as is a tail bound for short-vector-free forms.
What remains of Theorem Q is one named field, `FormCoordQ`: re-smoothing a birth of such a
datum while keeping a definite fraction of its effective support. The 1-D Poisson step needed
for a fibre merge is in place; the missing pieces are putting a short relation into
coordinates and turning the tail bound into a useful size factor `K`.


## 38. Round 36: sub-`η` 4-energy across dyadic levels (C″) (2026-12-03)

*Setting (§36.4).* `μ = 1_X γ/Σ`, `X` KM's almost-period set of density `σ` in the Gaussian
`γ` of width `λ`. `E_P` is the 4-energy of `μ` on `γ`'s ball plus `Spec_new` (`‖μ̂‖ ≥ η`), and
`E_rest` is the 4-energy outside the ball on coefficients `< η`. (C″) is `E_rest ≤ ¼ E_P` at
`η = 10^{−8}/u`. Write `e_j` for the share of `E_P` in the annulus
`2^j K/(2πλ) < ‖ξ‖ ≤ 2^{j+1} K/(2πλ)` on those coefficients, so `E_rest/E_P = Σ_j e_j`.

### 38.1 Lean (`EnergyRefine.lean`, axiom-clean, `--wfail`, in `scripts/AxiomCheck.lean`)

| theorem | content |
|---|---|
| `sum_filter_pow_four_le` | 4-energy on `‖c‖ < η` is `≤ η²` times the 2-energy there |
| `exists_ge_sum_sq_div` | `L²` to `L^∞`: some `i` has `d i ≥ (Σ w d²)/(Σ w d)` |
| `pow_mul_log_le` | `σ K^n ≤ 1`, `K > 1` ⇒ `n log K ≤ log(1/σ)` (refinement depth) |
| `card_filter_mul_log_le` | `∏(1 + e_j) ≤ R` ⇒ at most `log R / log(1 + c)` indices have `e_j ≥ c` |
| `exists_le_of_sum_le` | some level has `e_j ≤ (Σ e)/J` (multi-scale pigeonhole) |

### 38.2 Numerics (e45, `docs/experiments/e45_energy_levels.py`)

`Z/N`, `N = 2²⁰`, `λ = 16w`, `K = 3`. `raw` is `E_rest/E_P` at `η = 0.1` ((C″) needs `≤ ¼`).
`sub` is the excess over a random set of the same `γ`-density, at `η = 0.1, 0.03, 0.01`.
`chk` is `E_rest / (η² E_{2,rest})` at `η = 0.03` (`≤ 1` by `sum_filter_pow_four_le`).
`L` and `T` are the same KM-type proxies as in e44 (`T` is a superlevel set of `1_A ∘ 1_A`).

| family, `X` | `σ` | `raw` | excess at `0.1`, `0.03`, `0.01` | `chk` |
|---|---|---|---|---|
| random 0.02, `A` | .020 | .120 | −.002, .000, .000 | .60 |
| random 0.02, `L` / `T` | .44 / .13 | .003 / .003 | `.003/.001`, `.000`, `.000` | .33 / .29 |
| blob contrast 2, `A` | .015 | .197 | +.011, −.001, .000 | .62 |
| blob contrast 2, `L` / `T` | .48 / .23 | .001 / .001 | `.001/.000`, `.000`, `.000` | .30 / .19 |
| multiscale, `A` | .049 | .034 | +.014, −.004, .000 | .44 |
| multiscale, `L` / `T` | .59 / .16 | .001 / .005 | `.001/.003`, `.000`, `.000` | .33 / .20 |
| greedy 3AP-free, `A` / `L` / `T` | .005 / .14 / .20 | .007 / .003 / .011 | all `≤ .006` in abs. | `.66 / .32 / .51` |

* Every row has `raw ≤ 0.20 < ¼`. The KM-type sets `L`, `T` have `raw ≤ 0.011`.
* Excess over random is `≤ 0.014` at `η = 0.1` and `≈ 0` at `η ≤ 0.03`, on all eight annuli
  (`j = 0..7`). There is no spread energy in these families.
* `chk ≤ 0.66 ≤ 1`, as the Lean bound requires.

### 38.3 Angles (new; not R1–R56)

1. **Sub-`η` 4-energy is an `L²` fluctuation.** By `sum_filter_pow_four_le`,
   `E_rest ≤ η² E_{2,rest}`. Failing (C″) therefore means a definite 2-energy of `μ` outside
   the ball. In physical space that is the variance of `X` on a partition finer than `λ`, and
   `exists_ge_sum_sq_div` gives a cell whose density is at least the `L²`/`L¹` ratio. This is a
   fine-scale density jump of `X`, and, because `X` consists of almost periods, of `A`.
2. **New versus old frequencies** (best angle). Split the sub-`η` mass into frequencies in new
   directions and frequencies that refine old directions (finer resolution of the ambient
   Bohr set).
   * In new directions, a concentrated mass has Chang rank `O(η^{−2} log(1/σ))`, already
     budgeted for `η ≥ 10^{−8}/u` (§36 angle 3). A diffuse mass is the noise floor of §36
     angle 5 (e45: excess `≈ 0` on every mid-window family).
   * In old directions, a jump at one or a constant number of dyadic levels is the
     constant-depth case of the scale profile, paid by §30 as corrected in §31.
   * What remains is old-direction mass spread over `ω(1)` levels.
3. **Telescoping potential.** A refinement that produces a density factor `1 + Ω(e_j)` raises
   a potential `Φ = log(density)` by `log(1 + Ω(e_j))`. Since densities stay `≤ 1`,
   `Σ log(1 + e_j) ≤ log(1/σ)` and `card_filter_mul_log_le` bounds the number of levels with
   `e_j ≥ c` by `log(1/σ)/log(1 + c) = O(u²)`. Definite-size levels cannot be arbitrarily
   numerous; the leftover is a cascade with every `e_j < c`.
4. **BSG in the Gaussian measure.** If `E_rest` is large, Balog–Szemerédi–Gowers for the
   measure `μ` gives `X′ ⊆ X` with small doubling relative to `γ`. Bogolyubov on `X′` produces
   a Bohr set at the scale of the energy. This is paid if the new frequencies of `X′` are few
   (angle 2), and is a fine old-width shrink if they refine old directions — the same split.
5. **Adaptive `η`.** Walking `η` down from `1/2` to `10^{−8}/u`, either some admissible `η`
   already satisfies (C″), or there is a first failure, at which a `≥ ¼` share of the 4-energy
   sits in a single coefficient band. A genuine cascade (no jump) is exactly the spread case
   of angle 2.
6. **Inheritance from ν.** For scales coarser than `λ`, `f ≤ ν` is already almost periodic
   along old directions, so `X − X` consists of almost periods and does not create coarse
   old-direction energy. Below `λ`, ν has no mid-window coefficients (it is resolved at `λ`)
   and is silent: it neither forces nor forbids fine energy of `X` (R57).
7. **Multi-scale pigeonhole.** `exists_le_of_sum_le` finds a quiet level, which is the wrong
   direction. The useful form is the complement: if `Σ e_j > ¼`, some annulus has
   `e_j > 1/(4J)`. A one-level increment of this size, with a shrink of `2` (one dyadic step
   from the *current* width), is paid as a gain only when `1/(4J) ≥ 1/2000`, i.e. `J ≤ 500`.
   That covers `J = O(log u)` (the annuli between `λ = u^{−O(1)}` and constant width), but not
   an exponentially long cascade.
8. **Bloom–Sisask boosting.** Boosting many weak correlations, or a `1/J`-increment, up to a
   constant increment, requires a further width shrink that depends on the boost and is not
   a constant factor when the starting increment is `o(1)` (R58).
9. **One-shot shrink to the finest energetic annulus.** This captures the whole cascade in a
   single Bohr set of old width `2^{−J}λ`, at log-volume cost `D J`. It is paid only for
   `J = O(1)`, which is the constant-depth case already treated (R59).
10. **Refinement depth.** If each taken high-energy step has a definite density factor `K > 1`,
    `pow_mul_log_le` gives at most `O(log(1/σ)/log K)` such steps. That is `O(u²)` in the
    worst case, which would overflow the per-step rank budget `M` if every step added rank `M`.
    Nested (scale-profile) steps share frequencies and do not accumulate rank this way; a
    non-nested sequence of definite steps is paid only if each adds `o(M/u²)` frequencies, or
    if their number is `O(1)`.
11. **e45 and the spread hypothesis.** In every mid-window and KM-type example, the excess is
    at the noise floor on all eight annuli. The spread cascade is not seen in these families;
    it remains a structural possibility for a general almost-period set.

### 38.4 Status

* **Proved (Lean):**
  * the sub-`η` 4-energy / 2-energy comparison;
  * the `L²` to `L^∞` density jump;
  * the refinement-depth and level-counting bounds;
  * the multi-scale pigeonhole.
* **Paper:**
  * (C″) splits by new versus old frequencies (angle 2);
  * new-direction mass is either noise or low-rank, hence paid;
  * old-direction mass at constant depth is paid by §30/§31;
  * a telescoping potential caps the number of definite-size levels (angle 3).
* **Numerics (e45):** `raw ≤ 0.20` for every test set, `raw ≤ 0.011` for KM-type `L` and `T`,
  and no excess in any of the eight annuli.
* **Refuted** (`docs/LOGLOG.md` R57–R59):
  * inheritance of ν's low energy to scales finer than `λ`;
  * Bloom–Sisask boosting of `o(1)` increments at constant shrink;
  * a one-shot shrink to the finest energetic annulus, for `J = ω(1)`.
* **Remaining gap (D_fine).** (C″) reduces to old-direction sub-`η` 4-energy of `X`, spread
  over `ω(1)` dyadic scales finer than ν's, with each per-level share too small for a one-level
  paid increment. This is the scale-profile form of (D) inside the almost-period set.

*Analysed in §39.* Low-dimensional cascades are paid by shrinking those directions; the leftover is a full-rank faint cascade (D_full).

## 39. Round 37: a uniform tool for the fine-scale cascade (D_fine) (2026-12-03)

*Setting (§38.4).* `X` is KM's almost-period set, and (D_fine) is a faint cascade of
old-direction sub-`η` 4-energy of `μ = 1_X γ` across `J = ω(1)` dyadic scales finer than ν's,
with each per-level share `e_j` too small for a one-level paid increment, but `s = Σ e_j`
large enough to break (C″). This is the same scale-profile shape as (D) in §20, §30, §31 and
§38. The aim is a uniform tool that treats the cascade as one object.

### 39.1 Lean (`CascadeCombine.lean`, axiom-clean, `--wfail`, in `scripts/AxiomCheck.lean`)

| theorem | content |
|---|---|
| `apCount_add`, `apCount_sum` | `Λ` is linear in each slot, so a Littlewood–Paley split `f = Σ_j f_j` expands `Λ(f)` as `Σ_{j,k,ℓ} Λ(f_j, f_k, f_ℓ)` |
| `one_add_le_one_add_div_pow` | `1 + s ≤ (1 + s/J)^J` for `s ≥ 0`, `J ≥ 1` (combining `J` equal increments) |
| `prod_one_add_le_pow_card` | `∏(1 + a_i) ≤ (1 + (Σ a)/#s)^{#s}` (AM-GM): for a fixed total, the product of density factors is maximised when the mass is spread equally |
| `sum_mul_weighted_eq` | `Σ_x f(x) (Σ_j w_j k_j)(x) = Σ_j w_j Σ_x f(x) k_j(x)`: a mixture of kernels sees the weighted average |
| `sum_pow_filter_add` | 4-energy is additive over a partition of frequencies |

### 39.2 Numerics (e46, `docs/experiments/e46_cascade_3ap.py`)

`Z/N`, `N = 2²⁰`, `J = 8` lacunary frequencies `2^j f_0` with `f_0 = N/λ`, `λ = 16w`.
`3AP = Λ/(α³ N²)` (FFT identity; random baseline `≈ 1`). `pk` is the mean of `‖Â(2^j f_0)‖/Â(0)`
over the `J` tones; `share` is those tones' share of `Σ_{ξ≠0} ‖Â‖⁴`.

| family, `ε` | `3AP` | `pk` | `share` |
|---|---|---|---|
| Riesz density, `0.10` / `0.25` / `0.40` | 1.002 / 1.041 / 1.233 | .052 / .140 / .242 | `.50 / .50 / .48` |
| Riesz Bernoulli, same `ε` | 1.002 / 1.042 / 1.230 | .052 / .140 / .242 | `.013 / .29 / .45` |
| random-phase Bernoulli, same `ε` | 1.000 / 1.001 / 0.999 | .019 / .044 / .070 | `.000 / .006 / .041` |
| random `0.02` | 1.001 | .006 | .000 |
| greedy 3AP-free | 0 | .029 | .000 |
| greedy-on-riesz, `ε = 0.10` / `0.25` / `0.40` | 0 | .190 / .190 / .190 | .001 |

* An aligned Riesz cascade carries equal mass at all `J` tones (`pk ≈ ε/2`) and a 3AP excess
  that grows with `ε`. At the faint value `ε = 0.10` (`pk = 0.052`, under `η = 0.1`) the excess
  is `0.2%`.
* Random phases cancel both the 3AP excess and almost all of the 4-energy (`share ≤ 0.041`).
  An uncorrelated cascade is not an `E_rest` obstruction.
* A 3AP-free subset of the Riesz superlevel inherits a cascade at all eight tones, but the
  `0`-`1` cut amplifies the coefficients to `pk ≈ 0.19`, above `η`. This is a 3AP-free cascade,
  not a sub-`η` one. At this size, 3AP-free sets are too sparse for a sub-`η` construction to
  rise above the noise floor `1/√‖A‖`.

### 39.3 Angles (new; not R1–R59)

1. **A mixture of dyadic kernels sees the average.** By `sum_mul_weighted_eq`, the test
   `γ_* = Σ_j w_j β_{λ_j}` correlates as `Σ w_j V_j`. If each `V_j` is `s/J`, the mixture
   sees `s/J`, not `s`. A sum of Gaussians does not aggregate the cascade into one increment
   (R60).
2. **A product (Riesz) majorant sees the cumulative gain.** `one_add_sum_le_prod` and
   `prod_one_add_le_pow_card` give `1 + s ≤ ∏(1 + e_j) ≤ (1 + s/J)^J`. The product is
   maximised when the mass is spread equally, and `one_add_le_one_add_div_pow` says this is
   at least the total additive gain (and up to `e^s`). e46's Riesz density realises this:
   equal `pk` at all tones, and a 3AP / spectral cascade. The catch is the cost: the product
   is almost periodic only at the finest scale, so a step against it shrinks old widths by
   `2^{−J}`, which is R59.
3. **§31 power-`θ` tilt on the cascade.** Tilting a coarse blob field to `ν_θ ∝ D^θ` amortised
   a `1 + O(1/J)` drift at polynomial `L²` cost (§31 angle 7). The same tilt of a lacunary
   `J`-factor Riesz product has spectrum consisting of all sums `Σ ε_j ξ_j` with
   `‖ε_j‖ ≤ O(θ)`, of size `(O(θ))^J`, exponential in `J` (R62). The polynomial-rank
   amortisation does not carry over to a fine lacunary cascade.
4. **Littlewood–Paley expansion of the count.** By `apCount_sum`,
   `Λ(f) = Σ_{j,k,ℓ} Λ(f_j, f_k, f_ℓ)`. The doubling map sends annulus `j` to `j+1`, so the
   resonant terms are the diagonals `(j,j,j)` and the adjacent triples `(j,j,j+1)`. A
   3AP-free *function* would force these to cancel in the sum. e46 shows that a 3AP-free
   *set* can sit inside a cascading density and keep the tones (greedy-on-riesz), so the
   expansion does not forbid a cascade. At sub-`η` the same construction is inconclusive
   (the `0`-`1` cut leaves the faint regime).
5. **A square-function lower bound from 3AP-freeness?** The strong form — that a large
   Littlewood–Paley square function in old directions forces many 3APs — is not borne out:
   greedy-on-riesz is 3AP-free and has `pk ≈ 0.19` at all eight tones. There is no such
   obstruction to use as a tool (R63).
6. **Heath-Brown / Szemerédi combination.** `one_add_le_one_add_div_pow` turns `J` increments
   of size `s/J` into a gain of at least `1 + s`. Taken as a single compound step this is the
   one-shot shrink to the finest annulus, at log-volume cost `D J` (R59 again). Combination
   improves the gain bookkeeping, not the shrink cost.
7. **Arithmetic regularity / energy increment across scales.** `sum_pow_filter_add` says
   4-energy is strictly additive over a frequency partition: `E_4 = Σ_j E_{4,j}`. A `U²`
   energy-increment lemma therefore cannot bound the number of faint levels by anything
   stronger than `Σ e_j` itself (R61). A definite-threshold regularity lemma is already
   `card_filter_mul_log_le` in §38, and it leaves the faint cascade untouched.
8. **Dimensional reduction of the cascade** (best angle). The constructed cascade, and any
   cascade whose 4-energy lies in a low-dimensional subspan of the old dual (a few rays
   `2^j ξ_i`), is paid by shrinking *those* `r` old directions to the finest energetic
   width, at log-volume cost `r J`. This is affordable whenever `r J = O(D)`, in particular
   for `r = O(1)` or `r = O(D/J)`. Local Chang / BSG on the fine old spectrum of `X` is the
   test: if the mass is concentrated on a low-rank subset of `span(Old)`, only those
   directions are narrowed. e46 is one-dimensional, hence in the paid case.
9. **Compatibility with 3AP-freeness, as a construction.** e46 does not rule out (D_fine),
   and it does produce 3AP-free sets with a cascade of large coefficients (greedy-on-riesz,
   `pk ≈ 0.19`). A sub-`η` 3AP-free cascade was not produced at this size (the superlevel
   cut leaves the faint regime, and 3AP-free sets are too sparse for a soft tilt to clear
   the noise floor). The low-dimensional large-coefficient examples are paid by angle 8.
10. **Independent random phases.** e46's random-phase family has `3AP ≈ 1` and
    `share ≤ 0.041`. Uncorrelated fine energy does not accumulate 4-energy, so it does not
    break (C″). The dangerous cascade is a *coherent* one (aligned phases, or a common
    subspan of the old dual).
11. **Full-rank coherent cascade.** After angles 8–10, (D_fine) shrinks to a coherent
    old-direction cascade whose fine spectrum spans a rank-`ω(D/J)` subset of the old
    dual, with sub-`η` coefficients at `ω(1)` scales. This is the full-dimensional
    scale-profile of (D), now written as (D_full).

### 39.4 Status

* **Proved (Lean):**
  * multilinearity of the 3AP form, hence the Littlewood–Paley expansion of `Λ`;
  * the equal-increment combination `1 + s ≤ (1 + s/J)^J`;
  * the AM-GM bound on a product of density factors;
  * the mixture identity for a sum of test kernels;
  * additivity of 4-energy over a frequency partition.
* **Paper:**
  * a sum of dyadic kernels does not aggregate the cascade (angle 1);
  * a Riesz product does, at the cost of the finest width (angle 2);
  * the §31 tilt has exponential spectrum on a lacunary cascade (angle 3);
  * low-dimensional cascades are paid by shrinking those directions (angle 8).
* **Numerics (e46):**
  * aligned Riesz cascades carry equal mass at all tones, with a 3AP excess that grows
    with `ε` (`+0.2%` at faint `ε = 0.10`, `+23%` at `ε = 0.40`);
  * random phases cancel 3APs and 4-energy;
  * a 3AP-free superlevel subset inherits a large-coefficient cascade (`pk ≈ 0.19`).
* **Refuted** (`docs/LOGLOG.md` R60–R63):
  * aggregating the cascade by a sum of dyadic Gaussians;
  * a `U²` energy-increment bound on the number of faint levels, stronger than `Σ e_j`;
  * the §31 polynomial-rank tilt, on a lacunary cascade;
  * a square-function lower bound from 3AP-freeness that would forbid the cascade.
* **Remaining gap (D_full).** (D_fine) reduces to a coherent, full-rank (rank `ω(D/J)` in
  the old dual) faint sub-`η` cascade of `X` across `ω(1)` dyadic scales finer than ν's.
  Low-dimensional and uncorrelated cascades are paid or harmless.

*Analysed in §40.* Coherence plus 4-energy makes the fine spectrum a Freiman object; (D_full) is a fine approximate Bohr set or GAP of rank `ω(D/J)`.

## 40. Round 38: the full-rank coherent cascade (D_full) (2026-12-03)

*Setting (§39.4).* (D_full) is a coherent old-direction sub-`η` 4-energy cascade of
`μ = 1_X γ`, whose fine frequencies span a rank-`ω(D/J)` subset of the old dual, across
`J = ω(1)` dyadic scales finer than ν's. Uncorrelated and low-dimensional cascades were
paid or harmless in §39.

### 40.1 Lean (`CascadeRank.lean`, axiom-clean, `--wfail`, in `scripts/AxiomCheck.lean`)

| theorem | content |
|---|---|
| `exists_max_sum_card` | a heaviest `k`-element subset exists |
| `sum_max_card_ge` | the heaviest `k` parts sum to at least `(k / n)` of the total |
| `Dissociated.subset` | a subset of a dissociated set of characters is dissociated |
| `exists_relation_of_not_dissociated` | a non-dissociated set of characters admits a nontrivial `{0, ±1}`-relation |

### 40.2 Numerics (e47, `docs/experiments/e47_fullrank_cascade.py`)

`Z/N`, `N = 2²⁰`, `R = 8` incommensurate rays, `J = 6` lacunary tones per ray
(`2^j f_r`, `f_r ≈ N/λ`). `rays` is the number of rays whose mean `‖Â‖` is at least half
the overall `pk` (an effective-rank count, meaningful once `pk` is above the noise floor).
The table is for the faint amplitude `ε = 0.10`. (At `ε = 0.25` the 48-factor product is
peaked and leaves the faint regime.)

| family | `3AP` | `pk` | `share` | `rays` |
|---|---|---|---|---|
| multi-ray Riesz density | 1.050 | .075 | .45 | 8/8 |
| Riesz Bernoulli | 1.036 | .071 | .18 | 8/8 |
| random-phase Bernoulli | 1.000 | .010 | .000 | (noise) |
| greedy-on-riesz | 0 | .100 | .001 | 8/8 |
| random `0.02` | 1.000 | .007 | .000 | (noise) |
| greedy 3AP-free | 0 | .031 | .000 | (noise) |

* A coherent 8-ray cascade at `pk ≈ 0.07 < η = 0.1` exists as a density and as a Bernoulli
  set, with a modest 3AP excess (`+3.6%` to `+5.0%`). All eight rays carry comparable mass:
  the span has dimension `R = 8`, not `R J = 48`.
* Random phases again cancel 3APs and 4-energy.
* A 3AP-free subset of the Riesz superlevel keeps all eight rays at `pk ≈ 0.10`, at the
  sub-`η` threshold rather than comfortably below it (the `0`-`1` cut amplifies, as in e46).
  This does not rule out a sub-`η` 3AP-free full-rank cascade, and it does not construct one
  with a margin.

### 40.3 Angles (new; not R1–R63)

1. **Freiman structure of the fine spectrum** (best angle). Coherence across many directions
   and scales, together with a large `E_rest`, means the fine support `Σ` in the old dual has
   high additive energy. If `Σ` is dissociated, `exists_relation_of_not_dissociated` fails and
   Chang (`chang_card`, with `Dissociated.subset` for any subset of the union of levels)
   bounds `‖Σ‖`. If `Σ` is not dissociated, it has a nontrivial `{0, ±1}`-relation, and
   Balog–Szemerédi–Gowers plus the polynomial Freiman–Ruzsa theorem (Gowers–Green–Manners–Tao)
   place a large piece of `Σ` in a generalized arithmetic progression of some rank `r`.
   * If `r = O(D/J)`, the piece is paid by shrinking those directions (§39 angle 8).
   * PFR finds the genuine rank: it does not collapse a rank-`r` box to a lower rank.
   * So (D_full) is exactly the case that the fine spectrum is an approximate Bohr set or
     GAP of rank `ω(D/J)` in the old dual.
2. **Chang counts dimension once, not per level.** The lacunary tones `2^j ξ_i` all lie in
   the `r`-dimensional real span of the `ξ_i`. A dissociated subset of the union of levels is
   dissociated (`Dissociated.subset`), and `chang_card` applies to the union at a single
   threshold. e47 confirms the effective rank is `R = 8`, not `R J = 48`. The unpaid currency
   is the width cost `r J`, not a rank cost of `r J` new frequencies.
3. **Almost-period closure does not force a low-rank fine spectrum.** `X ⊆ S` and
   `X + X ⊆ S − S`, and `S − S` already sits in the coarse almost-period set of width `λ`.
   Any subset of `S` satisfies the same inclusion, so the constraint does not restrict the
   fine structure of `X` (R64).
4. **Sum-over-directions pigeonhole.** By `sum_max_card_ge`, the heaviest `k` directions
   carry at least `(k / D)` of the mass. A constant share on `O(D/J)` directions holds when
   the mass is concentrated, which is the paid case. When the mass is equidistributed, a
   constant share needs `k ≥ c D` directions, which is (D_full) itself whenever
   `c D = ω(D/J)`. The pigeonhole isolates (D_full) as the equidistributed case; it does not
   pay it.
5. **Iterated pigeonhole.** Peeling off a paid `O(D/J)`-rank piece, repeatedly, takes
   `Ω(J)` peels when the mass is uniform, and shrinks every old direction to the finest
   scale. The total log-volume cost is again `Θ(D J)`, unpaid (R65).
6. **Nested Bohr sets and GLC.** After angle 1, (D_full) is a fine approximate Bohr set of
   rank `ω(D/J)` (or a dense subset of one). This is the native setting of GLC, and a single
   shrink of those widths by `2^{−J}` writes the increment in theta-Bohr data. The shrink
   still costs `ω(D)` in log-volume, so GLC applies in form but does not pay the step
   (R66).
7. **(D_full) is the scale-profile form of (D), on `X`.** A high-rank narrower copy of the
   ambient Bohr set is exactly the scale-profile situation of §20 / §30 / §31, now located
   on the almost-period set rather than on `A` itself. Tools already developed for (D) apply
   in this language; the unpaid shrink is the same.
8. **e47: a multi-ray faint cascade exists.** An 8-ray Riesz product at `ε = 0.10` is a
   coherent, full-rank (in this 1-D model), sub-`η` cascade (`pk ≈ 0.07`), with a modest
   3AP excess. A 3AP-free superlevel subset keeps all eight rays, at `pk ≈ 0.10`. No
   comfortable sub-`η` 3AP-free construction was obtained at this size, and none was ruled
   out.
9. **Coherence is essential.** The 8-ray random-phase family has `3AP = 1` and
   `share = 0`, as in e46. A full-rank but uncorrelated fine spectrum is not an `E_rest`
   obstruction.
10. **Soft sampling keeps the faint regime, the hard cut does not.** The Bernoulli sample
    of the 8-ray density stays at `pk ≈ 0.07` and is not 3AP-free (`+3.6%`). The `0`-`1`
    superlevel leaves the faint regime, as in e46. A soft tilt of a 3AP-free set remains
    too sparse at this size for the cascade to clear the noise floor.
11. **Width, not rank, is the binding cost.** Chang and PFR together say the number of
    *new* frequencies needed is the dimension of the span, counted once across scales.
    What remains unpaid is narrowing `ω(D/J)` *old* widths by a factor `2^{−J}`.

### 40.4 Status

* **Proved (Lean):**
  * existence of a heaviest `k`-set, and the `(k / n)`-share pigeonhole;
  * dissociated sets are downward closed;
  * a non-dissociated spectrum has a nontrivial `{0, ±1}`-relation.
* **Paper:**
  * coherence plus 4-energy makes the fine spectrum a Freiman object;
  * (D_full) is a fine approximate Bohr set or GAP of rank `ω(D/J)` in the old dual
    (angle 1);
  * Chang counts that rank once across scales (angle 2);
  * this is the scale-profile form of (D), on `X` (angle 7).
* **Numerics (e47):** an 8-ray faint Riesz cascade exists (`pk ≈ 0.07`, all eight rays);
  random phases cancel it; a 3AP-free superlevel subset keeps all eight rays at
  `pk ≈ 0.10`.
* **Refuted** (`docs/LOGLOG.md` R64–R66):
  * almost-period closure as a low-rank constraint on the fine spectrum of `X`;
  * iterated direction-pigeonhole as a payment of the equidistributed case;
  * GLC as a paid step on a high-rank fine Bohr set.
* **Remaining gap (D_full).** A coherent, faint, sub-`η` cascade of `X` whose fine
  spectrum is an approximate Bohr set or GAP of rank `ω(D/J)` in the old dual, across
  `ω(1)` scales finer than ν's. Equivalently: the scale-profile form of (D), on the
  almost-period set. Low-dimensional, uncorrelated, and large-coefficient cases are paid
  or harmless.


## 41. Round 39: literature on iterated Bohr width, and a method-limit for (D_full) (2026-12-03)

Rounds 20–38 reduce to the same core: the scale-profile form of (D), now
(D_full), a high-rank fine Bohr or GAP structure on the almost-period set `X`,
in which narrowing `ω(D/J)` old widths by `2^{−J}` is unpaid. This section does
two things. (A) records a prior-art check, with arXiv links, of how the
standard Bohr-set arguments treat iterated width shrink, and of the current
best bounds. (B) builds, on paper and in e48, the strongest explicit
configuration in the (D_full) shape, and states a method-limit carefully: a
limit for this style of Bohr iteration, not an impossibility of a
`log log`-free bound.

### 41.1 What was checked

The following primary sources were consulted on 2026-12-03, via their arXiv
abstract pages and, where quoted below, the HTML body. Later improvements on
Raghavan were searched for and not found. Secondary summaries (Wikipedia and
citing abstracts) were compared with the theorems in the papers themselves
and are not the source of the statements here.

* Kelley–Meka, *Strong Bounds for 3-Progressions*,
  [arXiv:2302.05537](https://arxiv.org/abs/2302.05537).
  If `A ⊆ {1,…,N}` is 3AP-free then
  `|A| ≤ exp(−c (log N)^{1/12}) N`. Equivalently, a set of density at least
  `2^{−d}` has `≫ 2^{−O(d^{12})} N^2` three-term progressions. The stated bound
  has no `log log` in the exponent.
* Bloom–Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, [arXiv:2302.07211](https://arxiv.org/abs/2302.07211).
  A self-contained account of the same `1/12` bound, rewritten with classical
  Bohr-set techniques; this answers Kelley–Meka's Question 6.2. Same exponent,
  still no `log log` in the stated bound.
* Bloom–Sisask, *An improvement to the Kelley–Meka bounds on three-term
  arithmetic progressions*, [arXiv:2309.02353](https://arxiv.org/abs/2309.02353)
  (HTML also read via ar5iv). Theorem: `|A| ≤ exp(−c (log N)^{1/9}) N`. A
  remark records that a more elaborate version of the argument gives the
  exponent `5/41` in place of `1/9`. Over `𝔽_q^n` they obtain
  `q^{n − c n^{1/7}}`. The integer bound as stated has no `log log`.
* Raghavan, *Improved Bounds for 3-Progressions*,
  [arXiv:2603.27045](https://arxiv.org/abs/2603.27045)
  (HTML of the body read at `https://arxiv.org/html/2603.27045`). This is the
  `1/6` paper (the name was verified). Two displayed bounds disagree, and the
  theorem in the body is the one used here. The abstract claims
  `|A| ≤ exp(−c log(N)^{1/6} log log(N)^{−1}) N`. Theorem 1.4 states
  `|A| ≤ exp(−log(N)^{1/6−o(1)}) N`, and more specifically
  `|A| ≤ exp(−Ω(log(N)^{1/6} log log(N)^{−1/6})) N`.
  Theorem 1.5, over `𝔽_q^n` with `N = q^n`, is
  `|A| ≤ exp(−Ω((log N)^{1/5})) N`.
  End of §2 (the paragraph after Theorems 1.4 and 1.5): a common feature of
  Bohr-set density increments is that each step dilates the radius by a factor
  `α^{O(1)}`; over `O(ℒ(α))` iterations this would cost a “loss of two
  logarithms” between `𝔽_q^n` and `ℤ/Nℤ` (cf. his Lemma A.4). To obtain
  Theorem 1.4 he needs careful control of the radii. He records that it is not
  clear whether a bound `exp(−log(N)^{1/2−o(1)})`, nearly matching Behrend,
  could be proved by a density increment involving Bohr sets, and that if it
  could, there would still be a loss of one logarithm versus `𝔽_q^n`.
  Proposition 4.2 gives a variable increment: relative density `σα` on a Bohr
  set of rank at most `d + O(ℒ(α)^4)` and radius at least
  `Ω((c/(2d ℒ(α)))^{O(log σ)} ρ)`, for some `σ ∈ [1+2^{−12}, α^{−1}]`.
  That radius law is a paid shrink: a larger `σ` permits a smaller radius.
* Sanders, *On Roth's theorem on progressions*,
  [arXiv:1011.0104](https://arxiv.org/abs/1011.0104).
  `|A| ≪ N (log log N)^5 / log N`. Bohr sets and Croot–Sisask almost-periodicity;
  the `log log` is explicit in the bound.
* Sanders, *On certain other sets of integers*,
  [arXiv:1007.5444](https://arxiv.org/abs/1007.5444).
  `|A| ≪ N / (log N)^{3/4−o(1)}`.
* Bloom, *A quantitative improvement for Roth's theorem on arithmetic
  progressions*, [arXiv:1405.5800](https://arxiv.org/abs/1405.5800).
  `|A| ≪ N (log log N)^4 / log N`. This is the spectral improvement of Chang's
  lemma (the “spectral Bohr” bound in the request). The `log log` is explicit.
* Bloom–Sisask, *Logarithmic bounds for Roth's theorem via almost-periodicity*,
  [arXiv:1810.12791](https://arxiv.org/abs/1810.12791).
  `|A| ≪ N / (log N)^{1−o(1)}`. They discuss the number of `log log` factors
  in the almost-periodicity argument (`C = 7` as written, reducible, but not
  below `4` at the time).
* Bloom–Sisask, *Breaking the logarithmic barrier in Roth's theorem on
  arithmetic progressions*, [arXiv:2007.03528](https://arxiv.org/abs/2007.03528)
  (the “improvement to the logarithmic bound”).
  `|A| ≪ N / (log N)^{1+c}` for an absolute `c > 0`. This is the first
  upper bound with a power of `log N` strictly larger than `1`.
* Schoen, *Improved bound in Roth's theorem on arithmetic progressions*,
  [arXiv:2005.01145](https://arxiv.org/abs/2005.01145).
  `|A| ≪ N (log log N)^3 (log log log N)^5 / log N`.
* Schoen–Sisask, *Roth's theorem for four variables and additive structures in
  sums of sparse sets*, [arXiv:1408.2568](https://arxiv.org/abs/1408.2568),
  Forum Math. Sigma 4 (2016). This is not an `r_3` bound: for the equation
  `x+y+z = 3w` they obtain `|A| ≤ N / exp(c (log N)^{1/7})`, using
  almost-periodicity and Bohr sets. It is recorded because the request named
  it; it does not change the `r_3` table.

A search for a later improvement of Raghavan's integer bound, or for a
removal of the `log log` from the `1/6` exponent, returned no such paper as of
2026-12-03.

### 41.2 Width shrink, and whether the `log log` is already gone

The papers handle iterated Bohr width in three regimes.

* In the near-logarithmic arguments (Sanders, Bloom 2014, Schoen 2020,
  Bloom–Sisask 2018), each increment narrows a rank-`d` Bohr set by a factor
  depending on the density or the rank (regularity scales `ρ/d` or
  almost-periodicity scales). Over many increments this produces an explicit
  `(log log N)^C` in the bound, or a `1−o(1)` in the exponent of `log N`.
  Bloom–Sisask 2018 record that the number of `log log`s can be reduced, but
  they do not remove them.
* In Kelley–Meka and in Bloom–Sisask 2023 (`1/12` and `1/9`, and the `5/41`
  remark), the stated integer bounds have the shape
  `exp(−c (log N)^β) N` with no `log log` in the exponent. Bloom–Sisask
  2302.07211 recast Kelley–Meka in the language of Bohr sets, so the absence
  of a `log log` is not because those arguments avoid Bohr sets over `ℤ`.
  The width bookkeeping is absorbed into the sub-polynomial exponent. Removing
  a `log log` from the `1/9` bound is therefore not an open residual in that
  paper: it is not present in the statement.
* In Raghavan, a `log log` reappears in a milder form in the `1/6` bound:
  `(log log N)^{1/6}` in the denominator of the exponent (Theorem 1.4, not the
  abstract). He identifies the source: naive radius dilation `α^{O(1)}` at
  each of `O(ℒ(α))` steps would lose two logarithms between `𝔽_q^n` (exponent
  `1/5`, no `log log`) and `ℤ`. Careful radius control, together with the
  variable increment `σ` of Proposition 4.2, reduces that gap to `1+o(1)` in
  the reciprocal exponents, leaving the factor `(log log N)^{−1/6}`. Removing
  the `log log` from the `1/6` bound is not done in that paper, and no later
  paper doing so was found.

The project's conditional theorems (`rothNumberNat_le_of_logLogFreeStep` and
`rothNumberNat_le_of_logLogFreePaidStep`) already isolate the same mechanism:
a constant shrink, or a shrink paid by the density gain
`ρ' ≥ λ_0 (α/α')^{C_0} ρ`, gives `N exp(−c (log N)^{1/6})` with no `log log`.
Raghavan's radius law `Ω((c/(2d ℒ(α)))^{O(log σ)} ρ)` is the literature's
analogue of that paid step, with a residual `poly(d)` factor. As recorded in
`docs/LOGLOG.md` §0, that residual is the remaining `log log` in his bound.

### 41.3 Current best bounds (as of the sources in §41.1)

* Integers: Raghavan, Theorem 1.4,
  `|A| ≤ exp(−Ω((log N)^{1/6} (log log N)^{−1/6})) N`. This is the current
  best upper bound found. (The abstract's stronger-looking
  `(log log N)^{−1}` is not the theorem.)
* `𝔽_q^n`: Raghavan, Theorem 1.5, `exp(−Ω((log N)^{1/5})) N`, for `N = q^n`.
  The Bloom–Sisask `q^{n−c n^{1/7}}` bound is weaker in the exponent.
* Lower bound (for scale only): Behrend, improved in the constant by
  Elsholtz–Hunter–Proske–Sauermann,
  [arXiv:2406.12290](https://arxiv.org/abs/2406.12290), of the shape
  `exp(−c (log N)^{1/2}) N`. This is far smaller than the `1/6` upper bound,
  so a `log log` in the `1/6` exponent is not forced by the known examples.

### 41.4 The strongest explicit (D_full) configuration, and e48

A literal Bohr set of rank `R` and width `2^{−J}` has volume about
`N · 2^{−RJ}`. At the feasible size `N = 2^{20}` of e48, the pair
`(R, J) = (8, 6)` already gives volume `2^{−28}`, which is empty. A hard
fine high-rank Bohr set is therefore not a feasible configuration at this
size. The strongest explicit object in the (D_full) *shape* that still has
positive mass is a soft, faint multi-ray Riesz product: a coherent product
of `R` lacunary rays, each with `J` dyadic scales, at a small amplitude `ε`.

e48 (`docs/experiments/e48_dfull_barrier.py`) measures, on `ℤ/2^{20}ℤ`, the
3AP ratio `Λ/(α³ N²)`, the mean Fourier mass `pk` at the designed tones, the
effective rank `r_eff`, and the effective depth `J_eff` (mean number of
scales per surviving ray with mass at least `pk/2`). The width-cost proxy is
`cost = r_eff · J_eff` (log-volume units to narrow those directions to the
finest energetic scale); the paid budget for a constant shrink is
`paid = r_eff`; the unpaid ratio is `J_eff`. A run is flagged
under-resolved when `pk` is less than three times the sampling-noise floor
`1/√|A|`.

* Faint `(R, J, ε) = (8, 6, 0.10)`, as in e47. The density has `3AP = 1.050`,
  `pk = 0.075`, and a full `8 × 6` cascade (`cost = 48`, `ratio = 6`). A
  Bernoulli sample at density `0.02` stays faint (`3AP = 1.036`, `pk = 0.069`,
  same full cascade) and is not 3AP-free. A greedy 3AP-free subset of the
  superlevel has `α ≈ 0.0006`, `pk = 0.097` (under-resolved: noise `0.040`),
  and keeps all eight rays (ray means `0.088`–`0.110`) with `J_eff = 5.50`.
* The same shape at greater depth: `(8, 8, 0.08)`. The density remains faint
  (`3AP = 1.028`, `pk = 0.057`, full `8 × 8` cascade, `ratio = 8`). Bernoulli
  is similar. The greedy 3AP-free superlevel subset keeps all eight rays
  (`pk = 0.083`, noise `0.041`, `J_eff = 7.00`), again under-resolved.
* Higher rank, not faint: `(16, 6, 0.10)`. The density leaves the faint
  regime (`3AP = 442`, `pk = 0.50`). This is the large-coefficient case
  already treated as paid or harmless in §40.
* Higher rank, closer to faint: `(16, 6, 0.07)`. The density still has a
  moderate excess (`3AP = 2.74`, `pk = 0.113`, full `16 × 6` cascade).
  Bernoulli is almost random (`3AP = 1.053`, `pk = 0.057`) and keeps the full
  cascade. The greedy 3AP-free superlevel subset again keeps all sixteen rays
  at `pk = 0.078` (under-resolved).

So a soft (D_full) cascade of constant rank and constant depth coexists with
a 3AP-free *sample* at this size, at the edge of the noise floor, and a hard
Bohr set of the same rank and width does not exist at this size. A soft
Bernoulli sample with the same cascade is not 3AP-free. None of the runs
produces a comfortable sub-`η` 3AP-free cascade, and none rules one out. The
unpaid ratio is the designed depth `J_eff ≈ 6`–`8`, a constant at this `N`.

### 41.5 Angles for the method-limit

1. **The literature already isolates a paid radius law.** Raghavan's
   Proposition 4.2 shrinks the radius by a factor `(c/(d ℒ(α)))^{O(log σ)}`,
   which is paid by the increment `σ`. The residual `poly(d)` over
   `O(ℒ(α))` steps is his remaining `log log`. A method-limit for *our*
   constant-shrink budget is therefore not in conflict with his theorem: he
   does not claim a constant shrink either.
2. **A hard (D_full) Bohr set is empty at feasible size.** Volume
   `N 2^{−RJ}` with `(R, J) = (8, 6)` and `N = 2^{20}` is `2^{−28}`. e48
   cannot exhibit a 3AP-free subset of a literal fine high-rank Bohr set,
   because the container is empty. The obstruction at this size is measure,
   not 3AP-freeness.
3. **The strongest feasible object is a faint multi-ray Riesz.** It has the
   (D_full) *shape* (coherent, full-rank in the model, many fine scales) and
   positive mass. e48 at `(8, 6, 0.10)` and `(8, 8, 0.08)` confirms a modest
   3AP excess and a full cascade, as in e47.
4. **Packing more rank at a fixed `ε` leaves the faint regime.** At
   `(16, 6, 0.10)` the density has `3AP = 442`. That case is already classified
   as paid or harmless. A method-limit has to be argued in the faint regime.
5. **A 3AP-free greedy superlevel keeps the rays, but is under-resolved.**
   All eight or sixteen designed rays survive, with `J_eff` close to the
   designed depth, at `pk ≈ 2`–`2.4` times the noise floor. This is compatible
   with 3AP-freeness at feasible size. It is not a construction of a sub-`η`
   3AP-free cascade, and it is not evidence that `J` grows with `u`.
6. **The unpaid ratio at feasible size is a constant `J`, not a `log log`.**
   A single increment that narrows `r` old directions by `2^{−J}` with
   `J ≤ 8` costs a constant factor in the log-volume of that step. The
   `log log` in the `1/6` accounting is `log(1/λ) ∼ log u` (LOGLOG §0),
   which needs `J` or the regularity scale to grow with `u`, or a
   non-constant shrink at many of the `K ∼ u` iteration steps.
7. **A constant-shrink paid step cannot close a (D_full) increment of depth
   `J = ω(1)`.** If the only permitted shrink is a constant `λ_0`, and the
   configuration requires a shrink `2^{−J}` in `ω(D/J)` old directions, the
   step is outside the budget of `LogLogFreeStep`. This is a limit for that
   hypothesis, not a proof that a paid increment is unavailable.
8. **A paid increment of Raghavan's type may still close it.** The hypothesis
   `LogLogFreePaidStep` allows `ρ' ≥ λ_0 (α/α')^{C_0} ρ`. If a (D_full)
   increment produces a density gain `σ` with `(c/d)^{O(log σ)} ≲ 2^{−J}`,
   the width is paid. e48 does not measure a density increment, so it does not
   decide this.
9. **`𝔽_q^n` has no width, and no (D_full) obstruction of this kind.**
   Raghavan's exponent `1/5` over finite fields has no `log log`. The gap
   between that bound and the integer `1/6` with `(log log N)^{1/6}` is
   precisely a Bohr-radius phenomenon. This matches the project's accounting:
   (D_full) is about old *widths*.
10. **Behrend does not force a `log log` in the `1/6` bound.** The known
    3AP-free examples live at density `exp(−c (log N)^{1/2})`, far below
    `exp(−c (log N)^{1/6})`. A method-limit for removing the `log log` from
    the `1/6` bound has to be argued at the `1/6` density scale, not by
    pointing at Behrend.
11. **Feasible numerics cannot by themselves prove a growing-`J` barrier.**
    e48 sees only the designed depth. A statement that every Bohr iteration
    of this type *must* retain a `log log` would need either `J` growing with
    `u` in 3AP-free examples, or a proof that `Ω(u)` successive steps each
    require a non-constant unpaid shrink. Neither is in e48, and neither is
    in the literature checked above.

### 41.6 Barrier statement

The following is a limit for a Bohr-iteration of the type used in this
project, not a statement that a `log log`-free bound is false, and not a
statement that Raghavan's factor cannot be improved.

* A configuration in the (D_full) shape — a coherent, faint, high-rank fine
  Bohr or GAP structure on `X`, of rank `ω(D/J)` and depth `J = ω(1)` — can
  occur as a soft cascade at feasible size, and a 3AP-free sample can keep
  the rays (e47, e48), at the edge of the noise floor. A hard Bohr set of
  the same rank and width is empty at that size.
* If, at a typical increment, such a configuration requires narrowing those
  `ω(D/J)` old widths by `2^{−J}` and the density gain does not satisfy a
  paid radius law (constant shrink, or `ρ' ≥ λ_0 (α/α')^{C} ρ`, or
  Raghavan's `(c/(d ℒ(α)))^{O(log σ)}`), then that increment lies outside
  the budget of `LogLogFreeStep` and of `LogLogFreePaidStep`. The implication
  “every step is paid `⇒` `r_3(N) ≤ N exp(−c (log N)^{1/6})`” then does not
  fire from those hypotheses.
* This becomes a `log log` in the `1/6` accounting only if the unpaid shrink
  is of size `log(1/λ) ∼ log u`, or occurs at many of the `Θ(u)` iteration
  steps. A constant depth `J`, of the kind seen in e48, is a constant in the
  exponent, not a `log log`. The literature's remaining factor in the `1/6`
  bound is of this bookkeeping kind (`poly(d)` over `O(ℒ(α))` steps), already
  isolated in LOGLOG §0, rather than an unanalysed (D_full) phenomenon.

### 41.7 Recommended next direction

The literature's most efficient integer increment already uses a paid radius
law of Raghavan's type. Two concrete directions follow, and further rounds
that only re-identify (D_full) as a high-rank fine Bohr set do not.

* Check whether a (D_full) increment admits a paid radius law
  `ρ' ≥ λ_0 (α/α')^{C} ρ` (or the Raghavan form
  `(c/(d ℒ(α)))^{O(log σ)}`). If it does, `LogLogFreePaidStep` applies and
  the conditional `log log`-free `1/6` bound fires for that step. This is
  the direct remaining obligation of the project's accounting.
* Alternatively, formalize Raghavan's radius-controlled increment in Lean,
  so that the residual factor is identified with his
  `(log log N)^{1/6}` rather than left as an unpaid `2^{−J}`. That would
  align the formal bound with the current best theorem in the literature,
  without claiming a removal of the `log log`.

A complementary question, not settled by e48, is whether 3AP-freeness
forbids (D_full) with depth `J` growing in `u`. A constant `J` is a
constant in the exponent.

### 41.8 Status

* **Prior art (checked 2026-12-03, sources in §41.1).** Current best integer
  bound: Raghavan, Theorem 1.4,
  `exp(−Ω((log N)^{1/6} (log log N)^{−1/6})) N`. The abstract's
  `(log log N)^{−1}` is not the theorem. The Kelley–Meka `1/12` and
  Bloom–Sisask `1/9` bounds have no `log log` in the exponent. Removing the
  `log log` from the `1/6` bound is not in the literature checked.
* **Numerics (e48).** A faint multi-ray Riesz cascade of constant rank and
  depth exists and can be sampled in a 3AP-free superlevel set at the noise
  floor; a hard Bohr set of the same rank and width is empty at `N = 2^{20}`;
  packing more rank at a fixed `ε` leaves the faint regime. The unpaid ratio
  is a constant `J_eff`.
* **Method-limit.** A constant-shrink Bohr iteration cannot close a
  (D_full) increment of depth `J = ω(1)` inside `LogLogFreeStep`, unless the
  density gain pays for the width. This is a limit for those hypotheses. It
  is not an impossibility of a `log log`-free bound, and a constant `J` is
  not by itself a `log log`.
* **Remaining obligation.** A paid radius law for a (D_full) increment, or
  a Lean account of Raghavan's residual `poly(d)` factor. The gap is still
  (D_full), now with a documented relation to the literature's radius
  control.


## 42. Round 41: unimodular completion and LDL transport for Theorem Q in coordinates (2026-12-03)

**Question.** Discharge `FormCoordQ` (§37): complete a primitive vector of `ℤⁿ` to a basis; transport Mathlib's `Matrix.LDL` factorisation into the `gq` coordinates; turn `form_tail_le` into a concrete packing count and a useful `K` (e.g. `T^{-r}`); treat `S ≠ 0` by a `β → ∞` limit or a direct quotient; then an unconditional `glc_form_sized`, or a single smaller named field.

**Short answer.** Two of the four pieces are in Lean (`ThetaBohrCoord.lean`). A primitive `v ∈ ℤⁿ` is the first vector of a `ℤ`-basis (`exists_basis_of_primitive`), via Mathlib's Bézout identity `Finset.gcd_eq_sum_mul`, a PID basis of the dual pairing's kernel, and `Basis.mkFinCons`. A real positive-definite matrix is written as `L D Lᵀ` by Mathlib's LDL decomposition and then normalised to unitriangular `U D Uᵀ` form, so the quadratic form equals `gq` (`matrixForm_eq_gq`, `FormCoords.ofPosDef`). The packing count that would turn `form_tail_le` into a useful `K`, the fibre merge, the `S ≠ 0` quotient, and an unconditional `glc_form_sized` are not proved. The remaining field is still `FormCoordQ`.

### 42.1 What is in Lean (`Erdos142Lean/CapSet/ThetaBohrCoord.lean`, all in `AxiomCheck`)

| result | content |
|---|---|
| `intPairing`, `exists_int_pairing_eq_gcd`, `exists_int_pairing_eq_one` | The integer pairing `∑ wᵢ xᵢ`; Mathlib's `Finset.gcd_eq_sum_mul` realises the coordinate gcd as a pairing |
| `gcd_eq_one_iff_exists_pairing` | Primitivity (`Finset.univ.gcd v = 1`) iff a dual of pairing `1` exists |
| `exists_basis_of_primitive` | A primitive `v ∈ ℤⁿ` (`n ≥ 1`) is the first vector of some `ℤ`-basis of `ℤⁿ` |
| `lowerInv_isLowerTriangular`, `lower_isLowerTriangular`, `lower_diag_ne_zero` | Mathlib's `LDL.lowerInv` is lower triangular; so is its inverse `LDL.lower`; the diagonal is nonzero |
| `realForm`, `matrixForm`, `realForm_eq_ldl`, `diagEntries_pos` | The quadratic form `xᵀ S x` equals `Σᵢ Dᵢ (Lᵀ x)ᵢ²`; the LDL diagonal is positive |
| `formDiag`, `formOff`, `formDiag_pos`, `gq_eq_sum` | Unitriangular coefficients `cᵢ = Dᵢ Lᵢᵢ²`, and the expansion of `gq` as a sum of completed squares |
| `matrixForm_eq_gq`, `FormCoords.ofPosDef` | Every real `PosDef` matrix has `gq` coordinates, via this normalisation of Mathlib's LDL factorisation |

The first milestone was the primitive-vector basis (`89d4598`); the second was the LDL transport (`0ef0f2f`).

### 42.2 Assumed or open

* The fibre merge: after placing a short primitive relation as the first basis vector and writing the form in `gq` coordinates, sum out that coordinate by `gauss_poisson_cos`.
* A packing count that turns `form_tail_le` into a useful `K` (Theorem Q(iv): `T^{-r}`), for example a product bound on the half-width theta that produces an explicit threshold `T`.
* The `S ≠ 0` datum, as a `β → ∞` limit or as a direct quotient (after a unimodular change of coordinates, dropping relation variables stays inside `FormData`).
* `FormCoordQ` itself, and an unconditional `glc_form_sized`.

### 42.3 Angles tried

1. *Search Mathlib for an existing completion lemma.* `Submodule.smithNormalForm` / `Basis.SmithNormalForm` gives bases of `M` and of `N = span{v}` with `(bN i : M) = a i • bM (f i)`. No ready-made `exists_basis_of_primitive` was found. The SNF route would work after showing that primitivity forces the Smith coefficient to be a unit, then reindexing so the first basis vector is `±v`.
2. *Bézout for a family.* `Finset.gcd_eq_sum_mul` already produces a dual vector with `intPairing w v = gcd(v)`. Primitivity is then exactly the existence of a pairing `1`.
3. *Kernel of the dual pairing.* If `w · v = 1`, the form `φ(x) = w · x` splits: `ℤⁿ = ℤ v ⊕ ker φ`. `Submodule.basisOfPid` supplies a finite `Fin k`-basis of the kernel; `Basis.mkFinCons` assembles it with `v`.
4. *Reindex so the first index is `0`.* `Basis.indexEquiv` against `Pi.basisFun` identifies `Fin (k+1)` with `Fin n`. Composing with `Equiv.swap (e 0) 0` makes the reindexed basis send `0` to `v`.
5. *Euclid induction as a fallback.* Complete a primitive tail, then combine with a two-element Bézout identity on `(v₀, gcd(tail))`. This was not needed once the pairing-and-kernel argument compiled.
6. *Mathlib's LDL identity.* `LDL.lower_conj_diag` gives `S = L D Lᴴ`. For real `S`, `Lᴴ = Lᵀ`. Mathlib leaves as a TODO that `LDL.lower` is lower triangular; this follows from `LDL.lowerInv_triangular` and `blockTriangular_inv_of_blockTriangular`.
7. *Nonzero diagonal.* `det L = ∏ Lᵢᵢ` for a lower-triangular matrix, and `L` is invertible, so each `Lᵢᵢ ≠ 0`.
8. *Positivity of `D`.* Taking `x = L^{-T} eᵢ` in `xᵀ S x = Σⱼ Dⱼ (Lᵀ x)ⱼ²` yields `Dᵢ = xᵀ S x > 0` by positive-definiteness.
9. *Unitriangular normalisation.* `(Lᵀ x)ᵢ = Lᵢᵢ (xᵢ + Σ_{j>i} (L_{j i}/Lᵢᵢ) xⱼ)`, so `cᵢ = Dᵢ Lᵢᵢ²` and the off-diagonal table `formOff` put `xᵀ S x` in the exact shape of `gq`. The expansion `gq_eq_sum` matches the two expressions.
10. *Packing count.* `form_tail_le` already bounds the off-origin mass by `e^{-T²/2}` times the half-width theta. A product bound on that half-width theta (from the same inductive `gauss_shift_le` used in `summable_gq`), or a volume/packing comparison giving `K = T^{-r}`, is not formalised.
11. *`S ≠ 0` as a quotient rather than a new type.* After a unimodular change that places relations in the first `r` coordinates, the fibre sum (or a `β → ∞` limit) drops those variables and leaves a lower-dimensional `FormData`. This construction is not formalised.
12. *Remaining field.* `FormCoordQ` is unchanged: smoothness, relative-mass, and a useful size `K` for a re-smoothing of births of smooth `FormData`. There is no unconditional `glc_form_sized`.

### 42.4 What this does *not* show

It does not discharge `FormCoordQ`, produce a concrete `K` such as `T^{-r}`, construct the `S ≠ 0` datum, or give an unconditional size-controlled GLC on `FormData`. The two formalised pieces are the unimodular completion of a primitive vector and the transport of Mathlib's LDL factorisation into the existing `gq` coordinates.


## 43. Round 40: a paid radius law for a (D_full) increment (2026-12-03)

The question left at the end of §41 is whether a (D_full) increment admits a paid
radius law `ρ' ≥ λ₀ (α/α')^{C₀} ρ` (`LogLogFreePaidStep`), or a precise
quantitative gap. This section compares the gain a faint high-rank multi-scale
ripple can force (joint peaks, §30) with the width cost `2^{−J}` on
`ω(D/J)` old directions, records exactly where Raghavan's residual
`(log log N)^{1/6}` comes from, and checks whether the GLC / theta-Bohr
machinery of §17 and §26–§37 removes that source. (BJ §42 belongs to the
concurrent Lean worker and is not edited here.)

### 43.1 Lean (`DFullPaid.lean`, axiom-clean, in `scripts/AxiomCheck.lean`)

| theorem | content |
|---|---|
| `paid_uniform_two_pow` | a uniform shrink `x = 2^{−J}` is paid iff `λ₀ 2^J ≤ g^{C₀}` |
| `le_inv_iff_mul_le_one` | `a ≤ b⁻¹` iff `a b ≤ 1`, for `0 < b` |
| `paid_volume_two_pow` | an anisotropic shrink of `r` widths by `2^{−J}` is paid, in the volume form of a rank-`D` Bohr set, iff `λ₀^D 2^{r J} ≤ g^{C₀ D}` |
| `unpaid_volume_of_pow_lt` | the volume law fails when `g^{C₀ D} < λ₀^D 2^{r J}` |
| `unpaid_volume_of_one_add_lt` | likewise if `g ≤ 1+δ` and `(1+δ)^{C₀ D} < λ₀^D 2^{r J}` |

The second displayed law is the comparison of log-volume `r J log 2` (the cost
in §40) with the budget `D (log(1/λ₀) + C₀ log g)`. It is the natural
anisotropic form of `LogLogFreePaidStep`. The first law is the literal
single-radius form of that hypothesis.

### 43.2 Raghavan's residual, exactly

The residual is read from the proof of Theorem 1.4 in
[arXiv:2603.27045](https://arxiv.org/abs/2603.27045), assuming Proposition 4.2,
not from the abstract.

Proposition 4.2 supplies a density increment of relative size `σ`, on a Bohr set
of rank at most `d + O(ℒ(α)^4)` and radius at least
`Ω((c/(2d ℒ(α)))^{O(log σ)} ρ)`, for some
`σ ∈ [1+2^{−12}, α^{−1}]`. Iterating:

* the product of the `σ_j` is at most `α^{−1}`, so there are `J = O(ℒ(α))`
  steps;
* the rank accumulates as `d_j ≤ O(ℒ(α)^5)`;
* the final radius is
  `ρ_J ≥ ∏ (c/(2d ℒ(α)))^{O(log σ_j)} ≥ exp(−O(ℒ(α) log ℒ(α)))`.
  (Including or dropping `d ~ ℒ(α)^5` in the base changes only the implied
  constant in `O(ℒ log ℒ)`, since `log(d ℒ) = O(log ℒ)`.)

Lemma A.4 then gives
`μ(B') μ(B'') = exp(−O(ℒ(α)^6 log ℒ(α)))`, which is the volume cost
`d log(1/ρ) ~ ℒ^5 · ℒ log ℒ`. The 3AP comparison rearranges to
`N ≤ exp(O(ℒ(α)^6 log ℒ(α)))`, hence
`ℒ(α) ≳ (log N / log ℒ(α))^{1/6}`, and
`log ℒ(α) ~ log log N` produces the factor `(log log N)^{−1/6}` in
Theorem 1.4.

The `log ℒ` is specifically the per-step regularity / Chang factor
`1/poly(d, ℒ)`, raised to `O(∑ log σ_j) = O(ℒ)`, not a
`(D_full)`-type shrink of old widths by `2^{−J}`.

Naive radius dilation `α^{O(1)}` at each of `O(ℒ)` steps would give
`log(1/ρ) ~ ℒ^2` and volume `ℒ^7`, a “loss of two logarithms” versus the
finite-field exponent `1/5`. Careful control of Proposition 4.2 reduces that
to `ℒ^6 log ℒ`, a gap of `1+o(1)` in the reciprocal exponents, with the
`log ℒ` left over.

### 43.3 Does GLC / theta-Bohr remove that source?

Yes, that specific source, if a constant-shrink step with `M ≲ u^4` new
frequencies is available. GLC (§17, assembled in §26–§37) is designed to
produce a density increment at a constant old-width shrink `c`, with
`O(η^{−2} L(ξ))` births and no `c/d` factor. Then
`ρ_J ≥ c^{O(ℒ)} = exp(−O(ℒ))`, and the volume is `d log(1/ρ) = O(ℒ^6)`
without the `log ℒ`. That is exactly the project's conditional bound
`r₃(N) ≤ 12 N exp(−c (log N)^{1/6})` from `LogLogFreePaidStep` with bounded
`C₀` and `λ₀` (or `LogLogFreeStep`, `C₀ = 0`).

This removal is not complete in Lean: `FormCoordQ` remains on the general
theta-Bohr data. And it does not pay a `(D_full)` shrink of `ω(D/J)` old
widths by `2^{−J}` (R66). Those are two different costs.

### 43.4 The gain versus the width cost

A coherent faint cascade, with coefficients `c_ξ` at `r J` designed tones,
has first-order joint-peak gain `g ≤ 1 + κ Σ |c_ξ|` at the fine scale
(`one_add_sum_le_prod`, §30). The increment is available only after the
widths have been narrowed by `2^{−J}`: a constant-width joint peak does not
make the characters `2^{J} ξ` small.

*Uniform-radius law* (`paid_uniform_two_pow`, the literal hypothesis):
`g^{C₀} ≥ λ₀ 2^J`, i.e. `g ≥ λ₀^{1/C₀} 2^{J/C₀}`.

*Volume law* (`paid_volume_two_pow`, the §40 cost):
`g^{C₀ D} ≥ λ₀^D 2^{r J}`, i.e. `g ≥ λ₀^{1/C₀} 2^{r J/(C₀ D)}`.
In the (D_full) regime `r J = ω(D)`, the exponent `r J / D` is `ω(1)`, so
a fixed `C₀, λ₀` requires a superconstant gain `2^{ω(1)/C₀}`.

### 43.5 Numerics (e49, `docs/experiments/e49_dfull_paid.py`)

Same model as e48, `N = 2^{20}`, faint products `(R, J, ε) = (8, 6, 0.10)` and
`(8, 8, 0.08)`, with `λ₀ = 1`. `g_lin = 1 + Σ |hat|` at the designed tones;
`g_peak` is the mean of the Riesz density on a soft fine neighbourhood
`{x : max_r ‖2^{J−1} f_r x / N‖ ≤ τ}`.

| family, `(8, 6, 0.10)` | `g_lin` | `g_peak` (`τ = 1/8`, `1/16`, `1/32`) |
|---|---|---|
| density | 4.59 | 6.29, 6.63, 6.72 |
| Bernoulli | 4.41 | (neighbourhood of the density) |
| greedy-on-riesz | 5.46 | (under-resolved, as in e48) |

At `(8, 8, 0.08)`: density `g_lin = 4.64`, `g_peak = 4.62, 4.82, 4.87`.

Required gains and the volume test `g_lin^{C₀ D} ≥ 2^{R J}` (density):

* `C₀ = 1`, `J = 6`: uniform / `D = R` requires `g = 64`. Measured `g ≈ 4.6–6.7`.
  Unpaid (`unpaid_volume_of_pow_lt`). For `D ≥ 10 R`, required `g_vol ≤ 1.52`,
  paid.
* `C₀ = 4`, `J = 6`: required `g_unif = 2.83`. Measured gain pays, including at
  `D = R`.
* `C₀ = 1`, `J = 8`: required `g_unif = 256`. Unpaid at `D = R`. Paid once
  `D ≥ 10 R` (`g_vol ≤ 1.74`).
* `C₀ = 4`, `J = 8`: required `g_unif = 4.00`. Density `g_lin = 4.64` and
  `g_peak ≈ 4.87` pay, narrowly, at `D = R`.

A comfortable sub-`η` 3AP-free cascade was again not obtained, and not ruled
out. The greedy sample's `g_lin` is of the same order as the density's, but
under-resolved.

### 43.6 Angles

1. **The two paid laws are not the same.** The literal hypothesis shrinks every
   old width by `2^{−J}` and asks for `g ≥ 2^{J/C₀}`. The volume law charges
   only the `r` cascade directions and asks for `g ≥ 2^{r J/(C₀ D)}`. They
   agree when `D = r`. In (D_full) one has `r = ω(D/J)`, so `D` is larger
   than `r` and the volume law is the one that matches §40.
2. **Raghavan's residual is `ℒ^6 log ℒ` from `1/poly(d, ℒ)` per step.** It is
   not a `(D_full)` width of `2^{−J}`. The exact source is the proof of
   Theorem 1.4, recorded in §43.2.
3. **GLC removes that residual, not the (D_full) cost.** A constant shrink
   replaces `exp(−O(ℒ log ℒ))` by `exp(−O(ℒ))` in the final radius, which
   drops the `log ℒ` and with it the `(log log N)^{1/6}`. `FormCoordQ` is
   still open, and the `2^{−J}` shrink of old cascade widths is unchanged
   (R66).
4. **The fine-scale increment is a joint peak after the shrink.**
   `one_add_sum_le_prod` gives a first-order gain `1 + Σ |c|` only on a set
   where the fine characters are small, which is the narrower Bohr set. A
   constant-width birth does not access this increment.
5. **e49: the measured gain is a constant, about `4` to `7`.** For these
   faint products, `g_lin ≈ 4.5` and `g_peak ≈ 5–7`. The uniform law with
   `C₀ = 1` requires `64` or `256` and fails. With `C₀ = 4` it is met at
   these depths, narrowly at `J = 8`.
6. **The volume law pays as soon as `D` is a modest multiple of `r`.** At
   `C₀ = 1` and `D ≥ 10 r`, required `g_vol` is `1.5–1.7`, below the measured
   gain. In a typical KM ambient of rank `D ≈ u^5` with a cascade of fixed
   rank, the volume law would pay easily. (D_full) is the complementary
   regime `r J = ω(D)`.
7. **In the (D_full) regime the volume law requires a superconstant gain.**
   `g ≥ 2^{ω(1)/C₀}` for a fixed `C₀, λ₀`. A faint ripple whose total
   Fourier mass `Σ |c|` stays bounded cannot meet this once the little-omega
   is large. `unpaid_volume_of_one_add_lt` records the gap:
   `(1+δ)^{C₀ D} < 2^{r J}` when `δ` is bounded and `r J / D → ∞`.
8. **Parseval caps the linear gain, but not always below the threshold.**
   `Σ |c| ≤ √(r J) ‖c‖₂`. If the 4-energy (and so `‖c‖₂²`) is itself
   sub-`η` with `η` as small as `10^{−8}/u`, the cap can sit below
   `2^{ω(1)/C₀}` for large omega, or above it, depending on the size of
   `ω(1)` and `η`. e49 does not reach the `ω(D)` regime, so this remains a
   parameter comparison, not a numerical obstruction at feasible `N`.
9. **Adding the fine characters as new frequencies is outside the `M` budget
   when `r = ω(D/J)` is large.** `LogLogFreePaidStep` allows
   `M ≤ 10^{16} u^4` new frequencies. For `J` bounded, `ω(D/J)` can exceed
   that budget, so the rank-cost route (constant radius, new frequencies
   `2^J ξ`) is not available in general. The question remains a width
   question.
10. **A bounded `J` is a constant in the exponent.** As in §41, a single
    increment of fixed depth `J` with a fixed gain `g` and a fixed `C₀`
    either pays or leaves a constant factor, not a `log log`. The `log log`
    appears only if `J` or `r J / D` grows with `u`, or if the unpaid
    shrink is the regularity `1/poly(d)` of §43.2.
11. **Proposition 4.2 already has a paid shape, with a growing `C₀`.**
    Raghavan's radius is `ρ' ≳ (c/(d ℒ))^{O(log σ)} ρ`, which is
    `LogLogFreePaidStep` with `C₀ ~ log(d ℒ)`. That `C₀` grows with `u`,
    and `rothNumberNat_le_of_logLogFreePaidStep` then puts `C₀` into the
    constant `B`, which brings back the `log log` (`LogLogPaid.lean`, the
    remark on `kmStepSupplyPaid_of_supply_pow`). A paid law for (D_full)
    has to keep `C₀` bounded.

### 43.7 Verdict

Conditional, with an exact gap in the (D_full) regime.

* A (D_full) increment does **not** admit the literal uniform-radius law
  `ρ' ≥ λ₀ (α/α')^{C₀} ρ` with a bounded `C₀` and a bounded gain, once the
  depth `J` is large: the required gain is `λ₀^{1/C₀} 2^{J/C₀}`
  (`paid_uniform_two_pow`). e49: unpaid at `C₀ = 1` for `J = 6, 8`; paid at
  `C₀ = 4` for those fixed depths.
* In the volume form that matches §40, the same increment **is paid** when
  `r J / D` is bounded and the gain is of the size seen in e49
  (`g ≈ 4–7`). It is **unpaid** in the (D_full) regime `r J = ω(D)`, for
  any fixed `C₀, λ₀`, as soon as the gain stays bounded: the gap is
  `g^{C₀ D} < λ₀^D 2^{r J}` (`unpaid_volume_of_pow_lt`,
  `unpaid_volume_of_one_add_lt`).
* Raghavan's residual is the `log ℒ(α)` in `ℒ^6 log ℒ`, from a
  `1/poly(d, ℒ)` regularity shrink, not from (D_full). GLC / theta-Bohr
  would remove that residual (constant shrink, volume `O(ℒ^6)`), subject to
  `FormCoordQ`, and would not pay the (D_full) width.

The remaining obligation is therefore unchanged in substance, now
quantitative: either produce a (D_full) increment whose gain grows like
`2^{ω(1)/C₀}`, with `C₀` bounded, or show that 3AP-freeness forbids
`r J / D` from growing with `u`.

### 43.8 Status

* **Proved (Lean):** the exact paid criteria `paid_uniform_two_pow` and
  `paid_volume_two_pow`, and the unpaid corollaries when the gain is too
  small, including a `1+δ` bound.
* **Paper:** Raghavan's residual is `ℒ^6 log ℒ` from `1/poly(d, ℒ)`
  (Theorem 1.4 proof); GLC removes that source, not the `2^{−J}` old-width
  shrink; the (D_full) volume law requires `g ≥ 2^{ω(1)/C₀}`.
* **Numerics (e49):** faint ripple gain `g_lin ≈ 4.5–6.3`, `g_peak ≈ 5–7`;
  uniform law unpaid at `C₀ = 1`, paid at `C₀ = 4` for `J ≤ 8`; volume law
  paid once `D ≳ 10 r` at these depths, unpaid in the growing-`ω` regime
  for bounded `g`.
* **Remaining obligation.** A (D_full) increment with a growing gain at
  bounded `C₀`, or a proof that 3AP-freeness caps `r J / D`. The
  regularity residual of Raghavan is a separate, already-isolated cost.

## 44. Round 41: every radius shrink in Raghavan's Theorem 1.4 (2026-12-03)

Round 40 recorded that the residual `(log log N)^{1/6}` in Raghavan,
[arXiv:2603.27045](https://arxiv.org/abs/2603.27045), comes from a
`1/poly(d, ℒ)` per-step regularity shrink, and that GLC / theta-Bohr would
replace that factor by a constant shrink, subject to `FormCoordQ`. This
section tests that claim against the proof of Theorem 1.4, including
Proposition 4.2 and Appendix A. Every place a Bohr radius or width shrinks
is listed, with its factor, and compared with the theta-Bohr / GLC machinery
of §14–§17 and §26–§37, *assuming* `FormCoordQ`. The section also asks
whether the iteration ever performs a (D_full) old-width shrink, and how
Raghavan pays for translate-based almost periods (R16). (BJ §42 belongs to
the concurrent Lean worker and is not edited here.)

The HTML body of arXiv:2603.27045 was read in full for this check
(`https://arxiv.org/html/2603.27045`), including Appendix A. The displayed
Theorem 1.4, not the abstract, is the statement being analysed.

### 44.1 Lean (`RaghavanVolume.lean`, axiom-clean, in `scripts/AxiomCheck.lean`)

These are real-number identities for the radius product and the volume
conversion of Proposition A.4. They do not formalise the increment.

| theorem | content |
|---|---|
| `prod_succ_div_eq` | `∏ ρ_{j+1}/ρ_j = ρ_n/ρ_0` |
| `paid_radius_chain` | a chain `ρ_{j+1} ≥ λ (1/σ_j)^{C₀} ρ_j` with `∏ σ ≤ Γ` gives `ρ_n ≥ λ^n Γ^{-C₀} ρ_0` (the radius form of `LogLogFreePaidStep`) |
| `radius_chain_of_log_gain` | the same chain as `ρ_{j+1} ≥ e^{-A log σ_j} ρ_j`, giving `ρ_n ≥ e^{-A log Γ} ρ_0` |
| `volume_exp_eq` | `(4/ρ)^{2d} = exp(2d log(4/ρ))`, the cost of Proposition A.4 on two Bohr sets |
| `volume_exp_le_of_const_radius` | if `ρ ≥ e^{-C ℓ}` and `d ≤ M ℓ^5` with `ℓ ≥ 1`, then `(4/ρ)^{2d} ≤ exp(2M (log 4 + C) ℓ^6)` |
| `volume_exp_le_of_log_radius` | if `ρ ≥ e^{-C ℓ log(ℓ+1)}`, the bound is `exp(2M (log 4 + C) ℓ^6 (1 + log(ℓ+1)))` |
| `two_pow_neg_le_of_exp_pow_six` | `N ≤ exp(K ℓ^6)` implies `2^{-ℓ} ≤ exp(-log 2 · (log N / K)^{1/6})` |

So a paid or constant-shrink increment of Raghavan's rank budget
(`d = O(ℒ^5)`, `O(ℒ)` steps) yields volume `exp(O(ℒ^6))` and the log-log-free
`1/6` density shape. A residual `e^{-O(ℒ log ℒ)}` radius yields
`exp(O(ℒ^6 log ℒ))`, which is Theorem 1.4.

### 44.2 Shrink table (Theorem 1.4, Proposition 4.2, Appendix A)

Raghavan's Bohr set is `B(Λ, ρ) = {x : |1−γ(x)| ≤ ρ for all γ ∈ Λ}`. The
dilate `B_δ` has the same frequencies and radius `δρ` (Definition A.1). The
notation `B' ⊆_r B` means `B'` is regular and `B' = B_δ` for some
`δ ∈ [r/2, r]` (Definition 4.1). The absolute constant `c = 1/(2^{13}·100)`
is fixed for Lemmas A.5–A.8. In the table, “old” means a dilate of the
current frequency set; “new” means frequencies are added.

| # | location | what shrinks | factor | frequencies | role |
|---|---|---|---|---|---|
| 1 | Prop. 4.2 hypothesis; end of the proof of Thm 1.4 | `B¹ ⊆_{c/d} B`, `B² ⊆_{c/2d} B¹` (and the final `B', B'' ⊆_{c/2d} B^J`) | `(c/d)^{O(1)}` | old, uniform | regularity so that Lemmas A.5–A.8 apply at scale `c/d`, not `cα/d`; the final pair is used in the 3AP count |
| 2 | Lemma 4.4 | `B' ⊆ B_{c/d}`; then nested regular dilates `B''' ⊆_{c/d} B'' ⊆_{c/d} B'` | `(c/d)^{O(1)}` | old | Hölder lifting and unbalancing, via A.5 and A.7. In the proof of Prop. 4.2 this is `B⁴ ⊆_{c/d} B³ ⊆_{c/d} (2·B²)` |
| 3 | Lemma 4.4, A.6 | `B⁰ = B_{1+1/200d}` | a slight *widening*, not a shrink | old | regularity neighbourhood |
| 4 | Lemma 4.8, case (1) | `B'' ⊆_{c/d} B¹`, with `B' = B¹` | `(c/d)` on one of the two sets | old | `A₂` must live on a narrower Bohr set than `A₁`, “to perform the almost-periodicity step later on” |
| 5 | Lemma 4.8, case (2) | `B'' ⊆_{c/d} B' ⊆_{c/d} B²` | `(c/d)²` | old | when `L^p` is large on a translate of the narrow set |
| 6 | Lemma 4.5 iteration | each of `J = O(log σ)` (also `O(ℒ(α))`) doubling steps: `B^j = B^{j−2}_δ` with `δ ≥ (c/2d)³`, and `B^{j+1} ⊆_{c/d} B^j` | total `(c/2d)^{O(log σ)}` | old | sifting / bootstrapping of the correlation; conclusion (3) is `B' = B¹_δ` with `δ = (c/d)^{O(log σ)}` |
| 7 | Prop. 4.2, after Lemma 4.5 | `B⁷ ⊆_{c/d} B⁶`, and `B⁶ ⊆_{c/d} B⁵` | one more `(c/d)` | old | the set `S` of Theorem 4.9, so that `|B⁶ + B⁷| ≤ 2|B⁶|` |
| 8 | Theorem 4.9 (Croot–Sisask, [9, Thm 5.1]) | no Bohr-radius shrink; a set `X ⊆ B⁷` of relative density `ξ ≥ exp(−O(k² ℒ(α)⁴))` | a density cost in `X`, not a width | — | almost periods, with `ε = 2^{−12}` and later `k = O(1)` |
| 9 | Lemma 4.10 (Chang, [9, Prop. 5.3]) | `B⁸` of rank `≤ d + O(k² ℒ(α)⁴)` and radius `≥ Ω(ρ₇ · ν / (d² ℒ(ξ)))` | `ν/(d² ℒ(ξ)) = Ω(1/(d² ℒ(α)⁴))` since `ν = Ω(1)` | old widths shrink uniformly; new frequencies `Δ_{1/2}(X)` are added | bootstrap of `X` to a Bohr set |
| 10 | `k`-fold convolution `μ_X^{(k)}` | support in `k · B⁷` | a constant dilate (`k = O(1)`), absorbed into regularity | — | the tail `2^{1−k}` in the bootstrap |
| 11 | Outer iteration (proof of Thm 1.4) | `ρ_j ≥ (c/(2d ℒ(α)))^{C log σ_j} ρ_{j−1}`, rank `d_j ≤ d_{j−1} + C ℒ(α)⁴` | the Prop. 4.2 output, i.e. items 1–7 and 9 compounded | mixed | `J = O(ℒ)` steps, `d = O(ℒ^5)`, `ρ_J ≥ exp(−O(ℒ log ℒ))` (`radius_chain_of_log_gain` with `A = O(log(d ℒ))`) |
| 12 | Proposition A.4 | volume, not a shrink: `|B_ρ| ≥ (ρ/4)^d |B|` | `μ(B')μ(B'') = exp(−O(ℒ^6 log ℒ))` | — | the 3AP comparison `N ≤ exp(O(ℒ^6 log ℒ))` |

No other radius shrink was found in the body of §4, in the proof of Theorem 1.4, or in Appendix A. Lemmas A.5–A.7 are stability and comparison statements at scale `1/(O(d))`; Lemma A.8 is a density-increment alternative, effective at `δ ≈ c/d` rather than `cα/d`, and uses the input sets of item 1 without a further shrink. Lemma A.3 (existence of a regular dilate in `[1/2, 1]`) is a one-time constant-factor regularisation.

### 44.3 Which of these become constant under theta-Bohr / GLC, assuming `FormCoordQ`?

* **Items 1–6, the regularity dilates `⊆_{c/d}`.** Yes, as *stability* statements: exact Gaussian divisibility replaces regularity at a constant shrink `c`, with no `1/d` and no `α` (§14 angle 2, Lean `gaussianReal_eq_conv_of_le`, `exists_translate_ge`). On `ℤ/N` this remains a sketch, with the same smoothing condition as Theorem Q / `FormCoordQ`. If each micro-step of item 6 is a constant `c`, the product is `c^{O(log σ)} = σ^{-O(1)}`, a paid shrink with bounded `C₀` (`paid_radius_chain`).
* **Item 7, the same dilate used for doubling.** Not automatically. The point of `B⁷ ⊆_{c/d} B⁶` in the proof of Proposition 4.2 is `|A₂ + B⁷| ≤ |B⁶ + B⁷| ≤ 2|B⁶|`, so that Theorem 4.9 applies with `K = α^{-O(ℒ)}`. Regularity at scale `1/d` is what gives the factor `2`. A constant shrink does not give this for classical Bohr sets or for isotropic Gaussians: a constant-factor dilate can change the measure by `exp(Θ(d))` (Proposition A.4 in the widening direction; §14 angle 5). Gaussian divisibility replaces the *averaging* use of regularity, not this doubling bound.
* **Item 8, Croot–Sisask.** The lemma itself does not shrink a radius. It requires a set `S` with `|A+S| ≤ K|A|`. Raghavan arranges this by item 7. A dimension-free isotropic Gaussian Croot–Sisask is false (§14 angle 5: the ambient itself is a counterexample; the translate cost is `KL = π d x²`). This is R16.
* **Item 9, Chang.** Yes, for the factor `1/(d² ℒ(ξ))` on *old* widths: GLC / theta-Bohr Chang makes old-width shrink a constant `c` and charges new frequencies only, with rank `O(ℒ(ξ))` at threshold `1/2` (§14 angle 4, §17). This uses `FormCoordQ`.
* **Item 10.** Already `k = O(1)`. No further issue.
* **Items 11–12.** These are the product of the inner shrinks. If every inner shrink were constant or paid with bounded `C₀`, the volume would be `exp(O(ℒ^6))` (`volume_exp_le_of_const_radius`, `two_pow_neg_le_of_exp_pow_six`). Because item 7 is not removed, the product retains a `1/poly(d)` factor even at `σ = 1+Θ(1)`, and the volume remains `exp(O(ℒ^6 log ℒ))` (`volume_exp_le_of_log_radius`).

### 44.4 Does the iteration meet (D_full)? How are translate-based almost periods paid?

Raghavan uses translate-based almost periods: Theorem 4.9 produces `X ⊆ B⁷`, and the argument proceeds with the `k`-fold convolution `μ_X^{(k)}` of translates from `X`. This is the setting of R16.

He does not perform the almost-periodicity at a constant shrink of the original ambient `B`. He first narrows to `B⁷` by items 1–7, which include the `(c/d)^{O(log σ)}` paid product and the final `c/d` doubling shrink, and then applies Chang (item 9) at threshold `Δ_{1/2}(X)` with `ν = Ω(1)` and `k = O(1)`. The tail of the bootstrap is `2^{1−k}`, which does not require control of coefficients of `X` below `1/2`. He never shrinks old widths by `2^{−J}` to capture a fine, sub-`η`, high-rank cascade of `X`. **The iteration does not perform a (D_full) shrink.**

The (D_full) leftover of the project's Chang-at-small-`η` path (§36–§43) is a different argument, not this one. FormCoordQ plus GLC at threshold `1/2` would replace item 9 by a constant old-width shrink, and would still not create a (D_full) obligation in this proof, because the tail is already handled by `k = O(1)`.

### 44.5 Verdict, remaining factor, and named conditions

Not every shrink becomes constant under theta-Bohr / GLC, even assuming `FormCoordQ`.

The exact remaining factor is the Croot–Sisask doubling shrink of item 7: one factor `1/poly(d)` per increment (in the paper, `c/d`; in the Gaussian model of §14–§16, a relative width `x` with `log(1/x) = Θ(log d) = Θ(log u)`, typically `d^{−1/4}`), even when the density gain is `σ = 1+Θ(1)`. Over `O(ℒ)` steps with `d = O(ℒ^5)`, this is `log(1/ρ) += O(ℒ log d) = O(ℒ log ℒ)`, and Proposition A.4 gives volume `exp(−O(ℒ^6 log ℒ))`, which is the residual of Theorem 1.4. `FormCoordQ` alone does not remove it.

If, in addition to `FormCoordQ` and Gaussian divisibility on `ℤ/N`, one had an almost-periodicity or doubling lemma that achieved `K = α^{-O(ℒ)}` (or an increment not routed through Theorem 4.9) at a constant shrink of a theta-Bohr ambient — the open ambient-relative almost-periodicity of §14 angle 11 and §16 — then every shrink in the table would be constant or paid with bounded `C₀`. In that case the bookkeeping of §44.1 would give the following theorem-shaped statement, which is *not* available from the inputs assumed in this section and is recorded only to name the missing lemma:

> **Conditional statement, not proved here.** Assume `FormCoordQ`, Gaussian divisibility of theta-Bohr measures on `ℤ/N`, and an ambient-relative Croot–Sisask (or a replacement of Theorem 4.9) with doubling `K = α^{-O(ℒ)}` at constant old-width shrink. Then a density-increment iteration of the shape of Proposition 4.2, with rank budget `d = O(ℒ(α)^5)` over `O(ℒ(α))` steps and radius law `ρ' ≥ λ₀ (α/α')^{C₀} ρ` for absolute `λ₀, C₀`, yields `|B_ρ| ≥ exp(−O(ℒ(α)^6)) N` and therefore `r₃(N) ≤ N exp(−c (log N)^{1/6})` for an absolute `c > 0`, by `volume_exp_le_of_const_radius` and `two_pow_neg_le_of_exp_pow_six` (or by the existing `rothNumberNat_le_of_logLogFreePaidStep`).

The named conditions for that assembly are therefore three, of which only the first was assumed for the line-by-line test, and only the first two are in the project's GLC / theta-Bohr machinery:

1. `FormCoordQ` (GLC / Chang at constant old-width, new frequencies only);
2. Gaussian divisibility on `ℤ/N` (regularity averaging at constant shrink; still a sketch, the same smoothing as Theorem Q);
3. ambient-relative Croot–Sisask or doubling at constant shrink (§14.11, §16; R16), which is not known.

### 44.6 Status

* **Proved (Lean):** the radius product in paid and `e^{-A log σ}` form, and the volume conversions `exp(O(ℒ^6))` and `exp(O(ℒ^6 log ℒ))`, together with the log-log-free `1/6` density implication.
* **Paper, from the proof of Theorem 1.4.** Every shrink is in the table of §44.2. GLC / theta-Bohr, assuming `FormCoordQ`, makes the regularity *averaging* and the Chang old-width factor constant or paid, and does not create a (D_full) shrink in this argument. The remaining factor is the Croot–Sisask doubling shrink `1/poly(d)` per step (item 7 / R16), which reproduces `ℒ^6 log ℒ`.
* **Remaining obligation.** An ambient-relative almost-periodicity or doubling lemma at constant shrink, or a paid increment that avoids Theorem 4.9, if the log-log-free `1/6` bound is to follow from this transcription. (D_full) remains a separate obligation on the project's other increment path.

## 45. Round 42: fibre merge and a product packing bound for Theorem Q in coordinates (2026-12-03)

**Question.** Continue discharging `FormCoordQ`. Place a short relation as the first basis vector via `exists_basis_of_primitive`; sum that coordinate out with `gauss_poisson_cos` (the fibre merge), giving a non-negative mixture of `FormData` in one lower rank; turn `form_tail_le` into a concrete packing count and a useful `K` (e.g. `T^{-r}`); handle `S ≠ 0` by a direct quotient if the `β → ∞` limit is awkward. Target: an unconditional `glc_form_sized`, or a single smaller named field.

**Short answer.** The fibre merge and a concrete packing estimate are in Lean (`ThetaBohrCoord.lean`). Poisson in the first coordinate writes the rank-`(n+1)` form theta as a mixture of rank-`n` form thetas with non-negative, explicit weights (`formTheta_fibre`). When the first frequency is a relation (`γ 0 = 0`), those weights are independent of `x` (`formTheta_fibre_relation`). The theta mass is at most a product of one-dimensional Jacobi factors (`tsum_gq_le_prod`), so `form_tail_le` has an explicit half-width bound (`form_tail_le_prod`). Placing a short relation in the first coordinate by a change of basis, picking a single lower-rank `FormData` from the mixture with a useful `K` (e.g. `T^{-r}` or a `gColl` comparison), the `S ≠ 0` quotient, and an unconditional `glc_form_sized` are not proved. The remaining field is still `FormCoordQ`.

### 45.1 What is in Lean (`Erdos142Lean/CapSet/ThetaBohrCoord.lean`, all in `AxiomCheck`)

| result | content |
|---|---|
| `formTheta_fibre` | Poisson in the first coordinate: the rank-`(n+1)` form theta equals `(c₀^{1/2})⁻¹ Σ_m exp(-π (m-u₀)²/c₀)` times a rank-`n` form theta whose phases are shifted by `L₀·(m-u₀)` |
| `formTheta_fibre_relation` | If `γ 0 = 0`, the mixture weights are independent of `x`, and the tail is again a form theta (phases `aⱼ - L₀ⱼ (m+a₀)`) |
| `tsum_gq_le_prod` | `Σ_k exp(-π q(k)) ≤ ∏ᵢ (cᵢ^{1/2})⁻¹ Σ_m exp(-π m² / cᵢ)`, by `gauss_shift_le` and induction |
| `form_tail_le_prod` | `form_tail_le` with the half-width theta replaced by that product, giving an explicit packing estimate |

The unimodular completion and LDL transport remain those of §42.

### 45.2 Assumed or open

* Placing a short primitive relation as the first basis vector: `exists_basis_of_primitive` supplies the unimodular matrix, and LDL would rewrite the pulled-back form in `gq` coordinates, so that the first frequency is zero and `formTheta_fibre_relation` applies. The change-of-basis transport on `FormData` is not formalised.
* Selecting a single lower-rank `FormData` from the mixture (or a finite submixture) so that `FormCoordQ.requot` has a definite output, with no loss of relative mass.
* A useful size `K` for `gColl` (Theorem Q(iv): `T^{-r}`). The product bound is a packing estimate on the theta mass, not yet a comparison of `gColl` after a quotient. A det-style size `∏ √cᵢ` would drop by `√c₀` when the first coordinate is removed, and `c₀ = q(e₀)` is the length of the placed relation, but this is not hooked to `gColl`.
* The `S ≠ 0` datum as a direct quotient (dropping relation coordinates after a unimodular change, staying in `FormData`).
* `FormCoordQ` itself, and an unconditional `glc_form_sized`.

### 45.3 Angles tried

1. *Fibre formula from the existing positivity proof.* `tsum_gq_cos_nonneg` already performed Poisson in the first coordinate and induction on the Schur complement; `formTheta_fibre` is the same calculation as an equality of thetas rather than a sign.
2. *`consEquiv` reindexing.* The sum over `ℤ^{n+1}` is the iterated sum over the tail and the first coordinate, as in §37.
3. *Weights after Poisson.* The dual Gaussian `exp(-π (m-u₀)²/c₀)` and the prefactor `(c₀^{1/2})⁻¹` are non-negative, so the result is a mixture of lower-rank form thetas.
4. *Relations make the weights independent of `x`.* If `γ 0 = 0`, then `u₀(x) = -a₀` is constant, because `(0 : ZMod N).val = 0`. The mixture coefficients no longer depend on the group element.
5. *Tail phases stay in `FormData` shape.* The shifted argument is `(γⱼ x).val/N - (aⱼ - L₀ⱼ (m+a₀))`, i.e. the same frequencies and a translated phase table.
6. *Product bound by `gauss_shift_le`.* Each inner one-dimensional sum is at most the unshifted Jacobi factor; induction multiplies these factors over the coordinates.
7. *Empty form.* The rank-zero theta mass is `1`, and the empty product is `1`, which starts the induction.
8. *Half-width via `gq_smul`.* Replacing `c` by `c/2` turns `Σ exp(-π q/2)` into the setting of `tsum_gq_le_prod`, which is the factor in `form_tail_le`.
9. *Explicit packing threshold.* If `π q(k) ≥ T²` for `k ≠ 0`, then `θ(0)-1 ≤ e^{-T²/2} Πᵢ ((cᵢ/2)^{1/2})⁻¹ ϑ(2/cᵢ)`. This is a concrete form of the packing count; it is not yet a `K = T^{-r}` bound on `gColl`.
10. *Det-style size.* After a fibre merge that drops the first coordinate, `∏_{i>0} √cᵢ = (∏ √cᵢ)/√c₀`, and `gq(e₀) = c₀` is the squared length of the first basis vector. If that vector is a short relation of length `< T`, this would give a factor `T^{-1}` (up to `√π`). The comparison with `gColl` is not formalised.
11. *Change of basis still to do.* `exists_basis_of_primitive` and `FormCoords.ofPosDef` are the two ingredients, but they have not been applied to a `FormData` whose frequency vector is a primitive relation.
12. *Remaining field.* `FormCoordQ` still asks for a single re-smoothed `FormData` that is smooth, loses no relative mass, and has a useful `gColl` factor `K`. There is no unconditional `glc_form_sized`.

### 45.4 What this does *not* show

It does not discharge `FormCoordQ`, produce a `gColl` bound of the shape `T^{-r}`, construct the `S ≠ 0` quotient, or give an unconditional size-controlled GLC on `FormData`. The formalised pieces are the fibre merge (including the relation case with `x`-independent weights) and an explicit product form of the packing estimate `form_tail_le`.

## 46. Round 42: Croot–Sisask at constant shrink, and the large-`K` alternative (2026-12-03)

Round 41 left condition (3): an ambient-relative Croot–Sisask or doubling lemma at constant shrink, so that item 7 of the Theorem 1.4 shrink table (`B⁷ ⊆_{c/d} B⁶`, used for `|B⁶ + B⁷| ≤ 2|B⁶|`) becomes constant. This section tests whether that shrink is needed at all, and whether accepting `K = e^{O(d)}` at a constant dilate makes the extra density cost of `X` fit the per-step budget. (BJ §45 belongs to the concurrent Lean worker and is not edited here.)

The Croot–Sisask input is Theorem 4.9 of [arXiv:2603.27045](https://arxiv.org/abs/2603.27045), which is [9, Theorem 5.1] of Schoen–Sisask, [Forum of Mathematics, Sigma 4 (2016)](https://doi.org/10.1017/fms.2016.2) (arXiv:1408.2568). Bloom–Sisask [arXiv:2309.02353](https://arxiv.org/abs/2309.02353), Theorem 7, records the same bound. Raghavan's ℒ is `ℒ(α) = log(2/α)`.

### 46.1 Lean (`RaghavanVolume.lean`, extended, axiom-clean)

These are real-number identities. They do not formalise Croot–Sisask or Chang, and they do not claim a large-`K` step.

| theorem | content |
|---|---|
| `cs_xi_log_le` | `ξ ≥ exp(−C ℒ(η) log(2K))` implies `log(1/ξ) ≤ C ℒ(η) log(2K)` |
| `cs_xi_log_le_of_logK` | if also `log(2K) ≤ A d + B`, then `log(1/ξ) ≤ C ℒ(η)(A d + B)` |
| `rank_succ_le` | `d' ≤ d + C(A d + B)` rearranges as `d' ≤ (1+C A)d + C B` |
| `rank_chain_geom_le` | `d_{j+1} ≤ r d_j + S` with `r ≥ 1` gives `d_n ≤ r^n (d_0 + n S)` |
| `rank_add_const_le` | `d_{j+1} ≤ d_j + C` gives `d_n ≤ d_0 + n C` (small-`K` budget) |
| `one_add_mul_sq_pow_le` | `(1 + c ℓ^2)^n ≤ exp(n(log(1+c) + 2 log ℓ))` for `ℓ ≥ 1` |
| `volume_exp_le_of_held_rank` | if rank stayed `≤ M ℓ^5` and each of `n ≤ N₀ ℓ` steps paid log-volume `C ℓ^2 d`, the product is `exp(O(ℓ^8))` (counterfactual) |
| `two_pow_neg_le_of_exp_rpow` | `N ≤ exp(K ℓ^p)` implies the log-log-free density shape of exponent `1/p` |

### 46.2 What Theorem 4.9 actually costs

Theorem 4.9 supplies `X ⊆ S` with `|X| ≥ exp(−O(k² ε^{-2} ℒ(η) log(2K)))|S|` whenever `|A+S| ≤ K|A|` and `η = |M|/|L|`. Lemma 4.10 then returns a Bohr set of rank `d + O(ℒ(ξ))` and (classically) radius `Ω(ρ ν/(d² ℒ(ξ)))`. In the proof of Proposition 4.2 one has `k = O(1)`, `ε = 2^{-12}`, `ν = Ω(1)`, `η ≥ α^{O(ℒ(α))}` so `ℒ(η) = O(ℒ(α)²)`, and, with the shrink of item 7,

`|A₂ + B⁷| ≤ |B⁶ + B⁷| ≤ 2|B⁶| ≤ α^{-O(ℒ(α))}|A₂|`,

hence `log(2K) = O(ℒ(α)²)` and `ξ ≥ exp(−O(ℒ(α)⁴))`. The added rank is `O(ℒ(α)⁴)` per step (`rank_add_const_le`), and after `O(ℒ)` steps one has `d = O(ℒ^5)`.

The factor `2` itself is not essential. Any bound with `log K = O(poly(ℒ(α)))` keeps the same shape. The question is whether a constant dilate, which only gives `K = e^{O(d)} α^{-O(ℒ)}` by the crude Bohr volume `|B_{Cρ}|/|B_ρ| ≍ C^{O(d)}`, is affordable.

### 46.3 Angles (13)

1. **Exact `K`-dependence, then Chang.** From Theorem 4.9 and `cs_xi_log_le_of_logK`, a bound `log(2K) ≤ A d + B` produces `ℒ(ξ) = O(ℒ(η)(A d + B))`. Under `FormCoordQ`, the classical `1/(d² ℒ(ξ))` old-width shrink of Lemma 4.10 becomes a constant, but the *rank* increment remains `O(ℒ(ξ))` new frequencies (GLC at threshold `1/2`, §14 angle 4 and §17). The cost is not only a density of `X`; it is charged as rank, then as volume `c^{O(ℒ(ξ))}` of the new Bohr set.

2. **Accept `K = e^{O(d)}` at a constant dilate.** Then `log(2K) = O(d + ℒ(α)²)`, so `ℒ(ξ) = O(ℒ(α)² d + ℒ(α)⁴)`. The rank law is `d' ≤ d(1 + O(ℒ²)) + O(ℒ^4)` (`rank_succ_le`). Over `J = O(ℒ)` steps, `rank_chain_geom_le` and `one_add_mul_sq_pow_le` give `d_J ≤ exp(O(ℒ log ℒ))` times a polynomial in `ℒ`. This is a geometric explosion of rank, not a one-time log-volume `O(d)` factor. The volume of the final Bohr set is then far larger than `exp(O(ℒ^C))` for any fixed `C`, and there is no power-saving bound of the shape `two_pow_neg_le_of_exp_rpow`.

3. **Counterfactual held-rank volume.** If, contrary to angle 2, the rank were held at `d = O(ℒ^5)` and each step paid only log-volume `O(ℒ² d)`, then `volume_exp_le_of_held_rank` would give `exp(O(ℒ^8))` and a log-log-free exponent `1/8` (`two_pow_neg_le_of_exp_rpow`). This bookkeeping is recorded only to name the gap: the large-`K` recurrence does not hold the rank.

4. **Is `|B⁶ + B⁷| ≤ 2|B⁶|` necessary?** For the *small-`K`* budget, no: any `log K = O(poly(ℒ))` is enough, and Raghavan already has `K = α^{-O(ℒ)}` from the density of `A₂`. The factor `2` is a convenient regularity scale. What *is* necessary, in this transcription, is that `log K` not contain a `Θ(d)` term. A constant dilate introduces exactly that term.

5. **Weighted (posterior) Croot–Sisask, no `K` hypothesis** (§16, Lean `exists_shift_posterior_ge`). The doubling constant disappears, effectively `K = 1/α`. The posterior width is `k^{-1/2}` (Gaussians) or `ρ/k` (Bohr boxes), and the uniform `L^p` Hölder factor against a non-flat ambient forces `p ≳ √d`, hence width `d^{-1/4}`. This is R16, and it is a radius shrink, not a constant one.

6. **Gaussian measures, covariance sum, and Prékopa–Leindler.** A Gaussian is log-concave, and the convolution of two Gaussians is a Gaussian of width `√2` (exact covariance addition, Lean `gaussianReal` widths in §14). This is a constant-factor *measure* doubling, not a bound `|A+S| ≤ K|A|` for subsets. A dimension-free isotropic Gaussian Croot–Sisask is false (§14 angle 5): for `A` equal to the ambient, `ε`-almost periods have relative mass `e^{−Θ(d)}`, and Chang returns `Θ(d)` frequencies. That is the large-`K` / small-`ξ` cost of angle 2, and it is tight for this example, not only a worst-case bound.

7. **Bloom–Sisask, arXiv:2309.02353 Theorem 7 and arXiv:2302.07211.** Theorem 7 is the same `exp(−O(ε^{-2} k² ℒ(η) log K))` density. In the integer/Bohr setting they record an additional loss of Bohr size comparable to `d ℒ(α)`, and they identify that loss as the source of the two logs between `𝔽_p^n` and `ℤ`. Their variants still use a small-doubling hypothesis to place `X` inside a Bohr set. They do not supply a constant-shrink, small-`ℒ(ξ)` lemma.

8. **Schoen–Sisask local Croot–Sisask** (arXiv:1408.2568, Theorems 2.1 and 5.1). The local `L^p` form assumes `|A+S| ≤ K|A|` and gives `|T| ≥ 0.99 K^{−C p k²/ε²}|S|`; Theorem 5.1 is the `L^∞` form used by Raghavan, with the same `log(2K)`. Passing to a local statement does not remove the doubling hypothesis.

9. **Sanders' regular-pair trick.** For a regular Bohr set, a dilate of relative radius `≲ κ/d` satisfies `|B + B'| ≤ (1+κ)|B|` (e.g. Schoen, arXiv:1106.1601, Lemma 4.7 and Corollary 4.8). This *is* the shrink of item 7. It is the standard way to arrange small doubling, not a substitute for it.

10. **Comparison with R16.** R16 is the statement that translation almost periodicity relative to an ambient, at constant shrink, costs `d^{−1/4}` (Gaussians) or `d^{−1}` (Bohr boxes). Accepting `K = e^{O(d)}` is the same obstruction in density language: almost periods at constant shrink have mass `e^{−Θ(d)}` (angle 6), and feeding that density to Chang costs `Θ(d)` (or `Θ(ℒ² d)`) new frequencies per step, which compounds (angle 2). The two routes — shrink the radius by `1/poly(d)`, or keep the radius and pay `e^{−Θ(d)}` in `ξ` — are the same cost, accounted differently. This section does not differ from R16, and does not remove it.

11. **The global (`𝔽_q^n`) form.** Raghavan's Theorem 3.4 (and Bloom–Sisask Theorem 5) takes almost periods in the whole group, with no `K`, and `|X| ≥ exp(−O(k² ε^{-2} ℒ(α₁) ℒ(α₂)))|G|`. Combined with a subspace Chang, this is why Theorem 1.5 is `exp(−Ω((log N)^{1/5}))` with no log log. On `ℤ/N` the current ambient is a Bohr set of rank `d`, and almost periods are required to lie in a dilate of that set if the next increment is to remain inside a controlled Bohr set at constant old-width. Replacing `S` by `G` reopens the old-width problem that item 7 and Lemma 4.10 were arranged to close.

12. **Adjusting `k`, `ε`, or `η`.** The tail `2^{1−k}` and the increment `ε = 2^{−12}` force `k = O(1)` and `ε = Θ(1)` in Proposition 4.2. The product `k² ε^{-2} ℒ(η) log(2K)` cannot cancel a `log(2K) = Θ(d)` term without enlarging `k` or `ε^{-1}` enough to reintroduce a shrink or a tail problem.

13. **Charging `ξ` only as a final 3AP volume.** A single factor `exp(−O(ℒ² d))` at the last step would be `exp(−O(ℒ^7))` if `d` were still `O(ℒ^5)`, a log-log-free exponent `1/7`. Intermediate increments, however, need a Bohr set `B^8` on which to continue, so the Chang rank increment of angle 1 is incurred at every step.

### 46.4 Verdict and named conditions

Condition (3) is not obtained by accepting `K = e^{O(d)}` at a constant dilate, nor by the Gaussian covariance-sum or by the Bloom–Sisask, Schoen–Sisask, or Sanders regular-pair variants above.

The exact remaining cost, in this transcription of Theorem 4.9, is as follows.

* If one keeps `log K = O(poly(ℒ))`, one still needs a shrink of the ambient of size `1/poly(d)` per step (item 7, or the posterior width of angle 5). Under `FormCoordQ` and Gaussian divisibility the other shrinks of §44 are constant or paid, and the volume remains `exp(−O(ℒ^6 log ℒ))`, which is Theorem 1.4.
* If one drops that shrink and accepts `K = e^{O(d)}`, the Chang rank grows by a factor `1 + O(ℒ²)` at each of `O(ℒ)` steps and becomes `exp(O(ℒ log ℒ))`. That is strictly worse, and is the same obstruction as R16.

A log-log-free `1/6` assembly of Raghavan's iteration would still require all three named inputs, of which the third is not known and is not supplied by the large-`K` alternative:

1. `FormCoordQ` (GLC / Chang at constant old-width, new frequencies only);
2. Gaussian divisibility on `ℤ/N` (regularity averaging at constant shrink; still a sketch, the same smoothing as Theorem Q);
3. an ambient-relative Croot–Sisask or almost-periodicity lemma at constant shrink with `ξ ≥ exp(−O(poly(ℒ)))` (equivalently, `log K = O(poly(ℒ))` without a `1/poly(d)` radius shrink), which is not known.

No assembled log-log-free `1/6` statement is recorded. The bookkeeping of `volume_exp_le_of_const_radius` remains available if (3) is later supplied in the strong form `ξ ≥ exp(−O(poly(ℒ)))`.

### 46.5 Status

* **Proved (Lean):** the conversion from `log K` to `ℒ(ξ)`, the large-`K` and small-`K` rank recurrences, the `exp(O(ℒ log ℒ))` growth of a `1+O(ℒ²)` factor, the counterfactual `exp(O(ℒ^8))` volume, and the general `1/p` density shape.
* **Paper.** Every route that stays with translate-based Croot–Sisask at constant shrink either keeps a `1/poly(d)` radius shrink or pays an `e^{−Θ(d)}` density that explodes the rank. This is R16, not a new obstruction.
* **Remaining obligation.** Condition (3) in the strong form above, or a paid increment that avoids Theorem 4.9. (D_full) remains on the project's other path.

## 47. Round 43: twelve angles on condition (3) = R16 (2026-12-03)

Both remaining routes for a log-log-free `1/6` bound reduce to condition (3) of §44, which is R16: plentiful translation almost-periods (`ξ ≥ exp(−O(poly ℒ))`) of a convolution `1_A ∗ μ_B` at constant shrink of an isotropic ambient. This section tries twelve angles that are not among R1–R66. Several are adjacent to earlier ones; the distinction is recorded in each case. (If a concurrent Lean section is later numbered §47, this section keeps the number it had when written.)

The accounting uses the power-law model `|B_ρ| ≍ ρ^d` of Proposition A.4, formalised in `RaghavanVolume.lean`. It does not formalise Bohr sets, Croot–Sisask, or an increment.

### 47.1 Lean (extended `RaghavanVolume.lean`, axiom-clean)

| theorem | content |
|---|---|
| `pow_dilate_ratio` | `(C ρ)^d / ρ^d = C^d` |
| `pow_dilate_ratio_exp` | the same ratio is `exp(d log C)` for `C > 0` |
| `pow_dilate_ratio_independent` | the ratio is independent of the current radius |
| `pow_product_dilate_ratio` | widening only `r` of `d` directions by `C` costs `C^r` |
| `volume_exp_le_of_spectral_rank` | `n ≤ N₀ ℓ` steps, each of log-volume `C r` with `r ≤ M ℓ^4`, give `exp(O(ℓ^5))` |
| `volume_exp_le_of_full_rank_const` | the same with `r` replaced by `d ≤ M ℓ^5` and `C` constant gives `exp(O(ℓ^6))` |

A *constant* width shrink, or a constant-`C` volume factor `C^d` at full rank `d = O(ℒ^5)` over `O(ℒ)` steps, is already the log-log-free `1/6` shape (`volume_exp_le_of_const_radius`, `volume_exp_le_of_full_rank_const`, `two_pow_neg_le_of_exp_rpow`). The log log in Theorem 1.4 comes from a width ratio `1/poly(d)`, whose logarithm is `Θ(log ℒ)`, because `(poly d)^d = exp(Θ(d log d))` and the radius product is `exp(−O(ℒ log ℒ))`. A genuine constant-shrink or poly(ℒ)-rank product-doubling lemma would change the exponent bookkeeping; the angles below test whether one is available.

### 47.2 Angles (12)

1. **Anisotropic / product doubling, only in the directions Croot–Sisask uses.** Adjacent to §14 angle 9 and §16 angle 3 (anisotropic *translates*), but asked here of the *doubling hypothesis*. If `S` is a product of a narrow set in `r` spectral directions and a full-width set in the other `d−r` directions, `pow_product_dilate_ratio` says a constant widening costs `C^r`, not `C^d`. If `r = O(ℒ^4)` (the Chang budget for `A`), then `volume_exp_le_of_spectral_rank` gives `exp(O(ℒ^5))` and a log-log-free exponent `1/5`. The obstruction is that a set `A` of relative density `≍ α` in a Bohr set `B` of rank `d` already has those `d` frequencies as essential spectrum: if some old frequency were inessential, it could be dropped and the rank reduced. So the effective dimension for doubling is `d`, not a proper subset. Silent-direction widening of two full-width Gaussians or Bohr boxes is a factor `√2` or `2` in each such direction and costs `exp(Θ(d_silent))` with `d_silent ≈ d` (`pow_dilate_ratio_exp`). This does not give condition (3).

2. **Tilted-covariance Gaussians, with effective dimension equal to the rank of the spectral part.** The Cameron–Martin cost of a shift is `π |t|_{W^{-1}}^2`, so a covariance that is already wide in silent directions makes those directions cheap to leave unshifted. This is the Gaussian form of angle 1, and it meets the same obstruction: for `A` dense in the current ambient, the old directions are spectral, and the effective dimension is `d`.

3. **Multiplicative or dilation almost-periods.** Adjacent to unit dilations and Mehler moves (§16 angle 8, §18 angle 7), but as a different group action: almost-invariance of `1_A ∗ μ_B` under `x ↦ u x` for a large set of units `u ∈ (ℤ/N)*`. A 3AP is preserved by such maps, so the count is formally compatible. On `ℤ/N`, `γ_k(u x) = γ_{uk}(x)`, so a multiplicative move sends a Bohr set to one with dilated frequencies; it does not preserve a fixed additive Bohr set at constant width (unit dilations expand phases). Converting a large set of multiplicative almost-periods into an additive Bohr set at constant old-width shrink is a different lemma from Theorem 4.9, and is not known. This does not supply condition (3).

4. **Re-widening after an increment on the narrow set.** After a density increment on `B^8` (the `1/poly(d)`-narrow dilate, plus any new Chang frequencies), one might try to spread the increment back to a wider old set `B_{\mathrm{old,wide}} ∩ B_{\mathrm{new}}`. In the power-law model, the volume ratio of a constant re-widening is `C^d`, independent of how narrow `B^8` already is (`pow_dilate_ratio_independent`). A constant-factor density increment is then diluted by `exp(−Θ(d))` and disappears. Re-widening would preserve a constant increment only if the increment were already uniform in the old directions, i.e. if it were a new-frequency increment at constant old-width — which is the conclusion of condition (3) together with `FormCoordQ`, not a route to it.

5. **Amortising the `1/poly(d)` shrink against a cumulative-energy potential.** Adjacent to the (O1′) potentials of §27, but asked here of Raghavan's CS shrink. Each of the `Θ(ℒ(α))` density steps has gain `σ = 1+Θ(1)` (or is a bounded power of `α`), and each uses Theorem 4.9. The paid law allows only `O(u/\log u)` steps of cost `Θ(\log d) = Θ(\log u)` (`prod_shrink_ge_sparse`). A potential built from `1/α`, `log(1/α)`, or a bounded energy increment of size `Θ(1)` per step has budget `Θ(ℒ)`, which is not enough to pay `Θ(ℒ \log ℒ)` total width cost. The potential would help only if most steps could avoid the shrink, which is the original question.

6. **Shrink only once; Bourgain's pre-chosen regular radii.** For a *fixed* frequency set, a nested regular chain chosen in advance avoids a regularity search at each later radius. That does not apply to the CS doubling shrink, for two reasons recorded by the Lean identities. First, the frequency set grows, and a relative widening of the *current* Bohr set of rank `d_j` by a constant `C` costs `C^{d_j}` independently of how narrow the current radii already are (`pow_dilate_ratio_independent`): pre-narrowing does not make a later constant dilate have small doubling. To keep `|B+B'| ≤ 2|B|` one still needs a relative shrink `1/O(d_j)` of current widths at each step. Second, shrinking once at the start by the *product* of all later `1/poly(d)` factors yields the same final radius `exp(−O(ℒ \log ℒ))` and the same volume `exp(−O(ℒ^6 \log ℒ))`. Pre-choosing regular radii is a constant-factor device for a fixed `Λ`, not a substitute for condition (3).

7. **Croot–Sisask on `A−A` (or on `1_A ∘ 1_A`), using 3AP-freeness.** Adjacent to R44 (constant-shrink smoothing of a 3AP-free *set*), but asked of the difference set or the energy. 3AP-freeness bounds a trilinear form, not the doubling of `A−A`. For Behrend-type examples, `A−A` is a thick shell, and translation almost-periods of that shell at constant shrink have the same Cameron–Martin / radial cost as R16 and R44. Popular differences may be dense in the ambient, which makes a local doubling constant large rather than small. This does not produce `ξ ≥ exp(−O(poly ℒ))` at constant shrink.

8. **Bypass Theorem 4.9: convert the `L^p` bump of Proposition 4.2 directly to a GLC / Fourier increment on `A`.** Hölder lifting and sifting do not see widths (§16 angle 11). If the resulting bump of `μ_{A'} ∘ μ_{A'}` is carried by `O(poly ℒ)` frequencies, `FormCoordQ` / GLC would add those frequencies at constant old-width, and the bookkeeping of `volume_exp_le_of_spectral_rank` or `volume_exp_le_of_const_radius` would give a log-log-free `1/5` or `1/6` bound. This is available only when the bump is low-rank or has a large coefficient. When the energy is spread over the old dual of a rank-`d` Bohr set, the increment is an old-width shrink or a faint high-rank cascade, which is the (D) / R16 residual, not a new-frequency increment. Croot–Sisask is used in Proposition 4.2 precisely in the case where a single-frequency increment is not already in hand.

9. **One-direction-at-a-time local Croot–Sisask.** A relative shrink `O(1)` in a single direction has doubling cost `O(1)` in that direction (`pow_product_dilate_ratio` with `r = 1`). Repeating this in all `d` directions is a constant shrink of the isotropic ambient, which returns `|B_{1/2} + B_{1/2}| / |B_{1/2}| ≍ 2^d` (`pow_dilate_ratio`). It is the large-`K` problem of §46, not a reduction of the effective rank.

10. **Freiman modelling of the current Bohr set as a box in `ℝ^d`.** The continuous model is the setting in which the Cameron–Martin obstruction of §14 angle 5 was already computed, and in which a dimension-free isotropic Gaussian Croot–Sisask is false. Modelling does not remove R16.

11. **Random low-dimensional families of translates.** If only an `r`-dimensional space of translates were needed, a random or spectral `r`-plane with `r = O(poly ℒ)` would make the KL cost independent of `d`. As in angle 1, invariance of `1_A ∗ μ_B` for `A` dense in a rank-`d` ambient uses all `d` old phases, so a low-dimensional family leaves the complementary directions unstabilised.

12. **A one-shot volume charge `C^d` without width compounding.** If each step could pay a factor `C^{d_j}` in the 3AP count and then continue on a set of the original widths, `volume_exp_le_of_full_rank_const` would give `exp(O(ℒ^6))` and a log-log-free `1/6` bound even at full rank. There is no such mechanism: the next increment starts from the Bohr set just produced, so a volume factor that comes from a dilate compounds in the radius. This accounting distinguishes a (non-existent) one-shot charge from the width product that actually occurs.

### 47.3 Verdict, best angle, and the exact remaining gap

None of the twelve angles establishes condition (3).

The most promising accounting is angle 1 (with angle 2 and the low-rank case of angle 8): if doubling, or the `L^p` bump, could be confined to `r = O(poly ℒ)` directions *other than the old frequencies of a dense ambient*, the Lean identities would give a log-log-free exponent `1/5` or `1/6`. The exact remaining gap is that those old frequencies are essential. Equivalently, one still needs plentiful translation almost-periods of `1_A ∗ μ_B` at constant *old-width* shrink, with `ξ ≥ exp(−O(poly ℒ))`, or a conversion of the `L^p` bump to a GLC increment that does not route through Theorem 4.9 when the energy is spread on the old dual.

The named conditions are unchanged: `FormCoordQ`, Gaussian divisibility on `ℤ/N`, and that strong form of condition (3), which is not known. No assembled log-log-free `1/6` statement is recorded.

### 47.4 Status

* **Proved (Lean):** power-law dilate ratios, including independence of the current radius and the product-direction cost `C^r`; the `exp(O(ℒ^5))` and constant-`C` `exp(O(ℒ^6))` volume products.
* **Paper.** Twelve angles on condition (3), not among R1–R66. All either fail outright or reduce to the same gap: effective dimension `d` for a set dense in a rank-`d` ambient.
* **Remaining obligation.** Condition (3) in the strong form above, or a paid increment that avoids Theorem 4.9 when energy is spread on the old dual. (D_full) remains on the project's other path.

## 48. Round 43: placing a relation, fibre pick, and a conditional size-controlled GLC on forms (2026-12-03)

**Question.** Finish `FormCoordQ` (§45): apply `exists_basis_of_primitive` and `FormCoords.ofPosDef` so a short primitive relation becomes the first frequency; choose one lower-rank tail without losing relative mass (some mixture component has ratio at least the average); turn `form_tail_le_prod` into a concrete `gColl` factor `K` (e.g. `T^{-r}`); handle `S ≠ 0` by a direct quotient definition; then an unconditional `glc_form_sized`. If the full theorem resists, leave one smaller named field.

**Short answer.** The change of basis, the fibre pick, a direct quotient, a product packing factor, and a *conditional* `glc_form_sized` are in Lean (`ThetaBohrPlace.lean`). A primitive relation is placed as the first frequency by completing it to a `ℤ`-basis and re-factorising the Gram matrix (`FormData.rebasis`, `rebasis_gamma0`, `rebasis_c0`). When that first frequency vanishes, the weight is an `x`-independent mixture of lower-rank `FormData`, and the countable mixture lemma selects a tail with no loss of relative mass (`wt_fibre`, `exists_fibre_ratio`). Dropping the first coordinate is the direct `S ≠ 0` quotient (`dropFirst`, `quotFirst`), staying inside `FormData`. The product `∏ √cᵢ` shrinks by `√c₀` on a drop, and if `π c₀ ≤ T²` this is at least `√π / T` (`inv_sqrt_c_ge`). That factor is not yet a bound on `gColl`. `glc_form_sized` is Theorem GLC with size on `FormData`, but only given a `FormCoordQ`. The remaining field is still `FormCoordQ`: a single re-smoothing map with smoothness, relative mass, and a useful `gColl` factor `K`. There is no unconditional size-controlled GLC on forms.

### 48.1 What was already in place

From §42: a primitive vector of `ℤⁿ` completes to a basis (`exists_basis_of_primitive`), and a real `PosDef` matrix is written in `gq` coordinates (`FormCoords.ofPosDef`). From §45: Poisson in the first coordinate is a non-negative mixture of lower-rank form thetas (`formTheta_fibre`), with `x`-independent weights when `γ 0 = 0` (`formTheta_fibre_relation`), and `form_tail_le` has an explicit product bound (`form_tail_le_prod`). The mixture lemma `exists_relRatio_ge_of_tsum_mixture` was already proved in `ThetaBohrQuotient.lean` (§32).

### 48.2 Lean (`ThetaBohrPlace.lean`, axiom-clean)

| Statement | Content |
| --- | --- |
| `gqMatrix`, `gqMatrix_posDef`, `matrixForm_gqMatrix` | The Gram matrix of a `gq` form is `Uᵀ D U` with `U` upper unitriangular; it is positive definite and realises `gq` |
| `basisMat`, `congrMat_posDef` | A `ℤ`-basis gives a unimodular real matrix; the congruence `Pᵀ S P` stays positive definite |
| `FormData.rebasis`, `rebasis_gamma0`, `exists_rebasis_relation`, `rebasis_c0` | Rewrite a datum in that basis via `FormCoords.ofPosDef`. If the first basis vector is a relation, the new first frequency is `0`, and the new leading coefficient is the old form of that vector |
| `FormData.dropFirst`, `FormData.quotFirst` | Drop the first coordinate (the `m = 0` fibre is the direct quotient). This is the `S ≠ 0` datum, staying in `FormData`, without a `β → ∞` limit |
| `FormData.wt_fibre`, `exists_fibre_ratio` | When `γ 0 = 0`, the weight is the fibre mixture; some tail has relative mass on `X` at least that of the original |
| `formDetSize`, `dropFirst_formDetSize`, `inv_sqrt_c_ge` | `∏ √cᵢ` drops by `√c₀`; if `π c₀ ≤ T²` then `1/√c₀ ≥ √π / T`. Not a `gColl` bound |
| `glc_form_sized` | Theorem GLC with size on `FormData`, conditional only on `FormCoordQ` |

### 48.3 Twelve angles

1. *Gram matrix.* The recursive form `gq` is `xᵀ Uᵀ D U x` with `U` upper unitriangular, so Mathlib's `PosDef` and LDL apply to an existing `FormData`, not only to a matrix given in advance.
2. *Unimodular congruence.* `Basis.toMatrix` of a `ℤ`-basis of `ℤⁿ` has unit determinant, so the realification is injective and `Pᵀ S P` is positive definite.
3. *Placing a relation.* If `v` is primitive and `∑ vᵢ γᵢ = 0` in `ZMod N`, some basis has `b 0 = v`, and `rebasis` makes the first frequency vanish. This is the wiring of `exists_basis_of_primitive` to `FormData`.
4. *Leading coefficient.* After the change of basis, `c₀` is the old quadratic form of `v`. If `v` is short, the first dropped coefficient is short.
5. *Fibre identity on data.* `formTheta_fibre_relation` packages as `wt_fibre`: the original weight is an explicit non-negative combination of `dropFirst m` weights, with coefficients independent of `x`.
6. *Picking a tail.* The countable mixture lemma gives a fibre with relative mass at least the average. No mass is lost on `X`.
7. *Direct quotient.* `quotFirst` (the `m = 0` fibre) is a lower-rank `FormData`. After a unimodular change that places relations first, dropping those coordinates stays in the same type. This is the `S ≠ 0` construction, not a `β → ∞` limit.
8. *Product packing factor.* `formDetSize` shrinks by `√c₀` on a drop. Combined with `rebasis_c0`, a short relation of form `< T²/π` gives a factor at least `√π / T`.
9. *Not `gColl`.* `formDetSize` is not the collision size `(∑ wt)² / (N ∑ wt²)` used by `FormCoordQ.size` and `GQSized`. The packing product is not hooked to `gColl`.
10. *Births are not included.* `FormCoordQ.requot` must re-smooth a *birth* `wt · tbFac(θx−s)`, not only a static datum. Representing a birth as a `FormData` with one extra frequency, then placing a relation among the enlarged frequencies, is not formalised.
11. *Smoothness of a tail.* Phases of a fibre depend on `m`, but `P` and `γ` of the tail do not. Whether a tail of a smooth datum is itself smooth (or can be restored by `form_tail_le`) is not proved, and is needed for `FormCoordQ.smooth`.
12. *Remaining field.* `FormCoordQ` still asks for one re-smoothed `FormData` that is smooth, loses no relative mass, and has a useful `gColl` factor `K`. `glc_form_sized` is that theorem once `FormCoordQ` is given. There is no unconditional size-controlled GLC on `FormData`.

### 48.4 What this does *not* show

It does not discharge `FormCoordQ`, produce a `gColl` bound of the shape `T^{-r}`, or give an unconditional `glc_form_sized`. The formalised pieces are the change-of-basis placement of a primitive relation, the fibre mixture and a mass-preserving pick, a direct quotient by dropping relation coordinates, a product packing factor on `∏ √cᵢ`, and Theorem GLC with size on forms *conditional* on `FormCoordQ`.

## 49. Round 44: from Kelley–Meka `L^p` unbalancing to a GLC increment, bypassing Theorem 4.9 (2026-12-03)

Round 43 left open a conversion of the `L^p` bump of Proposition 4.2 to a GLC increment that does not route through Theorem 4.9, *when the energy is spread on the old dual* (R73). This section attacks that conversion. The model increment is
`‖μ_A ∘ μ_A‖_{L^p(μ_B)} ≥ (1+ε)` (or `‖(1_A−α)∗(1_A−α)‖_{L^p(μ_B)} ≥ εα²`) with `p = O(ℒ(α))`, as in Raghavan's Lemma 3.2 and the Hölder lifting of [4]. The question is whether this yields a theta-Bohr / GLC density increment at constant old-width shrink. (BJ §48 belongs to the concurrent Lean worker and is not edited here.)

### 49.1 Lean (`RaghavanVolume.lean`, extended, axiom-clean)

These identities do not formalise the increment.

| theorem | content |
|---|---|
| `rank_add_pow_le_of_steps` | `d_{j+1} ≤ d_j + C ℓ^k` over `n ≤ N₀ ℓ` steps gives `d_n ≤ d_0 + N₀ C ℓ^{k+1}` |
| `volume_exp_le_of_bounded_radius` | if `ρ ≥ ρ₀ ∈ (0, 4]` and `d ≤ M ℓ^a`, then `(4/ρ)^{2d} ≤ exp(2M log(4/ρ₀) ℓ^a)` |

Together with `two_pow_neg_le_of_exp_rpow`, a bounded-radius iteration of rank `O(ℒ^a)` is a log-log-free density bound of exponent `1/a`. A further per-step constant shrink of old widths (`ρ ≥ e^{−C ℒ}`) restores the `ℓ^{a+1}` volume of `volume_exp_le_of_const_radius` and the exponent `1/(a+1)`.

### 49.2 Exponent arithmetic, conditional on a successful conversion

Raghavan's finite-field increment (Proposition 3.1, Theorem 1.5) adds `O(ℒ(α)^4)` to the codimension at each of `O(ℒ)` steps, for total rank `O(ℒ^5)`, and the ambient is a subspace (no radius). The 3AP comparison is `N ≤ exp(O(ℒ^5))`, hence `r₃(N) ≤ N exp(−c (log N)^{1/5})`. In the power-law model this is `volume_exp_le_of_bounded_radius` with `a = 5` (`rank_add_pow_le_of_steps` at `k = 4`).

The same rank budget, transferred to a theta-Bohr set whose *old widths are not shrunk* (only new frequencies, each of constant width, under `FormCoordQ`), would therefore be a **log-log-free `1/5`** bound. If, in addition, each step shrinks old widths by a constant (`ρ ≥ e^{−C ℒ}`), `volume_exp_le_of_const_radius` gives volume `exp(O(ℒ^6))` and a **log-log-free `1/6`** bound. Neither arithmetic applies until the conversion produces new frequencies at constant old-width, rather than a refinement of the old dual.

### 49.3 Angles (12)

1. **`L^p` as an `L^2` norm of a pointwise power; Chang on the `p`-fold sumset.** For `h = μ_A ∘ μ_A` one has `‖h‖_p^p = ‖h^{p/2}‖_2^2`, and the Fourier transform of a pointwise power is a convolution of transforms: `ˆ(h^{m})` is supported on the `m`-fold sumset of `supp ˆh`. Chang or GLC applied to this `p`-fold structure sees only `span(Spec(h))`. When the energy of `h` is spread on the old dual of `B`, that span is the old span, and no new frequency is born. The `p`-fold construction does not escape the old directions.

2. **Kelley–Meka dependent random choice, then a large Fourier coefficient of the cross-correlation.** Lemma 3.3 (and the integer analogue in Proposition 4.2) produces `A₁, A₂` with `⟨μ_{A₁} ∘ μ_{A₂}, 1_S⟩ ≥ 1−ε` on a level set `S` of `h`. This is a physical-space statement. It does not by itself give a new frequency `γ` with `|ˆμ_{A₁}(γ) ˆμ_{A₂}(γ)|` large. The mass of the cross-correlation lies on `S`, so its spectrum is constrained by `Spec(h)`. When `Spec(h)` is the old dual, the large coefficients are old. This is why Proposition 3.1, after the same sifting, still invokes almost-periodicity (Theorem 3.4) rather than a single-coefficient increment.

3. **Bloom–Sisask spectral boosting, from an `L^p` mass to an `L^∞` coefficient with a `poly(ℒ)` loss.** Boosting, as in [arXiv:2007.03528](https://arxiv.org/abs/2007.03528), uses additive structure on a low-level spectrum to place a translate of that spectrum into a higher-level spectrum, and thereby improves an `L^2` increment. When the energy is already on the old dual, a “higher level” is a finer old-width constraint, not a new frequency. R58 recorded that boosting an `o(1)` increment to a constant, *at constant old-width shrink*, is not available: the boost carries a width shrink that depends on the starting increment. A `poly(ℒ)` loss in the height does not change the span.

4. **Gaussian Hölder lifting and sifting, with the sifted sets as GLC input.** These steps do not see widths (§16 angle 11). Under Gaussian divisibility they may be run at constant shrink of the ambient. GLC then applies to `A₁`, to `S`, or to a weight on `S`, at whatever frequencies those objects actually have. When the bump is a function of the old phases, those frequencies are old. Smoothness of the ambient (the GLC hypothesis on `ν`) does not create new frequencies in the subset.

5. **The `𝔽_q^n` argument of Raghavan, Bloom–Sisask, and Kelley–Meka: what replaces the Bohr-radius shrink, and whether theta-Bohr transfers it.** Croot–Sisask is *not* omitted in the finite-field proof. Raghavan's Theorem 3.4 (a special case of Schoen–Sisask, Theorem 3.2) supplies a global almost-period set `X ⊆ G` of density `exp(−O(ℒ(α)^4))`; Lemma 3.5 then replaces `X` by a subspace of codimension `O(ℒ(α)^4)`. What is absent is a *narrow dilate*: the ambient is already a subspace `V`, so `V+V = V` and the doubling constant is `O(1/α)`, hence `log K = O(ℒ(α))`, not `Θ(d)`. The iteration therefore has no radius to shrink, volume `|V_J| ≥ exp(−O(ℒ^5)) N`, and Theorem 1.5 is log-log-free of exponent `1/5`. A theta-Bohr or classical Bohr set is not additively closed: `ν ∗ ν` is a Gaussian of width `√2`, and `|B+B|/|B| = e^{Θ(d)}` at constant shrink (§46, `pow_dilate_ratio`). The finite-field replacement therefore does not transfer. It *is* condition (3) in group language: an ambient with small doubling at constant shrink.

6. **GLC / Chang applied directly to the unbalancing level set `S`.** Markov and the bound `h ≤ α^{−1}` give `μ(S) ≥ exp(−O(ℒ(α)^2))` in typical ranges, so `ℒ(ξ) = O(ℒ^2)` and a successful new-frequency increment would improve the rank budget (`k = 2` in `rank_add_pow_le_of_steps`) still further. But `S` is a superlevel of a convolution, hence a function of `Spec(h)`. When that spectrum is the old dual, `Δ_{1/2}(S)` lies in the old span, and GLC does not add new frequencies.

7. **Hausdorff–Young or `L^p`–`L^∞` interpolation, from `‖h‖_p` to `‖ˆh‖_∞`.** A large physical-space tail of `h` need not produce a large single Fourier coefficient. That is why the unbalancing lemma is not already a Meshulam-type increment. Interpolation against `‖h‖_∞ ≤ α^{−1}` and `‖h‖_2` (Parseval) yields at best a small coefficient when the energy is spread over many old frequencies.

8. **Duality: the `L^{p'}` witness is a power of `h`.** An extremal functional for `‖h‖_p` is proportional to `h^{p−1}`. Its spectrum is the `(p−1)`-fold sumset of `Spec(h)`, which is angle 1 again.

9. **Restriction to the old Bohr torus.** If `h` is a function of the old phases, the increment is a problem on a compact torus of dimension `d`. A further increment there is a refinement of old widths, or a higher harmonic of an old frequency, which in the theta-Bohr calculus is an old-direction shrink. This is the (D) / (D_full) residual, not a constant-old-width GLC increment.

10. **Even-moment expansions and Gowers inverses.** For even `p`, `‖h‖_p^p` is a `2p`-linear form. The `U^2` inverse is Fourier analysis and returns to angle 7. A higher Gowers inverse is the wrong tool for three-term progressions and has a large rank cost.

11. **GLC on `A` itself at a small threshold, to capture mid-size old coefficients.** At `η = 1/2` one sees only coefficients of size `1/2`, typically the old Bohr frequencies already built into `B`. A smaller `η` can capture a mid-spectrum, at rank `O(η^{−2} ℒ)` or by shrinking old widths by `2^{−J}` across a cascade, which is the unpaid (D_full) cost of §40–§43, not a bypass of Theorem 4.9 at constant old-width.

12. **The polynomial method, as used for cap sets.** It has no known analogue on `ℤ/N` or on Bohr sets (as Raghavan notes after Theorem 1.5), and is not a transfer of the finite-field *Kelley–Meka* argument, which itself uses Theorem 3.4.

### 49.4 Verdict, best angle, and the exact gap

The conversion is not obtained, in the case where energy is spread on the old dual.

The most informative angle is the finite-field comparison (angle 5), together with the span obstruction (angles 1, 6, 8). In `𝔽_q^n` one still uses Croot–Sisask, but globally, and Chang produces a subspace; there is no radius. That argument would give a log-log-free `1/5` bound on `ℤ/N` *if* a theta-Bohr ambient could play the role of a subspace (bounded radius, `+ O(ℒ^4)` new frequencies per step: §49.2). It cannot, because a theta-Bohr measure is not additively closed. Every other route that stays with the `L^p` bump meets the same spectral fact: a power, a level set, a sifted cross-correlation, or a boosting of `h` has spectrum in `span(Spec(h))`, and when the energy is on the old dual that span is old.

The exact remaining gap is therefore unchanged in substance, and can be named in two equivalent ways: a Croot–Sisask or almost-periodicity lemma at constant old-width shrink with `ξ ≥ exp(−O(poly ℒ))` (condition (3) / R16), or a lemma that turns an `L^p` bump whose energy is spread on the old dual into a *new-frequency* GLC increment at constant old-width, which is not known. The named conditions remain `FormCoordQ`, Gaussian divisibility on `ℤ/N`, and that lemma. No assembled log-log-free `1/5` or `1/6` statement is recorded.

### 49.5 Status

* **Proved (Lean):** a polynomial per-step rank budget, and the bounded-radius volume that realises the `1/a` density shape (the `1/5` shape of Theorem 1.5 when `a = 5`).
* **Paper.** Twelve angles on the `L^p`-to-GLC conversion, including the case of energy on the old dual. Croot–Sisask is used in the finite-field proof; what does not transfer is additive closure of the ambient.
* **Remaining obligation.** Condition (3), or a new-frequency increment from an old-span `L^p` bump. (D_full) remains on the project's other path.

## 50. Round 45: the old-span case — a constant-radius increment, or new frequencies (2026-12-03)

Round 44 recorded that a conversion of the Kelley–Meka `L^p` bump to a GLC increment, bypassing Theorem 4.9, is not obtained when the energy is spread on the old dual (R73, R77–R80). This section attacks that remaining case itself: when `Spec(h) ⊆ span(Λ)` for `h = μ_A ∘ μ_A` and `Λ` the current frequencies, obtain either a density increment at bounded or constant-shrunk old radius, or a new frequency. The ten angles are not among R1–R80. (BJ §48 is the concurrent Lean worker's section and is not edited here.)

### 50.1 Lean (`RaghavanVolume.lean`, extended, axiom-clean)

These identities do not formalise an increment. They are product-of-widths identities for a Bohr-box / Gaussian model.

| theorem | content |
|---|---|
| `prod_width_ratio` | `(∏ σ_i) / (∏ ρ_i) = ∏ (σ_i/ρ_i)` |
| `reshape_volume_eq_of_prod` | if `∏ σ_i = ∏ ρ_i`, the volume ratio is `1` |
| `reshape_two_dir_balance` | `(a/λ)(bλ) = ab` |
| `inherited_density_of_coarser` | `α ρ^d / ρ'^d = α (ρ/ρ')^d` |
| `inherited_density_of_coarser_le` | if `0 ≤ ρ ≤ ρ'` and `α ≥ 0`, that quantity is `≤ α` |
| `inherited_density_of_rank_drop` | `α ρ^d / ρ^r = α ρ^{d-r}` for `r ≤ d` |
| `harmonic_all_dir_ratio` | `(ρ/k)^d / ρ^d = k^{-d}` |
| `harmonic_all_dir_cost` | `ρ^d / (ρ/k)^d = exp(d log k)` |
| `harmonic_one_dir_ratio` | one direction narrowed by `k` costs a factor `k` |

### 50.2 Exponent arithmetic

A preliminary distinction is needed. A trigonometric polynomial whose spectrum lies in `Λ` itself (no higher harmonics) varies by `O(ρ)` on the current Bohr set `B_ρ`. For small `ρ` it is almost constant on `B`, so a large `L^p` bump cannot occur unless the current radius is already bounded. The old-span case that *survives at small radius* must use integer combinations and high harmonics of `Λ`. Those oscillate at scale `ρ/k` and are a finer old-width constraint — the scale-profile form of (D) already named `(D_fine)` / `(D_full)` in BJ §38–§40, now written in the form coordinates of `ThetaBohrForm`.

The volume comparisons are then as follows.

* A reshape that preserves the product of widths has volume ratio `1` (`reshape_volume_eq_of_prod`). If such a reshape captured the bump, there would be no volume cost, and `volume_exp_le_of_bounded_radius` at rank `O(ℒ^5)` would be a log-log-free `1/5`.
* An anisotropic shrink of only `r` directions by a constant, with the others held, costs `C^r` (`pow_product_dilate_ratio`). If `r ≤ M ℒ^4`, `volume_exp_le_of_spectral_rank` gives a product `exp(O(ℒ^5))` over `O(ℒ)` steps: a log-log-free `1/5` at bounded remaining radius.
* An isotropic shrink of every old direction by a *constant* factor `k` costs `k^d = exp(d log k)` (`harmonic_all_dir_cost`). With `d ≤ M ℒ^5`, `volume_exp_le_of_full_rank_const` / `volume_exp_le_of_const_radius` give volume `exp(O(ℒ^6))` and a log-log-free `1/6`.
* The same isotropic shrink with `k = poly(d)`, or with `k` any positive power of `d`, costs `exp(O(ℒ^5 log ℒ))`, which is Raghavan's residual.
* A coarser same-rank box (`ρ' > ρ`) inherits relative density at most `α` (`inherited_density_of_coarser_le`). For `A` already supported on the narrower box, a factor-`(1+ε)` increment on the coarser box, measured against the current `α`, is impossible. Dropping constraints at the same radius likewise dilutes by `ρ^{d-r}` (`inherited_density_of_rank_drop`).

None of this arithmetic applies to the isotropic fine-scale case until a constant-factor (not `1/poly(d)`) shrink, or a low-rank reshape, is obtained.

### 50.3 Angles (10)

**(a) Lift to the torus `T^d` via the old phase map `φ: ℤ/Nℤ → T^d`.** The map `φ(x) = (γ_1(x),…,γ_d(x))` is a homomorphism. Its image `C = φ(ℤ/Nℤ)` is a cyclic subgroup of `T^d`, a winding of a one-parameter subgroup. It is never topologically dense in `T^d` for `d ≥ 2`; "equidistribution at scale `ρ`" is the right dichotomy. If there is a short integer relation among the `γ_j`, the image at scale `ρ` lies near a proper subtorus, and Theorem Q together with the placement of a primitive relation (BJ §12, §48) drops a coordinate and reduces rank. After all short relations have been quotiented, the points of `C` in a `ρ`-box are equidistributed in that box, and the ambient is a genuine rank-`d` Bohr set (or GAP) of volume `∼ ρ^d N`. Translations by small torus elements that *lift* to `ℤ/Nℤ` are exactly the elements of a narrower dilate `B_δ`. Those that remain inside a constant-radius neighbourhood are translations by `B_{cρ}`, a constant shrink of the current ambient, not a transverse motion off the winding. An old-span function is the pullback of a function `H` on `T^d`; high harmonics of `H` are high-frequency on the same torus, and an increment or regularity argument for `H` is a finer-scale increment in the same coordinates. The dichotomy therefore reduces to Theorem Q versus a `d`-dimensional problem on the winding; it does not produce a constant-radius increment or a new (transverse) frequency in the general-position case.

**(b) A GAP / lattice-coordinate version, with a Minkowski basis from `ThetaBohrCoord`.** The LDL / Minkowski reduction of BJ §42 realises the current form as a box, or a GAP, with side lengths given by successive minima. Along a short side, `k`-fold sumset growth is linear in `k`. If some sides are already `O(poly ℒ)`, those directions do not contribute an exponential factor to doubling. The worst case — and the case of a general old-span bump after short relations have been removed — is a balanced box, with `|B+B|/|B| ≍ 2^d`. Polynomial growth along short sides is not a replacement for exponential growth in the long directions. If the basis reveals that only `r ≪ d` sides are long, the effective rank is `r`, which is Theorem Q / dropping short coordinates, not a new increment from a genuinely `d`-dimensional old-span bump. (Freiman modelling of `B` as a box in `ℝ^d` was R75; this is the same model, now with explicit successive minima.)

**(c) A dichotomy: old-span bump ⇒ correlation with a smooth function of old phases ⇒ increment on a coarser theta set.** If the function `F` of old phases is low-frequency, or depends on only `r ≪ d` of them, a superlevel is approximately a lower-rank or coarser set. After the iteration has already restricted `A` to a rank-`d` box `B_ρ`, the inherited density on a coarser same-rank `B_{ρ'}` or a lower-rank `B_ρ^{(r)}` is `α` times a volume ratio strictly less than `1` (`inherited_density_of_coarser_le`, `inherited_density_of_rank_drop`). A `(1+ε)` or `ℒ^{-O(1)}` correlation does not pay this. A large-`σ` jump could, but the Kelley–Meka unbalancing is not of size `exp(Ω(d))`. If `F` is a high-frequency function of all old phases, the superlevel is a finer region: a narrower old-width increment, or a constant shrink only if the degree is `O(1)`. The "good" side of the dichotomy does not pay for itself at the available gain; the "bad" side is the shrink under study.

**(d) Bourgain '99 / '08 increments within the same frequency set.** Bourgain's arguments (Geom. Funct. Anal. 9 (1999); J. Anal. Math. 104 (2008)) obtain density increments on Bohr sets, often keeping or slightly modifying the frequency set and shrinking the radius (including a regularity dilate). A large Fourier coefficient of a frequency already in `Λ` tightens that coordinate, or shifts the centre. A pure centre shift is a translate of the same `B`, hence a constant-radius increment; that alternative is already present in Raghavan's Proposition 4.2 (a dense translate of an input dilate). The remaining old-span case is oscillation *within* `B`, whose superlevel is a proper subset, not a translate of `B`. The quantitative cost in Bourgain's arguments is a radius shrink, historically a source of `log log` factors. This angle does not remove the shrink in the oscillatory case.

**(e) Sanders' local Bogolyubov–Ruzsa lemma.** The local lemma ([arXiv:1011.0107](https://arxiv.org/abs/1011.0107)) produces, from a set of doubling `K`, a Bohr set (or a coset progression) inside `2A-2A`, of rank `(log K)^{O(1)}`. For `A` dense in a rank-`d` Bohr set one has `|A+A|` comparable to `|B+B| ≍ 2^d |B|` in the balanced case, so `K = e^{Θ(d)}` and the output rank is `d^{O(1)}`, possibly with a radius shrink. When `A` is old-span structured, `A-A` is related to `B-B`, which already contains a dilate of `B`; the lemma tends to rediscover a (possibly narrower) dilate of the old Bohr set, not a new frequency. This is the same obstruction as Sanders' regular pairs in BJ §46.

**(f) Schoen–Sisask `L^∞` almost-periodicity.** For an old-span function `F = H ∘ φ`, almost-periods `t` satisfy `H(θ+φ(t)) ≈ H(θ)` uniformly in the image. If `H` has Lipschitz constant controlled by its highest harmonic `k`, then `φ(t) = O(ε/k)` suffices, i.e. `t ∈ B_{c/k}` relative to the current box. A function that varies by `Ω(1)` across `B_ρ` has `k = Ω(1/ρ)` in torus coordinates, or at least a variation scale equal to the box itself; `L^∞` almost-periodicity then forces a genuine shrink, typically stricter than the `L^2` / sampling form already used as Theorem 4.9 (Raghavan's Theorem 3.4 is a special case of Schoen–Sisask). If the degree were `O(1)`, the shrink would be constant — but an `O(1)`-degree function is the almost-constant-on-`B` case of §50.2, which does not produce a large bump at small radius. This angle does not improve on Theorem 4.9 for a function that already oscillates on the scale of `B`.

**(g) An energy increment or potential over the old span.** Let `E` be the Fourier mass of `A`, or the excess mass relative to `μ_B`, on the old dual. A large `L^p` bump implies some energy (or a higher moment) there. The standard `U^2` dichotomy then yields a density increment, or a concentration of energy onto fewer frequencies, or else the energy remains spread. Concentration onto `r ≪ d` frequencies is the low-rank / anisotropic side, already payable or cheap under (D) and under angle (h) below. When the energy is spread over a `d`-dimensional old dual — the case at hand — the density-increment alternative is a narrower Bohr set in those directions, or a `2^{-Ω(d)}` density increment, which does not fit the paid budget. A potential that amortises many small old-span shrinks was R70: `Θ(ℒ)` steps of cost `Θ(log ℒ)` already exceed the sparse paid budget. There is no lemma that old-span spread bumps are rare enough to be amortised.

**(h) Ellipsoid reshaping: change the Gaussian's form, not a scalar radius (`ThetaBohrForm`).** The volume of a Gaussian or a box is a function of the product of widths, or of `(det Q)^{-1/2}`. Shrinking some axes and stretching others can preserve that product (`reshape_two_dir_balance`, `reshape_volume_eq_of_prod`). If the `L^p` energy of `h`, viewed as a function on `T^d`, is concentrated on an `r`-dimensional subspace of the old dual (detectable, in principle, from a covariance or inertia tensor of `H`), one may restrict the form to that `r`-plane and shrink or reshape only those `r` widths, at cost `C^r` (`pow_product_dilate_ratio`). This is the "joint peaks" / low-rank side of (D), written in form coordinates, and the exponent arithmetic of §50.2 would then apply. If the energy is isotropic in all `d` old directions at a finer scale (the blob / `(D_full)` case), every ellipsoid that captures it has all widths smaller by the same factor; reshaping cannot preserve volume, and the cost is the full `k^{-d}`. The tool is the right language for the old-span case, and it *would* give a volume-preserving or `r`-dimensional increment when the bump is anisotropic or low-rank. It does not cheapen the isotropic fine-scale case, and there is no lemma that a Kelley–Meka `L^p` bump's old-span energy is always low-rank.

**(i) Quotient by the old span via Theorem Q.** Theorem Q quotients a *short relation* among frequencies. That is the dependent side of the dichotomy in (a), already in the toolkit (BJ §12, §48). Quotienting by the whole old span — collapsing the old coordinates and passing to a complementary torus — makes an old-span function constant: the bump disappears, and no new frequency is produced. The signal was exactly what was quotiented out.

**(j) Dependent random choice restricted to old-span fibres.** The fibres of `φ` are cosets of `ker φ`, approximately the annihilator of `Λ`. An old-span function is constant on fibres. DRC that uses such a function selects a subset of fibres, i.e. a subset of the image `C ⊂ T^d`: a level set of `H`, which is the torus reduction of (a) and the level-set analysis of BJ §49. It does not depend on complementary coordinates, so it does not produce new frequencies. DRC *inside* a fibre sees only the complementary directions, where the old-span function has no variation and there is no signal to exploit.

### 50.4 Verdict, best angle, and the exact gap

A density increment at bounded or constant-shrunk old radius, or a new frequency, is not obtained in the isotropic fine-scale old-span case.

The most informative angle is ellipsoid reshaping (h), together with the preliminary distinction of §50.2 and the torus dichotomy (a). Reshaping cleaves the old-span case: the anisotropic or low-rank subcase is a volume-preserving or `r`-dimensional increment, already the payable side of (D); the residual is isotropic fine-scale energy in all old directions, which a reshape does not cheapen, and which a coarser set, a same-frequency Bourgain increment, local Bogolyubov–Ruzsa, Schoen–Sisask `L^∞` almost-periodicity, an energy potential, a Theorem Q quotient, or fibrewise DRC does not convert into a constant-radius increment or a new frequency.

The exact remaining gap can be named as follows. One needs a lemma that either the old-span `L^p` energy is anisotropic or low-rank in the old dual (then a reshape or a rank drop at the arithmetic of §50.2), or there is a constant-factor — not `1/poly(d)` — shrink that still captures the isotropic fine-scale energy, or a new frequency. The constant-factor capture of isotropic fine old energy is condition (3) / R16, written in form language. The named conditions remain `FormCoordQ`, Gaussian divisibility on `ℤ/N`, and that lemma. No assembled log-log-free `1/5` or `1/6` statement is recorded.

### 50.5 Status

* **Proved (Lean):** product-of-widths identities for reshapes that preserve volume, for inherited density on a coarser or lower-rank box, and for the cost of seeing a `k`-th harmonic in one or all old directions.
* **Paper.** Ten angles on the old-span case, not among R1–R80. The residual after reshaping is isotropic fine-scale old energy.
* **Remaining obligation.** Condition (3), or a constant-factor shrink (or a new frequency) from isotropic fine-scale old-span energy. (D_full) remains on the project's other path.

## 51. Path 1: the superlevel-shape split, box case versus dust (2026-12-03)

This section develops Path 1 of `docs/PATHS_FORWARD.md`. Path 1 splits the Kelley–Meka
`L^p` bump into a *box case*, which gives a density increment directly by averaging,
without Croot–Sisask (Raghavan's Thm 4.9), Chang (Lemma 4.10) or the doubling shrink of
item 7 (§44.2), and a *dust case*, which is what is left for Paths 2, 4 and 5. Claims are
marked **(Lean)**, **(paper)** or **(example / heuristic)**. Nothing here is claimed as new.
The averaging step is the classical translate argument, written for weighted windows.

### 51.1 Setting and notation

* `B` is the current window (a theta-Bohr measure; `μ(B)` is its density). `A ⊆ B` has
  relative density `α`, and `ℒ = log(1/α)`.
* `r(t) = #{a ∈ A : a + t ∈ A}` is `selfRep A t` in Lean. Normalise
  `h(t) = r(t)/(α|A|)`, which is `|B|·μ_A∘μ_A(t)` in counting normalisation. Then
  `0 ≤ h ≤ 1/α` **(Lean `selfRep_le_card`)**.
* `ν` is the Kelley–Meka test measure (in Prop. 4.2, `μ_{B³}∘μ_{B³}∗μ_{B⁴}∘μ_{B⁴}`).
  After the preparation (Lemma A.8 and Lemma 4.4 have not ended the step),
  `‖h‖_{L^p(ν)} ≥ 1+ε` with `p = O(ℒ)` and `ε = 2^{-5}`.
* An *admissible window* `ω` is a probability weight that is a translate of a theta-Bohr
  measure: the current frequencies plus at most `M_new = O(ℒ⁴)` new ones, as FormData.
  Its cost is `κ(ω) = log(μ(B)/μ(ω))`, the log-volume ratio to the current window.
* The superlevel set is `E = E_τ = {t : h(t) ≥ τ}` with `τ = 1+ε/2`. More generally
  `E_σ = {h ≥ σ}`; Raghavan's `S` of Lemma 4.5 is `E_{(1−2^{-10})σ′}`.

### 51.2 The superlevel set is large (Lean)

**Lemma 51.2.** Let `w = ν` (total mass 1), `0 ≤ h ≤ H = 1/α` and
`Σ ν h^p ≥ (1+ε)^p`. Then:

* `E_τ` carries `p`-th moment `≥ (1+ε)^p − τ^p` **(Lean `superlevel_moment_ge`)**;
* `ν(E_τ) ≥ ((1+ε)^p − τ^p)·α^p` **(Lean `superlevel_weight_ge`)**.

For `ε ≤ 1` we have `(1+ε/2)/(1+ε) ≤ e^{-ε/4}`, so for `p ≥ 3/ε` the bracket is at least
`(1+ε)^p/2`. That gives `ν(E) ≥ α^p/2`, i.e. `log(1/ν(E)) ≤ pℒ + log 2 = O(ℒ²)`
**(Lean `log_inv_measure_le_of_moment` for the log form)**.

### 51.3 The dichotomy, stated precisely

The cost that a step may pay *and still be paid* in the sense of `LogLogFreePaidStep` is
the **paid curve**. Fix absolute constants `C₁, C₀`. A window of gain `σ` is paid if

    κ(ω) ≤ d·(C₁ + C₀ log σ)            (paid curve)

This follows from the radius law `ρ′ ≥ λ₀ σ^{-C₀} ρ`, applied in every one of the `d`
directions (`paid_radius_chain`).

**Definition 51.3 (box case, paid form).** There are an admissible window `ω` and a
`σ ≥ 1+ε/4` such that `⟨h, ω⟩ ≥ σ` and `κ(ω)` lies on or under the paid curve.

**Definition 51.3′ (box-like superlevel set; a sufficient geometric condition).** `E_τ` is
`(η, c)`-box-like if there is an admissible box `W` such that:

* `ω = ν|_W / ν(W)` is admissible (paper: a product of Gaussian forms is a Gaussian form);
* `ν(W ∖ E) ≤ η ν(W)` (inner approximation);
* `ν(W ∩ E) ≥ c ν(E)` (`W` holds a fraction `c` of `E`).

**Definition 51.3″ (dust case).** The box case fails: every admissible `ω` has

    ⟨h, ω⟩ < max{ 1 + ε/4 ,  exp((κ(ω)/d − C₁)/C₀) } ,

i.e. every window average of `h` lies strictly under the paid curve, at every cost. (The
average `⟨h, ω⟩` over a translate `x+ω₀` is `(h ∗ ω̃₀)(x)`, so this is a bound on the
*paid maximal function* of `h`.)

The two cases are exhaustive by definition. The content is in what each case gives.

### 51.4 The box case is an increment without Croot–Sisask

**Theorem 51.4 (Lean `exists_translate_density_ge_of_mean`, `box_case_increment`).**
Let `ω` be any weight of total mass `1` on a finite set `T`. If `⟨r, ω⟩ ≥ σ α|A|`, i.e.
`⟨h, ω⟩ ≥ σ`, then some `a ∈ A` has `Σ_t ω(t) 1_A(a+t) ≥ σα`. So the translate `a + ω`
carries `A` at relative density `≥ σα`.

*Proof.* Double counting gives `Σ_t ω(t) r(t) = Σ_{a∈A} Σ_t ω(t) 1_A(a+t)`
(`sum_weight_selfRep_eq`), and some term is at least the average
(`exists_translate_weighted_ge`). ∎

**Corollary 51.4′ (inner approximation; Lean `mean_ge_of_inner`, `box_case_increment`).**
Suppose `ω` puts mass `≤ η` outside `E_τ`. Since `h ≥ 0` everywhere and `h ≥ τ` on `E_τ`,
`⟨h, ω⟩ ≥ τ(1−η)`. So `A` has density `≥ τ(1−η)α` on a translate of `ω`. With
`τ = 1+ε/2` and `η ≤ (ε/4)/(1+ε/2)` this is `≥ (1+ε/4)α`. With Raghavan's level set
`S = E_{(1−2^{-10})σ′}` the gain is `≥ (1−2^{-10})(1−η)σ′`.

**Corollary 51.4″ (cost of a box-like superlevel set; Lean `window_log_cost_le`,
`box_rank_log_le_of_moment`).** If `E` is `(η, c)`-box-like via `W`, then
`ν(W) ≥ c ν(E) ≥ cα^p/2`, so `log(1/ν(W)) ≤ pℒ + log(2/c)`. If `W` narrows `ν` by `s` in
`r` directions, so that `ν(W) ≍ s^r`, this gives `r log(1/s) ≤ pℒ + log(2/c) + O(r)` (the
`O(r)` is the Gaussian normalisation). Two readings:

* `r ≲ ℒ²/log(1/s)`: a box-like superlevel set is low-rank;
* the extra narrowing costs `O(ℒ²)` in log-volume, far under the paid curve, which allows
  `Θ(d)`.

**Cost of a box step (paper).** For `ω = ν|_W/ν(W)` with Gaussian forms,
`κ(ω) = κ(ν) + log(1/ν(W)) + O(r)` (determinant identity for a sum of quadratic forms).
`κ(ν)` is the preparation cost of items 1–6 of §44.2:

* in Raghavan's Bohr-set form it is `(c/d)^{O(1)}`, i.e. `O(d log d)`;
* under conditions 1–2 (`FormCoordQ`, Gaussian divisibility on `ℤ/N`), §44.3 makes it a
  constant shrink, i.e. `O(d)`.

**Verdict on the box case.**

* A box step uses no almost-periodicity, no Chang, and no item 7.
* Under conditions 1–2 it costs `O(d) + O(ℒ²) = O(d)` log-volume, with rank unchanged (or
  `≤ M_new` new frequencies if `W` uses new ones) and gain `≥ 1+ε/4`. That is the cost of
  a constant-shrink step, which is log-log-free (`volume_exp_le_of_const_radius`,
  `volume_exp_le_of_full_rank_const`).
* In the paid form (51.3) the gain `σ` may be large and the cost correspondingly large.
* Without conditions 1–2, a box step still saves Thm 4.9, Lemma 4.10 and item 7, but keeps
  the `c/d` preparation.

### 51.5 Examples: which known shapes are box and which are dust (examples / heuristic)

| example | shape of `E` | case | why |
|---|---|---|---|
| `A` concentrated on a slab `‖γ₁x‖ ≤ s` | slab difference, `r = 1` | box | cost `log(1/s)`; matches §50(h) |
| one-direction comb `A ⊆ {‖kγx‖ ≤ c}` | `≈ kρ` teeth in one direction | box | one tooth is a box with `r = 1`, holding `c ≍ 1/(kρ)` of `E`: cost `log(kρ) + pℒ` |
| union of `m` random translates of a fine window `W_s` | diagonal box at `0` plus `m²` random blobs | box (paid form) | the diagonal window has `⟨h,ω⟩ ≍ 1/α` at cost `d log(1/s)`; paid if `log(1/s) ≤ C₁ + C₀ℒ` |
| Behrend shell of thickness `w`, radius `R` | `E ⊇` ball of radius `≍ w√d` about `0` | box (paid form) | gain `≍ 1/α` at cost `d log(R/(w√d))`, paid since `log(R/w) ≲ ℒ` (consistent with R44 and §24) |
| product comb, harmonics in all `d` directions | lattice of cells of width `1/k` in every direction | dust for old-direction windows; **box via a comb window (§52.5)** | a cell costs `d log k` at gain `1+O(1)`. Corrected in §52: a comb on `O(√(pd))` single-direction harmonics (not `d`) gives gain `1+ε/4` at cost `O(d)` |
| "random-wave" superlevel sets (high-frequency, aperiodic, all directions) | porous, no cheap full window | dust | candidate core for Path 4 |
| random `A` | no bump | — | `h ≈ 1` off `0`, so `‖h‖_p ≈ 1` |

### 51.6 The dust case, characterised for Path 4

Assume Definition 51.3″. Let `K₀ = C₁ d` (constant-shrink cost) and
`η₀ = (ε/4)/(1+ε/2)`. Then:

* **(D1) Mass (Lean, §51.2).** `ν(E) ≥ α^p/2`.
* **(D2) Porosity (Lean `mean_ge_of_inner`, contrapositive).** Every admissible window of
  cost `≤ K₀`, at every translate, puts mass `> η₀` outside `E`. `E` contains no
  constant-shrink window, even approximately.
* **(D3) Cheap smoothings are flat (definition).** For every admissible centred `ω₀` of
  cost `≤ K₀`, `‖h ∗ ω̃₀‖_∞ < 1+ε/4`.
* **(D4) High-pass mass on `E` (Lean `highpass_moment_ge`).** For every such `ω₀`,
  `h − h∗ω̃₀ ≥ ε/4` pointwise on `E`. Hence `Σ_E ν (h − h∗ω̃₀)^p ≥ ν(E)(ε/4)^p ≥ (αε/4)^p/2`.
* **(D5) Fourier form (paper).** `h − h∗ω̃₀` has transform `ĥ(1 − ω̂₀)`. So the `L^p` mass
  in (D4) comes from characters outside the dual of every constant-shrink window, i.e. from
  fine-scale spectrum in the sense of §50.2.
* **(D6) Below the curve at every cost (definition).** Raghavan's window `B⁸` (cost
  `O(d log d) + O(ℒ⁴)`, gain `1+Θ(1)`) is admissible and above `1+ε/4`. So in the dust
  case it lies under the paid curve: `κ(B⁸) > d(C₁ + C₀ log σ)`. This is item 7 seen from
  the window side.

**The exact remaining gap.** In the dust case (D1)–(D6), produce an admissible window with
`⟨h, ω⟩ ≥ 1+ε/4` at cost `O(d)` (with `poly(ℒ)` births), or show that a 3AP-poor `A`
cannot be in the dust case. This is condition (3) / R16 restricted to porous superlevel
sets. Path 1 does not prove it. It removes from the obligation every step whose superlevel
set is box-like, or has a large-gain window under the paid curve. That covers slabs,
one-direction combs, fine random blob unions and Behrend shells (§51.5).

What Path 4 has to show, stated in these terms:

* *(periodic dust)* if `E` correlates with a high harmonic, use Path 2's comb;
* *(aperiodic dust)* if the fine-scale spectrum in (D5) has no large coefficient at any
  harmonic, then the high-pass part is count-neutral, so `A` has `(1−o(1))α³` local 3APs,
  contradicting the 3AP deficit that produced the bump.

### 51.7 Angles (12)

1. **`E` itself a window (exact).** Too rigid. No natural example is exactly a window.
   Replaced by inner approximation (Lean).
2. **Outer approximation `W ⊇ E`.** Gives only `⟨h, ω_W⟩ ≥ τ ν(E)/ν(W)`, which is useless
   unless `ν(E)/ν(W) ≥ 1/τ`. Rejected.
3. **Fixed information budget `K = O(ℒ²)` as the box threshold.** Valid (51.4″) but too
   narrow. The paid curve allows `Θ(d)`, or `d log σ` at gain `σ`. Generalised.
4. **Paid maximal function (gain versus cost).** Adopted (51.3). It brings large-gain fine
   windows (blob unions, Behrend shells) into the box case. This links to Path 5.
5. **Unions of windows.** If `E ⊇` (up to `η`) a union of `m` admissible windows holding
   `c ν(E)`, one of them holds `≥ c ν(E)/m`, at extra cost `log m`. Box-likeness is stable
   under `e^{O(ℒ²)}`-fold unions.
6. **Covariance / John-ellipsoid test.** Necessary-type only. A one-direction comb has full
   covariance yet is box-like via one tooth. Kept as a numerical heuristic, not a
   definition.
7. **Raghavan's sifted level `S` (level `σ′`) in place of `τ`.** Gives gain
   `≈ σ′(1−η)` on a translate of the window. Adopted. The box case then also covers the
   large-`σ′` steps of Path 5 when `S` is box-like.
8. **Fullness scale / Lebesgue density.** Every `E` is full at fine enough scale (points),
   so box-likeness always holds at *some* cost; the content is the cost. This gives the
   definition of dust as "under the paid curve at every cost" (51.3″).
9. **Examples** (§51.5). Slabs, one-direction combs, blob unions and Behrend shells are box
   or paid. Product combs and random-wave sets are dust.
10. **Iterating box steps.** The new ambient `a + ν|_W` is a theta measure. The next step
    re-runs the preparation (constant cost under conditions 1–2). Rank is unchanged when
    `W` uses old directions. No obstruction found.
11. **Skipping Thm 4.9 for part of the dust case.** In the dust case no cheap window has a
    high average (D3), so a CS-free increment would have to come from outside the window
    family. That is exactly the gap, not a partial bypass.
12. **High-pass formulation for Path 4.** Adopted as (D4)/(D5): pointwise `≥ ε/4` on `E`,
    `L^p` mass `≥ (αε/4)^p/2`, fine spectrum.

### 51.8 Lean (`SuperlevelBox.lean`, axiom-clean, in `scripts/AxiomCheck.lean`)

The window is an arbitrary finite set with arbitrary weights. None of this formalises a
theta-Bohr window or the Gaussian product rule.

| theorem | content |
|---|---|
| `selfRep_le_card` | `r(t) ≤ |A|`, so `h ≤ 1/α` |
| `sum_weight_selfRep_eq` | `Σ_T ω r = Σ_{a∈A} Σ_T ω 1_A(a+·)` |
| `exists_translate_weighted_ge` | some `a ∈ A` is at least the average |
| `exists_translate_density_ge_of_mean` | `⟨r, ω⟩ ≥ (1+ε)α|A|` gives a translate of density `≥ (1+ε)α` |
| `mean_ge_of_inner` | `ω(T∖E) ≤ η` and `h ≥ τ` on `E` give `⟨h, ω⟩ ≥ τ(1−η)` |
| `box_case_increment` | the last two, assembled |
| `superlevel_moment_ge` | `{h ≥ τ}` carries moment `≥ M − τ^p` |
| `superlevel_weight_ge` | `ν({h ≥ τ}) ≥ (M − τ^p)/H^p` |
| `window_log_cost_le` | `ν(T) ≥ cν(E)`, `ν(E) ≥ m` give `log(1/ν(T)) ≤ log(1/m) + log(1/c)` |
| `highpass_moment_ge` | `h ≥ τ`, `g ≤ σ ≤ τ` on `E` give `Σ_E w (h−g)^p ≥ w(E)(τ−σ)^p` |

### 51.9 Status

* **Proved (Lean):** the finite-sum skeleton of the box case (mass, averaging, inner
  approximation, cost) and the dust-case inputs (D1), (D2), (D4).
* **Paper:**
  * the dichotomy with the paid curve;
  * the Gaussian cost identity `κ(ν|_W) = κ(ν) + log(1/ν(W)) + O(r)`;
  * the box step cost `O(d)` under conditions 1–2;
  * the examples table;
  * (D5).
* **Remaining obligation:** the dust case, i.e. condition (3) on porous superlevel sets
  (D1)–(D6). Next: Path 2 (periodic dust) and Path 4 (aperiodic dust).

## 52. Path 2: harmonic combs, and the periodic part of the dust case (2026-12-03)

This section develops Path 2 of `docs/PATHS_FORWARD.md` against the dust case (D1)–(D6) of §51.
Notation is §51.1. Claims are marked **(Lean)**, **(paper)** or **(example / heuristic)**.
Nothing here is claimed as new. The mechanism (a Fourier coefficient at a character `ξ` gives a
density increment on a Bohr set with `ξ` added at constant width) is the classical Roth/Bourgain
Bohr-set increment; the spectral positivity used is the Kelley–Meka / Bloom–Sisask positivity
`ĥ ≥ 0`, `ν̂ ≥ 0`; the moment bound in §52.6 is Rudin's inequality. What §52 does is price that
mechanism in theta-Bohr terms and count births against the `L^p` bump.

### 52.1 Setting: fine harmonics and their correlations

* `ν` is the Kelley–Meka test measure. In Raghavan's form `ν = ψ∘ψ` with
  `ψ = μ_{B³}∗μ_{B⁴}`, so `ν̂ = |ψ̂|² ≥ 0`. In theta form `ν` is a Gaussian form, `ν̂ ≥ 0`.
* `h = |B|·μ_A∘μ_A` (§51.1), so `ĥ = |B|·|μ̂_A|² ≥ 0`.
* For a character `ξ` put `c_ξ = ⟨h, cos(2πξ·) ν⟩`. By Parseval
  `⟨h, e_ξ ν⟩ = Σ_γ ĥ(γ) ν̂(ξ−γ)`, a sum of nonnegative terms. So `⟨h, e_ξ ν⟩` is real,
  `≥ 0`, and symmetric in `±ξ`: **`c_ξ ≥ 0` for every `ξ`** (paper; standard positivity).
* `β₀ = ⟨h, ν⟩` is the baseline. In the group model (`B` the whole group) the `γ = 0` term
  alone gives `β₀ ≥ 1`. In Bohr / theta form, `β₀ ≥ 1 − 2^{-8}` is a regularity statement
  of the kind supplied by items 1–6 of §44.2. **(B0)** below is that assumption. It is not
  checked here (open item, paper).
* A character `ξ` is **fine** for `ν` if `ν̂(mξ) ≤ e^{-T}` for all `m ≠ 0`, with `T` fixed below.
  For a harmonic `ξ = kλ_j` of an old frequency of width `ρ_j`, Gaussian `ν` gives
  `ν̂(mkλ_j) = exp(−2π² m² k² ρ_j²)` in the independent-direction case. So `kλ_j` is fine
  once `kρ_j ≥ √(T/(2π²))`. These are exactly the characters that (D5) says carry the dust's
  high-pass mass.
* A family `J` of fine characters is **ν-dissociated** if `ν̂(m·ξ_J)` is small for every
  `m ∈ ℤ^J ∖ 0`, where `m·ξ_J = Σ_j m_jξ_j`. Quantitatively the comb error `E_J` of §52.2 must
  be small. Distinct directions `k_jλ_j` with all `k_jρ_j` large are ν-dissociated: every
  nonzero `m·ξ_J` has old-coefficient vector `(m_jk_j)` of form-length `≥ min_j k_jρ_j`.
  Short relations are handed to Theorem Q (§48 placement), as for any birth.

### 52.2 (a) Pricing a comb window

Let `g_c(u) = θ_c(u)/c` with `θ_c(u) = Σ_n e^{-π(u−n)²/c²}` (the periodic Gaussian of width
`c`). Then `ĝ_c(m) = e^{-πc²m²}`: `ĝ_c(0) = 1`, `ĝ_c ≥ 0`, and `γ_c := ĝ_c(1) = e^{-πc²}`.
The **comb window** on a fine ν-dissociated family `J` is

    ω_J = ν · Π_{j∈J} g_c(ξ_j ·) / Z_J ,     Z_J = ⟨1, ν · Π_j g_c(ξ_j ·)⟩ .

It is a theta-Bohr window, namely `ν` with `|J|` new frequencies `ξ_j` at constant width `c`
(FormData with `|J|` extra rows). Old widths are untouched.

**Lemma 52.2 (comb mass).**

* `Z_J = Σ_{m∈ℤ^J} Π_j e^{-πc²m_j²} ν̂(m·ξ_J) = 1 + E_J` with `E_J ≥ 0` (paper; Fourier
  expansion of each `g_c`).
* One direction, Gaussian `ν` of width `ρ`, `ξ = kλ`:
  `Z = 1 + 2Σ_{m≥1} e^{-βm²}` with `β = πc² + 2π²k²ρ²`. Hence
  `1 ≤ Z ≤ 1 + 2e^{-β}/(1−e^{-β})` **(Lean `exp_tail_le`, `comb_mass_le`; the latter is stated
  with the factor `c`, i.e. for the unnormalised comb `θ_c`)**.
* Independent directions: `Z_J = Π_j Z_j`, so `E_J ≤ exp(Σ_j 2e^{-β_j}/(1−e^{-β_j})) − 1`.
  With `β_j ≥ log(8|J|/δ)` each term is `≤ δ/(3.5|J|)`, so `E_J ≤ e^{δ/3.5} − 1 ≤ δ` for
  `δ ≤ 1` (paper).
* The unnormalised comb `ν·Πθ_c(ξ_j·)` has relative mass `c^{|J|}(1+E_J)`.

**Cost.** `‖ω_J‖_∞ ≤ ‖ν‖_∞ · (θ_c(0)/c)^{|J|}/(1+E_J)` and `θ_c(0) = 1 + O(e^{-π/c²})`, so

    κ(ω_J) ≤ κ(ν) + |J| (log(1/c) + O(e^{-π/c²}))          (paper)

The cost is `O(1)` log-volume per harmonic, i.e. the price of a GLC birth at constant width
(BJ §17, §30). It is not the price of a `k`-fold dilate, which is how `harmonic_all_dir_cost`
(§50.2) priced a harmonic. Periodic Gaussians convolve exactly (`θ_c ∗ θ_{c′} ∝ θ_{√(c²+c′²)}`),
so Gaussian divisibility (condition 2) holds for the new rows.

### 52.3 The comb increment (positivity)

**Theorem 52.3 (paper; Lean skeleton `comb_numerator_ge`, `comb_ratio_ge`,
`box_case_increment`).** Let `J` be fine and ν-dissociated, `G_J = Σ_{j∈J} c_{ξ_j}`. Then

    ⟨h, ω_J⟩ ≥ (β₀ + 2γ_c G_J) / (1 + E_J) .

*Proof.* `Z_J ⟨h, ω_J⟩ = Σ_m Π_j ĝ_c(m_j) ⟨h, e_{m·ξ_J} ν⟩`. Every term is `≥ 0` (52.1).
Keep `m = 0` (giving `β₀`) and `m = ±e_j` (giving `γ_c(⟨h,e_{ξ_j}ν⟩ + ⟨h,e_{−ξ_j}ν⟩) = 2γ_c c_{ξ_j}`),
and drop the rest (`comb_numerator_ge`). Divide by `Z_J = 1+E_J` (`comb_ratio_ge`). ∎

So if `2γ_c G_J ≥ (1+ε/4)(1+E_J) − β₀`, then `⟨h, ω_J⟩ ≥ 1+ε/4`, and averaging
(`box_case_increment`, §51.4) gives a translate of `ω_J` on which `A` has density `≥ (1+ε/4)α`.

**Step cost.** `κ(ν) + O(|J|)`, i.e. `O(d) + O(|J|)` under conditions 1–2, with `|J|` births at
constant width. With `|J| ≤ M_new = O(ℒ⁴)` this is a constant-shrink step with in-budget births,
hence log-log-free in the sense of `LogLogFreePaidStep` (exponent bookkeeping as in §24).
No Croot–Sisask, no Chang, no item 7.

Notes:
* Multiples come for free. The comb on `kλ` also collects every `m·kλ` (the dropped terms
  are `≥ 0`), so one harmonic per direction suffices.
* Centring is optimal. With `ĥ, ν̂, ĝ_c ≥ 0`, the translate `x = 0` maximises
  `x ↦ ⟨h, ω_J(·−x)⟩`.
* Width. `c = 1/4` gives `γ_c = e^{-π/16} ≈ 0.822` at cost `log 4` per birth.

### 52.4 How many harmonics are needed: the linear-versus-quadratic gap

The gain in 52.3 is **linear** in the coefficients (an `ℓ¹` sum). The `L^p` bump is
**quadratic** in them (sub-Gaussian). In the flat product model this gap is a factor `√(dp)`,
which is why `O(√(pd))` harmonics suffice rather than `d`.

### 52.5 (b) Product combs in all `d` directions

**Product model** (the bad example of §51.5). Under `ν` the fine phases `φ_j = k_jλ_j x` are
independent and equidistributed (fine harmonics), and

    h = Π_{j=1}^{d} f_j(φ_j),   f_j = 1 + a_j cos(2πφ_j),   0 ≤ a_j ≤ 1 .

Then `c_{ξ_j} = a_j/2` (and `β₀ = 1`).

*The `L^p` constraint (paper).* `E f_j^p ≤ min(I₀(p a_j), (1+a_j)^p) ≤ exp(p·min(p a_j²/4, a_j))`,
using `I₀(x) ≤ e^{x²/4}`. So `‖h‖_p ≥ 1+ε` forces

    Σ_j min((p/4) a_j², a_j) ≥ L := log(1+ε).

*Births (Lean `product_births`, `exists_comb_births`, `births_threshold_eq`).* If
`Σ_S min(q a_j², a_j) ≥ L` with `q = p/4`, `|S| = d`, then for `θ = √(L/(2qd))` and
`k = ⌈√(Lqd/2)⌉ = ⌈√(Lpd/8)⌉` there is `J ⊆ S` with `|J| ≤ k` and `Σ_J a_j ≥ L/2`. (The
directions with `a_j > θ` carry `ℓ¹ ≥ L − qdθ² = L/2`; either they are at most `k`, or any `k`
of them already sum to `≥ kθ ≥ L/2`.)

*Gain.* `2γ_c G_J = γ_c Σ_J a_j ≥ γ_c L/2`. With `ε = 2^{-5}`, `c = 1/4`:
`γ_c L/2 ≥ 0.822 · 0.0308/2 ≥ 0.0126 ≥ ε/4 + 0.0048`. So `⟨h, ω_J⟩ ≥ 1+ε/4` once
`E_J ≤ 0.004` (choose `T` accordingly), with

    |J| ≤ ⌈√(log(1+ε) p d / 8)⌉ = O(√(pd)) = O(ℒ³)   for p = O(ℒ), d ≤ O(ℒ⁵) .

That is within `M_new = O(ℒ⁴)`. **The product comb is in the box case** (paid form, 51.3)
once comb windows are admissible. This corrects the §51.5 table entry. The flat case
`a_j ≡ 2√(L/(dp))` shows `Θ(√(pd))` single-direction harmonics are also necessary for this
kind of comb (example / heuristic).

**Single combined harmonic.** `ζ = Σ_j k_jλ_j` has `c_ζ = Π_j (a_j/2) ≤ 2^{-d}` in the product
model, so a comb on `ζ` gains nothing. Rejected.

**Random projection to `O(ℒ²)` combined harmonics.** `ζ_i = Σ_j s_{ij} k_jλ_j` (random signs or
Gaussian coefficients): each `ζ_i` touches `≍ d` coordinates, so `c_{ζ_i} ≤ (max a/2)^{≍d}`.
Rejected. The comb is not linear in the characters: it sees `ĥ` only on `ℤ`-combinations of
its own characters, and a product's spectrum lives on low-weight characters. Johnson–
Lindenstrauss-type compression creates high-weight characters.

**Random coordinate sampling.** In the flat case any `⌈√(Lpd/8)⌉` coordinates work. In general
the greedy top-`k` set of `exists_comb_births` works. Adopted.

### 52.6 Beyond products: dissociated fine spectrum

Suppose the fine part of `h` is `Σ_{ξ∈Ξ} a_ξ cos(2πξ·)` with `a_ξ ≥ 0` (positivity) on a
ν-dissociated set `Ξ` of size `n`. Rudin's inequality, in ν-weighted form (paper sketch, constant
`C_R` absolute), gives `‖Σ a_ξ cos‖_p ≤ C_R √p ‖a‖₂`. Split `Ξ` into the top `R` coefficients
and the tail. Then `‖a_tail‖₂² ≤ n·a_(R)² ≤ n (‖a_top‖₁/R)²`, so

    ε ≤ ‖a_top‖₁ (1 + C_R √(pn)/R) .

With `R = ⌈C_R√(pn)⌉`, `‖a_top‖₁ ≥ ε/2`. So **`O(√(pn))` births suffice when the fine spectrum
is dissociated of size `n`** (paper). This is within `M_new = O(ℒ⁴)` whenever
`n ≲ ℒ⁸/p ≍ ℒ⁷`. Products (`n = d`) are the case `n ≤ ℒ⁵`.

### 52.7 (c) Doubling and Croot–Sisask relative to combs

* A comb window is a Bohr set of rank `d + |J|`. Its sumset doubling obeys the same
  rank–scale law, `(1+δ)^{d+|J|}`. Combs do not improve Croot–Sisask, and they do not need it:
  the comb increment is pure averaging (52.3).
* The next step's preparation runs on rank `d + |J|`, at constant cost per row under
  conditions 1–2. Births per step stay `O(ℒ³)` to `O(ℒ⁴)`.
* Later old-width shrinks reduce `k_jρ_j`. When `k_jρ_j ≲ √T` the harmonic stops being fine.
  The row `‖k_jλ_jx‖ ≤ c` then becomes a short relation with the old row `λ_j` and is merged
  by Theorem Q (§48 placement), at no log-volume cost beyond the placement bound.
* Comb rows themselves shrink like any row (`θ_c → θ_{c′}`, exact on the circle).

### 52.8 (d) Periodic versus aperiodic dust, precisely

Fix `R₀ = M_new = O(ℒ⁴)`, comb width `c = 1/4`, and fineness `T` with `E_J ≤ δ₀ = 2^{-9}` for
all `|J| ≤ R₀` (e.g. `T = log(8R₀/δ₀)`). Define the **harmonic profile**

    H(R₀) = max { Σ_{ξ∈J} c_ξ : J fine, ν-dissociated, |J| ≤ R₀ } .

**Definition 52.8.** (If (B0) only gives `β₀ ≥ 1 − 2^{-8}`, take `δ₀ = 2^{-11}` and `c = 1/8`;
the threshold changes by constants.) Dust (Def. 51.3″) is **periodic** if
`2γ_c H(R₀) ≥ (1+ε/4)(1+δ₀) − β₀`. Otherwise it is **aperiodic**.

* Periodic dust is not dust once comb windows are counted. Theorem 52.3 gives
  `⟨h, ω_J⟩ ≥ 1+ε/4` at cost `κ(ν) + O(R₀)`. Under conditions 1–2 and (B0) that is box case
  (paid form). **Path 2 handles it** (paper, Lean skeleton).
* **Aperiodic dust** = (D1)–(D6), and in addition every fine ν-dissociated family of
  `≤ ℒ⁴` characters has `ℓ¹` correlation `< ((1+ε/4)(1+δ₀) − β₀)/(2γ_c) ≈ 0.006` (with
  `β₀ = 1`; the product model has `G_J ≥ L/4 ≈ 0.0077`). By §52.5–52.6 this forces one of the following:
  * **(AP1) spread spectrum:** the fine positive spectrum is (close to) dissociated but of
    effective size `n ≫ ℒ⁷`, as in random waves on `≫ ℒ⁷` characters;
  * **(AP2) structured, non-product spectrum:** the fine `L^p` mass sits on non-dissociated
    families (short `ℤ`-relations among fine characters) whose dissociated subfamilies all
    carry small `ℓ¹`, as in fine Bohr structure and the (D_full) cell box.
  This is what Path 4 inherits.

### 52.9 Angles (12)

1. **Comb as a dilate** (old pricing, §50.2). Cost `log k` per direction. Superseded by 52.2.
2. **Gaussian comb, Poisson mass** (52.2). Adopted. Lean for the 1-D tail; paper for the product.
3. **Fejér or indicator combs.** `ĝ ≥ 0` holds for Fejér, but exact divisibility fails.
   Gaussian chosen.
4. **Positivity drop-terms** (52.3). Adopted. It turns the comb average into
   `β₀ + 2γΣc`, linear in the correlations.
5. **Multiple harmonics of one direction.** Automatic (dropped terms `≥ 0`). One comb per
   direction suffices.
6. **Comb width trade-off.** `c → 0` sends `γ_c → 1` but cost `log(1/c) → ∞`. `c = 1/4` suffices.
7. **Single combined harmonic.** Coefficient `Π(a_j/2)`. Rejected (52.5).
8. **Random projection to `O(ℒ²)` harmonics.** High-weight characters. Rejected (52.5).
9. **Greedy / random coordinate sampling.** `O(√(pd))` births (Lean `exists_comb_births`).
   Adopted.
10. **Dissociated spectra via Rudin.** `O(√(pn))` births (52.6). Adopted (paper).
11. **Off-centre combs.** Never better under positivity (52.3, notes).
12. **Interaction with later shrinks.** Fine harmonics may become coarse. Theorem Q merges
    them (52.7).

### 52.10 Lean (`HarmonicComb.lean`, axiom-clean, in `scripts/AxiomCheck.lean`)

| theorem | content |
|---|---|
| `exp_tail_le` | `Σ_{m=1}^{n} e^{-βm²} ≤ e^{-β}/(1−e^{-β})` for `β > 0` |
| `comb_mass_le` | `c ≤ c(1 + 2Σ_{m≥1} e^{-βm²}) ≤ c(1 + 2e^{-β}/(1−e^{-β}))` |
| `comb_numerator_ge` | with nonnegative weights and correlations, the sum over a subfamily is at most the full sum |
| `comb_ratio_ge` | numerator `≥ W₀β₀ + G`, mass `≤ W₀(1+E)` give average `≥ (β₀ + G/W₀)/(1+E)` |
| `product_births` | `Σ min(qa², a) ≥ L` gives `Σ_{a>θ} a ≥ L − q|S|θ²` |
| `exists_comb_births` | `≤ k` directions carry `ℓ¹ ≥ L/2` when `q|S|θ² ≤ L/2 ≤ kθ` |
| `births_threshold_eq` | `θ = √(L/(2qd))` gives `qdθ² = L/2` and `(L/2)/θ = √(Lqd/2)` |

Not formalised: theta windows on `ℤ/N`, the Fourier identity of 52.3, positivity, the
`L^p` constraint (`I₀` bound), Rudin's inequality, and (B0).

### 52.11 Status

* **Proved (Lean):** the 1-D comb mass tail; the positivity and ratio skeleton of the comb
  increment; the births count in the product model.
* **Paper:**
  * comb pricing `κ(ν) + |J|log(1/c)`;
  * Theorem 52.3;
  * the product-model `L^p` constraint;
  * the `O(√(pn))` dissociated count;
  * the periodic/aperiodic definition.
* **Corrected:** product combs in all `d` directions are box case via `O(√(pd)) = O(ℒ³)`
  harmonics, not `d`.
* **Open items:** (B0) `β₀ ≥ 1 − 2^{-8}` in Bohr / theta form; ν-dissociation and `E_J` for
  general (non-independent) old directions, i.e. the lattice Poisson bound of §37 applied to
  comb rows.
* **Remaining gap:** aperiodic dust (AP1)/(AP2), for Path 4.

## 53. Path 3: plumbing (FormCoordQ, Gaussian divisibility on `ℤ/N`), with §52's loose items (2026-12-03)

This section develops Path 3 of `docs/PATHS_FORWARD.md` and folds in §52's two open items: the comb
error `E_J` for dependent old directions, and the baseline (B0). Claims are marked **(Lean)**,
**(paper)** or **(example / heuristic)**. Nothing here is claimed as new.

*Git check.* The RES-17 Lean worker was stopped mid-round. No commits after `4e7ea98` came from it:
`origin/formq48` = `4e7ea98` is merged, and later commits are §50–§52. It did leave one **untracked**
file, `/workspace/wt-r12/Erdos142Lean/CapSet/ThetaBohrFormQ.lean` (825 lines, 07:34 CST). It had two
compile errors (a `change` timeout in `FormData.wt_append`, and a missing `mul_sum` in
`GData.sum_wt_sq_le_mass`). A copy with those fixed is committed here, so the worker's work was not
duplicated; the untracked original was left in place. It supplies births as an enlarged `FormData`, the
packing-to-`gColl` hook (`gColl_ge_div_pack`), the birth collision factor (`gColl_birth_ge`) and fibre-tail
smoothness (`exists_fibre_ratio_smooth`).

### 53.1 Notation (repo convention)

* A `FormData` weight is `wt(x) = Σ_{k∈ℤⁿ} e^{-π q(k)} cos(2π k·(γx/N − a))`, with `q = gq n c L`.
  The phase window in direction `i` has width `≍ √cᵢ`.
* `ψ_w(ζ) = Σ_{m ≡ ζ (N)} e^{-π w m²}` (`tbPsi`), and `θ(w) = Σ_m e^{-π w m²}` (`tbTheta`).
* `gT(t, φ) = Σ_{k : Σ kᵢγᵢ + φ ≡ 0} e^{-π t q(k)}` is the relation (coset) theta mass. Smoothness
  `gSmooth ε ct` means `gT(t, 0) ≤ 1+ε` at `t ∈ {1, 1/2, ct²}`.
* `d.append θ w α` adds a row of frequency `θ`, width `w`, phase `α`, block-diagonally. A birth is
  `w = 1`. A comb of §52 is `w = c²`.

### 53.2 The birth decomposition (Lean)

**Theorem 53.2 (`formP_block`, `FormData.P_append`, `FormData.gT_append`, `gT_append_split`).**

    P'(ζ₀, ζ) = ψ_{tw}(ζ₀) · P(ζ),
    gT'(t, φ) = Σ_{ζ₀ ∈ ℤ/N} ψ_{tw}(ζ₀) · gT(t, φ + ζ₀θ)
              = ψ_{tw}(0) · gT(t, φ) + Σ_{ζ₀ ≠ 0} ψ_{tw}(ζ₀) · gT(t, φ + ζ₀θ).

The last sum at `φ = 0` is the **birth defect** `D_t(θ, w)` (`FormData.birthDefect`). It is exactly
the relation mass contributed by relations that pass through the new row.

### 53.3 Item (1): the comb error `E_J` for dependent old directions

§52.2 bounded `E_J` assuming independent old directions. In repo terms the comb normaliser of one
harmonic is `gT'(t,0)/gT(t,0) = ψ_{tw}(0) + D_t/gT(t,0)`. So

    E = (ψ_{tw}(0) − 1) + D_t(θ, w)/gT(t, 0),      gT(t, 0) ≥ 1 .

* **Aliasing** `ψ_{tw}(0) − 1 = Σ_{j≠0} e^{-πtwN²j²} ≤ 2e^{-πtwN²}/(1 − e^{-πtwN²})` (paper; it is
  `> 0`, Lean `one_lt_tbPsi_zero`).
* **Defect, no independence (Lean `gT_le_of_long`, `birthDefect_le_of_long`).** Suppose every integer
  `k` with `Σ kᵢγᵢ + ζ₀θ ≡ 0` for some `ζ₀ ≠ 0` has `π q(k) ≥ T²`. In words: every relation through
  the new row has an old part of form-length `≥ T`. Then for `0 < s ≤ t`,

      D_t(θ, w) ≤ θ(tw) · e^{-(t−s)T²} · gT(s, 0).

  *Proof.* Termwise `e^{-πtq} ≤ e^{-(t−s)T²} e^{-πsq}` on the coset. A coset mass is at most the
  lattice mass (`gT_le_zero`, positivity of `pfwt`). Finally `Σ_{ζ₀} ψ_{tw}(ζ₀) = θ(tw)`. ∎
* **Choice of `s`.** At `t = 1` take `s = 1/2`, and at `t = 1/2` take `s = ct²`. Both have
  `gT(s, 0) ≤ 1+ε` from smoothness, with no extra hypothesis. At the lowest scale `t = ct²` there is no
  smaller smooth scale. Close it with the crude bound `gT(s,0) ≤ Σ_{ℤⁿ} e^{-πsq} ≤ formMass`
  (`gT_ofForm_le_theta`, `formMass_le_det`), which is `≍ ∏ᵢ (s cᵢ)^{-1/2}`. This costs a length
  requirement `T² ≳ log(formMass)/ct²`, i.e. relations longer than `√(log-volume)/ct`.
* **Several harmonics.** Append them one at a time. The hypothesis for harmonic `j` is on the datum
  that already contains harmonics `< j`, and `Z_J = ∏_j (1 + E_j)` (paper).
* **Assembled (Lean `gSmooth_append_of_long`).** Long relations plus the three budgets
  `ψ_{tw}(0) gT(t,0) + θ(tw) e^{-(t−s_t)T²} M_t ≤ 1+ε` give a smooth appended datum.

This replaces §52's "`E_J` for non-independent old directions" open item. The cost is that the
threshold `T` is a form-length on the relation coset, not `log|J|` as in the independent case.

### 53.4 Item (2): the baseline (B0)

Let `ν = ψ∘ψ`, `ν(t) = Σ_z ψ(z)ψ(z+t)` (`selfCorr`), and `S(f,g) = Σ_{x,x'} f(x) g(x') ν(x−x')`.

**Theorem 53.4 (Lean, `BaselineCS.lean`).**
* `sum_conv_mul_conv`: `S(f,g) = Σ_y (f∗ψ)(y)(g∗ψ)(y)`.
* `pair_sq_le` (Cauchy–Schwarz): `S(f,g)² ≤ S(f,f) S(g,g)`.
* `pair_linear_ge` (positivity, using `selfCorr_neg`, `pair_self_nonneg`):
  `S(f,f) ≥ 2α S(f,g) − α² S(g,g)`.
* `baseline_ge_of_pair`: arithmetic to `β₀`.

**Set form** (`f = 1_A`, `g = 1_B`, `|A| = α|B|`). Write `m̄ = E_{a∈A} ν(B − a)` and
`m̄_B = E_{b∈B} ν(B − b) ≤ 1`. Then

    β₀ ≥ m̄² / m̄_B ≥ m̄²   (CS),         β₀ ≥ 2m̄ − m̄_B   (positivity).

**Theta form** (`f = 1_A b`, `g = b`, `b` the ambient theta weight, relative normalisation
`β₀ = S(f,f)/(α² S(b,b))`, which is `1` for `A` = everything). Let

    δ_ν(A) = ⟨1_A, b·(b∗ν)⟩ / (α ⟨1, b·(b∗ν)⟩) ,

A's density on the **core measure** `b·(b∗ν)` relative to its density on `b`. Then

    β₀ ≥ δ_ν(A)²   and   β₀ ≥ 2δ_ν(A) − 1 .

In the group model `b ≡ 1` we have `δ = 1`, so `β₀ ≥ 1`, matching §52.1.

**So (B0) reduces exactly to the named regularity fact**

    (REG_ν)   δ_ν(A) ≥ 1 − 2^{-9}     (set form: E_{a∈A} ν(B − a) ≥ 1 − 2^{-9}),

which gives `β₀ ≥ 1 − 2^{-8}`.

* *Bohr form (paper, standard).* `ν(B − a) = 1` for `a ∈ B_{1−ρ}` when `supp ν ⊆ B_ρ`. Bohr regularity
  gives `|B ∖ B_{1−ρ}| ≤ O(ρd)|B|`. So (REG_ν) holds once `ρ ≤ c α/d`. This is a `c/d`-type radius,
  i.e. the items 1–6 cost. With a Bohr-set `B` and a Gaussian `ν` of constant relative width,
  `ν(B − a)` is `e^{-Θ(d)}` for typical `a`, so the set form also needs the small radius.
* *Theta form.* For a Gaussian ambient `b` (covariance `Σ`) and `ν` of relative width `s`, the core
  `b·(b∗ν)` is the Gaussian of covariance `Σ(1+s)/(2+s)`. Even as `s → 0` this tends to `b²`, which is
  narrower by `√2` in every direction. This is specific to weights: for sets `1_B² = 1_B`. So
  (REG_ν) says that `A` is not biased, by more than `2^{-9}`, toward the low-weight part of `b`
  relative to a concentric Gaussian narrower by at most `√2`. Shrinking `ν` does not remove this. It
  is a genuine condition: an `A` concentrated where `b` is `e^{-c√d}` below its typical value has
  `β₀ < 1` already at `ν = δ₀`.
* *Dichotomy (paper).* If `δ_ν(A) ≥ 1 + η`, `A` has density `≥ (1+η)α` on the core, which is a
  theta window of constant shrink (cost `O(d)`): a paid increment in the Lemma A.8 style. If
  `δ_ν(A) ∈ [1 − 2^{-9}, 1+η)`, (B0) holds. If `δ_ν(A) < 1 − 2^{-9}` (`A` biased outward), this is
  the open case.
* Gaussian divisibility does not give (REG_ν). Divisibility is an averaging statement: *some*
  translate of the core has density `≥ α` (`exists_translate_ge`, §44.3). (REG_ν) is a statement about
  the A-average at the centre.

**Consequence for §44.3 (correction of scope).** §44.3 said items 1–6 become constant "as stability
statements" under Gaussian divisibility. That covers the *existence-of-a-good-translate* uses. The
baseline use (B0) needs (REG_ν). For Bohr-set ambients it holds at `ν`-radius `≲ α/d`. For theta
ambients it is a separate condition (outward bias), and it has a paid branch (`δ ≥ 1+η`) and an open
branch (`δ < 1 − 2^{-9}`).

### 53.5 Item (3): FormCoordQ

**What is now in Lean.**

* *Births are a `FormCoordQ` up to `smooth`* (`FormData.birthQ`, `glc_form_sized_births`):
  * `requot d θ s = d.birth θ s`;
  * `ratio` holds with equality (`wt_birth_fun`);
  * `size` holds with `K = birthCollK = (e^{-π/4}/θ(1))² ≈ 0.38` (worker's `gColl_birth_ge`).
  So `glc_form_sized` (§48) now needs only the `smooth` field for births.
* *Packing hooked to `gColl`* (worker's `gColl_ge_div_pack`). This is an **absolute** bound
  `gColl ≥ (2−gT(1,0))²/(M·gT(1,0))` with `M = formDetSize⁻¹ ∏ θ(1/cᵢ)`. It answers §48's "the
  packing factor is not hooked to `gColl`", in absolute rather than ratio form.
* *Tail smoothness of the fibre pick* (worker's `dropFirst_gSmooth`, `exists_fibre_ratio_smooth`).
  Fibre tails share `gT`, so the picked tail is smooth iff the residual form is.

**The fixed-`ε` `smooth` field is false (Lean `append_not_smooth_of_tight`).** Since
`gT'(1,0) ≥ ψ_w(0)·gT(1,0)` and `ψ_w(0) > 1`, a datum with `gT(1,0) = 1+ε` exactly has no `ε`-smooth
birth, of any width or phase. So no `requot` built from births alone satisfies
`FormCoordQ.smooth` as stated. The excess is only the aliasing `e^{-πN²}`-size term plus the defect,
but it is positive.

**The exact remaining fields.**

* **(F1) Slack ladder.** Replace `smooth : gSmooth ε d → gSmooth ε (requot d θ s)` by
  `gSmooth ε d → gSmooth (ε+σ) (requot d θ s)`, and run `glc_form_sized` with `ε_m = ε₀ + mσ` over
  `m ≤ 2log(1/ξ)/(κ₀η²)` steps. This is paper; the Lean proof of `glc_form_sized` uses a fixed
  `ε` subtype and would need re-running with a step-indexed invariant. For generic `θ`, births meet
  (F1) by `gSmooth_append_of_long` with `σ` = aliasing plus `θ(w)e^{-(t−s)T²}M`.
* **(F2) Non-generic branch.** When some relation through the new row is short (`π q < T²` on its
  old part), `requot` must place that relation and drop it:
  * `rebasis` (§48) puts the relation first;
  * `exists_fibre_ratio_smooth` picks a tail with no loss of ratio.
  What is missing is (a) smoothness of the residual after the drop and (b) a `gColl` factor across
  `rebasis` plus drop. The absolute bound `gColl_ge_div_pack`, with `dropFirst_formDetSize`, is the
  natural route for (b).

So there is no unconditional `glc_form_sized` yet. The single conditional input is now
"smoothness of births with slack (F1), plus the short-relation branch (F2)", down from the whole
`FormCoordQ` structure.

### 53.6 Item (4): Gaussian divisibility on `ℤ/N`

**Theorem 53.6 (rank one, Lean `ThetaDivisible.lean`).** The `ℤ/N` Fourier coefficients of
`tbFac N w` are `ψ_w(ζ)`. Convolution multiplies them, and

    ψ_v(ζ) ψ_w(ζ) = ψ_{v+w}(ζ) + R(ζ),
    0 ≤ R(ζ) ≤ e^{-π u N²/4} θ(u/2)²,   u = min(v, w)

(`tbPsi_mul_eq`, `offdiag_nonneg`, `tbPsi_add_le_mul`, `offdiag_le`). So the convolution of two
rank-one theta-Bohr factors is the factor of width `v+w` up to a nonnegative Fourier-side error of
size `e^{-πuN²/4}`. That is divisibility on `ℤ/N` with an explicit aliasing term.

**Higher rank (paper, precise statement).** Take two `FormData` with the same frequencies `γ`, forms
`q₁, q₂` and phases `a₁, a₂`. The coefficient of `wt₁ ∗ wt₂` at `φ` is
`Σ_{k,k' ∈ C_φ} e^{-πq₁(k) − πq₂(k')} e(…)`.
* The diagonal `k = k'` is exactly the coefficient of the `FormData` with form `q₁+q₂` and phase
  `a₁+a₂`.
* The off-diagonal runs over `k' − k ∈ Λ ∖ 0`, where `Λ = {λ : Σλᵢγᵢ ≡ 0}` is the relation lattice
  (it contains `Nℤⁿ`). Since `q₁(k) + q₂(k+λ) ≥ q_∥(λ)`, with `q_∥ = (Q₁⁻¹ + Q₂⁻¹)⁻¹` the parallel
  form, it is at most `(Σ_{λ∈Λ∖0} e^{-π q_∥(λ)/2}) · Σ_k e^{-π(q₁(k)+q₂(k+λ))/2}`.
* So exact divisibility holds up to the relation-lattice tail of the parallel form. That is a
  smoothness quantity of the same type as `gT − 1`. Rank one is the case `Λ = Nℤ`,
  `q_∥(Nj) ≥ uN²j²/2`.

**Where divisibility is and is not needed.**
* *Not needed for positivity.* `ν := ψ∘ψ` is defined as a convolution square, so `ν̂ ≥ 0` exactly
  (`pair_self_nonneg`).
* *Needed* for the stability uses of §44.3 (`b ≈ φ∗core`), with error given by the tail above.
* *Does not supply* (REG_ν) (53.4).

### 53.7 Angles

**(1) `E_J`, dependent directions (11).**
1. The independent-direction product `∏ Z_j`: superseded.
2. `form_tail_le_prod` over all of `ℤⁿ` (worker's `gSmooth_of_packing`): needs every `cᵢ ≥ T²/π`,
   so wide windows only. Rejected for narrow windows.
3. Restrict to the relation coset (`gT_le_of_long`): adopted.
4. Coset mass `≤` lattice mass (`gT_le_zero`): adopted; removes the dependence on `φ`.
5. Scale descent `s < t`: adopted. Scales `1` and `1/2` are free from smoothness.
6. Lowest scale closed by `formMass`: adopted. Requires `T² ≳ log-volume/ct²`.
7. Sequential appends for `|J|` harmonics: paper.
8. Aliasing `ψ(0) − 1`: explicit (paper); strictly positive (Lean).
9. Dual-lattice (Poisson) bound for sharper thresholds: not formalised.
10. Identification with §52's `E_J`: `E = (ψ(0) − 1) + D/gT`.
11. Phases do not affect the phase-free masses `gT`: noted.

**(2) (B0) (11).**
1. Group-model positivity: `β₀ ≥ 1`.
2. Relative positivity: `β₀ ≥ 2δ − 1` (Lean).
3. Cauchy–Schwarz: `β₀ ≥ δ²` (Lean).
4. Bohr regularity: (REG) at `ρ ≲ α/d`.
5. Theta core measure `b·(b∗ν)`: a constant shrink onto a different shell.
6. Shrinking `ν` (Pinsker): does not help in theta form, since the core tends to `b²`. Rejected.
7. Average over core translates (divisibility): gives a good translate, not (REG). Rejected.
8. Move the ambient to the core: a density decrement. Rejected.
9. Low-rank `ν`: (REG) at `s ≲ α²/r`. But Kelley–Meka needs a full-rank `ν`. Partial.
10. Relative normalisation `h_rel = (f∘f)/(α² b∘b)`: `β₀ = 1` for full `A`, but the averaging step
    then needs the same (REG)-type condition on `ω`. Noted.
11. Dichotomy on `δ_ν`: `≥ 1+η` is a paid core increment; the outward-biased case `< 1 − 2^{-9}` is
    open.

**(3) FormCoordQ (11).**
1. `requot` = birth: `ratio` exact, `size` `K ≈ 0.38` (Lean).
2. Fixed-`ε` `smooth`: false (Lean).
3. Slack ladder (F1): paper.
4. Exact `gT_append` decomposition: Lean.
5. Generic `θ` gives smooth births: Lean.
6. Lowest-scale closure: Lean pieces, composed on paper.
7. Short relation branch (F2): `rebasis` + fibre pick exist; not composed.
8. Packing to `gColl`, absolute form: Lean (worker).
9. Replace the ratio `size` by an absolute size via `formDetSize`: suggested (paper).
10. Width-1 births versus width-`c` combs: both covered by `append`.
11. `gSmooth_of_packing` only for wide forms: noted.

**(4) Divisibility on `ℤ/N` (10).**
1. Rank-one identity: Lean.
2. Divisibility from below: Lean.
3. Aliasing bound: Lean.
4. Higher rank via the relation lattice and the parallel form: paper.
5. Different frequency sets: append structure, as in `gT_append` (paper).
6. Positivity without divisibility (`ν = ψ∘ψ`): Lean.
7. Stability uses on `ℤ/N`: paper, with the tail error.
8. Phases add on the diagonal: paper.
9. Real-line version already in Lean (`gaussianReal_eq_conv_of_le`).
10. What divisibility does not give: (REG_ν).

### 53.8 Lean (axiom-clean, in `scripts/AxiomCheck.lean`)

| file | theorems |
|---|---|
| `ThetaBohrFormQ.lean` (worker file, fixed) | `formTheta_block`, `FormData.append`, `wt_append`, `FormData.birth`, `wt_birth`, `tbFac_ge`, `gColl_le_one`, `gColl_ge_div_mass`, `formMass_le_det`, `gColl_ge_div_pack`, `birthCollK`, `gColl_mul_ge`, `gColl_birth_ge`, `gT_ofForm_le_theta`, `theta_mass_le_of_packing`, `gSmooth_of_packing`, `dropFirst_gSmooth`, `exists_fibre_ratio_smooth`, and helpers |
| `ThetaBohrBirthQ.lean` | `formP_block`, `P_append`, `gT_append`, `gT_append_split`, `one_lt_tbPsi_zero`, `gT_append_ge`, `append_not_smooth_of_tight`, `gSmooth_append_of_defect`, `gT_le_of_long`, `birthDefect_le_of_long`, `gSmooth_append_of_long`, `sum_wt_sq_pos_of_smooth`, `birthQ`, `glc_form_sized_births` |
| `BaselineCS.lean` | `sum_conv_mul_conv`, `pair_sq_le`, `selfCorr_neg`, `pair_self_nonneg`, `pair_linear_ge`, `baseline_ge_of_pair` |
| `ThetaDivisible.lean` | `tbPsi_mul_eq`, `offdiag_nonneg`, `tbPsi_add_le_mul`, `sq_ge_of_cast_eq`, `offdiag_le` |

### 53.9 Status

* **Closed:**
  * §52's `E_J` for dependent directions: a Lean bound under a long-relation hypothesis.
  * `ratio` and `size` of `FormCoordQ` for births: Lean.
  * Rank-one divisibility on `ℤ/N`: Lean.
* **Reduced to a named fact:** (B0) ⇐ (REG_ν). For Bohr ambients this holds at radius `α/d`. For
  theta ambients it is "no outward bias against the core". The inward-bias branch is a paid
  increment; the outward-bias branch is open.
* **Remaining fields for an unconditional `glc_form_sized`:** (F1) the slack ladder and (F2) the
  short-relation branch.
* **Higher-rank divisibility:** stated precisely (paper), not formalised.

## 54. Path 4: aperiodic dust and the 3AP deficit (2026-12-03)

This section develops Path 4 of `docs/PATHS_FORWARD.md` against the aperiodic dust cases (AP1)
and (AP2) of §52.8. Claims are marked **(Lean)**, **(paper)** or **(example / heuristic)**.
Nothing here is claimed as new. The ingredients are standard: Kelley–Meka's spectral positivity
and the `∗`-versus-`∘` moment comparison (in the Bloom–Sisask exposition), Chang's lemma, Rudin's
inequality, and Bourgain's use of dissociated spectrum. Section 54.2 is stated in the **group
model** (`G = ℤ/N`, `N` odd, uniform measure). The relative (theta-Bohr) versions needed at later
steps are listed in 54.8 and are not checked here.

### 54.1 Setting

* `A ⊆ G` has density `α`, `μ_A = 1_A/α`, `ℒ = log(1/α)`, `E` is the average over `G`.
* `g = μ_A ∗ μ_A`, `h = μ_A ∘ μ_A`, so `ĝ = μ̂_A²` and `ĥ = |μ̂_A|² ≥ 0`, with `ĥ(0) = 1`.
* The 3AP density is `Λ = E_{x,d} μ_A(x)μ_A(x+d)μ_A(x+2d) = ⟨g, μ_{2·A}⟩`. If `A` has only
  trivial 3APs and `αN ≥ 2`, then `Λ ≤ 1/2`.
* A cheap window from (D3): `ψ` with `ψ̂` real, `0 ≤ ψ̂ ≤ 1`, `ψ̂(0) = 1`, and `ω₀ = ψ∗ψ` of
  cost `≤ K₀`. Put `φ̂ = (1 − ψ̂²)^{1/2}`, `F = μ_A − 1`, `F_c = F∗ψ`, `F_f = F∗φ`. Then, exactly,

      g − 1 = F_c∗F_c + F_f∗F_f ,     h − 1 = F_c∘F_c + F_f∘F_f ,

  with `h_c := 1 + F_c∘F_c = h∗ω₀` (the coarse part) and `h_f := F_f∘F_f` (the fine part),
  `ĥ_f = |μ̂_A|²(1 − ψ̂²) ≤ |μ̂_A|²` on `γ ≠ 0`.

### 54.2 The deficit sits in the fine part (deficit transfer)

**Lemma 54.2a (`∗` versus `∘`; standard, paper).** For real `F` and `k ≥ 1`,
`‖F∗F‖_{2k} ≤ ‖F∘F‖_{2k}`. Both `2k`-th moments expand as sums over
`γ₁+…+γ_k = γ'₁+…+γ'_k`; the `∘` sum has the absolute values of the `∗` terms.

**Lemma 54.2b (coarse part; Lean `coarse_even_moment_le`).** Put `X = h_c − 1`. In the dust case
(D3) `X ≤ ε/4` pointwise. `X̂ ≥ 0` gives `E X^q = Σ_{γ₁+…+γ_q=0} Π X̂(γ_i) ≥ 0` for every `q`. The
Lean lemma (any finite probability weight, `X ≤ b`, `E X^{2k+1} ≥ 0`) gives

    E X^{2k} ≤ 3 (ε/4)^{2k} ,   i.e.   ‖h_c − 1‖_{2k} ≤ 3^{1/(2k)} ε/4 .

The proof splits `X` into positive and negative parts (`negPart_odd_moment_le`): the odd moment
of the negative part is at most `b^{2k+1}`, and `y^{2k} ≤ y^{2k+1}/b + b^{2k}` (`pow_le_div_add`).

**Theorem 54.2 (deficit transfer; paper, Lean arithmetic `deficit_transfer`).** Suppose `A` has
`Λ ≤ 1/2` and is in the dust case (D3) for the window `ω₀`. Let `2k = 2⌈ℒ⌉` and `ε = 2^{-5}`.
Then

    ‖h_f‖_{2k} ≥ ‖F_f∗F_f‖_{2k} ≥ α^{1/(2k)}/2 − 3^{1/(2k)} ε/4 ≥ e^{-1/2}/2 − √3/128 ≥ 0.289 .

*Proof.* `⟨g − 1, μ_{2·A}⟩ = Λ − 1 ≤ −1/2`. By Hölder and `‖μ_{2·A}‖_{(2k)'} = α^{-1/(2k)}`, the
coarse term is `|⟨F_c∗F_c, μ_{2·A}⟩| ≤ ‖F_c∘F_c‖_{2k} α^{-1/(2k)}` (Lemma 54.2a), which is at
most `3^{1/(2k)}(ε/4)α^{-1/(2k)}` (Lemma 54.2b). `deficit_transfer` gives
`|⟨F_f∗F_f, μ_{2·A}⟩| ≥ 1/2 − 3^{1/(2k)}(ε/4)α^{-1/(2k)}`. Hölder again, then Lemma 54.2a. ∎

**Consequence for the goal of Path 4.** Path 4 was phrased as "the high-pass part is
count-neutral". Theorem 54.2 shows that in the dust case this is false: the coarse part is
count-neutral (its contribution is `O(ε)`), and the fine part carries the whole deficit, at the
constant level `0.289` in `L^{2k}`, not at the bump level `ε/4` of (D4). The correct target is:

> **(P4)** In the dust case, `‖h_f‖_{2k} ≥ 0.289` gives a paid window (a contradiction with
> aperiodicity), or else a 3AP-poor `A` is never in the dust case.

**R45 as an identity (Lean `three_count_one_add`).** On a finite group in which doubling is a
bijection, if `Σψ = 0` then `Σ_{x,h} φ(x)φ(x+h)φ(x+2h) = |G|² + c³ Σ_{x,h} ψ(x)ψ(x+h)ψ(x+2h)` for
`φ = 1 + cψ`. First- and second-order terms vanish exactly. The `c²ω` term seen in R45 / e41 comes
from restricting `h` to a local window. This is the same message as Theorem 54.2: modulation by
a blob field does not move the count; the deficit is in the remainder (R45, R46).

### 54.3 (AP1) Spread dissociated spectrum is periodic

**Theorem 54.3 (paper, group model; Lean for the level count `sum_Ico_inv_sq_le`, `tail_sq_le`,
`tail_sq_le_of_level`).** In the setting of Theorem 54.2, suppose the fine spectrum is
dissociated: `ĥ_f` is supported on `Ξ ∪ −Ξ` with `Ξ` dissociated (no relation
`Σ ε_ξ ξ = 0`, `ε_ξ ∈ {−1,0,1}`, not all `0`). Write `a_ξ = ĥ_f(ξ)` and sort
`a_(1) ≥ a_(2) ≥ …`. Then there is `m ≤ 400 C_R² C_Ch² ℒ²(2ℒ+2) + 1 = O(ℒ³)` with

    Σ_{j ≤ m} a_(j) ≥ 0.094 ,

where `C_R` is the constant in Rudin's inequality `‖Σ_Ξ c_ξ e_ξ‖_{2k} ≤ C_R √(2k) ‖c‖₂` and
`C_Ch` the constant in Chang's lemma (`|Λ| ≤ C_Ch η^{-2} ℒ` for dissociated `Λ ⊆ Spec_η`;
`C_Ch = 2` in the commonly quoted form). The size `n = |Ξ|` plays no role.

*Proof.*

1. **Chang.** `a_ξ ≤ |μ̂_A(ξ)|²`, so `{ξ ∈ Ξ : a_ξ ≥ u}` is a dissociated subset of the large
   spectrum `Spec_{√u}(A)`. Chang's lemma gives `#{a_ξ ≥ u} ≤ C_Chℒ/u`. So `a_(j) ≤ C_Chℒ/j`.
2. **Tail.** `Σ_{j > m} a_(j)² ≤ (C_Chℒ)² Σ_{j > m} 1/j² ≤ C_Ch²ℒ²/m` (`sum_Ico_inv_sq_le`).
3. **Rudin.** `h_f = Σ_Ξ 2a_ξ cos(2πξ·)`. The tail has `‖·‖_{2k} ≤ 2C_R√(2k) · C_Chℒ/√m ≤ 0.1`
   for the stated `m`. The top part has `‖·‖_∞ ≤ 2Σ_{j≤m} a_(j)`.
4. With Theorem 54.2: `0.289 ≤ 2Σ_{j≤m} a_(j) + 0.1`. ∎

**Corollary (AP1 is periodic).** The top `m` characters form a family `J` with `|J| = O(ℒ³)`,
well inside `M_new = O(ℒ⁴)`. In the group model the comb of §52.3 gives

    ⟨h, ω_J⟩ ≥ ĥ(0) + 2γ_c G_J/(1+E_J) ≥ 1 + 0.154/(1+E_J)        (c = 1/4, γ_c ≈ 0.822),

using the sharper form of positivity in 54.5 (`ĥ(0) = 1` is not divided by `1+E_J`). This is
`≥ 1+ε/4` whenever `E_J ≤ 18`, for instance when `J` is ν-dissociated in the sense of §52.1.
That is periodic dust. So **(AP1) in the exact form of Theorem 54.3 (dissociated fine spectrum,
ν-dissociated top family) is periodic in the group model**, for every spectrum size `n`. The
"close to dissociated" remainder allowed in §52.8 belongs to (AP2).

**On the `ℒ⁷` threshold.** §52.6 bounded the top family with Rudin alone, at the bump level
`ε`, which needs `n ≲ ℒ⁷`. Chang's lemma bounds the coefficient profile `a_(j) ≤ C_Chℒ/j` whatever
`n` is, so no threshold is needed. The §52.8 example "random waves on `≫ ℒ⁷` characters" is a
model `h`, not a function of the form `μ_A∘μ_A`. A flat Riesz-type profile `a ≍ (np)^{-1/2}` on
`n` dissociated characters satisfies Chang only if `n ≤ C_Ch²pℒ² = O(ℒ³)` (example / heuristic,
from step 1). This corrects the §52.8 description of (AP1).

### 54.4 The hypercontractive idea (AP1, as proposed), checked

The brief proposed: a spread spectrum makes `h_f` Gaussian-like, so its `L^p` mass is controlled
by its `L²` norm and is too small for (D4). The computation shows that this alone does not give
a contradiction (paper, explicit):

* Gaussian-like `h_f` with variance `σ²` has `‖h_f‖_p ≈ σ√p`. The bump needs `σ ≳ √(2L/p)`
  with `L = log(1+ε)`.
* (D4) needs `ν(h_f ≥ ε/4) ≥ α^p/2`. A Gaussian of that variance has
  `P(G ≥ ε/4) ≈ exp(−ε²p/(64L)) ≈ e^{−εp/64}`, far above `α^p = e^{−pℒ}`.

So Gaussian-like dust is compatible with (D4) and with the bump. What rules it out is not the
`L^p`-versus-`L²` gap but the entropy bound in Chang's lemma: dissociated large spectrum has
profile `a_(j) ≤ C_Chℒ/j` (54.3, step 1). Adopted in that form.

### 54.5 Sharper positivity for combs and Chang-span windows (group model, paper)

For any family `Λ` of characters, widths `c_j`, and the comb `ω = Π_j g_{c_j}(ξ_j·)/Z`:

    Z⟨h, ω⟩ = Σ_{m∈ℤ^Λ} Π_j e^{-πc_j²m_j²} ĥ(m·ξ) ,     Z = Σ_{m : m·ξ = 0} Π_j e^{-πc_j²m_j²} .

Every term is `≥ 0`. The `m` with `m·ξ = 0` contribute exactly `Z·ĥ(0) = Z`. So

    ⟨h, ω⟩ ≥ 1 + (1/Z) Σ_{γ ≠ 0} ĥ(γ) · max_{m : m·ξ = γ} Π_j e^{-πc_j²m_j²} .

The relation mass `Z = 1 + E` divides only the gain, not the baseline. In theta form the
baseline is (B0), §53.

### 54.6 (AP2) Structured spectrum: the level split

Fix the level `u₀ = C_Chℒ^{-3}`. Chang's lemma gives a dissociated `Λ ⊆ S_{u₀}` with
`|Λ| ≤ C_Chℒ/u₀ = ℒ⁴` and `S_{u₀} ⊆ ⟨Λ⟩_{±1}`, where `S_u = {γ ≠ 0 : ĥ_f(γ) ≥ u}`. Split
`h_f = h_{≥} + h_{<}` by Fourier support. By Theorem 54.2 one of the following holds:

* **(AP2a)** `‖h_{≥}‖_{2k} ≥ 0.19`. Then `Σ_{S_{u₀}} ĥ_f ≥ 0.19`, since `‖·‖_∞ ≤ ‖ĥ‖₁`.
* **(AP2b)** `‖h_{<}‖_{2k} ≥ 0.099`: the fine `L^{2k}` mass is carried by Fourier coefficients
  below `C_Chℒ^{-3}`.

**(AP2a): Chang-span comb (paper sketch, conditional).** Each `γ ∈ S_{u₀}` is `m·ξ_Λ` with
`m ∈ {−1,0,1}^Λ` of support size `s(γ) ≤ |Λ|`. Let `s = max s(γ)` and take the comb on `Λ` at
width `c/√s`. By 54.5, `⟨h, ω⟩ ≥ 1 + e^{-πc²} · 0.19/Z`, which is `≥ 1+ε/4` once `Z ≤ 24e^{-πc²}`.

* `Z` counts the relations `m·ξ_Λ = 0` of length `|m| ≲ √s`. The condition **(Q_s)** that `Z`
  be `O(1)` asks that such relations be absorbed by a Theorem Q quotient (§48), which turns
  `Λ` into GAP coordinates. A rank-`r` GAP `{Σ m_jζ_j : |m_j| ≤ M_j}` is handled the same way,
  with widths `c/(M_j√s')`.
* **Cost:** `κ(ω) ≤ κ(ν) + ½|Λ| log s + O(|Λ|)` with `|Λ| ≤ ℒ⁴` and `s ≤ ℒ⁴`.
* **Bookkeeping:** per step there are `≤ ℒ⁴` births at width `≥ c/ℒ²`, so the extra cost is
  `O(ℒ⁴ log ℒ)`. Over `O(ℒ/ε)` steps that is `O(ℒ⁵ log ℒ) = o(ℒ⁶)`, and total rank stays
  `O(ℒ⁵)`. This is log-log-free in the sense of §24.
* The `½ log s` per birth is the Bohr-set `r log r` phenomenon (a character in the `±1`-span of
  `r` elements needs width `≍ 1/r` on an indicator Bohr set). Gaussian windows reduce it to
  `1/√s`. It is affordable here only because births are counted once, not as a shrink of all
  `d` old directions.

**(AP2b): the exact remaining gap.** If the characters below `u₀` were dissociated, the Lean
level count with Chang (`tail_sq_le_of_level`, `K = C_Chℒ`, `t = u₀`) and Rudin would give
`‖h_{<}‖_{2k} ≤ 2C_R√(2k) · (2Ku₀ + u₀²)^{1/2} = O(C_R C_Ch ℒ^{-1/2})`, contradicting `0.099` for
large `ℒ`. So (AP2b) needs small Fourier coefficients with high weighted additive energy:

    E h_{<}^{2k} = Σ_{γ₁+…+γ_{2k} = 0} Π_i ĥ_{<}(γ_i) ≥ 0.099^{2k} ,    all ĥ_{<} < C_Chℒ^{-3}

(exact identity, paper). This is the regime where spectral methods (Bourgain, Sanders, Bloom)
lose polynomially and where Kelley–Meka use physical-space almost periodicity instead. We know
no example of a 3AP-poor set in (AP2b). Its existence is not excluded.

### 54.7 Angles (13)

1. **High-pass count-neutrality** (the original Path 4 statement). Shown false in the dust case
   (Theorem 54.2): the fine part carries `≥ 0.289`. Replaced by (P4).
2. **Coarse count via odd moments.** Adopted. Lean `coarse_even_moment_le`.
3. **`∗` versus `∘` even moments.** Adopted (standard, paper).
4. **Gaussian / hypercontractive `L^p`-versus-`L²` gap.** Checked (54.4). Compatible with (D4)
   and the bump; no contradiction by itself.
5. **Rudin–Chang dichotomy.** Adopted (54.3): (AP1) is periodic with `O(ℒ³)` births.
6. **The `ℒ⁷` threshold.** Superseded: Chang's profile `a_(j) ≤ C_Chℒ/j` removes it.
7. **R45 numerics as a theorem.** Lean `three_count_one_add` (global count, exact). The local
   `c²ω` term is the window effect, consistent with 54.2.
8. **Sharper comb positivity** (`ĥ(0)` undivided). Adopted (54.5, group model).
9. **Theorem Q quotient / comb in reshaped coordinates for (AP2).** Adopted for (AP2a) as the
   Chang-span or GAP comb, conditional on (Q_s).
10. **Width `1/√s` cost and bookkeeping.** Computed: `o(ℒ⁶)` total. Log-log-free if
    `|Λ| ≤ ℒ⁴` per step on average.
11. **Lowering the level `u₀`.** Below `ℒ^{-3}` the Chang dimension exceeds `M_new`, total rank
    exceeds `ℒ⁵`, and the constant shrinks of later steps exceed the `O(ℒ⁶)` budget. So
    `u₀ ≍ ℒ^{-3}` is the natural cut (bookkeeping, paper).
12. **Decoupling / BSG–Freiman on the high-energy small spectrum (AP2b).** Gives structure with
    polynomial losses in the energy ratio. The cost has not been computed. Not adopted, not
    refuted.
13. **KM sifting restricted to dust.** Sifting runs on `h ≥ 0`, not on `h_f`. Its output
    (Croot–Sisask, then Chang) is the rank-`ℒ⁴` Bohr set with the item-7 narrowing, unchanged by
    the restriction. No gain found.

### 54.8 Relative versions (needed after the first step; not checked in theta form)

The group-model statements use: (R1) Hölder against `μ_{2·A}` relative to a two-scale Bohr pair
(standard in Bohr form); (R2) the coarse/fine split `ψ̂² + φ̂² = 1` in `ν`-weighted form;
(R3) local Chang (Sanders; Bloom's relative form); (R4) Rudin's inequality relative to `ν`.
The odd-moment positivity in 54.2b holds for `ν`-weighted moments when `ν̂ ≥ 0`. In theta form
the baseline in 54.5 is (B0) (§53), and the outward-bias branch of (REG_ν) remains open there.

### 54.9 Lean (`DustNeutral.lean`, axiom-clean, in `scripts/AxiomCheck.lean`)

| theorem | content |
|---|---|
| `odd_pow_eq_posPart_sub_negPart`, `even_pow_eq_posPart_add_negPart` | sign splits of powers |
| `negPart_odd_moment_le` | `Σ w X^q ≥ 0`, `q` odd, `X ≤ b` give `Σ w (X⁻)^q ≤ Σ w b^q` |
| `pow_le_div_add` | `y^{2k} ≤ y^{2k+1}/b + b^{2k}` |
| `coarse_even_moment_le` | probability weight, `X ≤ b`, `Σ w X^{2k+1} ≥ 0` give `Σ w X^{2k} ≤ 3b^{2k}` |
| `deficit_transfer` | `D ≤ \|c+f\|`, `\|c\| ≤ e` give `D − e ≤ \|f\|` |
| `sum_Ico_inv_sq_le` | `Σ_{m≤j<n} 1/(j+1)² ≤ 1/m − 1/n` |
| `tail_sq_le`, `tail_sq_le_of_level` | `a_j ≤ t` (`j<m`), `a_j ≤ K/(j+1)` give `Σ a_j² ≤ mt² + K²/m`, and `≤ 2Kt + t²` at `m ≈ K/t` |
| `sum_shift`, `sum_double_shift`, `three_count_one_add` | the R45 identity for `1 + cψ` |

Not formalised here: Fourier analysis on `ℤ/N`, Lemma 54.2a, Hölder, the comb positivity of
54.5, and all relative versions. *(Correction, §56.)* Chang's lemma and Rudin's inequality
(exponential form) are already in the repo (`ForMathlib/Fourier/Chang.lean`: `Fourier.chang`,
`Fourier.chang_card`, `Fourier.sum_exp_le_of_dissociated`, with `C_Ch = 2` in the form
`δ²|Λ| ≤ 2 log(|G|/|A|)`). They are not yet wired into the statements of this section.

### 54.10 Status

* **Proved:**
  * deficit transfer (Theorem 54.2): paper in the group model; Lean for the moment and
    arithmetic steps;
  * R45 identity: Lean.
* **Closed in the group model (paper):** (AP1) is periodic, for any spectrum size, with
  `O(ℒ³)` births. No `ℒ⁷` threshold.
* **Handled conditionally (paper sketch):** (AP2a), large-spectrum structure at levels
  `≥ C_Chℒ^{-3}`, by a Chang-span or GAP comb at cost `½|Λ|log s + O(|Λ|)`, given (Q_s). Total
  `o(ℒ⁶)`.
* **Exact remaining gap:** (AP2b): fine `L^{2k}` mass `≥ 0.099` carried by Fourier coefficients
  below `C_Chℒ^{-3}` with high weighted additive energy. Relative versions (54.8) are also needed.

## 55. Path 5: big jumps at item 7, the moment ladder and the (AP2b) count (2026-12-03)

This section develops Path 5 of `docs/PATHS_FORWARD.md` together with the §54 residual (AP2b).
Claims are marked **(Lean)**, **(paper)** or **(example / heuristic)**. Nothing here is claimed
as new. The sifting step is Kelley–Meka's dependent random choice. Its use at a higher moment
is a parameter change, not a new method.

### 55.1 Bookkeeping: what item 7 costs and when a step pays it

Steps `j = 1, …, K` have gain `σ_j ≥ 1+ε/4`, rank `d_j ≤ Mℒ⁵` and `Π σ_j ≤ 1/α₀`, so
`Σ_j log σ_j ≤ ℒ`. Each step shrinks old widths by a paid factor `λ₀ σ_j^{-C₀}`
(`paid_radius_chain`). A step that uses item 7 unpaid shrinks them by a further `c/d_j`.

* **Uniform form (repo Lean, `volume_exp_le_of_const_radius` / `_of_log_radius`).** Log-volume
  is `O(d_K)·(K log(1/λ₀) + C₀ℒ + Σ_{j∈U} log(d_j/c))`. Here `U` is the set of steps whose
  item-7 shrink is unpaid. It is log-log-free iff `Σ_{j∈U} log(d_j/c) = O(ℒ)`, for instance
  `|U| = O(ℒ/log ℒ)`.
* **Per-direction form (FormData widths, paper).** A direction born at step `i` only suffers
  the shrinks of steps `j > i`, so log-volume is `Σ_j d_j log(1/shrink_j)`. The criterion
  becomes `Σ_{j∈U} d_j log(d_j/c) = O(ℒ⁶)`. Lean `unpaid_sum_le` bounds this by
  `|U|·D log(D/c)` with `D = Mℒ⁵`.
* **When a step pays (Lean `log_le_of_gain`).** If `d_j/c ≤ σ_j^{C₀}` then
  `log(d_j/c) ≤ C₀ log σ_j`, which is absorbed by `Σ log σ ≤ ℒ`. Since `d_j ≤ Mℒ⁵`, a gain
  `σ_j ≥ ℒ^{c′}` pays for any fixed `c′ > 0`, with `C₀ = ⌈6/c′⌉` and `ℒ` large. So "big" means
  `σ ≥ ℒ^{c′}`, which is the same as `σ ≥ d^κ` up to constants.

### 55.2 The potential alone does not do the counting

* **Big steps are few (Lean `card_big_mul_log_le`).** `#{j : σ_j ≥ T}·log T ≤ ℒ`. At
  `T = ℒ^{c′}` there are at most `ℒ/(c′ log ℒ)` big steps, and they are paid.
* **Small steps are not bounded by the potential (Lean `small_steps_exist`).**
  `⌊ℒ/log(1+ε)⌋` steps of gain `1+ε` satisfy `Σ log σ ≤ ℒ`. So `Σ log σ ≤ ℒ` does **not**
  force the small-gain steps down to `ℒ/log ℒ`. That count needs a structural reason: each such
  step must either be paid by another route (§§51–54) or be shown to be rare.

The small-gain steps that §§51–54 do not pay are:

1. dust (D1)–(D6) with fine `L^{2k}` mass in (AP2b) (§54.6);
2. any step where one of the conditions behind §§51–54 fails: the relative (theta) versions of
   §54.8, (Q_s) for (AP2a), (B0) on the outward-bias branch of (REG_ν) (§53), and (F1)/(F2) for
   FormCoordQ (§53).

### 55.3 The moment ladder: big jumps are visible at moment `3p`

Fix `Λ = ℒ^{c′}` and let `p` be the KM moment (`p = O(ℒ)`).

**Theorem 55.3 (Lean `high_level_moment_le`, `ladder_tail_le`; sifting step paper).**

* **(L-big)** If `‖h‖_{L^{3p}(ν)} ≥ Λ`, then the superlevel set `E_{Λ/2}` carries all but
  `2^{-3p}` of the `3p`-th moment, and `ν(E_{Λ/2}) ≥ (αΛ)^{3p}/2` (§51.2 with `p → 3p`; Lean
  `superlevel_weight_ge`). KM's sifting at moment `3p` with `S = E_{Λ/2}`, followed by
  Raghavan's final case at level `σ′ = Λ/2`, gives a gain `≥ (1−2^{-10})Λ/2 ≥ ℒ^{c′}/3`. That
  is a paid big jump. *Paper; the constants of Raghavan's Prop. 4.2 with `p` replaced by `3p`
  are not re-derived here. Births and `ℒ(η)` grow by a factor `3`.*
* **(L-small)** Otherwise `Σ_{h ≥ Λ²} ν h^p ≤ Λ^{-p}` (Lean `ladder_tail_le`). Since
  `‖h‖_p^p ≥ (1+ε)^p ≥ 1`, the KM bump at moment `p` is carried by heights `h < Λ² = ℒ^{2c′}`,
  up to `Λ^{-p}`. The same holds at the deficit moment `2k` of §54.2, with the ladder taken at
  `6k`.

*Proof of the Lean part.* On `{h ≥ λ}`, `h^q = h^p h^{q−p} ≥ λ^{q−p} h^p`. At `q = 3p`,
`λ = Λ²` this gives `Λ^{4p} Σ_{h≥Λ²} ν h^p ≤ Λ^{3p}`. ∎

So the unpaid small-gain set satisfies `U ⊆ {bounded-height (L-small) steps}`, intersected with
55.2(1)–(2). The ladder costs nothing extra: moment `3p` is still `O(ℒ)`.

### 55.4 Does (AP2b) force a big jump?

The question is whether "fine `L^{2k}` mass `≥ 0.099` on Fourier coefficients `< C_Chℒ^{-3}`
with high weighted additive energy" forces (L-big). Five checks:

1. **KM sifting gain equals the sifting level.** KM's dependent random choice and Croot–Sisask
   give a gain equal to the level of the set `S` on which they run, up to `1 − 2^{-10}`. That
   level is fixed by the moment ladder (55.3), not by the size of Fourier coefficients. (AP2b)
   is a statement about the spectrum of `h_f`. It does not by itself fix the ladder.
2. **Interpolation (rigorous, negative).** If every coefficient of `h_<` is `≤ u` and
   `‖h_<‖_{2k} = M`, then `M^{2k} ≤ ‖h_<‖_∞^{2k−2}‖h_<‖₂²` and
   `‖h_<‖₂² ≤ u·h_<(0) ≤ u‖h_<‖_∞`, so `‖h_<‖_∞ ≥ M(M/u)^{1/(2k−1)}`. At `2k ≍ ℒ` and
   `u = ℒ^{-3}` this is `M(1+o(1))`. No height forcing.
3. **Blob-field model (example / heuristic).** Let `f = κΣ_i (μ_{x_i+B_f} − 1)`, with `M` fine
   blobs `B_f` of measure `m` at spread centres. Its coefficients are `κ·(centre sum)·μ̂_{B_f}`.
   These are small, and they have high energy, since each lives on the dual of `B_f`. With
   `κ/m ≍ 0.1` and `Mm ≍ 1` the function has bounded height `≍ 0.1` and `L^{2k}` norm `≍ 0.1`.
   So (AP2b)-type spectra with bounded height exist as functions. For a 3AP-poor `A` of this
   shape, §31 (transference with `A`'s own blob-scale density `ν` as majorant) and R45 put the
   deficit on the remainder `1_A/ν`, i.e. on `A` relative to its blob field. That is another
   instance of the same problem, not a big jump.
4. **`α`-power gain.** This needs `‖h‖_{3p} ≥ α^{-c}`. At most `1/c` steps can have it
   (`card_big_mul_log_le` with `T = α^{-c}`). (AP2b) does not force it.
5. **"1 + Ω(1)".** KM's gain is already `1+Ω(1)` (`ε = 2^{-5}` is absolute). That does not pay
   `log(d/c) ≍ log ℒ`. A paid step needs `σ ≥ ℒ^{c′}`.

**Verdict.** We found no argument that (AP2b) forces (L-big). The blob-field model (heuristic)
shows that the spectral description of (AP2b) is compatible with bounded height.

### 55.5 The BSG / Freiman angle, costed (paper estimate)

* Pigeonhole the weighted `2k`-energy of `h_<` to one dyadic level `u` and a set `Γ` of
  characters at that level. With `2k ≍ ℒ` the pigeonhole over level tuples loses
  `(log(1/u_min))^{O(k)}`. Truncating coefficients below `α^{C}` makes this `e^{O(ℒ log ℒ)}`.
* BSG for a `2k`-fold energy ratio `δ` gives `Γ′ ⊆ Γ` with doubling `δ^{-O(1)}` and
  `|Γ′| ≥ δ^{O(1)}|Γ|`. Polynomial Freiman–Ruzsa / Sanders then covers `Γ′` by a GAP or
  Bohr-dual of rank `O(log^{O(1)}(1/δ))`.
* With `δ ≥ α^{O(1)}` the rank is `ℒ^{O(1)}` and the captured `ℓ¹` mass is `≥ α^{O(1)}·W_Γ`,
  with `W_Γ = Σ_Γ ĥ`. The positivity gain of §54.5 is then `α^{O(1)}W_Γ/Z`. It reaches `ε/4`
  only if `W_Γ ≥ α^{-C}` for an exponent `C` set by BSG. That is possible, since total fine
  `ℓ¹` mass is `≈ 1/α`, but it is not established.
* The window cost is the rank times the log of the GAP sides. That is paid only for sides
  `poly(ℒ)`.

Not adopted, not refuted. The `α^{O(1)}` losses are the obstruction.

### 55.6 Exact remaining gap

> **(BH)** Let `U` be the set of steps that are dust (D1)–(D6), aperiodic with (AP2b) fine mass,
> and in the bounded-height case (L-small) at `Λ = ℒ^{c′}`. Show `Σ_{j∈U} log(d_j/c) = O(ℒ)`
> (for instance `|U| = O(ℒ/log ℒ)`), or produce a paid window at such steps. Here `|U|` is the
> number of steps in `U`.

Together with the conditions listed in 55.2(2), this is everything left of the log log at
exponent `1/6` in this framework. Equivalently, (BH) asks for a small-gain step in bounded-height
(AP2b) dust that avoids the `c/d` doubling shrink, which is the R16 / condition (3) obstruction
confined to that regime.

### 55.7 Angles (13)

1. **Potential `Σ log σ ≤ ℒ` as a counter.** Insufficient for small steps (Lean
   `small_steps_exist`). Bounds big steps (Lean `card_big_mul_log_le`).
2. **Threshold `d^κ` versus `ℒ^{c′}`.** Equivalent, since `d = poly(ℒ)`. Any `c′ > 0` pays with
   `C₀ = O(1/c′)` (Lean `log_le_of_gain`).
3. **Per-direction (rank-weighted) amortisation.** Criterion `Σ_U d_j log(d_j/c) = O(ℒ⁶)`. It
   allows more unpaid steps early, when `d_j` is small, but still `O(ℒ/log ℒ)` late ones
   (Lean `unpaid_sum_le`).
4. **Moment ladder at `3p`.** Adopted (Theorem 55.3). Big jumps are detected at no change of
   order in `p`. Reduces `U` to bounded height.
5. **Higher moments `q ≫ ℒ`.** Not needed: `3p` suffices for the truncation. Larger `q` would
   scale births and `ℒ(η)` by `q/p`.
6. **KM sifting / DRC in (AP2b).** The gain is the sifting level. (AP2b) does not fix it
   (55.4(1)).
7. **Interpolation height bound.** Rigorous and trivial at `2k ≍ ℒ` (55.4(2)). Negative.
8. **Blob-field model of (AP2b).** Bounded height is possible as a function. The deficit moves to
   the remainder `1_A/ν` (§31, R45). Example / heuristic.
9. **`α`-power gains.** At most `O(1)` such steps. Not forced.
10. **BSG / Freiman on the high-energy spectrum.** Costed (55.5). The `α^{O(1)}` loss blocks it
    unless `W_Γ ≥ α^{-C}`.
11. **Deferred narrowing (several small steps under one item-7 shrink).** This would cut `|U|`
    by the block length. It needs `|A₂ + B⁷|` to stay `≤ 2|B⁶|` across steps whose ambient
    changes, which is condition (3) again. Not established.
12. **Relative (theta) versions, cheap part.** Every Lean statement here is for an arbitrary
    finite probability weight, so the ladder and the amortisation hold for `ν`-weighted moments
    as they stand. The sifting step at `3p` in theta form is not checked.
13. **Extremal examples.** Behrend shells and blob unions are box or paid with gain `≍ 1/α`
    (§51.5), i.e. (L-big). No example of a bounded-height (AP2b) 3AP-poor step is known to us.

### 55.8 Lean (`BigJumpLadder.lean`, axiom-clean, in `scripts/AxiomCheck.lean`)

| theorem | content |
|---|---|
| `card_big_mul_log_le` | `σ ≥ 1`, `Σ log σ ≤ L` give `#{σ ≥ T}·log T ≤ L` |
| `small_steps_exist` | `⌊L/log(1+ε)⌋` steps of gain `1+ε` fit under `Σ log σ ≤ L` |
| `log_le_of_gain` | `d/c ≤ σ^{C₀}` gives `log(d/c) ≤ C₀ log σ` |
| `unpaid_sum_le` | `Σ_U d_j log(d_j/c) ≤ \|U\|·D log(D/c)` for `c ≤ d_j ≤ D` |
| `high_level_moment_le` | `λ^{q−p} Σ_{h≥λ} w h^p ≤ Σ w h^q` for `h ≥ 0`, `p ≤ q` |
| `ladder_tail_le` | `Σ w h^{3p} ≤ Λ^{3p}` gives `Σ_{h≥Λ²} w h^p ≤ Λ^{-p}` |

Not formalised: the sifting step at moment `3p`, Raghavan's final case, the blob-field model,
and the BSG / Freiman estimate.

### 55.9 Status

* **Proved (Lean):**
  * the amortisation counts: big steps are few, small steps are not bounded by the potential,
    a big jump pays, and the unpaid-sum bound;
  * the moment-ladder truncation.
* **Paper:** (L-big) gives a paid big jump via sifting at moment `3p` (constants not
  re-derived). The criterion for log-log-freeness is `Σ_{j∈U} log(d_j/c) = O(ℒ)`.
* **Answered:** `Σ log σ ≤ ℒ` does not force `ℒ/log ℒ` small steps. (AP2b) does not, by any
  argument found, force a big jump. Its spectral description is compatible with bounded height
  (heuristic).
* **Exact remaining gap:** (BH), the bounded-height (AP2b) dust steps, plus the conditions of
  55.2(2).

## 56. Path 6: doubling ladders and the (BH) residual (2026-12-03)

This section develops Path 6 of `docs/PATHS_FORWARD.md` against the §55 residual (BH), the
bounded-height (AP2b) dust steps. Claims are marked **(Lean)**, **(paper)** or **(example /
heuristic)**. Nothing here is claimed as new. The tools are Chang's lemma, Rudin's inequality,
Hölder and the `∗`/`∘` comparison, all standard.

**Question.** The 3AP count `Λ₃ = Σ_γ μ̂(γ)² μ̂(−2γ)` links `γ` to `2γ`. In a 3AP-poor set with
(AP2b)-type spectrum, is the deficit forced onto chains `ξ, 2ξ, 4ξ, …` or onto a few
one-dimensional ladders?

**Short answer.**
* The identity forces pair correlation only: a single `×2` edge `(γ, 2γ)` per unit of deficit.
  It does not force chains of length `≥ 3` (56.3).
* Pairs whose double `2γ` is large are paid by a halved Chang-span comb (Lean core, comb
  conditional on (Q_s) as in (AP2a); 56.2).
* What is left, (BH′), is the doubly-small pairs. Nothing found forces them onto
  dilation-closed structures. At the small `N` we can reach, the greedy 3AP-free sets show no
  `×2` ladders (56.6).

### 56.1 Setting and the pair inequality (group model, paper)

The notation is §54: `G = ℤ/N` with `N` odd, `ĥ = |μ̂_A|²`, the fine part `ĥ_f = ĥφ̂²`,
`2k = 2⌈ℒ⌉`, and `S_≥ = {ĥ_f ≥ u₀}`, `S_< = {ĥ_f < u₀}` at `u₀ = C_Chℒ^{-3}`. Here
`C_Ch = 2` in the repo's normalisation (`Fourier.chang_card`: `δ²|Λ| ≤ 2 log(|G|/|A|)`). The
§54 deficit transfer gives `|Σ_γ φ̂(γ)²μ̂(γ)²μ̂(−2γ)| ≥ 0.478` for the fine count.

**Lemma 56.1 (paper).** In (BH), (AP2a) fails, i.e. `‖h_≥‖_{2k} < 0.19`. Then
`Σ_{γ∈S_<} ĥ_f(γ) |μ̂(2γ)| ≥ 0.164`.

*Proof sketch.*
1. The `S_≥` part of the count is `⟨F_≥∗F_≥, μ_{2·A}⟩`, where `F_≥` has Fourier support `S_≥`
   (symmetric).
2. Hölder gives the bound `‖F_≥∗F_≥‖_{2k}·‖μ_{2·A}‖_{(2k)′}`.
3. The comparison `‖F∗F‖_{2k} ≤ ‖F∘F‖_{2k}` holds because the `∘` coefficients are the moduli
   of the `∗` coefficients. Also `‖μ_{2·A}‖_{(2k)′} = α^{-1/2k} ≤ e^{1/2}`. So the `S_≥` part
   is `< 0.19·e^{1/2} < 0.314`.
4. The `S_<` part is therefore `≥ 0.478 − 0.314 = 0.164` in absolute value, and the triangle
   inequality finishes.

### 56.2 Half-ladders into the large spectrum are paid (Lean core + paper)

Split `S_<` by the size of the double: `Γ = {γ : |μ̂(2γ)|² ≥ v₀}` with `v₀ = C_Chℒ^{-3}`.

* **Half-ladder Chang (Lean `half_ladder_chang`).** For an automorphism `e` (doubling, since `N`
  is odd), the set of characters `γ` with `‖Σ_{x∈A} γ(e x)‖ ≥ δ|A|` is spanned by
  `{0,±1}`-combinations of a dissociated `Λ ⊆ Γ` with `δ²|Λ| ≤ 2ℒ`. Take `δ = √v₀`; then
  `|Λ| ≤ ℒ⁴`. The proof is Chang applied to `e(A)`, because `|e(A)| = |A|`.
* **Comb (paper, conditional on (Q_s)).** Suppose `Σ_{γ∈Γ∩S_<} ĥ_f(γ)|μ̂(2γ)| ≥ 0.082`. Since
  `|μ̂| ≤ 1`, the fine mass on `Γ` is `≥ 0.082`. The Chang-span comb of §54.5 built on `Λ`
  (instead of a basis of `S_≥`) has `ŵ ≥ e^{-πc²}` on `Γ`, so it gains `≥ e^{-πc²}·0.082/Z`.
  That is `≥ ε/4` when `Z ≤ 10.5 e^{-πc²}`, at cost `½|Λ| log s + O(|Λ|)`, the same as (AP2a).
  Positivity uses `ĥ ≥ 0` only.

So either the half-ladder part is paid in the same way as (AP2a), or:

**(BH′) (the exact residual).** `Σ_{γ : ĥ_f(γ) < u₀, ĥ(2γ) < v₀} ĥ_f(γ)|μ̂(2γ)| ≥ 0.082`. The
deficit sits on pairs `(γ, 2γ)` that are both below the Chang threshold `ℒ^{-3}`.

The `−γ/2` direction needs nothing new: a pair with `ĥ_f(γ)` large is already in `S_≥`.

### 56.3 What the identity does and does not force

1. **Edges, not chains (paper).** `Λ₃` is a sum over the edges `(γ, 2γ)` of the functional graph
   of `×2`. A deficit spread over edges whose `×2`-graph components have size 2 is consistent
   with the identity. Nothing in the count couples `2γ` to `4γ`. (The `ξ ↦ ξ` and `ξ ↦ −2ξ`
   roles are not symmetric, so there is no telescoping.)
2. **Ladders would be cheap (Lean `signed_binary_eq_zero` + paper).** `Σ_{j<J} ε_j2^j = 0` with
   `ε_j ∈ {−1,0,1}` forces `ε = 0` in `ℤ`. Hence for a unit `ξ` and `2^J ≤ N`, the rungs
   `{2^jξ}_{j<J}` are dissociated in `ℤ/N`, since `|Σ ε_j2^j| < 2^J ≤ N`. They lie in the
   rank-1 progression `{mξ : |m| < 2^J}`, whose one-direction comb costs `J log 2 + O(1)`,
   i.e. `O(1)` per rung, against `½ log s` per rung for a Chang-span comb. So ladders, *if
   present*, are cheaper than the generic case. The open question is their existence, not their
   cost.
3. **Dyadic level pigeonhole (paper).** Pigeonhole `(ĥ_f(γ), ĥ(2γ))` into dyadic cells
   `(2^{-i}, 2^{-j})`. A cell with `u = 2^{-i} < ℒ^{-3}` has Chang dimension up to `2ℒ/u > ℒ⁴`.
   That exceeds `M_new`, so no single-step comb is affordable. This is exactly why (BH′) is
   not covered, and it is the same obstruction as §54.11 ("lowering `u₀`").

### 56.4 Dilation and the physical-space energy

* **KM is dilation-blind (Lean `selfRep_map_equiv`, `sum_selfRep_pow_map`).** We have
  `r_{e(A)}(e t) = r_A(t)`, so every moment `Σ_t r_A(t)^p` is invariant under an automorphism.
  On the Fourier side `μ̂_{m·A}(γ) = μ̂_A(mγ)`. Replacing `A` by `2·A` therefore gives no new
  identity: the sifting and the bump see the orbit of `A` under dilation as one object. A
  dilation-ladder decomposition has to come from the count `⟨g, μ_{2·A}⟩`, the only place
  where `A` and `2·A` meet. That is the edge structure of 56.3(1).
* **Bourgain's `ξ → 2ξ` (paper).** In Bourgain's density increment the doubling enters as the
  two-scale pair `B`, `2·B′` (Bohr sets with a constant `1/2` shrink of radius). Since
  `2·B(Γ,ρ) = B(Γ∘(½·), ρ)`, dilation acts on Bohr sets by relabelling, at `O(1)` cost per step.
  It does not localise the energy.
* **Gowers / `U²` view (paper).** The 3AP count is `U²`-controlled. Cauchy–Schwarz on (BH′)
  gives `Σ ĥ_f(γ)|μ̂(2γ)| ≤ (Σ ĥ_f²)^{1/2}(Σ ĥ)^{1/2}`, and `Σ ĥ = 1/α`. The resulting
  `U²`-type control `Σ_{γ≠0}|μ̂|⁴ ≳ α` loses a factor `α^{-1}` against a density increment.
  Higher Gowers norms play no role for `k = 3`.

### 56.5 Orbit decomposition

The `×2` orbits on `(ℤ/N)^×` have length `ord_N(2)`. Grouping `Λ₃` by orbits is exact, but in
the e50 greedy sets each orbit carries only `O(1)` edges of the deficit (largest `×2`-component
`2`). Orbit grouping therefore gives no compression beyond the edge count (example).

### 56.6 Numerics (`docs/experiments/e50_doubling_ladders.py`, about 13 s)

**Definitions.**
* `a(γ) = |μ̂(γ)|²` with `μ̂(0) = 1`, and `D = −Σ_{γ≠0} Re μ̂(γ)²μ̂(−2γ)`. For 3AP-free `A`,
  `D + 1/(Nα²) = 1`.
* At level `u`, `S = {a ≥ u}`.
* "Share" is the part of `D` from edges with `γ` and `2γ` both in `S`, one of them in `S`
  ("half"), or neither ("none").
* `R_m = #{γ∈S : mγ∈S}/|S|` is compared with `base = |S|/N`. "chain" is the longest `×2` chain
  in `S`.

| set | `N` | `α` | `ℒ` | `D` | pairs for `D/2` | share none / half / both (`u = α`) | `R₂` vs base | chain |
|---|---|---|---|---|---|---|---|---|
| greedy 3AP-free | 10007 | .021 | 3.9 | .77 | 249 | .75 / .23 / .01 | .02 vs .013 | 2 |
| greedy 3AP-free | 30011 | .012 | 4.4 | .78 | 526 | .75 / .23 / .02 | .03 vs .011 | 2 |
| greedy 3AP-free | 100003 | .007 | 5.0 | .80 | 1540 | .84 / .15 / .01 | .02 vs .007 | 2 |
| random (control) | 100003 | .007 | 5.0 | −.23 | — | .77 / .21 / .02 | .01 vs .007 | 2 |
| base-3 digits | 600011 | .007 | 5.0 | .96 | 6 | .11 / .03 / .86 | .07 vs .006 (`R₃` .54) | 4 |
| Behrend | 2000003 | .0001 | 9.0 | (trivial APs dominate) | — | — | `u=4/|A|`: .12 vs .03 (`R₈` .28) | 8 |

**Readings.**
* **Greedy (the AP2b-like case).** Here `max a/α ≈ 2–3`: there is no large spectrum, and the
  levels `16/|A|` and `64/|A|` are empty. The deficit is spread out: the number of pairs
  carrying half of `D` grows roughly like `N^{0.8}` (`≈ 1.2–2.2|A|`). 75–84% of `D` sits on
  pairs with both `a(γ), a(2γ) < α`. The `×2` enrichment is `R₂/base ≈ 1.5–3`, similar to the
  random control, and the largest `×2` component of `S` is `2`. **No ladders.**
* **Structured sets (base 3, Behrend).** Ladders appear under the digit dilation: `×3` for
  base 3 (`R₃ ≈ 0.4–0.65`) and `×2M` for Behrend (`R_{2M} ≈ 0.2–0.4`). Weaker `×2` chains reach
  length `4–11`. But these sets have large coefficients (`max a/α ≈ 50` and `10³–10⁴`), and
  base 3 concentrates `D` on `5–6` pairs. They are the box/periodic type handled by
  (AP1)/(AP2a), not (AP2b).
* **Caveats.** At these sizes `ℒ ≤ 9`, so `ℒ^{-3}` is close to `α` and the levels do not
  separate. There is no Bohr ambient and no coarse/fine split. Behrend's count at feasible `N`
  is dominated by trivial APs. The numbers say nothing about the asymptotic regime.

### 56.7 Angles (12)

1. **Dilation-orbit decomposition.** Exact, but no compression: `O(1)` edges per orbit in the
   greedy sets (56.5).
2. **Pair inequality.** Paper (56.1): `Σ_{S_<} ĥ_f|μ̂(2·)| ≥ 0.164`.
3. **Half-ladder Chang.** Lean core; the comb is paid, conditional on (Q_s) (56.2).
4. **The `−ξ/2` side.** Already (AP2a) (56.2).
5. **2-adic / ladder Chang.** Truncated ladders are dissociated (Lean in `ℤ`, paper in `ℤ/N`).
   They are cheap rank-1 GAPs at `O(1)` per rung (56.3(2)). Existence is not forced.
6. **Chains from the identity.** Not forced; the count is an edge sum (56.3(1)).
7. **KM energy versus 2-dilation.** Dilation-blind (Lean, 56.4).
8. **Bourgain's `ξ → 2ξ`.** Relabelling of Bohr sets at `O(1)` cost; no localisation (56.4).
9. **Gowers / `U²` / Cauchy–Schwarz.** Loses `α^{-1}` (56.4).
10. **Dyadic level pigeonhole on (BH′).** Chang dimension `> ℒ⁴` below `ℒ^{-3}`; this is the
    obstruction, quantified (56.3(3)).
11. **Numerics on greedy 3AP-free sets.** No `×2` ladders; the deficit is spread over
    `≈ 2|A|` doubly-small pairs (56.6).
12. **Structured examples (base 3, Behrend).** They have ladders under the digit dilation, but
    they are large-coefficient (box/periodic) sets, not (AP2b) (56.6).

### 56.8 Lean (`DoublingLadder.lean`, axiom-clean, in `scripts/AxiomCheck.lean`)

| theorem | content |
|---|---|
| `half_ladder_chang` | Chang for `{γ : ‖Σ_A γ∘e‖ ≥ δ\|A\|}`, `e` an automorphism: dissociated spanning `Λ`, `δ²\|Λ\| ≤ 2 log(\|G\|/\|A\|)` |
| `signed_binary_eq_zero` | `Σ_{j<J} ε_j 2^j = 0`, `ε_j ∈ {−1,0,1}` ⇒ `ε_j = 0` |
| `selfRep_map_equiv` | `r_{e(A)}(e t) = r_A(t)` |
| `sum_selfRep_pow_map` | `Σ_t r_{e(A)}(t)^p = Σ_t r_A(t)^p` |

`half_ladder_chang` is a corollary of the repo's `Fourier.chang`. Not formalised: Lemma 56.1,
the comb of 56.2, the `ℤ/N` ladder dissociation, and the numerics.

### 56.9 Status

* **Answered.** The 3AP-deficit identity forces `(γ, 2γ)` pair correlation, not chains or
  ladders. The energy is **not** shown to be forced onto dilation-closed structures. The
  small-`N` greedy data show no such structure.
* **Paid (conditional on (Q_s)).** The part of the deficit on pairs whose double is in the large
  spectrum `≥ ℒ^{-3}`: half-ladder Chang (Lean) plus the comb (paper).
* **Exact remaining gap.** (BH′) inside (BH): fine-count deficit `≥ 0.082` on pairs
  `(γ, 2γ)` with `ĥ_f(γ) < C_Chℒ^{-3}` and `ĥ(2γ) < C_Chℒ^{-3}`. These steps must still be
  counted (`Σ_U log(d_j/c) = O(ℒ)`) or given a paid window. A ladder structure would be one
  such window, at `O(1)` per rung, but none is forced.

## 57. Path 7: a sandbox for (BH′) (2026-12-03)

This section develops Path 7 of `docs/PATHS_FORWARD.md`: a test model that keeps the §56
residual (BH′) alive. Claims are marked **(Lean)**, **(paper)** or **(example / heuristic)**.
Nothing here is claimed as new. Chang's inequality in `ℓ²` form and the weighted Rudin
inequality are standard (Tao–Vu §4.5). The Lean versions here are the repo's own.

**Short answer.**
* (BH′) by itself is realised in the sandbox, by explicit sets. The examples are sparse random
  3AP-free sets and their periodic lifts. They fail either the size condition (S) or the
  bounded-height condition (BH), so the sandbox must impose both.
* With (BH), weak-weak mass is small on three kinds of carrier:
  * a few dissociated sets, including ladders (Lean);
  * the dual of any Bohr set of complexity `≲ ℒ log ℒ` (Lean core + paper);
  * product (Riesz) constructions, at `O(ℒ^{-2})` (paper + numerics).
* No example satisfying (S) + (BH) + (BH′) is known to us, and none is ruled out. The open
  class is described in 57.7.

### 57.1 The model

**TG-0 (group form).**
* `G = ℤ/N` with `N` prime, and `A ⊆ G` of density `α = e^{-ℒ}`.
* `μ̂(γ) = |A|^{-1}Σ_{x∈A} e(−xγ/N)`, `ĥ = |μ̂|²`, `h = μ_A∘μ_A` (so `E h = 1`), `p = ⌈ℒ⌉`.
* Weak level `u₀ = C_Chℒ^{-3}`, with `C_Ch = 2` in the repo normalisation.

Conditions:
* **(Def)** relative 3AP density `Λ₃ ≤ 1 − ε`. With the §54 split this gives fine count
  `≥ 0.478`.
* **(S)** size: `log(Nα²) ≥ ℒ^K` for a fixed `K ≥ 2`. The KM iteration has
  `log|B| ≥ ½ log N`, and at the target exponent `log N ≍ ℒ⁶`.
* **(BH)** bounded height: `‖h‖_{L^{3p}} < ℒ^{c′}` (§55: otherwise a paid big jump).
* **(¬paid)** (AP2a) and the §56 half-ladder case both fail.

**Question (BH′)_model.** Under these conditions, can the pairs with `ĥ_f(γ) < u₀` and
`ĥ(2γ) < u₀` carry `W ≥ 0.082`, where `W = Σ_{weak-weak} ĥ_f(γ)|μ̂(2γ)|`?

**TG-d (window form).** The same, with `ν` a rank-`d` Gaussian theta window on `ℤ/N`
(`ℒ² ≪ d ≤ Mℒ⁵`). Densities, `μ̂` and `h` are taken relative to `ν`, and the coarse window is `ν`
at radius `cρ/d`. TG-0 is TG-d with `ν` uniform.

**What the model keeps.**
* The §56 reductions are stated in TG-0 and hold there verbatim: the pair inequality, the
  half-ladder case and (BH′).
* (S) and (BH) are properties the real step has. (S) is the ambient size. (BH) holds because
  otherwise §55 pays the step.
* Prime `N` keeps the cost structure: Bohr sets are not subgroups, so an increment onto a
  rank-`d` Bohr set pays the item-7 shrink.

**What is lost.**
1. **Relative versions.** The real step lives in TG-d, and the relative Chang/Rudin/Hölder
   steps are the §54.8 open items. TG-0 assumes them away.
2. **One step only.** There is no iteration bookkeeping and no (Q_s).
3. **Wrong toys.**
   * In `F_q^n` every Bohr set is a subspace, so increments are free and (BH′) carries no cost.
   * Highly composite `N` has subgroups, and the lifts of 57.2 become free increments.
   * `T^d` with `ℤ^d` frequencies has the same count formula `Σ_m f̂(m)²f̂(−2m)`, but doubling
     is `2^d`-to-1 there. So the half-ladder Chang of §56 (which needs an automorphism) fails,
     and `T^d` is only used as a continuum picture (57.6).

### 57.2 Why (S) and (BH) are needed: explicit (BH′) sets (example; e51 E4)

**(E-S) Sparse random 3AP-free sets.**
* Take a greedy 3AP-free `B ⊆ ℤ/M`. It stops near `Mβ² ≈ 5–6`.
* All its coefficients are at noise level: `max ĥ ≈ 2–2.5β < u₀` at these sizes.
* `D ≈ 0.80`, and **all** of it sits on weak-weak pairs:

| `M` | `β` | `ℒ` | `u₀` | `max ĥ` | `D` | `D_ww` | `‖h‖₂` | `‖h‖₃` | `‖h‖_{3p}` |
|---|---|---|---|---|---|---|---|---|---|
| 100003 | .0071 | 4.94 | .0166 | .0159 | .804 | .804 | 1.18 | 3.08 | 65 |
| 1000003 | .0024 | 6.02 | .0092 | .0062 | .830 | .830 | 1.16 | 4.15 | 214 |

* These fail (S): `log(Mβ²) ≈ 1.6`.
* **Correction to the reading of §56.6.** The greedy sets of e50 are of this type
  (`Nα² ≈ 5`). Their "no ladders, deficit on doubly-small pairs" profile is a property of the
  sparse random regime. It is not evidence about sets satisfying (S).

**(E-BH) Periodic lifts.**
* Let `A = π^{-1}(B) ⊆ ℤ/(MK)`. It has the same spectrum (on the annihilator subgroup), the same
  `D` and the same height, for every `K`. So (S) holds for large `K`.
* The progressions with difference `≡ 0 mod M` are genuine 3APs in the lift, so `A` is
  3AP-poor with deficit `0.80`, not 3AP-free.
* Height: `‖h‖_q ≥ M^{-1/q}/β ≈ e^{ℒ(1−2/q)}`, i.e. `65` and `214` at `q = 3p`.
* So (BH) fails. This is (L-big) of §55, paid by sifting at `3p`.
* For prime `N` the analogue replaces the subgroup by a Bohr partition (paper, same
  mechanism).
* The lift has `‖h‖₂ ≈ 1.2` but `‖h‖₃ ≈ e^{ℒ/3}`. The `L⁴` energy does not see it; the `L⁶`
  energy already does.

### 57.3 Dissociated and ladder carriers carry little (Lean)

* **Chang's inequality (Lean `chang_l2`).** For dissociated `Λ`,
  `Σ_{γ∈Λ}|μ̂(γ)|² ≤ 2ℒ`. The proof goes through the weighted Rudin inequality
  (`sum_exp_weighted_le`, from the repo's Riesz-product identity) and Jensen on `A`.
* **Weak mass (Lean `dissociated_weak_mass_le`).** For `b_γ ≤ η`,
  `Σ_Λ |μ̂(γ)|² b_γ ≤ 2ηℒ`.
* **Consequence (paper).** Suppose the weak-weak pairs carrying `W` have first coordinates in
  `⋃_{i≤r}(Λ_i ∪ −Λ_i)`, with each `Λ_i` dissociated. Take `b_γ = |μ̂(2γ)|·1_{weak-weak}`,
  which is `≤ √u₀`, and use `ĥ_f ≤ ĥ` and the `±` symmetry. Then
  `W ≤ 4r√u₀·ℒ = 4√2·r·ℒ^{-1/2}`.
* So (BH′) needs `r ≥ 0.0145·ℒ^{1/2}` dissociated pieces.
* A truncated `×2` ladder `{2^jξ}` (unit `ξ`, `2^J ≤ N`) is dissociated (§56, Lean
  `signed_binary_eq_zero`). So **`o(ℒ^{1/2})` ladders cannot carry (BH′)**. This does not need
  (BH).

### 57.4 Height bounds carriers inside a Bohr dual (Lean core + paper)

Let `β` be a probability measure on `G` with `β ≤ m` pointwise, for example a normalised Bohr
set or Gaussian window, with `m ≈ 1/|B|`. Let `P ⊆ {γ : |β̂(γ)|² ≥ 1/4}`.

1. Positivity of `ĥ` gives `Σ_P ĥ ≤ 4Σ_γ ĥ|β̂|² = 4Σ_t h(t)·(β∗β̃)(t)`.
2. Lean `mean_pow_le` (Jensen for `x^q`, then `w ≤ m`) gives `(Σ_t w h)^q ≤ m Σ_t h^q`.
3. So `Σ_P ĥ ≤ 4(N/|B|)^{1/q}‖h‖_q`.
4. With (BH) at `q = 3p`: `W_P ≤ √u₀·Σ_P ĥ ≤ 4√2·ℒ^{-3/2+c′}(N/|B|)^{1/(3p)}`.

This is `o(1)` as soon as `log(N/|B|) ≤ 3p(3/2 − c′ − δ) log ℒ`. For a rank-`r` Bohr set of
radius `ρ`, that means `r log(1/ρ) ≲ (4.5 − 3c′) ℒ log ℒ`.

So under (BH), (BH′) cannot sit inside the half-spectrum of a Bohr set of complexity
`≲ ℒ log ℒ`. The lifts of 57.2 (`log|H^⊥| ≈ 2ℒ`) violate exactly this, which is how (BH) rules
them out. Windows of the iteration have rank up to `Mℒ⁵`, so carriers inside the dual of a
rank-`ℒ⁴` Bohr set are **not** excluded by this argument.

### 57.5 Controlled-height constructions (paper + Lean `sum_sq_mul_le` + e51)

**Riesz pair products.** Let `f = Π_{i≤K}(1 + 2a_i cos t_i − 2b_i cos 2t_i)` with independent
frequencies (Kronecker; valid when `log N ≫ K`). Suppose `a_i, b_i ≤ η = √u₀` and
`2a_i + 2b_i ≤ 1`, and that `f` can be sampled at density `α`.

* All nontrivial `|f̂|² ≤ η²`, so every pair is weak-weak.
* The count factorises: `Λ₃(f) = Π(1 − 2a_i²b_i)`.
* Each factor has maximum `≥ 1 + (2/3)(a_i + b_i)`. Then `‖f‖_∞ ≤ 1/α` gives
  `Σ(a_i + b_i) ≤ 2ℒ`.
* Hence `D ≤ Σ2a_i²b_i ≤ 2η²Σa_i ≤ 4u₀ℒ = 8ℒ^{-2}` (Lean `sum_sq_mul_le` for the middle step).

e51 E1, with `a = b = 0.9η` and `K = ⌊ℒ/log max factor⌋`:

| `ℒ` | `K` | `D = D_ww` | predicted `2Ka²b` | `D/(ℒu₀)` | `‖h‖_{3p}` |
|---|---|---|---|---|---|
| 8 | 67 | .0235 | .0238 | .75 | 1.30 |
| 10 | 115 | .0150 | .0150 | .75 | 1.33 |
| 14 | 263 | .0075 | .0075 | .73 | 1.33 |

**General tensor products (paper).** `D_total ≤ ΣD_i`, `log‖f‖_∞ = Σ log‖f_i‖_∞` and
`log‖h‖_q = Σ log‖h_i‖_q`. So products help only through a factor with a large ratio
`D_i / log‖f_i‖_∞` at bounded height. Sparse random factors have a good ratio but huge height
(57.2).

**Ladder Riesz products** (`f = Π_j(1 + 2a cos(2π2^jx/N + φ_j))`, `φ_{j+1} = 2φ_j + π`, e51 E2,
`J = 19` rungs at `N ≈ 2^20`):

| `a` | `max ĥ` vs `u₀ = .0039` | `D` | `D_ww` |
|---|---|---|---|
| `.056` (weak) | .0032 | .0054 | .0054 |
| `.15` | .022 | .076 | −.004 |
| `.30` | .090 | .31 | −.03 |

A sizeable ladder deficit rides on strong coefficients.

**Additive random phases, clipped to `[0, 1/α]`** (e51 E3, `ℒ = 8`): `D ≤ 0.013`, and up to 39%
of the points are clipped. The heuristic reason is Salem–Zygmund: the minimum is about
`−a√(K log N)`, so positivity caps `K a² ≲ 1/log N`.

### 57.6 Energies and the continuum shell (paper / heuristic)

* **`L⁴` / `L⁶` energy (task item 4).** Under (BH), `Σĥ² = ‖h‖₂² ≤ ℒ^{2c′}`. But (BH′) only
  forces two things:
  * `Σ_P ĥ_f ≥ 0.082/√u₀ ≈ 0.058ℒ^{3/2}`, by weakness;
  * `Σ_P ĥ² ≥ W²α`, by Cauchy–Schwarz with `Σĥ(2γ) ≤ 1/α`.

  About `0.03ℒ^{4.5}` frequencies at level `u₀` satisfy both (bookkeeping), with `Σĥ² ≈ ℒ^{-3/2}`. So the energy
  of weak frequencies is automatically small, and energy bounds plus Chang/Rudin exclude
  (BH′) only on the structured carriers of 57.3–57.4. The lift shows that `‖h‖₂` cannot see
  the obstruction, while `‖h‖₃` (`L⁶`) already does (57.2).
* **Behrend shell in `T^d`** (`d ≫ ℒ`). A thin shell `{|x|² ∈ [R², R² + δ]}` in a box is
  3AP-poor, and its nontrivial coefficients are `O(d^{-1/2})`, so all weak once `d ≫ ℒ³`. But
  its spectrum lives at `|m| ≲ 1/δ`, inside the coarse window of radius `cρ/d`. It is a coarse
  example, handled by sifting, not (BH′) (heuristic, consistent with §51.5).

### 57.7 Exact remaining gap

**(BH′) in TG-0 / TG-d under (S) + (BH).** The weak-weak carrier would have to be all of the
following:
* not covered by `o(ℒ^{1/2})` dissociated sets (57.3), and in particular not by `o(ℒ^{1/2})`
  ladders;
* not inside the half-spectrum of any Bohr set of complexity `≲ ℒ log ℒ` (57.4);
* not produced by a product of bounded-height factors with `D_i / log‖f_i‖_∞ = O(u₀)` (57.5).

The natural candidates are random-like subsets of the dual of a Bohr set of complexity between
`ℒ log ℒ` and `ℒ⁵`. A real set of this shape with (S) and (BH) would be a genuine obstruction.
None is constructed.

### 57.8 Angles (13)

1. **Model TG-0 / TG-d with (S), (BH).** 57.1, including what is lost.
2. **Size condition.** Needed: sparse random sets realise (BH′) (E-S).
3. **Height condition.** Needed: lifts realise (BH′) at any size (E-BH); paid by §55.
4. **Chang `ℓ²` on dissociated carriers.** Lean; `W ≤ 4√2·r·ℒ^{-1/2}`.
5. **Ladders.** A corollary of 4; `o(ℒ^{1/2})` ladders cannot carry (BH′).
6. **Height on Bohr-dual carriers.** Lean core + paper; complexity `≲ ℒ log ℒ` is excluded.
7. **Riesz pair products.** `D ≤ 8ℒ^{-2}` (paper); e51 matches `2Ka²b` exactly.
8. **Ladder Riesz products.** Weak amplitude gives a tiny deficit; a large deficit needs strong
   coefficients (e51).
9. **Additive random-phase constructions.** Positivity caps them (Salem–Zygmund heuristic,
   e51).
10. **Tensor-product reduction.** Reduces to the single-factor ratio at bounded height.
11. **`L⁴` / `L⁶` energies.** `L⁴` cannot exclude (BH′); `L⁶` detects the lifts.
12. **Continuum Behrend shell.** Coarse, not (BH′).
13. **`F_q^n`, composite `N`, `T^d`.** Each loses a piece of the cost structure (57.1).

### 57.9 Lean (`WeakPairs.lean`, axiom-clean, in `scripts/AxiomCheck.lean`)

| theorem | content |
|---|---|
| `sum_exp_weighted_le` | weighted Rudin: `Σₓ exp(Σ_Λ w_γ Re(c_γγ(x))) ≤ \|G\| exp(Σw²/2)`, `Λ` dissociated, `\|c_γ\| = 1` |
| `chang_l2` | `Σ_{γ∈Λ}‖Σ_{x∈A}γ(x)‖² ≤ 2\|A\|² log(\|G\|/\|A\|)` for dissociated `Λ` |
| `dissociated_weak_mass_le` | `Σ_Λ \|μ̂_A\|² b_γ ≤ 2η log(\|G\|/\|A\|)` for `b_γ ≤ η` |
| `sum_sq_mul_le` | `Σ a_i²b_i ≤ η²Σa_i` for `0 ≤ a_i, b_i ≤ η` |
| `mean_pow_le` | `(Σ w h)^q ≤ m Σ h^q` for probability weights `w ≤ m`, `h ≥ 0` |

Not formalised: the Fourier/Poisson step of 57.4, the product factorisation of 57.5, the lift
computations, and the numerics.

### 57.10 Status

* **Model:** defined (TG-0 / TG-d with (Def), (S), (BH), (¬paid)). (S) and (BH) are shown to be
  necessary by explicit (BH′) sets that fail them.
* **Ruled out under the model:** dissociated or ladder carriers (Lean, `O(rℒ^{-1/2})`), carriers
  in low-complexity Bohr duals (Lean core + paper), and product constructions (`O(ℒ^{-2})`).
* **No paid window in general, and no explicit obstruction.**
* **Exact remaining gap:** 57.7.

## 58. Path 8: fewer births per step (2026-12-03)

This section develops Path 8 of `docs/PATHS_FORWARD.md`. Claims are marked **(Lean)**,
**(paper)**, **(example / heuristic)** or **(literature, record only)**. Nothing here is claimed as
new. The spectral-window increment of 58.6 is the standard Bourgain/Chang density-increment
mechanism.

**Short answer.**
* **Raghavan's step as written.** Births are `O(ℒ(ξ)) = O(ℒ⁴)`. None of the three direct routes
  removes a `log ℒ`:
  * Chang is sharp at constant threshold (Green);
  * the improved Chang bounds in the literature save only at small threshold, or improve the
    combination length rather than the dimension;
  * `p ≍ ℒ` is optimal in the accounting model.
* **Only the small-gain steps need the saving (Lean `volume_exp_le_of_mixed_births`).** Big jumps
  may keep `ℒ⁴` births each.
* **In the group-model spectral route of §54–§57**, every paid sub-case can be run with
  `≤ ℒ⁴/(1+log(ℒ+1))` births by raising the Chang level by a factor `1+log(ℒ+1)` (Lean
  arithmetic). A (BH′) step whose weak carrier has low `{0,±1}`-dimension is a spectral-window
  increment (Lean core + paper). What is left, (BH″), is weak carriers of dimension `> ℒ⁴`.

### 58.1 Where `ℒ⁴` comes from (recap of §46.2)

Births are the rank of the Chang basis of the almost-period set `X`: `b = O(ℒ(ξ))` at constant
threshold. The factors are:
* `ℒ(ξ) = O(ε_CS^{-2}·ℒ(η)·log 2K)` (Croot–Sisask, Theorem 4.9);
* `ℒ(η) = O(pℒ)`, from sifting at moment `p`;
* `log 2K = O(pℒ)`, from the density of `A₂` under item 7.

With `p ≍ ℒ` and `ε_CS = Θ(1)`, `b ≍ ℒ⁴`. Over `n = O(ℒ)` steps the total rank is `O(ℒ⁵)`,
and the radius is `e^{-O(ℒ log ℒ)}` (item-7 shrinks `c/d`). Hence log-volume
`ℒ⁵·ℒ log ℒ = ℒ⁶ log ℒ`, the log-log.

`volume_exp_le_of_log_radius_small_rank` needs the **total** rank `d` with
`d(1+log(ℒ+1)) ≤ Mℒ⁵`. So "births `ℒ⁴/log ℒ` per step" is one way to meet a total budget of
`ℒ⁵/log ℒ` distinct directions.

### 58.2 Angle 1: sharper Chang (literature, record only)

| source | statement (as recorded) | effect on births here |
|---|---|---|
| Chang 2002; Green, *Spectral structure of sets of integers*, and CPC 12 (2003) | `Spec_ρ(A)` is spanned by `O(ρ^{-2}log(1/α))` elements, sharp up to constants (an example needs `≥ 2^{-12}ρ^{-2}log(1/α)`) | at `ρ = Θ(1)` the `ℒ(ξ)` count is sharp in general |
| Shkredov, arXiv:math/0605689 (Izv. 2008) | spanning sets whose combinations have length `≤ 8 log(1/density)`, at size `(density/threshold)²·log^{13/7}`, or `log^{5/3}·log log` | improves **combination length** (radius loss), not dimension |
| Bloom, JLMS 2016 (doi:10.1112/jlms/jdw010), Thm 1.6 | a subset of `Spec_η` of relative size `≳ η` is covered with dimension `≲ η^{-1}log(1/α)` | saves `η^{-1}`; nothing at constant `η` |
| arXiv:2605.07916 (2026) | Chang in `F_p^n` with a cosetwise `ℓ¹` refinement, same dimension | none |

Raghavan's Lemma 4.10 applies Chang at threshold `1/2`. So no recorded improvement shaves a
`log ℒ` from births at that step. Short combinations (Shkredov) would reduce the
`1/(d²ℒ(ξ))`-type radius loss, which is already constant under FormCoordQ (§46). Constants and
hypotheses were not re-verified.

### 58.3 Angle 2: smaller or variable `p` (paper, accounting model)

Write `p = ℒ/t`. The steps are:
1. **Hölder.** `‖g−1‖_p ≥ εα^{1/p} = εe^{-t}`.
2. **Unbalancing (KM).** From a bump `δ₀`, this reaches `‖h‖_{p′} ≥ 1+δ₀/2` with
   `p′ ≍ δ₀^{-1}log(1/δ₀)·p`. So the gain is `δ ≍ e^{-t}` and `p′ ≍ te^{t}ℒ` for `t ≥ 1`.
3. **Sifting and Croot–Sisask** at precision `≍ δ`. Births `b ≍ δ^{-2}(p′ℒ)² ≍ t²e^{4t}ℒ⁴`.
4. **Steps.** `n ≍ ℒ/δ ≍ e^{t}ℒ`, so total rank `D ≍ t²e^{5t}ℒ⁵`.

For `t ≤ 1` (`p ≥ ℒ`), `δ ≍ 1`, `p′ ≍ ℒ/t` and `D ≍ t^{-2}ℒ⁵`. So
`D(t) ≍ ℒ⁵·max(t^{-2}, t²e^{5t})`, minimised at `t = Θ(1)`.

`p = ℒ/log ℒ` gives `D ≍ ℒ^{10}log²ℒ`, and a variable `p` is no better step by step. In this
model `p ≍ ℒ` is optimal and `ℒ⁴` births are pinned. This is a model of the exponents only;
constants are not tracked.

### 58.4 Angle 3: spectral dimension via dissociated sets (paper)

Lemma 4.10's rank is already the size of a maximal dissociated subset of `Spec_{1/2}(X)`
(`Fourier.chang`). `chang_l2` (§57) bounds the `ℓ²` mass on a dissociated set. At a fixed
threshold it gives the same count `2ℒ(ξ)/δ²`. The sharp example is a constant-width Bohr set of
rank `≍ ℒ(ξ)`. So no saving in general.

A narrow `X` (rank `r`, width `ρ_X`, `r log(1/ρ_X) ≈ ℒ(ξ)`) would need only
`ℒ(ξ)/log(1/ρ_X)` births. Chang over-counts there by `log(1/ρ_X)`. But nothing forces `X` to be
narrow (heuristic: `A₁`, `A₂` unions of translates of a wide high-rank Bohr set).

### 58.5 Angle 4: distinct directions over the whole iteration

* **The budget is total (Lean).** `volume_exp_le_of_mixed_births`: suppose at most `K₁ℒ/log ℒ`
  steps have `≤ ℒ⁴` births each, and at most `K₂ℒ` steps have `≤ ℒ⁴/(1+log(ℒ+1))` each. Then,
  with Raghavan's radius `e^{-Cℒ log(ℒ+1)}`, the volume factor is
  `(4/ρ)^{2d} ≤ exp(2M(log 4 + C)ℒ⁶)` with `M ≥ 2K₁ + K₂`.
* **Big jumps keep their births.** By §55 (`card_big_mul_log_le`), big jumps (`σ ≥ ℒ^{c′}`)
  number `≤ ℒ/(c′ log ℒ)`. So they fit `K₁ = 1/c′` with `ℒ⁴` births each. **Only small-gain
  steps need the `log ℒ` saving.**
* **Reuse.** Births that are harmonics of the old dual already cost nothing, since rank is
  counted modulo the old span. Nothing found forces later births to repeat earlier ones. In
  product-type examples each step's structure lives in fresh coordinates (heuristic).
* **Per-direction form (§55.1).** A direction born at step `i` suffers only later shrinks. That
  saves a factor `≈ 2` in `Σ_i b_i(n−i) log d`, not a `log ℒ`.

### 58.6 Angle 5: §57 residual and the spectral window (Lean core + paper, group model)

**Lemma 58.6.** Let `P ⊆ Ĝ∖{0}` with every `γ ∈ P` a `{0,±1}`-combination of a set `Λ`,
`|Λ| = r`. Let `β` be the normalised Bohr set `B(Λ, 1/(8r))`.
* For `x ∈ B` and `γ ∈ P`, `γ(x) = e(Σε_λθ_λ)` with `|2πθ_λ| ≤ π/(4r)`. So `Re γ(x) ≥ √2/2`
  (Lean `cos_combo_ge`), and `|β̂(γ)|² ≥ 1/2`.
* Positivity of `ĥ` (Lean `sum_mul_ge_of_window`, with `c = 1/2`, `i₀ = 0`) gives
  `Σ_γ ĥ|β̂|² ≥ 1 + ½Σ_P ĥ`.
* Hence `A` has density `≥ α(1 + ½Σ_P ĥ)` on a translate of `B`: a step with `r` births at
  width `1/(8r)`.

**Applying it in the dust case of §54 (TG-0).** Raise the Chang level to
`u₀′ = 2ℒ^{-3}(1+log(ℒ+1))`.

1. **(AP2a) and the half-ladder case.** Their Chang bases have
   `|Λ|(1+log(ℒ+1)) ≤ ℒ⁴` (Lean `births_le_of_raised_level`). The §54/§56 constants
   (`0.19`, `0.164`, `0.082`) do not depend on the level. (AP1) has `O(ℒ³)` births. So every
   paid sub-case fits the small-step budget, with the combs still conditional on (Q_s).
2. **(BH′) at level `u₀′`.**
   * The carrier `P` of the weak-weak pairs has `Σ_P ĥ ≥ 0.082/√u₀′ ≈ 0.058ℒ^{3/2}/√(1+log(ℒ+1))`.
   * **If `dim_±(P) ≤ ℒ⁴`,** Lemma 58.6 gives a gain `≥ 0.029ℒ^{3/2}/√(1+log(ℒ+1))`. That is a
     big jump for `c′ < 3/2`, with `≤ ℒ⁴` births, and the mixed budget absorbs it.
   * **If some `P′ ⊆ P` has `dim_±(P′) ≤ ℒ⁴/(1+log(ℒ+1))` and `Σ_{P′}ĥ ≥ ε/2`,** the step has
     gain `≥ 1 + ε/4` within the Path 8 budget.
3. **Tie-in to §57.7.** A carrier inside the half-spectrum of a Bohr set of rank `≤ ℒ⁴` is
   covered whatever its complexity `r log(1/ρ)`. Under (S), `log N ≥ ℒ⁶` leaves room for the
   new Bohr set. So the §57 band "complexity between `ℒ log ℒ` and `ℒ⁵`" is covered when the
   rank is `≤ ℒ⁴`.

**Caveats.**
* This is the group model: the new Bohr set is taken in `G`, not inside a current ambient, so
  the relative version is a §54.8 open item.
* The births are at width `1/(8r)`, i.e. `log(8r) ≈ 4 log ℒ` each. That is within the
  small-rank radius budget, but it is a cost, not free.

### 58.7 More angles

6. **Mixed budget.** Lean, 58.5.
7. **Raised Chang level.** Lean arithmetic, 58.6(1). The price is a slightly larger weak class:
   the §57.3 bound becomes `4√2·r·ℒ^{-1/2}·√(1+log(ℒ+1))`.
8. **Narrow births.** 58.4. Chang over-counts by `log(1/ρ_X)` for narrow `X`; nothing forces
   narrowness.
9. **Short combinations (Shkredov).** Affects the radius, not births (58.2).
10. **Large-subset Chang (Bloom).** Threshold-dependent; nothing at constant threshold (58.2).
11. **Per-direction volume.** Factor 2 only (58.5).
12. **Variable `p` per step.** Each step's cost is minimised at `t = Θ(1)` (58.3).
13. **Lifts of §57.2.** Their carrier has `dim_± ≈ log M ≈ 2ℒ ≤ ℒ⁴`, so Lemma 58.6 applies;
    without (S) the Bohr set `B(Λ, 1/(8r))` has volume below `1` (consistent, vacuous).

### 58.8 Lean (`BirthBudget.lean`, axiom-clean, in `scripts/AxiomCheck.lean`)

| theorem | content |
|---|---|
| `one_add_log_succ_le` | `1 + log(ℓ+1) ≤ 2 log ℓ` for `ℓ ≥ e²` |
| `volume_exp_le_of_mixed_births` | big jumps with `ℓ⁴` births (`nb log ℓ ≤ K₁ℓ`) plus small steps with `ℓ⁴/(1+log(ℓ+1))` births (`ns ≤ K₂ℓ`) give `(4/ρ)^{2d} ≤ exp(2M(log 4 + C)ℓ⁶)` |
| `births_le_of_raised_level` | `2ℓ^{-3}(1+log(ℓ+1))·n ≤ 2ℓ ⇒ n(1+log(ℓ+1)) ≤ ℓ⁴` |
| `cos_combo_ge` | `\|S\| ≤ r`, `\|ε_i\| ≤ 1`, `\|θ_i\| ≤ π/(4r)` ⇒ `cos(Σ ε_iθ_i) ≥ √2/2` |
| `sum_mul_ge_of_window` | `Σ_s ab ≥ a_{i₀} + cΣ_P a` (window positivity) |

Not formalised: the Bohr-set Fourier estimate, the density-increment step, the §54/§56
constants at the raised level, the accounting model of 58.3, and the literature entries.

### 58.9 Status and exact remaining gap

* **Raghavan's step as written.** `ℒ⁴` births stand: Chang is sharp at threshold `1/2`, `p ≍ ℒ`
  is model-optimal, and dissociated counting gives the same bound.
* **Proved (Lean).** Only small-gain steps need `ℒ⁴/log ℒ` births.
* **Group-model spectral route (TG-0, dust case).** All paid sub-cases fit the budget at the
  raised level, and (BH′) carriers of `dim_± ≤ ℒ⁴` are big jumps.
* **Exact remaining gap (BH″).** A (BH′) step (level `u₀′`) whose weak carrier `P` meets all of:
  * `dim_±(P) > ℒ⁴`;
  * every `P′ ⊆ P` with `dim_±(P′) ≤ ℒ⁴/(1+log(ℒ+1))` has `Σ_{P′}ĥ < ε/2`;
  * every `P′` with `dim_± ≤ ℒ⁴` has `Σ_{P′}ĥ < 2ℒ^{c′}`.

  Add to this the relative (TG-d) versions of 58.6 and (Q_s) for the combs.

## 59. Path 9: measured (non-Bohr) ambients (2026-12-03)

This section develops Path 9 of `docs/PATHS_FORWARD.md`: iterate on the measured regions
themselves (superlevel sets, sifted sets, spectral windows) instead of on Bohr sets, priced by
what the measurements cost (A3), with (BH″) of §58.9 as the target. Claims are marked **(Lean)**,
**(paper)**, **(example / heuristic)** or **(literature, record only)**. Nothing here is claimed as
new. The Fourier facts used (Chang's bound for a weight, Parseval for shifts) are standard.

**Short answer.**
* **The step is cheap in any ambient, for every `A`.** `E = {h ≥ 1+ε/2}` costs
  `log(1/ν(E)) ≤ pℒ + O(1) = O(ℒ²)`, and `A` has relative density `≥ (1+ε/2)α` on a translate of
  `E` (Lean, §51: `log_inv_measure_le_of_moment`, `exists_translate_density_ge_of_mean`). So at the
  step itself (BH″) is not a special case. All of the difficulty is in *continuing* in the ambient
  `E`.
* **Continuing needs a count inside the ambient.**
  * A one-scale count has linear terms of order one (e52: `CV = 0.58` even for an interval).
  * A cost-only baseline is impossible: Behrend-type 3AP-free ambients exist at every cost
    `≥ C√(log N)`.
  * So one needs the two-scale count `x ∈ E`, `d ∈ T`, with `T` the almost-periods of `E`.
* **Almost-periods cost spectral dimension in every ambient (Lean core + paper).**
  `log(N/|T|) ≥ dim_η(E)/8`: `chang_renyi`, `sum_shift_parseval`, `re_sum_eq` and
  `sum_filter_lt_half_le`.
  * Relative to a spread ambient, almost-periods have relative width `≲ d^{-1/2}` per direction
    (§16, Lean `overlap_le_of_shift`). That makes the per-step relative cost `(d/2)log d − O(d)`
    (paper volume count; e52 Part 2).
  * So in the nested two-scale scheme, a non-Bohr ambient gives the same `Σ d_i log d_i` law as
    theta-Bohr sets. The `log log` is not a Bohr artefact.
* **Capture.** Any window `w`, Bohr or not, with `|ŵ| ≥ δ` on a dissociated `Λ` has Rényi-2 cost
  `≥ δ²|Λ|/2` (Lean `chang_renyi`). Capturing all of a (BH″) carrier therefore costs
  `> δ²ℒ⁴/2` in every ambient, so a non-Bohr ambient does not sidestep the "random-like subsets of
  Bohr duals" obstruction for full capture. For a *partial* gain `ε/4`, the general lower bound is
  of order `ε·min(D₁ℒ^{-c′}, ℒ⁴/M_P)` (Lean `sum_mul_le_split` + paper). That is below
  budget, so it is not a blocker.
* **What would remove the `log log` here** (59.12) is one of:
  * an ambient that is not spread in all of its accumulated directions ("forgetting");
  * a one-scale count that handles the linear terms by a cheaper increment;
  * almost-periodicity that is not translation-based.

### 59.1 Setting and costs

Work in `G = ℤ/N` (`N` odd), with `h = μ_A∘μ_A` normalised to mean `1`. An *ambient* is a
probability weight `ν` on `G`. We use three costs:
* the set cost `log(1/ν(S))` for `ν = μ_S`;
* the Rényi-2 cost `log(N Σν²)`;
* the min-entropy cost `log(N‖ν‖_∞)`.

All three agree for `ν = μ_S`, and Rényi-2 ≤ min-entropy in general. A *measured iteration* is a
chain `ν₀ = μ_G, ν₁, …` with densities `α_j = ⟨1_A, ν_j⟩` growing by `σ > 1` per step. The
final contradiction needs the last ambient to contain many 3APs of `A_n`.

### 59.2 Angle 1: the step on a superlevel set (recap, Lean §51)

If `E` carries a fraction `θ` of `‖h‖_p^p ≥ (1+ε)^p`, then `log(1/ν(E)) ≤ pℒ + log(1/θ)`
(`log_inv_measure_le_of_moment`). Averaging `|A ∩ (a+E)|/|E|` over `a ∈ A` gives `α⟨h, μ_E⟩`, so
some translate has density `≥ (1+ε/2)α` (`exists_translate_density_ge_of_mean`).

e52 confirms this. Greedy 3AP-free sets (`N = 2003, 4001`) have `c_E = 1.24, 1.13` and an
average increment of `1.62, 1.60` on translates of `E`. Behrend sets have `c_E = 4.6, 5.1` and an
increment of about `100×`. The step never looks at the spectrum, so (BH″), (BH′) and the dust
cases of §51–§54 are all paid at this step, at cost `O(ℒ²)`. What none of them gives is a next
ambient on which the argument restarts.

### 59.3 Angle 2: what the next step needs in an ambient `E`

Write `1_{A′} = α′ν + f` on `supp ν`. Then `Λ(A′) − α′³Λ(ν)` has three kinds of terms:
* **linear terms**, such as `α′²⟨ν∗ν, f(2·)⟩`;
* **quadratic terms**;
* **the cubic term**. Only this one is KM's spectral-positivity term.

In a group the linear terms vanish. In a Bohr ambient they are made small by two-scale regularity.
In a measured `E` they are uncontrolled. The relevant size is the variation of `(1_E∗1_E)(2y)`
over `y ∈ E`:

| `A` (e52) | `c_E` | rel. 3AP density of `E` | closure `⟨1_E∗1_E,1_E⟩/|E|²` | `CV` of `1_E∗1_E(2·)` on `E` |
|---|---|---|---|---|
| interval, `α = 0.05` | 2.37 | 5.33 | 0.75 | 0.58 |
| Bohr rank 2, half | 1.79 | 1.49 | 0.58 | 0.91 |
| Behrend (`M=4, d=4`) | 4.60 | 21.7 | 0.48 | 0.73 |
| random, `α = 0.05` | 3.34 | 1.03 | 0.05 | 0.98 |
| greedy 3AP-free, `N=4001` | 1.13 | 1.00 | 0.34 | 0.09 |

**(example)** The linear terms are not small even for an interval. A large linear term is itself
an increment, onto the weighted ambient `ν·(ν∗ν)(2·)`, and that weight is again non-structured.
Iterating this is a regularity/dense-model loop, which is the expensive regime of R48. This is why
the standard relative count is two-scale: `x ∈ E`, `d ∈ T`, with `x+d, x+2d ∈ E` for most pairs.

**(paper) A cost-only baseline is impossible.** Suppose every ambient of Rényi-2 cost `≤ R` had
`≫ e^{-O(R)}N²` nontrivial 3APs. That is a Roth theorem at density `e^{-R}`. Behrend's sets have
cost `≍ √(log N)` and no nontrivial 3APs, so no such statement holds for `R ≥ C√(log N)`. In the
target regime the accumulated ambient cost is `≍ log N`. So the baseline must come from structure
(two scales), not from the cost alone. This answers the "next round" item of Path 9 in
`PATHS_FORWARD.md` in the negative for cost-only bounds.

### 59.4 Angle 3: the almost-period set of a measured ambient (Lean core + paper)

Let `T = AP_η(E) = {t : |E Δ (E+t)| ≤ η|E|}`, and let `π(γ) = |1̂_E(γ)|²/(N|E|)` (a probability
on characters, by Parseval). Define `dim_η(E)` as the least `m` such that some set `Γ` with
`π(Γ) ≥ 1−η` has no dissociated subset larger than `m`.

**Theorem 59.4.** `log(N/|T|) ≥ dim_η(E)/8` for every `E` and every nonempty `T ⊆ AP_η(E)` (no
structure assumed).

*Proof.*
1. `sum_shift_parseval`: `Σ_γ |γ(t)−1|² |1̂_E|² = N|E Δ (E+t)| ≤ ηN|E|`, i.e.
   `E_π|γ(t)−1|² ≤ η` for `t ∈ T`.
2. Average over `t ∈ T` and use `re_sum_eq`: `E_π(1 − Re μ̂_T(γ)) ≤ η/2`.
3. Markov (`sum_filter_lt_half_le`): `Γ = {Re μ̂_T ≥ 1/2}` has `π(Γ) ≥ 1−η`.
4. `chang_renyi` with `w = μ_T` and `δ = 1/2`: every dissociated `Λ ⊆ Γ` has
   `|Λ|/4 ≤ 2 log(N/|T|)`. ∎

The four steps are Lean; the assembly (choice of `Γ`, the definition of `dim_η`) is paper.

*Consequences.*
* **(paper)** If dimensions accumulate (`dim_η(E_n) ≳ D_n`, the total births), the final
  companion costs `≥ D_n/8`, which is about `ℒ⁵/8`. This is an *absolute* bound: it costs only
  `ℒ⁵`, not `ℒ⁶ log ℒ`, and does not by itself force per-step recharging.
* **(example)** e52: for all the 3AP-poor sets (Behrend, greedy) `E` has no almost-periods at
  `η = 0.2`: `T = {0}`, `c_T = log N`. At `η = 0.5` only the `M=4, d=4` Behrend set has a
  nontrivial `T`, with `c_T = 7.34` against `log N = 9.90`. These superlevel sets are dust
  ambients (§51). Only interval or Bohr-like `A` give a usable `T` (interval: `c_T = 3.98` against
  `c_E = 2.37`).

### 59.5 Angle 4: relative cost of almost-periods in a spread ambient (Lean §16 + paper)

`overlap_le_of_shift` (§16) says: if the ambient has variance `≤ σ²` along a direction `φ`, then a
translate by `D` along `φ` has overlap `≤ 4σ²/D²` with it. For overlap `≥ 1−η`, every direction
needs `|D| ≤ 2σ/√(1−η)`. In a `d`-dimensional spread ambient (covariance `≍ σ²I_d`), the
almost-period set therefore sits in a ball of radius `O(σ)`. Its relative volume is
`(O(1)/√d)^d`, i.e. relative cost `(d/2)log d − O(d)`.

e52 Part 2 shows the per-dimension cost for a product Gaussian with the exact total-variation
almost-period ball:

| `η` | `d=1` | `16` | `256` | `4096` |
|---|---|---|---|---|
| 0.1 | 2.11 | 2.89 | 4.17 | 5.54 |
| 0.2 | 1.41 | 2.19 | 3.47 | 4.84 |
| 0.5 | 0.43 | 1.21 | 2.49 | 3.86 |

These grow like `(1/2)log d`.

In the nested two-scale scheme, step `i` restricts to a translate of `T_i` inside `E_i`. So it pays
`(d_i/2)log d_i` relative to the current ambient, with `d_i` the dimension accumulated so far. The
total is `Σ_i (d_i/2) log d_i ≍ ℒ⁶ log ℒ`: the same law as for Bohr sets, up to the constant in
front of `log d`. Bookkeeping (Lean `measured_iteration_cost_le`): with step cost `c + j b`, the total
is `≤ Sc + S²b/2`, `S = log(1/α)/log σ`. The charge per accumulated direction is `b/(births per
step)`. It must be `O(1)` for `exp(O(ℒ⁶))` (the §1.3 shrink lever), and spread ambients give
`(1/2)log d`.

### 59.6 Angle 5: full capture of a (BH″) carrier (Lean)

`chang_renyi`: for any probability weight `w` with `|ŵ| ≥ δ ≥ 0` on a dissociated `Λ`,
`δ²|Λ| ≤ 2 log(N Σw²)`. `chang_minentropy` gives the same with `log(N‖w‖_∞)`, and `chang_card` is
the case `w = μ_S`. A maximal dissociated subset of `P` spans `P`, so it has size
`≥ dim_±(P) > ℒ⁴`. Hence any ambient whose transform is `≥ δ` on all of a (BH″) carrier costs
`> δ²ℒ⁴/2`.

So the "random-like subsets of Bohr duals" obstruction (§57) is **not** sidestepped by a non-Bohr
ambient for full capture: the cost is the dimension, whatever the window's shape. The bound has
no `log`. Bohr windows pay `dim·log(1/ρ)`, so a non-Bohr window could gain at most that `log`.

### 59.7 Angle 6: partial gain (Lean `sum_mul_le_split` + paper)

A step needs only a constant gain from the carrier, i.e. `Σ_{γ∈P} ĥ(γ)|ŵ(γ)|²` of order `ε` for
a window `w`. Let `R` be its
Rényi-2 cost and `L_t = {|ŵ|² ≥ t}`.
* By `chang_renyi`, every dissociated subset of `L_t` has size `≤ 2R/t`, so `L_t` is
  `{0,±1}`-spanned by `≤ 2R/t` frequencies.
* Apply `sum_mul_le_split` at `t₁ = 2R/D₁` (`D₁ = ℒ⁴/(1+log(ℒ+1))`) and at `t₂ = 2R/ℒ⁴`, with the
  (BH″) mass bounds `< ε/2` and `< 2ℒ^{c′}` on low-dimensional pieces.
* The result is `gain ≤ ε/2 + 2ℒ^{c′}t₁ + M_P t₂`, where `M_P` is the carrier's total mass.

So a carrier gain `≥ 3ε/4` forces `R ≥ ε·min(D₁ℒ^{-c′}, ℒ⁴/M_P)/32`. With `M_P ≍ ℒ^{1.5}` (§57)
and `c′ ≤ 1` the minimum is the `M_P` term, `≍ εℒ^{2.5}/32`. That is below the §58 budget
`ℒ⁴/(1+log(ℒ+1))`. **Not a
blocker**: Chang-type information bounds leave room for a cheap partial window. No construction is
known here; see 59.8 for the natural one.

### 59.8 Angle 7: Riesz-product (spectral-window) ambients (paper)

Take `v = Π_{λ∈Λ}(1 + Re(c_λλ))` on a dissociated `Λ ⊆ P` and `w = v∘v`, normalised. Then
`ŵ ≥ 0`, `ŵ = 1/4` on `Λ`, and `⟨h, w⟩ ≥ 1 + (1/4)Σ_Λ ĥ`. The min-entropy cost is
`≤ |Λ| log 2`, since `v ≤ 2^{|Λ|}` and `v` has mean `1` by dissociation. The Rényi-2 cost is
`|Λ| log 1.5` when the `{0,±1,±2}`-combinations of `Λ` are distinct. Either way this is a
**constant cost per direction**, the shrink lever.

But (BH″) bounds every dissociated `Λ` with `|Λ| ≤ D₁` by `Σ_Λ ĥ < ε/2`. So a gain of `ε/4` needs
`|Λ| > D₁`, and it exists only if `P` contains a dissociated set of mass `≥ ε` (not implied by
(BH″)). In that case the step costs `≍ D₁`, within the §58 budget.

Continuing from `v` hits 59.5. `v` is a product over `|Λ|` near-independent phases, so its
almost-periods have relative cost `(|Λ|/2) log|Λ|`. The constant per-direction cost of the window
does not carry over to its companion.

### 59.9 Angle 8: `S∘S` structure, and popular-difference sets (paper + literature, record only)

`E ⊆ A − A`, and `T = AP_η(E) ⊆ E − E` for `η < 2`. Approximate closure of `E` is what a two-scale
count needs. e52 closure ratios are `0.31–0.75`, but almost-periods are absent for 3AP-poor `A`
(59.4).

*(Literature, record only.)* Ruzsa's niveau sets show that `A + A` (so `A − A`) need not contain a
large low-rank Bohr set. `2A − 2A` always does (Bogolyubov, Chang, Sanders). So the closure needed
for almost-periodicity appears at the `2A−2A` / Croot–Sisask level, which is where KM's `ℒ⁴`
births enter. A superlevel set of `μ_A∘μ_A` has the needed structure only after this step.

### 59.10 Angle 9: KM's physical-space proof in `𝔽_qⁿ`, and corners (literature, record only)

* **`𝔽_qⁿ`.** KM's `𝔽_qⁿ` argument also passes from the sifted sets to a subspace, via
  Croot–Sisask and Chang. It does not iterate on the sifted sets. A subspace is its own
  almost-period set, so the companion of 59.4 is free: `b = 0` in `measured_iteration_cost_le`.
  In this accounting the `𝔽_qⁿ` iteration has no cumulative charge.
* **Corners.** Jaber–Lovett–Ostuni–Sawhney (arXiv:2504.07006, FOCS 2025) iterate on
  *non-structured* ambients, products `X × Y` (rectangles), with a "spread" pseudorandomness
  condition (no small-codimension affine increment). Spreadness replaces Shkredov's costly
  pseudorandomization. They get `exp(−c(log|G|)^{1/600})` and remark that their techniques appear
  unable to approach Behrend's exponent `1/2`.

This is a working example of a measured-ambient iteration. Its invariance substitute is spreadness
relative to subspaces, an affine notion again. For 3APs in `ℤ/N` the analogue would be spreadness
relative to Bohr sets, which brings the Bohr cost back into the pseudorandomness check.

### 59.11 Angles 10–12

* **Angle 10: Rényi-2 versus min-entropy.** `chang_renyi` uses only `Σw²`. Sifted measures can be
  priced by Rényi-2 (A3) without losing the Chang bound. The capture and almost-period costs above
  hold in the weaker Rényi-2 currency too. The currency is not the issue.
* **Angle 11: one-scale counting with the linear term as an increment.** A large linear term gives
  an increment on `ν·(ν∗ν)(2·)`. Each such step costs `O(1)` Rényi-2 but loses translation
  structure (R47). Without a bound on the number of these steps independent of the ambient's
  dimension, this is the R48 dense-model loop.
* **Angle 12: the "random-like subsets of Bohr duals" carriers in a measured ambient.** By 59.6
  full capture costs the dimension in any ambient. By 59.7 partial capture is not excluded at
  cost `≲ ℒ⁴/log`. The measured step (59.2) does not need capture at all. So in a measured
  iteration the obstruction moves entirely to continuation (59.4–59.5).

### 59.12 Lean (`SiftedAmbient.lean`, axiom-clean, in `scripts/AxiomCheck.lean`)

| theorem | content |
|---|---|
| `exp_le_renyi`, `chang_renyi` | weight `w ≥ 0`, `Σw = 1`, `‖Σ w γ‖ ≥ δ ≥ 0` on dissociated `Λ` ⇒ `δ²|Λ| ≤ 2 log(N Σw²)` |
| `chang_minentropy` | same with `w ≤ M` and `2 log(NM)` |
| `fhat_shift_sub`, `sum_shift_parseval` | `Σ_ψ ‖ψ(t)−1‖²‖f̂‖² = N Σₓ ‖f(x−t) − f(x)‖²` |
| `norm_sub_one_sq`, `re_sum_eq` | `‖z−1‖² = 2 − 2Re z` on the circle; `Re Σ_T ψ = |T| − ½Σ_T‖ψ−1‖²` |
| `sum_filter_lt_half_le` | Markov: `Σ_{r<1/2} π ≤ 2Σ π(1−r)` |
| `sum_mul_le_split` | level split `Σ ab ≤ Σ_{b≥t} a + tΣa` |
| `cumulative_cost_le`, `measured_iteration_cost_le` | `Σ_{j<n}(c + jb) ≤ nc + n²b/2`; with `ασⁿ ≤ 1`, total `≤ Sc + S²b/2` |

*Lean vs paper.*
* **Lean:** every inequality in the table.
* **Paper:**
  * the assembly of Theorem 59.4 (definition of `dim_η`, choice of `Γ`);
  * the volume count of 59.5;
  * the gain bound of 59.7 (two applications of the split, plus Chang on level sets);
  * the Riesz-window computation of 59.8;
  * the Behrend baseline remark of 59.3.
* **Numerics:** e52.
* **Literature (record only):** 59.9–59.10.

### 59.13 Status and exact remaining gap

**Verdict.** A non-Bohr ambient makes the *step* cheap for every `A` (`O(ℒ²)`, Lean §51), but it
does not by itself remove the `log log`. Continuing needs a two-scale count. Its companion
(almost-periods of the ambient) costs at least the ambient's spectral dimension in every ambient
(Theorem 59.4, Lean core). For spread ambients it costs `(d/2)log d` relative per step (§16 +
paper), which reproduces `ℒ⁶ log ℒ`. Full capture of (BH″) carriers costs `≥ δ²ℒ⁴/2` in every
ambient. Partial capture is not excluded.

**Exact remaining gap for Path 9.** Any one of the following would suffice:
* **(MA1) forgetting:** a measured iteration in which `E_{i+1}` is spread in only `O(births)` new
  directions, so that `dim_η(E_{i+1}) − dim_η(E_i)` does not include the old ones. Equivalently,
  the companion's charge per accumulated direction is `O(1)`, `b = O(ℒ⁴)` in
  `measured_iteration_cost_le`.
* **(MA2) one-scale count:** a bound on the number of linear-term increments (59.3, angle 11) that
  does not depend on the ambient's dimension.
* **(MA3) non-translational almost-periodicity:** a counting lemma using a companion that is not a
  set of translates, which escapes the hypothesis of `overlap_le_of_shift`.

For the Bohr route, (BH″) of §58.9 stands unchanged. 59.7 shows only that Chang-type information
bounds do not exclude a cheap partial window for it.

*Plain language.* We tried making the next "room" of the argument the region we actually measured,
instead of a tidy Bohr set. Moving into such a room is cheap and always gives a density boost. To
keep going, though, you need to be able to shift around inside the room and stay inside it.
Measured rooms for 3AP-poor sets turn out to have essentially no such shifts. Even for nice rooms,
the shifts cost at least the room's dimension (proved in Lean). In spread-out rooms they cost the
same `d log d` that produces the `log log`. So the `log log` is not an artefact of using Bohr sets.
It would go away only if the rooms could forget old directions, if the count could be done at one
scale, or if a different kind of almost-periodicity were available.

## 60. Path 10: exponent trade-off, and the end of the ten-path campaign (2026-12-03)

This section develops Path 10 of `docs/PATHS_FORWARD.md` and closes the ten-path campaign
(§§51–60). Claims are marked **(Lean)**, **(paper)**, **(conditional)** or **(literature,
record only)**. Nothing here is claimed as new. The corollary in 60.2 is immediate from
Raghavan's Theorem 1.4, which itself states `exp(−log(N)^{1/6−o(1)})`.

**Short answer.**
* **The best `log log`-free exponent from what is known is every `θ < 1/6`.** It follows at once
  from the Raghavan-shape bound, and it is now in Lean as `kelley_meka_explicit_lt_sixth`:
  `r₃(N) ≤ 12N exp(−(1−6θ)^{1/6}(log N)^θ/24000)` for `N ≥ 16`.
* **So "above `5/41`, toward `1/7`" is already done unconditionally.** The repo also had a
  direct `log log`-free `1/7` (`kelley_meka_explicit_7`). `5/41 ≈ 0.122 < 1/7 ≈ 0.143 < 1/6`.
* **The only `log log`-free exponent not covered is `1/6` itself.** Our pieces from §§51–59
  matter only there, or for a better gauge `exp(−c(log N)^{1/6}(log log N)^{−β})` with `β < 1/6`.
* **At `1/6` everything is conditional.** In Lean the condition is `LogLogFreePaidStep`. On paper
  it reduces to the named items of 60.4, with (BH″) the one open piece of mathematics on the
  spectral route.

### 60.1 The exponent table

| bound | `log log`? | literature | Lean in this repo |
|---|---|---|---|
| Kelley–Meka `1/12` | no | arXiv:2302.05537 | `kelley_meka_explicit_12` |
| Bloom–Sisask `1/9` | no | arXiv:2309.02353 | `kelley_meka_explicit_9` |
| Bloom–Sisask `5/41` (remark, "with more work") | no | arXiv:2309.02353 | not formalised |
| iterated sifting, no radius control, `1/7` | no | via Raghavan's iterated sifting | `kelley_meka_explicit_7` (`Roth7.lean`) |
| every `θ < 1/6` | no | corollary of Raghavan Thm 1.4 | **new** `kelley_meka_explicit_lt_sixth` |
| Raghavan `(log N/log log N)^{1/6}` | yes | arXiv:2603.27045 Thm 1.4 | `kelley_meka_explicit_6` |
| `1/6` | no | open | conditional: `rothNumberNat_le_of_logLogFreeStep`, `rothNumberNat_le_of_logLogFreePaidStep` |

Raghavan's abstract shows `log log(N)^{−1}`, while Theorem 1.4 displays `log log(N)^{−1/6}`. The
repo's bound has the Theorem 1.4 shape.

### 60.2 Lean (`KelleyMeka/ExponentTradeoff.lean`, axiom-clean, in `scripts/AxiomCheck.lean`)

| theorem | content |
|---|---|
| `rpow_le_div_log_rpow` | `x > 1`, `θ < 1/6` ⇒ `(1−6θ)^{1/6} x^θ ≤ (x/log x)^{1/6}` (from `log x ≤ x^s/s`, `s = 1−6θ`) |
| `rothNumberNat_le_of_lt_sixth`, Main `kelley_meka_explicit_lt_sixth` | `r₃(N) ≤ 12N exp(−(1−6θ)^{1/6}(log N)^θ/24000)` for `N ≥ 16` |
| `volume_exp_le_of_partial_saving` | Raghavan radius `ρ ≥ e^{−Cℓlog(ℓ+1)}` and rank `d(1+log(ℓ+1))^γ ≤ Mℓ⁵` ⇒ `(4/ρ)^{2d} ≤ exp(2M(log 4 + C)ℓ⁶(1+log(ℓ+1))^{1−γ})` |

The constant degrades like `(1−6θ)^{1/6}` as `θ → 1/6`, so the exponent `1/6` itself is not
reached. That is the precise sense in which only `1/6` remains.

### 60.3 Exact accounting

The iteration bound (`LogLog.lean`) is
`log|G| ≲ (steps K ≍ u)·(rank D = KM)·log(1/λ)`, with `u = ℒ`. Each row below is read off a Lean
statement.

| births `M` | `log(1/λ)` per step | `log|G|` | exponent | Lean |
|---|---|---|---|---|
| `u⁸` | `u²` | `u¹²` | `1/12` | `km_card_lt_exp_12` |
| `u⁶` | `u` | `u⁹` | `1/9` | `km_card_lt_exp_9` |
| `u⁴` | `u` | `u⁷` | `1/7` | `km_card_lt_exp_7` |
| `u⁴` | `log u` | `u⁶ log u` | `1/6` with `log log` | `km_card_lt_exp_6` |
| `u^a` | `O(1)` (paid) | `u^{a+2}` | `1/(a+2)`, no `log log` | `km_card_lt_exp_of_paid_supply` (conditional) |
| `u⁴/(1+log)` on small steps | `log u` | `u⁶` | `1/6`, no `log log` | `volume_exp_le_of_mixed_births` (volume only) |
| `u⁴/(1+log)^γ` | `log u` | `u⁶(log u)^{1−γ}` | gauge `β = (1−γ)/6` | **new** `volume_exp_le_of_partial_saving` (volume only) |

The last two rows bound the volume only. The `r₃` inversion would follow the pattern of
`rpow_div_log_le_of_lt` in `Roth6.lean`, which is the `γ = 0` case. A general `γ` is missing (item
F7 below).

**(paper)** With `log N ≍ T⁶(log T)^{1−γ}` one gets
`T ≍ (log N)^{1/6}(log log N)^{−(1−γ)/6}`. So any partial births saving `γ > 0` on the small-gain
steps would already improve on Raghavan's gauge.

### 60.4 Do §§51–59 push a `log log`-free exponent to `1/6`? (conditional)

Not unconditionally. The paid cases established so far are:

| case | status | where |
|---|---|---|
| big jumps `σ ≥ ℒ^{c′}` pay item 7, `≤ ℒ/(c′ log ℒ)` of them | Lean (accounting) + paper (moment ladder) | §55 |
| box case: increment on a translate of a low-cost window, no CS | Lean skeleton + paper `O(d)` cost (conditions 1–2) | §51 |
| product combs: `O(ℒ³)` harmonics | Lean (`exists_comb_births`) + paper | §52 |
| (AP1) periodic dust | paper (group model) | §54 |
| (AP2a), half-ladders | conditional on a Theorem Q quotient / (Q_s) | §54, §56 |
| low-dimensional (BH′) carriers: spectral-window big jump | Lean core + paper | §58 |
| raised Chang level: paid sub-cases fit `ℒ⁴/(1+log)` births | Lean arithmetic | §58 |
| measured step: `O(ℒ²)` for every `A` | Lean (§51) | §59 |

**Conditional statement (paper).** In the group model, `log log`-free `1/6` follows, via
`rothNumberNat_le_of_logLogFreePaidStep` or via the mixed-births volume bound, from:
* **(BH″)** (open mathematics, §58.9);
* the **relative (TG-d) versions** of the spectral window (58.6) and of (Q_s);
* the **deficit transfer** of §54 (paper, group model) in relative form;
* conditions 1–2 of the §51 box case;
* the `FormCoordQ` fields (F1) slack ladder and (F2) short-relation branch (§53), where Theorem Q
  is used.

R16 (the Croot–Sisask doubling shrink `1/poly(d)`, condition (3)) is what each paid case
bypasses. It is not a separate item once every step is paid.

On the measured-ambient route (§59), any one of (MA1)–(MA3) replaces the Bohr-specific items.

For a better gauge (`β < 1/6`) the same items are needed only for a `γ`-fraction of the saving
(`volume_exp_le_of_partial_saving`). None of them is proved, so no gauge improvement is claimed.

### 60.5 End-to-end formalisation map

**What exists (Lean, axiom-clean):**
* the unconditional chain to `1/12`, `1/9`, `1/7`, `1/6`·`log log`, and every `θ < 1/6`;
* the conditional wrappers `LogLogFreeStep` / `rothNumberNat_le_of_logLogFreeStep` (constant
  radius ratio) and `LogLogFreePaidStep` / `rothNumberNat_le_of_logLogFreePaidStep` (paid shrink,
  any births exponent `a` via `km_card_lt_exp_of_paid_supply`);
* the volume levers (`RaghavanVolume.lean`, `BirthBudget.lean`, `ExponentTradeoff.lean`);
* the per-case skeletons (`SuperlevelBox`, `HarmonicComb`, `DustNeutral`, `BigJumpLadder`,
  `DoublingLadder`, `WeakPairs`, `BirthBudget`, `SiftedAmbient`).

**Missing pieces for `log log`-free `1/6` end-to-end:**

| # | piece | kind |
|---|---|---|
| F1 | (BH″): weak carriers of `{0,±1}`-dimension `> ℒ⁴` give a paid step, or are excluded | open mathematics |
| F2 | each paid case as a `KmStepSupplyPaid` instance on sharp Bohr sets: `Γ'`, `ρ'`, regularity `IsRegularRadius Γ' ρ' …`, 3AP-free `A' ⊆ bohr Γ' ρ'`, gain `≥ 1 + 1/2000` | Lean engineering, given the paper cases |
| F3 | theta/Gaussian windows (§51 box case, §52 combs) to sharp Bohr sets, or a theta-Bohr version of `km_group_bound_of_paid_supply` | Lean engineering + some paper |
| F4 | the §51 dichotomy (box vs dust, paid curve) as one Lean case split | Lean |
| F5 | deficit transfer (§54) and its relative form | paper → Lean |
| F6 | relative (TG-d) spectral window and (Q_s) / Theorem Q fields (F1)–(F2) of §53 | paper + Lean |
| F7 | `r₃` wrappers for the rank lever (`ℒ⁴/(1+log)` births with Raghavan's radius) and for general `γ` (inversion of `T⁶(log T)^{1−γ}`) | Lean engineering |

F2–F7 are formalisation or paper-to-Lean work once F1 is settled. F1 is the open mathematics.

### 60.6 Prior-art check (literature, record only)

* Raghavan, arXiv:2603.27045, Theorem 1.4: `exp(−log(N)^{1/6−o(1)})`. So `log log`-free
  `θ < 1/6` is an immediate corollary, not new.
* Bloom–Sisask, arXiv:2309.02353: `1/9`, with the `5/41` remark.
* Lean formalisations found (search not exhaustive):
  * plby/lean-proofs (`1/12`);
  * LeanAPAP (targets `1/9`);
  * a Prove2Me entry for the Kelley–Meka `1/12` statement (Zexuan Liu, Sep 2026), marked "Proved"
    but displaying a `sorry` statement. Not checked further.
* No Lean formalisation of a `log log`-free `1/6`, or of Raghavan's bound, was found outside this
  repo. A placeholder file in jaredwilder/erdos411 states a "strengthened Raghavan" bound with a
  non-proof.

### 60.7 Where we stand after all ten paths

| path | outcome | remaining |
|---|---|---|
| 1 superlevel-shape split (§51) | box case: increment by averaging, no CS (Lean skeleton + paper) | dust case |
| 2 harmonic combs (§52) | product combs cost `O(ℒ³)` harmonics (Lean) | dependent directions, (Q_s) |
| 3 plumbing (§53) | `E_J`, (B0)→(REG_ν), `FormCoordQ` ratio/size (Lean) | (F1), (F2), theta-ambient bias |
| 4 aperiodic dust (§54) | high-pass carries the deficit; (AP1) periodic (paper) | (AP2b) |
| 5 big jumps (§55) | `σ ≥ ℒ^{c′}` paid (Lean); moment ladder (paper) | (BH) |
| 6 doubling ladders (§56) | edges not chains; half-ladders paid (conditional) | (BH′) |
| 7 sandbox (§57) | TG-0/TG-d; several carrier classes excluded (Lean) | intermediate-complexity carriers |
| 8 births (§58) | mixed budget (Lean); low-dimensional carriers paid | **(BH″)** |
| 9 measured ambients (§59) | cheap step; companion cost `≥ dim/8` in any ambient (Lean core) | **(MA1)–(MA3)** |
| 10 exponent trade-off (§60) | every `θ < 1/6` without `log log` (Lean) | `1/6` itself = F1 + F2–F7 |

**The refined remaining gap.**
* **R16** is the root (§44, §47). On the spectral group-model route it is now localised to
  **(BH″)** plus the relative versions (F6). On the measured-ambient route it is (MA1), (MA2) or
  (MA3).
* Everything else on the route to a `log log`-free `1/6` is either paper already (F5, the box-case
  conditions) or Lean engineering (F2–F4, F7).

**Recommended next three rounds.**
1. **(BH″) construct-or-exclude** in TG-0 with `dim > ℒ⁴`. 59.7 left room for a cheap partial
   window, and 59.8 needs a dissociated subset of mass `≥ ε`. So decide whether (BH″) carriers must
   contain one, prove it, or build a counterexample with controlled height.
2. **Formal plumbing F2 + F4** for the cases already on paper (big jumps via the moment ladder, the
   box case). Then Lean states "`LogLogFreePaidStep` ⇐ (BH″) ∧ F5 ∧ F6" as one implication, and
   the conditional chain becomes a single named `Prop`.
3. **(MA1) forgetting**: track `dim_η(E_i)` over two or three measured steps (e52-style numerics
   plus Theorem 59.4). Test whether a hybrid (Bohr for old directions at constant shrink, measured
   for new ones) avoids the per-step recharge.

*Plain language.* The ten-path campaign ends with the problem pinned down much more tightly than
it started. Any exponent below `1/6` is already reachable without the `log log`, and this is now
checked by Lean. Only the exact exponent `1/6` is hard. Everything that makes it hard has been
traced to one kind of configuration: weak frequency patterns spread over more than `ℒ⁴`
directions with no small concentrated piece. Equivalently, on the other route, ambients that cannot
forget their old directions. The other missing pieces are bookkeeping and translation into Lean.
We have neither an example of the bad configuration nor a proof that it can't occur.

## 61. Round 1: settling (BH″) (2026-12-04)

Target: the exact gap (BH″) of §58.9 / F1 of §60.5. Setting is §54/§58 (TG-0, `G = ℤ/N`, `N`
odd, `ĥ = |μ̂_A|²`, `a = |μ̂_A|`, `ĥ_f ≤ ĥ`, weak-weak pairs carry
`W = Σ_{weak-weak} ĥ_f(γ)a(2γ) ≥ 0.082` at level `u₀′ = 2ℒ^{-3}(1+log(ℒ+1))`,
`D₁ = ℒ⁴/(1+log(ℒ+1))`). Claims are marked **(Lean)**, **(paper)**, **(literature)**,
**(numerics, scratch only)**.

**Verdict.** (BH″) is neither excluded nor realised, but it is **sharply reduced**. Bloom's
weighted large-spectrum theorem, run greedily, excludes every weak-weak configuration whose deficit
sits at `ĥ(γ) ≥ t₀ := (2¹⁵ℒ_B/D₁)² ≈ 2³⁰(1+log(ℒ+1))²ℒ⁻⁶`. Only the **very weak** regime
(BH‴) below is left. Its carrier must have `ĥ`-mass `≳ ℒ³/log ℒ` (the (BH″) carrier only needed
`≍ ℒ^{3/2}/√log ℒ`), sitting entirely at `|μ̂| < 2¹⁵ℒ_B/D₁`.

### 61.1 Literature input: Bloom's Theorem 4.1 (literature, verified from the text)

T. F. Bloom, *A quantitative improvement for Roth's theorem on arithmetic progressions*,
J. LMS 93 (2016), arXiv:1405.5800, **Theorem 4.1** (with `B = G`, so `Δ_ε(B) = {0}`):

> Let `f : G → ℂ`, `α = ‖f‖₁/(‖f‖_∞|G|)`, and `ω ≥ 0` supported on
> `Δ_η(f) = {γ : |f̂(γ)| ≥ η‖f‖₁}`. Then some `Δ′ ⊆ Δ_η(f)` has `Σ_{Δ′}ω ≥ 2⁻¹²η‖ω‖₁` and is
> `2¹⁴ℒ_B(α)η⁻¹`-covered, i.e. `Δ′ ⊆ ⟨Λ⟩ = {Σ ε_λλ : ε_λ ∈ {0,±1}}` with
> `|Λ| ≤ 2¹⁴ℒ_B(α)/η`. Here `ℒ_B(δ) = 2 + ⌈log(1/δ)⌉`.

Theorem 1.6 there is the special case `ω = 1_{Δ_η}`. The point for us is that the weight is
**arbitrary**, so we may take `ω = ĥ·1_R` for any `R ⊆ {ĥ ≥ t}∖{0}` (`η = √t`, `f = 1_A`).
Replacing `Δ′` by `Δ′ ∩ R` keeps the mass, and `⟨Λ⟩`-covering passes to subsets. Bloom's own
§5 applies this theorem dyadically. So the use below is standard, not new.

### 61.2 The no-window hypothesis

**(NW_κ).** Every `S ⊆ Ĝ∖{0}` with `dim_±(S) ≤ D₁` has `Σ_S ĥ < κ`.

If (NW_κ) fails, Lemma 58.6 (which holds for **any** `P ⊆ Ĝ∖{0}`, not just the carrier) gives a
step of gain `≥ 1 + κ/2` with `≤ D₁` births. That is a Path 8 small step. The constant `ε/4` of
58.6(2) becomes `κ/2`, which multiplies the number of small steps by a constant factor only.
The second and third (BH″) conditions are both implied by (NW_κ) once `κ ≤ ε/2`. So we argue
under (NW_κ) with an absolute constant `κ`, fixed in 61.4.

### 61.3 Level-mass bound (Lean core + literature)

Let `m(t) = Σ_{γ≠0, ĥ(γ) ≥ t} ĥ(γ)`.

**Proposition 61.3.** Under (NW_κ), for every `t ≥ t₀ = (2¹⁵ℒ_B/D₁)²`:
`m(t) < max(2κ, K′/t)` with `K′ = 2²⁸κℒ_B/D₁ = 2²⁸κu′`, `u′ := ℒ_B/D₁ ≈ ℒ⁻³(1+log(ℒ+1))`.

*Proof.*
* Take `S = {ĥ ≥ t}∖{0}` and weight `w = ĥ`. Theorem 4.1 is the oracle `hext`, with
  `c = 2⁻¹²√t` and `d₀ = 2¹⁴ℒ_B/√t`. `dim_±` is subadditive (`⟨Λ₁⟩ ∪ ⟨Λ₂⟩ ⊆ ⟨Λ₁∪Λ₂⟩`).
* `t ≥ t₀` is exactly `2d₀ ≤ D₁`.
* **(Lean `greedy_cover`)** `k` rounds leave mass `≤ (1−c)ᵏm` at dimension `≤ kd₀`.
* **(Lean `exists_window`)** If `m ≥ 2κ` and `cmk ≥ 2κ`, some piece of dimension `≤ kd₀` has
  mass `≥ κ`. The proof uses `(1−c)ᵏ(1+ck) ≤ 1`.
* **(Lean `mass_lt_of_no_window`)** With `k = ⌈2κ/(cm)⌉`, (NW_κ) forces `m < 2κ` or
  `mcD₁ < 4κd₀`.
* **(Lean `bloom_constant`)** With Bloom's `c`, `d₀`, the bound `4κd₀/(cD₁)` equals
  `2²⁸κℒ_B/(tD₁)`. ∎

Bloom's theorem is a hypothesis of the Lean lemmas, not formalised.

### 61.4 The deficit above `t₀` is small (paper; constant checked numerically)

Write the weak-weak deficit as `W ≤ Σ_{γ∈C} ĥ(γ)a(2γ)` over the weak-weak class `C` (using
`ĥ_f ≤ ĥ`). Split `C` by the level of `γ`.

1. **`ĥ(γ) ≥ t₀`, `ĥ(2γ) ≥ t₀`.** Use dyadic layers `I_j = {ĥ ∈ [2^{-j-1}, 2^{-j})}`, with
   masses `ℓ_j ≤ L_j := max(2κ, 2K′2^j)` by 61.3.
   * For `γ ∈ I_j`, `2γ ∈ I_k`, **(Lean `pair_sum_le`)** plus injectivity of `γ ↦ 2γ` gives
     `S_{jk} ≤ 2^{-j/2}√(L_jL_k)`.
   * **(Lean `pair_sum_le_of_le`)** gives `S_{jk} ≤ 2^{-k/2}L_j`.
   * Taking the minimum, in the `K′` regime `Σ_k S_{jk} ≤ 2K′·5.84·2^{j/2}`. Summing to the last
     layer above `t₀` gives `≤ 28.3K′/√t₀ = 28.3·2¹³κ`. The `2κ` regime adds `≤ 40κ`.
   * Exact summation over all layers, with `L_j = 2κ + 2K′2^{j+1}` and `u′` from `10⁻⁵` to
     `10⁻²⁰` (scratch `r1_constant.py`), gives `≤ 1.66·10⁵κ`.
2. **`ĥ(γ) ≥ t₀ > ĥ(2γ)`.** `pair_sum_le_of_le` with `s = √t₀` gives
   `≤ √t₀·m(t₀) ≤ max(2κ√t₀, K′/√t₀) ≤ 2¹³κ`.

So pairs with `ĥ(γ) ≥ t₀` carry `≤ 1.8·10⁵κ` in total. **Fix `κ = 2·10⁻⁷`**, which makes this
`≤ 0.036 < 0.041`.

### 61.5 What is left: (BH‴) (paper)

**Theorem 61.5.** Suppose (NW_κ) holds with `κ = 2·10⁻⁷` (otherwise there is a paid small step).
Then the very-weak carrier `P₃ = {γ ∈ C : ĥ(γ) < t₀}` satisfies:
* (i) `Σ_{P₃} ĥ_f(γ)a(2γ) ≥ 0.041`;
* (ii) `M₃ := Σ_{P₃}ĥ ≥ 6·10⁻⁷/u′ = 6·10⁻⁷ℒ⁴/(ℒ_B(1+log(ℒ+1))) ≈ 6·10⁻⁷ℒ³/(1+log(ℒ+1))`;
* (iii) every subset of dimension `≤ D₁` has mass `< κ`.

*Proof of (ii).* Split (i) by the level of `2γ`.
* `ĥ(2γ) < t₀` contributes `≤ √t₀M₃`.
* `ĥ(2γ) ≥ t₀` contributes `≤ √t₀√M₃√m(t₀) ≤ √(M₃·max(2κt₀, K′))` (Lean `pair_sum_le`, `s = √t₀`).
* Hence `M₃ ≥ min(0.0205/√t₀, 0.041²/(4K′))`. With `√t₀ = 2¹⁵u′` this is `≥ 6.2·10⁻⁷/u′`. ∎

**(BH‴), the exact remaining gap.** A weak-weak configuration in which deficit `≥ 0.041` is
carried by `γ` with `|μ̂_A(γ)| < 2¹⁵ℒ_B/D₁`, on `ĥ`-mass `≳ ℒ³/log ℒ`, with no `D₁`-dimensional
piece of mass `κ`. Compared with (BH″):
* the level drops from `ĥ ≲ ℒ⁻³log ℒ` to `ĥ ≲ ℒ⁻⁶log²ℒ`;
* the required mass rises from `ℒ^{3/2}` to `ℒ³` (up to logs);
* Chang allows such sets to span up to `2ℒ/t₀ ≈ ℒ⁷` dimensions, so (BH‴) is not excluded by
  counting.

**Why the method stops at `t₀`.** One Bloom round at level `t` costs `2¹⁴ℒ_B/√t` dimensions. At
`t₀` this equals `D₁/2`, the whole small-step budget. Below `t₀` a single round is already over
budget. The big-jump budget (`dim ≤ ℒ⁴`, mass `2ℒ^{c′}`) moves the edge only by `log²ℒ`, and the
resulting pair bound `≍ 2¹⁴ℒ^{c′}` is not small. To go lower one needs a large-spectrum structure
theorem with dimension `≪ ℒ/η^{1−c}` per unit relative mass at `η ≈ ℒ⁻³`, which is beyond
Theorem 4.1. The natural lead is the additive non-smoothing / spectral-boosting machinery of
Bloom–Sisask (arXiv:2007.03528, §§8–11; literature, record only). It targets exactly the
"large spectrum, Bloom's lemma not enough" case, but its gains are of the form `η^{c}` with a tiny
`c` and are not quantified for this range.

### 61.6 The angles (ten-plus)

| # | angle | outcome |
|---|---|---|
| 1 | Bloom-style iterated Chang (weighted Thm 4.1, greedy) | **works**: 61.3–61.5, reduction to (BH‴) |
| 2 | Energy increment on the carrier (Shkredov / Bateman–Katz `E_{2m}`) | is the engine of Thm 4.1. `E_{2m}(Δ) ≥ αη^{2m}|Δ|^{2m}` is all a pure carrier yields, so nothing beyond angle 1 |
| 3 | Sanders' local Chang (math/0605520) / relative Chang | Thm 4.1 is already relative (`Δ_ε(B)`-covering for a Bohr set `B`), so 61.3 transfers to TG-d with the §54.8 control caveats. This is partial F6 evidence, paper only |
| 4 | Bogolyubov–Ruzsa on the large spectrum | needs small doubling of the spectrum, which a (BH‴) carrier need not have. With energy instead it collapses to angle 2 |
| 5 | Almost-periodicity relative to the carrier | the companion cost `≥ dim_η/8` (Thm 59.4) applies unchanged, so no gain at `dim > ℒ⁴` |
| 6 | Entropy / sifting decomposition | the dual of sifting is the random subset in the first case of Bloom's proof (`‖ω‖₂` large), already inside angle 1 |
| 7 | Slice-rank / polynomial-method analogue | no `ℤ/N` analogue. In `F₃ⁿ` Ellenberg–Gijswijt makes the question moot |
| 8 | Random-subspace / random-quotient restriction | `ℤ/N` (prime) has no subgroups. Random dilation + projection loses mass in proportion to dimension (§52 note). No gain |
| 9 | Arithmetic-regularity dichotomy | tower-type complexity, far over the `ℒ⁴` budget |
| 10 | Big-jump budget instead of `D₁` | moves `t₀` by `log²ℒ` only; the pair bound `≍ 2¹⁴ℒ^{c′}` is not small (61.5) |
| 11 | Mixed-level pairs (`ĥ(γ) ≥ t₀ > ĥ(2γ)`) | **works**: `≤ 2¹³κ` (61.4.2), so only `γ` itself needs to be very weak |
| 12 | Counterexample search, numerics (`scratch/r1_levels.py`, not committed) | greedy 3AP-free `A ⊆ ℤ/20011` (`α = 0.015`, deficit `0.78`) and greedy cap in `F₃⁸` (`α = 0.040`, deficit `0.90`): `≥ 80%` / `≥ 92%` of `Σ ĥ a(2γ)` sits at `ĥ < 0.01` / `< 0.025`, i.e. `ĥ ≈ α²…α`. At these sizes `ℒ⁻⁶ ≈ α²`, so the regimes collapse. Consistent with (BH‴) but no asymptotic information |
| 13 | Explicit constructions (Behrend, Riesz products) | Behrend-type sets have spectral dimension `≲ ℒ` (digits), so they are covered. The §57 products give deficit `≤ 8ℒ⁻²`. No candidate for (BH‴) |

### 61.7 Lean (`CapSet/LargeSpectrumGreedy.lean`, axiom-clean, in `scripts/AxiomCheck.lean`)

`greedy_cover`, `exists_window`, `mass_lt_of_no_window`, `bloom_constant`, `pair_sum_le`,
`pair_sum_le_of_le`. These are the finitary core of 61.3–61.5. The literature input (Bloom
Thm 4.1) is the explicit hypothesis `hext`. The dyadic summation constant of 61.4 is paper plus
numerics.

### 61.8 Status

* **Progress.** (BH″) is reduced to (BH‴), with the level squared and the carrier mass squared.
  The mixed pairs are excluded.
* **Remaining gap.** (BH‴) of 61.5, plus F6 (relative versions). The step constant `ε/4` becomes
  `κ/2 = 10⁻⁷` (paper: constant factor in the step count).
* **Round 2 (F2 + F4 plumbing) not started.** (BH″) is reduced, not settled. The single Lean
  implication "`LogLogFreePaidStep` ⇐ (BH‴) ∧ F5 ∧ F6" would also need `LogLogFreePaidStep`'s
  gain constant `1/2000` relaxed to an arbitrary absolute constant.

*Plain language.* The bad configuration is now much more specific. The leftover obstruction is
not just a weak frequency pattern spread over many directions. It must be extremely weak, about
the square of the previous threshold, and it has to carry about the square of the previous total
weight. Anything stronger is caught by a known 2016 structural theorem, applied repeatedly. We
still have neither an example of the very weak configuration nor a proof that it cannot occur.

## 62. Round 2: attacking (BH‴); arbitrary-gain paid steps in Lean (2026-12-04)

Setting and notation as in §61: `a = |μ̂_A|`, `ĥ = a²`, weak class `C`, `κ = 2·10⁻⁷`,
`t₀ = (2¹⁵ℒ_B/D₁)²`, `u′ = ℒ_B/D₁`, and (NW_κ) is the no-window hypothesis. Claims are marked
**(Lean)**, **(paper)**, **(literature)**.

**Verdict.**
1. **Lean.** The gain constant in the paid step is no longer hard-coded. `LogLogFreePaidStepGain q`
   is a paid step with gain `1 + 1/(2000q)` and `q` times the step budget, and it still gives
   `r₃(N) ≤ 12N exp(−log 2·(log N/B)^{1/6})` with `B = 5·10⁶⁰(1 + log(1/λ₀) + C₀)q⁶`. So the §61
   small step (`κ/2 = 10⁻⁷`, `q = 5000`) fits the Lean chain.
2. **(BH‴) sharpened, not closed.** Faint–strong pairs are now excluded too. What is left is a
   single number: the **faint `ℓ³` mass** `Σ_{0<ĥ<t₀}|μ̂|³ ≥ 0.044` (62.2).
3. **Bloom–Sisask does not apply at this scale** (62.1). Its increments have rank `≥ α^{-1/k}`,
   i.e. exponential in `ℒ`, and its `≲_α` notation hides unspecified `log(4/α)^C = ℒ^C` losses.
4. Round 3 (F2 + F4) is still deferred, since (BH‴) is not closed.

### 62.1 Bloom–Sisask, read from the text (literature; arXiv:2007.03528, current version)

* **Notation (§2).** "`X ≲_α Y` means `|X| ≤ C₁ log(4/α)^{C₂} Y`", with `C₁, C₂` unspecified.
  "Density increment of strength `[δ, d; C]`" means an increment of `≫ δ` (up to `C`) on a Bohr
  set of rank `+O(d)`.
* **Model sketch (§3).** At level `η` (`|1̂_A(γ)| ≥ ηα`, the same as our `|μ̂| ≥ η`), dyadic
  pigeonholing gives `|Δ_η∖{0}| ≳_α η⁻³`, and the hard case is `η ≈ α`. The dichotomy is: small
  increment `[K^{-O(1)}, K^{O(1)}]`, or large increment `[K, K⁻¹α⁻¹]`, with `K = α^{-c}`.
* **Proposition 8.1 (exact form).**
  * Alternatives (1)–(3): many progressions, or small increment `[1, α^{-1/k}; Õ_α(h log t)]`,
    or large increment `[α^{-1/k}, α^{-1+1/k}; Õ_α(h log t)]`.
  * Alternative (4), a non-smoothing large spectrum: a set `Δ` with
    `α^{-3+O(1/k)} ≪ |Δ| ≲_α α⁻³`, an additive framework of height `h` and tolerance `t`, and
    robust `(τ, k′)`-additive non-smoothing with `τ ≈ α^{2±O(1/k)}`.
* **Theorem 9.1 and Proposition 11.8** (the non-smoothing structure and spectral boosting) turn
  alternative (4) into an increment of the same `α`-power shape.
* **Lemma 7.10** (higher-energy lower bound):
  `E_{2m}(ω; Δ_{1/2}(B′)) ≫ η^{2m}α‖ω‖₁^{2m}` for `ω` supported on `Δ_η(f)`. This is the
  relative form of the inequality behind Bloom 2016, Theorem 4.1.

*Consequence.* Even the "small" increment costs rank `α^{-1/k} = e^{ℒ/k}`, far beyond our step
budget `D₁ = ℒ⁴/log ℒ`. The suppressed `ℒ^{C₂}` factors alone would exceed any `ℒ⁴` budget
unless `C₂ < 4` were made explicit. So the machinery that goes below Bloom's threshold does so at
Roth scale (rank `α^{-1+c}`), not at Kelley–Meka scale (rank `polylog(1/α)`). Using it as a
black box cannot close (BH‴). A quantitative KM-scale analogue of Theorem 9.1 would be a new
theorem; we have not found one in the literature.

### 62.2 Faint–strong pairs are cheap (Lean core + paper)

Round 1 bounded the pairs with `ĥ(γ) < t₀ ≤ ĥ(2γ)` only through Cauchy–Schwarz (61.5(ii)). Now:
* for such a pair, `ĥ(γ)a(2γ) ≤ t₀a(2γ) ≤ √t₀·ĥ(2γ)` (Lean `faint_strong_le`);
* `γ ↦ 2γ` is injective, so the sum is `≤ √t₀·m(t₀) < max(2κ√t₀, K′/√t₀) ≤ 2¹³κ = 0.0017`
  (Prop. 61.3).

Together with 61.4 (`≤ 0.036`), faint–faint pairs therefore carry
`≥ 0.082 − 0.036 − 0.0017 ≥ 0.044` of the weak-weak deficit.

**Theorem 62.2 (the faint `ℓ³` criterion).** Under (NW_κ), with
`F = {γ ≠ 0 : ĥ(γ) < t₀}`:
* **(Lean `faint_pair_sum_le`)**, from `a²b ≤ (2a³+b³)/3` and injectivity of doubling:
  `Σ_{γ∈F} |μ̂(γ)|³ ≥ Σ_{γ, 2γ ∈ F} a(γ)²a(2γ) ≥ 0.044`;
* the faint `ĥ`-mass is `≥ 0.044/√t₀ = 0.044/(2¹⁵u′) ≈ 1.3·10⁻⁶ℒ³/(1+log(ℒ+1))`. This doubles
  the constant of 61.5(ii), and the case split there is no longer needed.

**(BH‴), final form: the exact remaining gap.** There is a weak-weak configuration with
(NW_κ) and faint `ℓ³` mass `Σ_{0<ĥ<t₀}|μ̂_A|³ ≥ 0.044`, where `t₀ ≈ 2³⁰ℒ⁻⁶log²ℒ`, carried by
faint–faint pairs `(γ, 2γ)`. The low cut of §61 still applies: `γ` with `a(γ) ≤ α/100` carry
`≤ 0.01`, so the relevant levels are `ĥ ∈ [α²/10⁴, t₀)`, about `2ℒ` dyadic layers.

### 62.3 The angles

| # | angle | outcome |
|---|---|---|
| 1 | Bloom–Sisask non-smoothing (Prop 8.1 (4), Thm 9.1) | **scale mismatch** (62.1): rank `≥ α^{-1/k}`, hidden `ℒ^{C₂}` |
| 2 | Bloom–Sisask spectral boosting (Prop 11.8) | same: it converts `|Δ| ≈ α⁻³` structure into increments of `α`-power strength and rank |
| 3 | Higher energy `E_{2m}` (BS Lemma 7.10, Shkredov) on faint layers | the lower bound needs `ω` on a level set. Dyadic faint layers give exactly Bloom's `ℒ/η`, so nothing beyond §61 |
| 4 | Height upper bound on the faint energy | `E_{2k}(ĥ1_F) ≤ E_{2k}(ĥ) = ‖h‖_{2k}^{2k} ≤ ℒ^{2kc′}` (positivity), but the only lower bound, `‖ω‖₁^{2k}/|kF|`, is weak because `F` is huge. No contradiction |
| 5 | Multiscale Bloom, budget recycled via big jumps | below `t₀` the big-jump budget `ℒ⁴` works only down to `t₁ = 2³⁰ℒ⁻⁶` (a `log²ℒ` window), and the pair bound there is `≈ 4.6·10⁵ℒ^{c′}`, not small. Fails |
| 6 | Faint–strong pairs via the strong side | **works**: 62.2, `≤ 2¹³κ` |
| 7 | AM-GM / `ℓ³` reformulation | **works**: Theorem 62.2, a single scalar target |
| 8 | Kelley–Meka sifting on the faint carrier (`h_F = Σ_F ĥγ`) | the deficit is a correlation of `h_F` with the dilate of `μ_A`; increments on superlevel sets of `h_F` are measured ambients, so the Path 9 companion cost `≥ dim/8` applies. Circular |
| 9 | Chang-extremal niveau (Hamming-ball) sets as counterexamples | weight-`k` characters in dimension `n`: level `(ℒ/n)^k`, mass `ℒ^k/k!`. Their faint `ℓ³` mass is `ℒ^{3k/2}/(k!n^{k/2}) ≤ ℒ^{-k/2}/k!` for `n ≥ ℒ⁴`. **Excluded** |
| 10 | Behrend-type sets | the strong Bessel bump `|ξ| ≲ d/R` is low-dimensional (`≲ d log d`, `d ≲ ℒ`), so it is a paid window. Caveat: the digit continuum makes `dim_±` large (`≈ d log M`) while the Bohr rank stays `≤ d`, so `dim_±` overcounts rank-structured carriers (open, below) |
| 11 | Random sets / random sampling (Bateman–Katz) | random sets have no deficit. Sampling is the first case of Bloom's proof |
| 12 | Counterexample with controlled height | none found. A candidate must be 3AP-poor with faint `ℓ³ ≥ 0.044` at `ĥ < ℒ⁻⁶`, and all standard families fail (9–11) |
| 13 | Gain plumbing (Lean) | **done**: 62.4 |

**Open caveat (angle 10).** (NW_κ) is phrased with `dim_±`, which counts `{0,±1}`-generators.
Carriers of Bohr rank `≤ D₁` but large `dim_±` (digit continua) are not excluded by (NW_κ), but
they might be payable by a Bohr window of rank `r` at radius `1/X`. Its radius cost `log X` must
then be paid by the gain, `(α/α′)^{C₀}`. Whether such carriers can carry faint `ℓ³` mass is part
of (BH‴).

### 62.4 Lean (`KelleyMeka/LogLogPaidGain.lean`, `CapSet/FaintPairs.lean`, axiom-clean)

* `KmStepSupplyPaidGain g`: the paid step with gain `1+g`.
  * `kmStepSupplyPaid_iff_gain`: the old step is `g = 1/2000` (`Iff.rfl`).
  * `kmStepSupplyPaidGain_mono`: a larger gain implies any smaller one (the bridge).
  * `exists_gain_nat`: every `g > 0` dominates some `1/(2000q)`.
* `km_group_bound_of_paid_supply_gain`: the iteration for any gain `g` and step count `K` with
  `2^{ℓ+1} ≤ (1+g)^K`.
* `km_growth_gain`: `K = kmIt(q(ℓ+1)−1) = 2000q(ℓ+1)` works for `g = 1/(2000q)`.
* `km_card_lt_exp_of_group_bound` and `km_card_lt_exp_of_paid_supply_gain`: the gain version is
  reduced to the existing arithmetic at the padded level `ℓ′ = q(ℓ+1)−1`.
* `LogLogFreePaidStepGain q C₀ λ₀`, `rothNumberNat_le_of_logLogFreePaidStepGain`,
  `logLogFreePaidStepGain_one` (the old hypothesis is `q = 1`), and `kappa_half_gain_fits`
  (`q = 5000` covers `κ/2`).
* `sq_mul_le_cube`, `faint_pair_sum_le`, `faint_strong_le`.

`scripts/check_axioms.py`: 1071 theorems, no disallowed axioms. `lake build --wfail` is green.

### 62.5 Status

* **Progress.** The gain plumbing is in Lean, and (BH‴) is now a single scalar condition
  (faint `ℓ³` mass `≥ 0.044` below `t₀`, under (NW_κ)).
* **Remaining gap.**
  * Faint `ℓ³` (62.2), including the rank-versus-`dim_±` caveat.
  * F6 (relative versions).
* **Next.** A KM-scale structure theorem for faint spectra: dimension `≪ ℒ/η^{1−c}` per unit
  relative mass at `η ≈ ℒ⁻³`, with explicit `ℒ`-powers. Alternatively, a Bohr-rank (instead of
  `dim_±`) version of (NW) together with a radius-paid window.

*Plain language.* Two things moved. First, the Lean machinery no longer insists that each step
gains a fixed amount: any fixed gain, however small, now feeds into the same final bound. That is
what the round-1 steps need. Second, the leftover bad case is now one number: the total "cubed
size" of the very faint frequencies must be at least 0.044. The strongest known tool for
going past this, the Bloom–Sisask machinery, works at a much coarser scale than we need, so it
can't be used off the shelf. There is still no example and no proof.

## 63. Round 3: Bohr-rank windows with paid radius; testing faint `ℓ³` concentration (2026-12-04)

Notation as in §§61–62. `M = 10¹⁶u⁴` is the per-step rank budget of `LogLogFreePaidStepGain`, and
`q`, `C₀`, `λ₀` are its constants. Claims are marked **(Lean)**, **(paper)**, **(numerics,
scratch only)**.

**Verdict.**
1. The Bohr-rank restatement is done, and it gives a clean **dichotomy of windows**:
   * *short* windows (bounded `ℓ¹` length) are fully paid inside the Lean chain;
   * *long* windows (length `≈` rank, which is what Chang and Bloom produce) are paid only by a
     gain `≥ (8λ₀X)^{1/C₀}` or by the partial-saving volume gauge.
2. **Correction to §62.** The §61 small step is a long window: `dim_±` windows at radius
   `1/(8D₁)`. Its gain fits `LogLogFreePaidStepGain`, but its radius loss `8D₁ ≈ 8ℒ⁴` does not,
   since paying it would need `C₀ ≳ 10⁷ log ℒ`. It is payable only through the §58 mixed-births /
   §60 partial-saving gauge (Lean lever `volume_exp_le_of_partial_saving`), whose iteration
   wrapper is plumbing item F3. So "§61 step fits the Lean chain" (62 verdict 1) holds for the
   gain only.
3. **Concentration test: negative.** No available tool forces the faint `ℓ³` mass onto a short
   low-rank window. Dissociated pieces of the faint carrier carry `ℓ³ ≲ ℒ⁻²log ℒ` (Lean
   `chang_l3`), so the carrier needs `≳ ℒ²/log ℒ` dissociated parts, but this does not give a
   short window.
4. The Round-2 caveat about Behrend digits is resolved: Behrend carriers are low-dimensional at
   every relevant level (63.4).

### 63.1 Windows by Bohr rank and length (Lean + paper)

* A **window** `(Λ, X)` is `W = ⟨Λ⟩_X = {Σ n_λλ : n ∈ ℤ^Λ, ‖n‖₁ ≤ X}` with `|Λ| ≤ M`.
  * For `x ∈ B(Λ, 1/(8X))` and `γ ∈ W`, `Re γ(x) ≥ √2/2` (Lean `cos_l1_combo_ge`, the
    `ℓ¹` form of `cos_combo_ge`).
  * By positivity (58.6), `A` has density `≥ α(1 + m/2)` on a translate, with
    `m = Σ_{W∖0}ĥ`.
* **Payment (Lean `window_radius_paid`).** The radius ratio `1/(8X)` satisfies the paid-step
  inequality `ρ′ ≥ λ₀(α/α′)^{C₀}ρ` as soon as `8Xλ₀ ≤ (1 + m/2)^{C₀}`. The gain must also be
  `≥ 1 + 1/(2000q)`, i.e. `m ≥ 1/(1000q)`.
* **(NWB) (Bohr-rank no-window).** For every `Λ` with `|Λ| ≤ M` and every `X ≥ 1`,
  `Σ_{⟨Λ⟩_X∖0} ĥ < m*(X) := max(1/(1000q), 2((8λ₀X)^{1/C₀} − 1))`. If (NWB) fails, there is
  a paid step **inside** `LogLogFreePaidStepGain`, with no plumbing beyond F2.
* **Dichotomy.**
  * *Short* windows (`X ≤ X₀`, a constant): `m*` is a constant, so these are small steps.
  * *Long* windows (`X ≈ ℒ⁴`): `m* ≈ 2(8λ₀)^{1/C₀}ℒ^{4/C₀}`, so they need a growing gain.
  * The `{0,±1}`-span of `r` generators has length `r`. So (NW_κ) windows are long
    (`X = D₁`), and through this route they are paid only by the volume gauge (verdict 2).

### 63.2 Does faint `ℓ³` concentrate on a short low-rank window? (paper)

* **Short windows capture little faint mass.** `|⟨Λ⟩_X| ≤ (2|Λ|+1)^X`. On the faint set
  (`ĥ < t₀`), a short window captures `< (2M+1)^X t₀`.
  * For `X = 1` this is `≲ 10¹⁶ℒ⁴·2³⁰ℒ⁻⁶log²ℒ → 0`, so `X = 1` windows never pay.
  * For `X ≥ 2` there is room in principle (`(2M)²t₀ ≍ ℒ²log²ℒ`), but nothing forces it.
* **What the structure tools give.**
  * **Chang:** generators `≤ 2ℒ/t`, so at `t < t₀` there are `≳ ℒ⁷` of them, over the rank
    budget.
  * **Bloom (§61):** rank `2¹⁴ℒ/√t ≈ ℒ⁴`, but length `X = rank` and piece mass `≈ 2⁻¹²√t·m_t`,
    which is at most the layer's `ℓ³` mass, a constant. The payment needs mass
    `≳ ℒ^{4/C₀}`. **Fails.**
  * **`ℓ³`-Chang (Lean `chang_l3`).** A dissociated `Λ ⊆ F` has
    `Σ_Λ|μ̂|³ ≤ √t₀·2ℒ_B = 2¹⁶ℒ_Bu′ ≈ 2¹⁶(1+log(ℒ+1))ℒ⁻²`. So by Lean
    `mass_le_card_mul_parts`, any cover of `F` by dissociated sets has
    `≥ 0.044ℒ²/(2¹⁶(1+log(ℒ+1)))` parts. `F` is therefore far from dissociated, i.e. it has many
    additive relations. But "many relations" is again `dim_±` information, and it yields long
    windows only.
* **Conclusion.** Spectral size information (Parseval, Chang, Bloom, `ℓ³`-Chang) does not force
  short windows. Forcing them needs 3AP-poorness *at the faint level*, which is exactly (BH‴).

### 63.3 The angles

| # | angle | outcome |
|---|---|---|
| 1 | Bohr-rank (NWB) with radius paid by the gain | **done** (63.1): exact payment rule (Lean). Short windows are in-chain, long windows are not |
| 2 | Chang-type bound for `ℓ³` with explicit `ℒ`-powers | **done** (Lean `chang_l3`): dissociated faint pieces carry `≲ 2¹⁶ℒ⁻²log ℒ` of `ℓ³`, so `≳ ℒ²/log ℒ` parts are needed. Structure, but not a window |
| 3 | Dual `ℓ³` / third-moment Bohr argument | the faint–faint deficit is `Λ₃(f_F) = E_y (f_F∗f_F)(2y)\,\overline{f_F(y)}` for the faint projection `f_F`. `‖f_F∗f_F‖_∞ ≤ M_F` and `‖f_F‖₁ ≤ √M_F` only give `M_F^{3/2}`. No physical-side gain without `L^∞` control of `f_F` |
| 4 | 3AP count restricted to faint pairs | equals `Λ₃(f_F)` up to the cut terms. `|Λ₃(f_F)| ≤ ‖f̂_F‖_∞‖f_F‖₂²` is attained only if the `ℓ³` mass sits at the top faint level `≈ t₀`. Not forced |
| 5 | Restriction to random Bohr sets (rank `≤ M`, constant radius) | the relative spectrum is `ĥ` times Bohr multipliers `≤ 1`, so faint stays faint. No gain |
| 6 | Shkredov / Bateman–Katz higher energy on faint layers | `E_{2m}(Δ) ≥ αη^{2m}|Δ|^{2m}` (BS Lemma 7.10) with sampling gives subsets of relative size `≈ η` and dimension `ℒ^{O(1)}/η`, i.e. long windows again. Bloom's version is the sharp one we already use |
| 7 | Gaussian (theta) ambient, `ℓ²` length instead of `ℓ¹` | in a theta window a `{0,±1}`-combination of `r` generators needs width `≈ 1/√r`, not `1/r`. The radius loss is `√D₁ ≈ ℒ²`, still not constant. A constant-factor saving in the §58 gauge only (paper) |
| 8 | Big-gain capture of the whole faint carrier | gain `≈ M_F/2 ≳ 10⁻⁶ℒ³/log ℒ` would pay length up to `X ≈ λ₀⁻¹(M_F/2)^{C₀}`. But capturing `F` needs rank `≥` its dissociated cover number, and Chang allows `≈ ℒ⁷` generators at `t₀`, over `M`. Not forced below `M` |
| 9 | Behrend digits + faint carrier, explicit rank count | 63.4. Behrend is low rank / low `dim_±`. Products `B × R` have deficit `T(B)T(R)`-structured, so the faint part reduces to `R`'s own faint carrier with ranks adding. No counterexample |
| 10 | Numerics (scratch `r3/behrend.py`, Behrend `d = 5, 6, 8`, `N ≤ 1.7·10⁷`) | `Σ a²a(2γ)` is spread over the whole digit box (`|n_i| ≤ M`) at toy sizes. Consistent with 63.4, since at toy sizes every `q ≤ M` is a relevant major arc. `Σ|terms| ≈ 80–110` against deficit `≈ 1`, i.e. heavy cancellation. No asymptotic information |
| 11 | Cancellation instead of absolute values | the real deficit is `|Σ μ̂²μ̂(−2·)|`, not `Σ a²a(2·)`. Using phases could only shrink the faint contribution, but no phase-structure theorem is available. Recorded as a lever |
| 12 | F2 + F4 plumbing | deferred: (BH‴) is not closed |

### 63.4 Behrend carriers (paper, circle-method sketch; not a theorem here)

Take `A` = lattice sphere `{x ∈ [M]^d : |x|² = r}`, embedded in base `2M`, so `N = (2M)^d` and
`α ≈ e^{-cd}` (density loss `≈ M⁻²/d`), hence `d ≲ ℒ`. Its Fourier transform at digit frequency
`ξ ∈ (ℝ/ℤ)^d` is a theta-type sum.
* Near `ξ ≈ a/q`, the size is `≈ q^{-d/2}` times a Bessel factor decaying like
  `(|ξ − a/q|R)^{-(d−1)/2}`, with `R ≈ √(r)`.
* Levels `≥ α` therefore need `q ≤ e^{2ℒ/d} = O(1)` and `|ξ − a/q|R ≲ d·O(1)`.
* In generators `λ′_i = (2M/q)λ_i`, every such frequency has coefficients `|a_i| ≤ q` plus a
  `√d`-box offset. Over the `O(1)` relevant `q`:
  * Bohr rank `O(d) = O(ℒ)`;
  * `ℓ¹` length `O(d^{3/2})`;
  * `dim_± = O(d log d) = O(ℒ log ℒ) ≤ D₁`.

So Behrend-type carriers are **inside** (NW_κ) windows (long, but low-dimensional) at all relevant
levels. The Round-2 worry ("digit continuum, `dim_± ≈ d log M`") overcounted: the generators can
be rescaled by `2M/q`. Toy numerics cannot see this (63.3 #10).

### 63.5 Lean (`CapSet/BohrRankWindow.lean`, axiom-clean)

`cos_l1_combo_ge`, `window_radius_paid`, `chang_l3`, `mass_le_card_mul_parts`.
`check_axioms`: 1075 theorems, no disallowed axioms. `lake build --wfail` is green.

### 63.6 Status and exact remaining gap

* **Progress.**
  * The payment rule for Bohr windows is in Lean, splitting windows into short (in-chain) and
    long (gauge-paid).
  * `ℓ³`-Chang: the faint carrier needs `≳ ℒ²/log ℒ` dissociated parts.
  * Behrend is excluded (sketch).
  * The §62 overstatement is corrected.
* **Remaining gap (BH‴), unchanged in content.** Under (NW_κ), faint `ℓ³`
  `Σ_{0<ĥ<t₀}|μ̂|³ ≥ 0.044` on faint–faint pairs. The only thing that would close it via (NWB) is
  a theorem forcing faint `ℓ³` onto a short window (`X = O(1)`, rank `≤ M`), and spectral size
  information alone does not force this (63.2).
* **Plumbing debt, now explicit.** The small steps of §61 need F3 (the anisotropic-width /
  partial-saving iteration in Lean) in addition to `LogLogPaidGain`.

*Plain language.* We worked out exactly when a "zoom-in" step can pay for itself. A zoom built
from a few frequencies combined in short ways is fully paid by its density gain, and that is now
checked in Lean. The zooms that the known theorems actually produce are long combinations, and
those are only paid by a separate volume bookkeeping that is not yet wired into Lean. We also
checked that Behrend's classical construction is no threat. What remains is the same single
number as before: the very faint frequencies would need a total cubed size of at least 0.044.
Nothing we know forces them into the cheap, short form, and we found no example where they avoid
it.

## 64. Round 4: F3 volume ledger in Lean; phases of faint–faint pairs (2026-12-04)

Notation as in §§61–63: `u = ℓ + 1`, `α ≥ 2^{-ℓ}`, `t₀ = (2¹⁵ℒ_B/D₁)²`, faint means
`ĥ = |μ̂|² < t₀`. Claims are marked **(Lean)**, **(paper)**, **(numerics, scratch only)**.

**Verdict.**
1. **F3 is in Lean at the ledger level.** `KelleyMeka/Ledger.lean` iterates log-volume instead of
   one radius. Any mix of small steps (gain `1+g`, log-volume cost `c_s`) and big jumps (gain `B`,
   cost `c_b`) ends with `|G| < T·exp(c·log(1/α))` when `c_s ≤ c log(1+g)`, `c_b ≤ c log B`.
   `LedgerSupply K ⟹ r₃(N) ≤ 12N exp(-log 2·(log N/(K+4))^{1/6})` is one Lean implication.
   It has no `log log`.
2. **The Round-3 debt for long windows is paid inside the ledger** (Lean arithmetic,
   `window_cost_le`). A window of length `X ≤ K₃u⁴` costs `M log(16X) = O(u⁴ log u)` for its own
   `M` new frequencies. The old widths pay only their per-step shrink. With anisotropic widths
   the length no longer multiplies into the old `D ≈ u⁵` frequencies.
3. **(BH‴) is not closed.** Phase information gives an exact sign rule in `𝔽₃ⁿ` (64.2).
   It also shows that bounded-density "designed-phase" (Riesz-product) examples cannot carry
   faint deficit (64.3 #7). Neither forces the faint deficit onto a paid window. The gap is
   unchanged in content.

Prior art. Width vectors `ρ: Γ → [0,2]`, `ρ ∧ ρ′`, and an iteration that tracks
`|B_{i+1}| ≥ exp(−cost)|B_i|` are in Bloom 2016 §7 (statement read from the stored full
text, around Lemma 7.1). Both go back to Bourgain 1999. The ledger theorem is a formal
packaging of that standard bookkeeping. No novelty is claimed.

### 64.1 F3 in Lean (`KelleyMeka/Ledger.lean`, axiom-clean)

* `ledger_iteration`. State machine `(dens, vol, Good, Inv)`. Bad states have `vol < T`. A good
  state steps either to `dens′ ≥ (1+g)dens, vol ≤ e^{c_s}vol′` or to
  `dens′ ≥ B·dens, vol ≤ e^{c_b}vol′`. The potential `log(vol₀/vol) − c log(dens/dens₀)` never
  increases. Termination comes from `density_iteration` with gain `min(g, B−1)`. Conclusion:
  `vol₀ < T·exp(c log(1/α))`.
* `ledger_rate`. `c = max(c_s/log(1+g), c_b/log B)` pays both step types.
* `window_cost_le`. Cost of a long window: `D s + M log(16X) ≤ (K₁s + K₂(log(16K₃)+4))u⁵`.
* `LedgerSupply K` (def), `card_lt_of_ledgerSupply`
  (`2N+1 < exp((K+4)u⁶)`), `rothNumberNat_le_of_card_bound` (generic wrapper),
  `rothNumberNat_le_of_ledgerSupply`.

**What the ledger does not do.** `LedgerSupply` is abstract. It says a ledger *exists*, and
it is not yet instantiated with anisotropic Bohr sets. Instantiating it is the remaining F2/F3
engineering:
* Bohr sets `B_ρ(Γ)` with width vectors;
* the volume lemma `|B ∩ B(Λ, δ)| ≥ (δ/2)^{|Λ|}|B(1/2)|` (Tao–Vu ch. 4 type);
* regularity for width vectors (Bloom Lemma 7.1);
* the KM step inside such a set.

Because the hypothesis is abstract, `LedgerSupply` alone is close to restating the bound. Its
value lies in the costs it allows: rate `c ≤ Ku⁵` and mixed step types. The KM step must still
shrink the old widths by a **paid** factor `λ₀(α/α′)^{C₀}` (cost `D·C₀·log(gain)`, which
telescopes). An unpaid `poly(ℒ)` shrink per step costs `D log ℒ` per step, which is
`u⁶ log u` in total. That is the original `log log` source, and F1/(BH‴) is about it.
Iterating `volume_exp_le_of_partial_saving` as such is therefore not needed for long windows.
The partial-saving gauge remains the fallback for the KM step's own shrink.

### 64.2 Exact sign rule in `𝔽₃ⁿ` (paper, elementary)

For `γ ≠ 0` let `b_j = |A ∩ {γ·x = j}|/|A| − 1/3`, so `Σb_j = 0`. Then
`μ̂(γ) = b₀ + b₁ω + b₂ω²` and **`Re μ̂(γ)³ = (27/2)·b₀b₁b₂`** (checked symbolically,
`scratch/r4/phase.py`). In `𝔽₃ⁿ` we have `−2γ = γ`, so the 3AP count is `Σ_γ μ̂(γ)³`.
* A direction lowers the count iff `b₀b₁b₂ < 0`: exactly one light coset and two heavy ones.
* Directions with one heavy coset (the Meshulam increment) *raise* the count.
* For a cap set, `Σ_{γ≠0} Re μ̂(γ)³ = −1 + 1/(α²3ⁿ)`. So
  `(27/2)Σ_{F₋}|b₀b₁b₂| = 1 − 1/(α²3ⁿ) + (27/2)Σ_{F₊}b₀b₁b₂`.
* Magnitude-wise this is still the `ℓ³` criterion restricted to `F₋`, so there is no new size
  information.

### 64.3 Angles (≥ 10)

| # | Angle | Outcome |
|---|---|---|
| 1 | Sign-aware 3AP count (64.2) | Exact sign rule in `𝔽₃ⁿ`. Deficit directions are "one light coset"; no magnitude gain |
| 2 | Cauchy–Schwarz on `⟨μ̂², μ̂(2·)⟩_F` | `≤ (Σ_F|μ̂|⁴)^{1/2}(Σ|μ̂|²)^{1/2} ≤ √t₀/α`: useless (Parseval mass `1/α`) |
| 3 | Large sieve | In a finite group the dual large sieve is Parseval; the localized versions are Chang (already used) |
| 4 | Halász–Montgomery large values | `Σ_Γ|μ̂|² ≤ α⁻¹(1 + |Γ|·max off-diag)`: the TT* form of Chang/energy; nothing at faint levels |
| 5 | TT* / trilinear form | `S_F = ⟨μ−1, P_F(μ∗μ)(2·)⟩`: this is exactly the KM input, so circular for window structure |
| 6 | Symmetric carriers | If `A` is symmetric about `x₀`, phases are trivial and only `sign μ̂(2γ)` matters (anti-concentration on `2·`). No bound |
| 7 | Designed-phase counterexample (Riesz products on chains `γ, 2γ, 4γ…`, phases `θ_{j+1}=2θ_j+π`) | Each link gives deficit `≤ 2(a/2)³`, and density `≤ 1/α` forces `n ≲ ℓ/a` factors. Total `≲ ℓ t₀ ≈ 2³⁰ℒ⁻⁵log²ℒ ≪ 0.044`. **Bounded-density designed phases cannot carry faint deficit.** This matches the exact need `Σ_F|μ̂|² ≥ 0.044/√t₀` (§62): faint deficit is a sparse-set phenomenon |
| 8 | Bispectrum invariance | Only `2φ(γ) − φ(2γ)` is translation-invariant; no constraint beyond the identity `Σβ = −1 + …` |
| 9 | Dilation orbits `{2ʲγ}` | Along orbits, AM–GM gives `Σ r_j²r_{j+1} ≤ Σ r_j³`, the same `ℓ³` bound |
| 10 | Sign-restricted Bloom greedy | Bloom Thm 4.1 is about level sets of `|μ̂|`; restricting to `F₋` only lowers mass |
| 11 | Higher-order (U³) phases | The 3AP deficit is controlled by U²; quadratic phases are irrelevant here |
| 12 | Coherence numerics | Faint–faint coherence `−ΣRe β/Σ|β|`, with `t` = 0.1, is 0.14–0.15 for random-greedy sets in `ℤ/3⁹` and greedy caps in `𝔽₃⁷`, and 0.57 for the Szekeres set. Heavy cancellation; not asymptotically informative |

### 64.4 Status and exact remaining gap

* **Progress.**
  * F3 at ledger level in Lean (§64.1), with the end-to-end implication
    `LedgerSupply K ⇒` log-log-free `1/6`.
  * Long windows are paid in the ledger (`window_cost_le`).
  * There is an exact sign rule in `𝔽₃ⁿ`.
  * Designed-phase Riesz examples are ruled out as faint carriers.
* **Remaining gap.**
  1. **(BH‴)** (unchanged): under (NW_κ), faint–faint `Re Σ μ̂(γ)²μ̂(−2γ) ≤ −0.044` must be
     shown to give a paid window. Phases did not force this.
  2. **F2/F3 instantiation**: `LedgerSupply K` from anisotropic Bohr sets (width vectors, volume
     lemma, regularity, KM step with paid shrink).
  3. **F5, F6** as before.
* F2 + F4 plumbing is deferred, because (BH‴) did not close.

*Plain language.* We built the general accounting system in Lean. It lets the proof mix small
zoom-ins, big jumps, and the "long" zoom-ins that last round could not pay for. It shows that if
every step pays at a fixed exchange rate, the 1/6 bound follows with no `log log`. Long zoom-ins
now fit, because each new direction is given its own width and the old ones are not squeezed.
We also studied the signs of the faint frequencies. In one model we found an exact rule for
which directions help. We also showed that a natural kind of "engineered" example cannot hide
the deficit in faint frequencies. But we still cannot prove that the faint part always reduces
to a cheap zoom. That single question is still the gap.

## 65. Round 5: width-vector Bohr sets in Lean; one named hypothesis ⇒ bound; coset signs lifted to ℤ/N (2026-12-04)

Notation as in §§61–64: `u = ℓ + 1`, `α = 2^{-ℓ}`, `t₀ = (2¹⁵ℒ_B/D₁)²`, faint means
`|μ̂|² < t₀`. Claims are marked **(Lean)**, **(paper)**, **(numerics, scratch only)**.

**Verdict.**
1. **The ledger inputs are now in Lean, on width-vector Bohr sets** (`bohrW Γ ρ`, one width per
   frequency, which already existed in `Bohr/Weighted.lean`):
   * a covering lemma;
   * the volume lemma `∏_{χ∈Λ}(δ_χ/11)²·|B_Γ(ρ/2)| ≤ |B_Γ(ρ) ∩ B_Λ(δ)|`;
   * doubling `|B_Γ(2ρ)| ≤ 81^{|Γ|}|B_Γ(ρ)|`;
   * a shrinking cost `|B_Γ(ρ)| ≤ 81^{|Γ|k}|B_Γ(θρ)|` when `2^{-k} ≤ θ`;
   * a regular-scale lemma.
   The volume lemma has `(δ/11)^{2|Λ|}` in place of `(δ/2)^{|Λ|}`. That is the same shape with
   a different constant, and it only changes `K`.
2. **One Lean implication:**
   `WidthKMStep g C₀ λ₀ M₀ X₀ ⟹ LedgerRateSupply K ⟹ r₃(N) ≤ 12N exp(-log 2·(log N/(K+4))^{1/6})`
   with an explicit `K = widthK g C₀ λ₀ M₀ X₀`, and no `log log`. `WidthKMStep` is the single
   named hypothesis. Lean builds everything else: states, invariants, the rank budget, the volume
   accounting and the ledger.
3. **(BH‴) is not closed.** The F₃ sign rule is now in Lean (`CapSet/CosetSign.lean`). Its ℤ/N
   lift (65.3) turns (BH‴) into a precise positive-dependence statement, but that statement is
   not proved.

### 65.1 Lean

`Bohr/WidthVector.lean` (axiom-clean):
* `bohrW_mono`, `zero_mem_bohrW`, `bohrW_nonempty`;
* `card_le_mul_cells` (covering by cells);
* `card_bohrW_inter_ge` (volume lemma);
* `card_bohrW_two_mul_le` (doubling);
* `card_bohrW_le_pow`, `card_bohrW_le_of_shrink`;
* `exists_regular_scaleW` (regularity, pigeonhole form, same shape as `exists_regular_radius`).

The proofs reuse the grid argument of `card_univ_le_bohrW` and `exists_ratio_le`.

`KelleyMeka/WidthLedger.lean` (axiom-clean):
* `ledger_rate_iteration`. Steps of any gain `≥ 1+g` paying volume `(gain)^c` give
  `vol₀ < T·exp(c log(1/α))`. `LedgerRateSupply K` generalizes `LedgerSupply K`
  (`ledgerRateSupply_of_ledgerSupply`). `rothNumberNat_le_of_ledgerRateSupply`.
* `card_le_of_widthStep`. The step `B_Γ(ρ) → B_{Γ∪Λ}(θρ ∧ δ)` costs
  `≤ 81^{|Γ|k}·∏_Λ(11/δ)²` when `2^{-k} ≤ θ/2`. This combines the volume lemma and the shrink.
* `width_cost_le`, `widthRate`. With a paid shrink `θ ≥ λ₀(α/α′)^{C₀}`, the step's volume
  exponent is `≤ c·log(α′/α)`, where
  `c = (D log 81 (2 + log(1/λ₀)/log 2) + 2M log(11/δ_min))/log(1+g) + D log 81·C₀/log 2`.
* `WidthStepAt` (the named hypothesis in one group), `exists_widthLedger`,
  `card_lt_of_widthStepAt`. The states are `(Γ, ρ, A, x)` with `A ⊆ x + B_Γ(ρ)`, widths in
  `(0,1]`, and `A` 3AP-free. The invariant is `|Γ| ≤ M(1 + log(dens/α)/log(1+g))`, so the rank
  budget is *derived*, not assumed. The ledger starts at `B_∅ = G`.
* `WidthKMStep`, `widthK`, `widthRate_le` (`c ≤ K u⁵`), `ledgerRateSupply_of_widthKMStep`,
  `rothNumberNat_le_of_widthKMStep`.

`check_axioms`: 1109 theorems, no disallowed axioms. `lake build --wfail` is green.

**What `WidthKMStep` says, exactly.** Take any `3`-AP-free `A ⊆ x + B_Γ(ρ)` in `ℤ/(2N+1)` with
widths in `(0,1]`, relative density `≥ 2^{-ℓ}`, `|Γ| ≤ M₀u⁴(1 + u/log(1+g))` and
`|B_Γ(ρ)| ≥ e^{4u}`. For every such `A` there must exist:
* `≤ M₀u⁴` new frequencies `Λ`, disjoint from `Γ`, with widths in `[1/(X₀u⁴), 1]`;
* a common shrink `θ ∈ (0,1]` of the old widths;
* a `3`-AP-free `A′ ⊆ y + B_{Γ∪Λ}(θρ ∧ δ)` of density `α′ ≥ (1+g)α`;
* a **paid** shrink: `θ ≥ λ₀(α/α′)^{C₀}`.

The threshold `e^{4u}` is far above the trivial-AP threshold `≈ α^{-2}`, so the hypothesis is
never asked for a step where none can exist.

**What it bundles.** It is one hypothesis, but not *only* (BH‴) + F5 + F6. It also contains the
Kelley–Meka step itself, in width-vector form: almost-periodicity and sifting relative to a
width-vector Bohr set, and use of a regular scale. That step is standard on paper (Bloom 2016 §7
for width vectors) but not in this repository's Lean. The step *with a paid shrink* is not
known: the known KM step shrinks the old widths by `poly(ℒ)`, which is the `log log`. So
`WidthKMStep` = (KM step on width-vector Bohr sets, paper → Lean) + (paid shrink: (BH‴) excluded,
F5, F6). Splitting it further means formalizing the KM step itself, which is out of scope this
round.

### 65.2 Coset sign rule in Lean (`CapSet/CosetSign.lean`)

* `omega3_sum`, `omega3_cube`.
* `re_coset_cube`: `Re(b₀ + b₁ω + b₂ω²)³ = (27/2)b₀b₁b₂` when `Σb_j = 0`.
* `re_coset_cube_neg_iff`: the sign rule.

These are elementary, and no novelty is claimed.

### 65.3 Lifting the sign rule to ℤ/N via Bohr cosets (paper)

* **Exact per-direction form.** Let `ν_γ` be the pushforward of `μ` under `x ↦ γx/N ∈ ℝ/ℤ`.
  Then `μ̂(γ)²·conj μ̂(2γ) = ν̂_γ(1)²·conj ν̂_γ(2)`, and
  `Re = r₁²r₂ cos 2π(2φ₁ − φ₂)`. The term is negative iff the second harmonic of the marginal is
  anti-aligned with the square of the first, i.e. the marginal is **flat-topped**. Example: the
  indicator of an arc of length `L` has `sign ν̂(2) = sign sin 2πL`, which is negative for
  `L ∈ (1/2, 1)`. Such a set avoids an arc of length `< 1/2`. This is the ℤ/N analogue of "one
  light coset". The light arc is a rank-1 Bohr coset of constant width.
* **One direction is not a step.** A faint deficit direction has bias `r ≤ √t₀ ≈ 2¹⁵ℒ⁻³log ℒ`.
  The heavy arcs carry a density gain `1 + O(r)`, far below a constant `1 + g`.
* **Aggregation, and the precise missing statement.** Take `d` faint deficit directions with
  biases `r_i`, and the box `E = ⋂{γ_i x ∈ heavy arc_i}`. This box is a translate of a width-vector
  Bohr set of rank `d` with *constant* widths, so it is a **short** window and its cost in the
  ledger is `O(d)`. If the events were positively dependent,
  `(PD_d)  P_A(E)/P_G(E) ≥ c·∏(1 + c′r_i)`,
  then `d` directions with `Σ r_i ≥ g/c′` would give a constant gain. If they come from a
  dyadic level `r ≈ ρ`, that needs `d ≈ g/(c′ρ)`. This fits the budget `d ≤ M₀u⁴` only when
  `ρ ≳ g/(c′M₀u⁴)`, i.e. at levels `≳ ℒ⁻⁴`. Faint means `ρ < √t₀ ≈ 2¹⁵ℒ⁻³log ℒ`, so this is a
  window of about one power of `ℒ`. Faint `ℓ³` mass at levels `≪ ℒ⁻⁴` is **not** covered: it
  would need more directions than the rank budget allows. Nothing known rules that case out, and
  Parseval allows it.
  So **(BH‴) ⇐ (PD_d) + (LV)** (paper, conditional). Here (LV) says a fixed fraction of the
  faint–faint deficit sits at levels `|μ̂| ≳ ℒ⁻⁴`, and (PD_d) is for `d ≤ M₀u⁴` of those
  directions. (PD_d) is
  a statement about the joint `d`-dimensional marginal. That marginal is controlled by the
  coefficients of `μ` on the span of the `γ_i`, i.e. by the additive closure of the faint
  spectrum. Nothing known forces positive dependence. Sparse sets can have arbitrary joint
  marginals subject to the pairwise data.
* **Numerics (scratch only, `scratch/r5_pd.py`).** Greedy cap in `𝔽₃⁷`, 540 deficit directions.
  For random 8-tuples of the strongest deficit directions, the actual density gain on the box
  tracks the product prediction (for example 2.53 vs 2.52, 3.04 vs 2.88, 2.12 vs 2.64). These are
  strong directions in tiny dimension, so the test says nothing about the faint regime.

### 65.4 Status and exact remaining gap

* **Progress.**
  * Width-vector geometry is in Lean.
  * `WidthKMStep ⟹ LedgerRateSupply ⟹` log-log-free `1/6` is one Lean implication, with an
    explicit constant.
  * The F₃ sign rule is in Lean.
  * (BH‴) is reduced, on paper, to positive dependence (PD_d) plus the level condition (LV).
* **Remaining gap.**
  1. `WidthKMStep`, which bundles:
     * (a) the KM step on width-vector Bohr sets (standard on paper, not in Lean);
     * (b) the paid shrink, which needs (BH‴) excluded, plus F5 and F6.
  2. For (BH‴): (PD_d) and (LV), or any other route to a paid window. Deficit at levels
     `≪ ℒ⁻⁴` is a separate sub-case that (PD_d) does not reach.

*Plain language.* The bookkeeping half of the proof is now complete in Lean, using
"stretchable" zoom-ins where every direction has its own width. Lean checks the volume rules,
the step-by-step accounting and the final bound. It all hangs on one clearly stated assumption:
each zoom-in step exists and costs only a fixed fraction of its gain. That assumption contains
the known zoom-in machinery (on paper, not yet in Lean) plus the open part. On the open part, we
turned the 𝔽₃ⁿ sign rule into an exact rule for the integers. Directions that help are those
where the set's shadow on a circle is flat-topped. The rest would follow if those many weak
"flat-top" signals reinforced each other the way independent ones do. We cannot yet prove that
they do.

## 66. Round 6: `WidthKMStep` split in Lean; (PD_d) and (LV) attacked from 13 angles (2026-12-04)

**Headline.**
* `WidthKMStep` is now split in Lean into two named hypotheses, and `(a) ∧ (b) ⟹ WidthKMStep ⟹`
  the log-log-free `1/6` bound is one Lean implication:
  * (a) a poly-shrink KM step, `KMStepPoly`;
  * (b) a paid upgrade, `PaidUpgrade`.
* Lean also shows that (a) alone gives a ledger rate affine in `log(1/θ_KM)`. That is exactly
  where the `log log` enters.
* On (BH‴): (PD_d) as stated is **false in a natural model class**. The class is microcanonical
  shells whose directions are genuine deficit directions, and in those models every box gain is
  capped at `e^{s²/2}` (Lean). The models are not 3AP-free, so this does not refute (BH‴). It
  shows that (PD_d) cannot follow from per-direction or pairwise data. In the same models the
  increment lives on a **niveau set**, not a box.

### 66.1 Lean

* **`KelleyMeka/WidthSplit.lean`.**
  * `KMStepPolyAt G α g θ_KM M δ_min D T` is (a). It has the same data as `WidthStepAt`, but
    the shrink condition is only `θ_KM ≤ θ`. Globally, `KMStepPoly g c₁ C₁ M₀ X₀` uses
    `θ_KM = (c₁/u)^{C₁}`. This is the `1/poly(ℒ)` shrink in the format of Bloom 2016 §7
    (width vectors, `ρ ∧ ρ′`). Its source is Raghavan Thm 1.4 (BJ §44).
  * `PaidUpgradeAt` / `PaidUpgrade` is (b). For every state, and every output of (a) whose
    shrink is unpaid (`θ < λ₀(α/α′)^{C₀}`), there is a paid output.
  * `widthStepAt_of_split`, `widthKMStep_of_split` and `rothNumberNat_le_of_split` give
    (a) ∧ (b) ⟹ `WidthKMStep` ⟹ `r₃(N) ≤ 12N exp(-log 2 (log N/(K+4))^{1/6})`.
  * `widthStepAt_of_kmStepPolyAt`: (a) *is* `WidthStepAt` with `C₀ = 0, λ₀ = θ_KM`.
  * `card_lt_of_kmStepPolyAt`: (a) alone gives `|G| < T exp(c log(1/α))` with
    `c = widthRate D M g 0 θ_KM δ_min`.
  * `widthRate_zero_eq`: that `c` is affine in `log(1/θ_KM)`, with slope
    `D log 81/(log 2 · log(1+g))`. With `D ≍ u⁵` and `θ_KM = (c₁/u)^{C₁}`, this gives
    `c ≍ u⁵ log u`. That is the `log log` (the final `r₃` wrapper for that shape is not
    formalised).
  * *Honesty note.* (b) is stated at the level of steps. Mathematically it is "(BH‴) excluded +
    F5 + F6", but it is not a Fourier-level formalisation of (BH‴). (a) remains a named
    hypothesis: the Bloom §7 KM step on width-vector Bohr sets is standard on paper, and
    formalising it is a large separate project.
* **`CapSet/ArcDependence.lean`** (elementary pieces of the (PD_d)/(LV) analysis):
  * `one_add_sum_le_prod`: `1+Σx ≤ ∏(1+x)`.
  * `gain_of_pd`: (PD_d) plus `Σr ≥ s` gives gain `≥ c(1+c′s)`.
  * `exists_level_ge`: dyadic pigeonhole.
  * `card_ge_of_level`, `card_ge_of_cube_level`: rank budgets `|S| ≥ s/ρ`, `m/ρ³`.
  * `sum_cube_le_of_le`: `Σ r³ ≤ τ Σ r²` below level `τ`.
  * `card_filter_forall_ge`: the Bonferroni box bound.
  * `shell_box_gain_le`, `shell_box_gain_lt`: the box-gain cap `exp(sx − x²/2) ≤ exp(s²/2)`.
* Build `--wfail` green; the axiom check covers 1124 theorems with no disallowed axioms.

### 66.2 A correction to the first shell experiment

The first scratch run (`scratch/r6/shell_clt.py`) put a constraint on `Σθ_i²` (a Behrend-type
sphere). A small tilt `1 + ε(θ² − 1/12)` has Fourier coefficients `(−1)^k/(2π²k²)`. So
`ν̂(1)² ν̂(2) > 0`, and those directions are **not** deficit directions. That run is therefore
not evidence about (PD_d) for deficit directions.

The corrected model (`scratch/r6/shell_phi.py`) constrains `Σφ(θ_i)` with
`φ = −cos 2πθ − cos 4πθ`. Here `f̂(1)² f̂(2) = −1/8 < 0`, so every direction is a genuine
deficit (flat-topped) direction.

### 66.3 Thirteen angles on (PD_d) and (LV)

1. **FKG/Harris.** These need a distributive lattice with a log-supermodular measure. `μ_A` on
   the torus image has no such structure, and the events `{γ_i x ∈ heavy arc}` are not monotone
   in any order compatible with `μ_A`. Not applicable.
2. **Janson / Suen / LLL.** Each needs a product space, or a dependency graph, under the
   measure in question. Under `μ_A` the arc events are all mutually dependent through the
   additive closure of the spectrum. Not applicable.
3. **Box Fourier expansion.** `P_A(E)/P_G(E) = Σ_k w_k μ̂(k·γ)` with `Σ|w_k| ≈ (1+C)^d`. A
   product lower bound needs the companions `μ̂(k·γ)` (for `k` with ≥2 nonzero coordinates) to be
   exponentially small in `d`. Nothing forces this.
4. **Bohr-coset product structure.** Assuming that `A` is near a product of the `d` circle
   marginals is the conclusion of a structure theorem we do not have. This is circular.
5. **Hypercontractivity / log-Sobolev** on `𝕋^d`. These control `L^q` norms of low-degree
   parts by `L²`. In the sparse regime `‖1_A/α‖₂² = 1/α = e^ℒ`, so every resulting bound is
   vacuous.
6. **Brascamp–Lieb.** It gives *upper* bounds on multilinear integrals. Reverse BL (Barthe)
   needs log-concavity, which `μ_A` lacks. It gives no lower bound on `P_A(E)`.
7. **Microcanonical φ-shell (the counterexample model).** Take the constraint
   `Σ_{i≤d} φ(θ_i) ∈ [R, R+w]` with `R = s·√d·σ_φ`. A local CLT gives
   `P(E_S)/P_G(E_S) ≈ exp(s x − x²/2)` with `x = |S|Δm/(σ√d)`. The product prediction is
   `exp(s x)`. Numerics (`shell_phi.py`, `d = 10³…10⁵`):
   * at `s = 0.3`, the box at the `d′` predicted to reach gain 1.1 gives about 1.05, and at
     `3d′` it gives 0.82–0.87 against a predicted 1.33–1.35;
   * at `s ≥ 1` the product prediction holds up to the needed `d′`.
8. **Box-gain cap (Lean, `shell_box_gain_le`).** `sx − x²/2 ≤ s²/2`, so **no box of any size**
   in the shell has gain above `e^{s²/2}`. For `s < √(2 log(1+g))`, (PD_d) fails for every `d`.
   Meanwhile each marginal is biased by about `0.65 s/√d`, which is faint when `d` is large.
   So per-direction data plus deficit signs cannot imply (PD_d).
9. **Canonical (Gibbs) tilt / equivalence of ensembles.** Under the product tilt `∏e^{λφ(θ_i)}`,
   (PD_d) holds exactly. The microcanonical shell agrees with it only while `x ≪ s`. That is the
   classical equivalence-of-ensembles picture (cf. Diaconis–Freedman, finite exchangeable
   sequences), applied here, with no novelty claimed.
10. **Niveau sets instead of boxes.** In the shell model the set itself is a niveau set
    `{Σφ(γ_i x) ≥ R}` of a sum of `d` weak cosines. Its density gain there is about
    `1/P_G(tail)`, which is large. Increments exist, but they live on niveau sets, not Bohr
    boxes. This points (BH‴) at the measured-ambient / niveau-set route (Path 9, MA1/MA2) rather
    than at (PD_d). The cost is a ledger for niveau ambients, which is not in place.
11. **(LV) by dyadic pigeonhole** (Lean `exists_level_ge`, `card_ge_of_cube_level`).
    * Over `J ≈ log ℒ` dyadic levels below `√t₀`, some level `ρ` carries cubic deficit mass
      `≥ 0.044/J`, and so contains `≥ 0.044/(Jρ³)` directions.
    * A box at that level needs about `g/(c′ρ)` directions (rank budget `M₀u⁴`).
    * A niveau set at that level needs about `ρ⁻²` directions, because constant gain needs
      `s ≍ ρ√d ≍ 1`.
    * The pigeonhole does not choose the level, so (LV) is not forced.
12. **(LV) by ℓ³/ℓ² mass** (Lean `sum_cube_le_of_le`). If (LV) fails at `τ = ℒ⁻⁴`, then the
    low-level ℓ² mass is `≥ 0.044·ℒ⁴/2`. Parseval allows up to `1/α = e^ℒ`, so there is no
    contradiction. Companion costs give no extra constraint without (3).
13. **Paley–Zygmund on the 3AP count.** This produces increments on threshold (niveau) sets of
    the convolution, the same structure as in angle 10, not on Bohr boxes. It is consistent with
    angle 10 but does not give a paid Bohr window.

### 66.4 Status and exact remaining gap

* **Progress.**
  * In Lean, the chain is `KMStepPoly ∧ PaidUpgrade ⟹ WidthKMStep ⟹ LedgerRateSupply ⟹`
    log-log-free `1/6`.
  * Also in Lean: `KMStepPoly` alone gives a rate `∝ log(1/θ_KM)`, which isolates the `log log`
    to one parameter.
  * (PD_d) is shown to need 3AP-freeness itself (it fails in the shell model class), and the
    natural increments in that class are niveau sets.
* **Remaining gap.**
  1. (a) `KMStepPoly` in Lean (paper-standard: Bloom §7 with Raghavan Thm 1.4).
  2. (b) `PaidUpgrade` = (BH‴) excluded + F5 + F6. For (BH‴), (PD_d) + (LV) is now a doubtful
     route. The leading candidate is a niveau-set (measured-ambient) step with its own ledger.
     The open input there is a volume/regularity theory for niveau ambients comparable to
     `Bohr/WidthVector.lean`.

*Plain language.* The proof's one remaining assumption is now cut into two named pieces, and
Lean checks that the two pieces together give the improved bound. The first piece is the
standard "zoom in" step from the literature. Lean also confirms that this piece alone gives only
the old bound with the extra `log log`. The second piece, a cheap zoom-in, is the genuinely open
part. We tested the idea that many weak signals reinforce each other like independent ones. In a
natural family of models they do not, and no small box captures the gain. What does capture it
there is a "threshold set": the points where the many weak signals add up past a cutoff. That
points the next attack at threshold sets rather than boxes.

## 67. Round 7: threshold-set ambients in Lean; a threshold step feeds the width ledger; where the `log log` re-enters (2026-12-04)

**Headline.**
* **Lean, `Bohr/Threshold.lean`.** Volume, almost-period and regularity theory for threshold
  (niveau) sets `T_s = {x : Σ_{i∈S} wᵢ Re χᵢ(x) ≥ s}`, analogous to `Bohr/WidthVector.lean`.
* **The structural advantage, proved in Lean.** A threshold set has **one boundary**.
  * `sum_sq_cosSum_shift_eq`: `Σₓ (f(x+t) − f(x))² = |G|/2 · Σ wᵢ²‖χᵢ(t) − 1‖²`.
  * `card_cross_le`: `#{f(·+t) ≥ s > f} ≤ shell + Σ(Δf)²/η²`.
  * Together these give L² almost-periods whose per-direction width does **not** depend on the
    number of directions `d`. A Bohr set has `d` boundaries, so it needs width `≍ 1/d`.
* **Lean, `KelleyMeka/ThresholdStep.lean`.** `ThresholdPairs ⟹ WidthKMStep ⟹` log-log-free
  `1/6`. A threshold step with an L²-type pair count and a **constant** shrink `θ ≥ λ₀` meets
  `PaidUpgrade` (`paidUpgradeAt_of_thresholdPairsAt`). The transfer is pure double counting; no
  containment `E + P ⊆ E′` is needed.
* **Where the `log log` re-enters (paper).**
  1. Inside the Bohr-state ledger, the *old* Bohr state is a cube with `|Γ|` boundaries. For an `A`
     spread over it, the pair count at constant `θ` loses a fraction `≈ |Γ|θ`. That is Bourgain's
     `1/d` again.
  2. In a threshold-state ledger the companion width is `≍ ε^{3/2}/κ` (`κ` = depth). This holds
     *under (CV_T)*: the shift increment `f(x+t) − f(x)` has the same variance on `T` as on `G`.
     The Lean-backed global Chebyshev bound gives only `ε^{3/2}Q(κ)^{1/2}/κ`, a cost of about
     `V/2` per direction. By Gaussian isoperimetry / Borell noise stability (classical),
     half-spaces are optimal. So in the CLT
     regime no ambient of volume `e^{-V}` does better than `≍ ε/√V`, a `½ log V ≈ ½ log ℒ` cost
     per direction. It does not accumulate, though.

### 67.1 Prior art (quick search, record only; no novelty claimed)

* **Niveau sets.** Ruzsa (Acta Arith. 60, 1991), threshold sets of `Σ cos(2πaⱼx/p)` for
  `K`-independent `aⱼ`; their CLT behaviour gives the `exp((log p)^{2/3+ε})` sumset
  construction. Green's survey "Spectral structure of sets of integers" gives the `𝔽₂ⁿ` version
  (Green–Ruzsa). Sanders, "Green's sumset problem at density one half" (Acta Arith. 146, 2011),
  uses niveau sets with measure concentration.
* **Almost-periodicity.** Croot–Łaba–Sisask (CPC 22, 2013), `L^p` almost-periodicity of
  convolutions on Bohr sets of rank `Cp/ε²`, radius `cε`. Kelley–Meka (spectral positivity,
  sifting, almost-periodicity); Bloom–Sisask (arXiv:2309.02353, exponent `1/9`).
* **Level sets as ambients.** Sanders ("On certain other sets of integers", arXiv:1007.5444)
  describes Bohr sets as intersections of approximate character level sets. A recent paper runs
  density increments relative to *quadratic* level sets in `𝔽_pⁿ` (arXiv:2409.07962).
* **Not found** in this quick search: a density-increment iteration for 3APs on linear-phase
  threshold ambients `{Σ wᵢ cos ≥ s}`. Gowers–Wolf (true complexity) is not about ambients. This
  is a search note, not a novelty claim.

### 67.2 Lean (`Bohr/Threshold.lean`, `KelleyMeka/ThresholdStep.lean`; 20 theorems, axiom-clean)

| Lemma | Content |
|---|---|
| `cosSum`, `thr`, `mem_thr`, `thr_anti` | definitions; `T_{s′} ⊆ T_s` for `s ≤ s′` |
| `sum_cosSum_eq_zero` | mean zero for nontrivial characters |
| `card_ge_of_mean_zero` | **size:** `Σf²/(2W) − s|G| ≤ W·|T_s|` for mean-zero `|f| ≤ W` |
| `re_shift_le`, `cosSum_shift_le`, `thr_add_mem` | **L∞ almost-periods:** `T_s + t ⊆ T_{s−η}` if `Σ|wᵢ|‖χᵢ(t)−1‖ ≤ η` |
| `card_filter_abs_ge_mul_le` | Chebyshev |
| `card_cross_le` | **one-boundary crossing:** `#{F′ ≥ s > F} ≤ #{s−η ≤ F < s} + Σ(F′−F)²/η²` |
| `re_sq_eq`, `sum_sq_re_eq` | orthogonality: `Σₓ(Re Σcᵢχᵢ)² = |G|/2 Σ‖cᵢ‖²` (distinct, non-opposite `χᵢ`) |
| `sum_sq_cosSum_shift_eq` | **L² shift identity** `Σₓ(f(x+t)−f(x))² = |G|/2 Σ wᵢ²‖χᵢ(t)−1‖²` |
| `exists_ratio_le_thr` | **regularity:** a regular threshold exists among `J` levels |
| `exists_translate_ge_of_pairs` | **transfer:** `m` good pairs `⟹` some `y` with `|E|·#{a : y−a ∈ P} ≥ m` |
| `log_vol_eq` | **step cost identity:** `log(|G|/|T|) = log gain + log(|A|/|A∩T|)` |
| `neg_mem_bohrW` | width-vector Bohr sets are symmetric |
| `ThresholdPairsAt`, `widthStepAt_of_thresholdPairsAt` | named hypothesis `⟹ WidthStepAt` (paid, any `C₀ ≥ 0`) |
| `paidUpgradeAt_of_thresholdPairsAt` | it meets (b) `PaidUpgradeAt` |
| `widthKMStep_of_thresholdPairs`, `rothNumberNat_le_of_thresholdPairs` | global chain to the log-log-free `1/6` |

The axiom check covers 1144 theorems with no disallowed axioms; `lake build --wfail` is green.

*Tooling note.* During this round a malformed `AxiomCheck.lean` (truncated by my own edit, then
restored from git) produced `0 theorems checked; errors: 0`. `check_axioms.py` does not count
Lean `error:` lines. Worth hardening, but I did not change it this round.

### 67.3 Threshold-set theory (paper, on top of the Lean lemmas)

* **Size.**
  * Generally (Lean): `|T_s| ≥ (σ²/(2W) − s)|G|/W` with `σ² = Σf²/|G|` and `W = ‖f‖_∞`. This is
    only nontrivial for `s ≲ σ²/W`.
  * For `K`-independent frequencies (Ruzsa), `f/σ` is approximately Gaussian and
    `|T_{κσ}| ≈ Q(κ)|G|`. The volume cost is `≈ κ²/2`.
* **Almost-periods.**
  * L∞ version (Lean): the Bohr set `B_S(η/Σ|w|)`. For flat weights this is width `η/d`.
  * L² version (Lean identity + Chebyshev): for `t` with `‖χᵢ(t) − 1‖ ≤ δ` for all `i`, we get
    `|T Δ (T+t)| ≤ shell(η) + |G|δ²σ²/η²`.
  * For depth `κ` the shell has relative size `≈ κη/σ`. Choosing `η = εσ/κ` and
    `δ = ε^{3/2} Q(κ)^{1/2}/κ` makes `|TΔ(T+t)| ≤ 2ε|T|`, provably from the Lean lemmas.
  * The factor `Q(κ)^{1/2} = e^{-κ²/4}` comes from counting bad `x` over all of `G`. It costs
    about `V/2` per direction.
  * Under **(CV_T)**, i.e. `Var_{x∈T}(f(x+t) − f(x)) ≲ Var_{x∈G}`, the bad count is relative to
    `|T|`, and `δ = ε^{3/2}/κ` suffices. (CV_T) holds in the CLT regime, where `Δf` is nearly
    independent of `f(x)`: their covariance is `−½Σwᵢ² Re(1 − χᵢ(t)) = O(δ²σ²)`. It is not in
    Lean.
  * **No dependence on `d`.** A Bohr cube of rank `d` needs `δ ≍ ε/d`, because each of its `d`
    faces contributes.
* **Pointwise version** (needed for transfer). For a fixed `a`, as `t` ranges over the Bohr
  companion `P`, `f(a+t) − f(a)` has variance `≤ ‖M‖_op Σwᵢ²`. Here `M` is the Gram matrix of the
  phases on `P`. Call the condition `‖M‖_op ≲ δ²` **second-moment isotropy (ISO)**. It holds when
  the phase vector is near-uniform on a box, e.g. for `K`-independent frequencies with
  `K ≳ 1/δ`. It fails for strongly related frequencies; that is the low-dimensional, Chang-type
  case.
* **Regularity** (Lean). Among `J` threshold levels with total volume ratio `R`, one has
  consecutive ratio `≤ R^{1/J}`.
* **Step cost** (Lean identity). Moving to `T` costs `log gain + log(1/P_A(T))`, so the step is
  paid iff `A` keeps a `gain^{-O(1)}` fraction of its mass in `T`. If `A` concentrates in the
  shell, the shell itself is a paid step: its gain and its cost are both `≈ log(1/shell)`.

### 67.4 Squaring with Theorem 59.4 (companion cost)

Theorem 59.4 says `log(N/|AP|) ≥ dim_η/8`. The threshold companion `B_{S}(δ)` with `d`-free
`δ` costs `d log(1/δ) = d·O(log(κ/ε))` under (CV_T), or `d·(V/2 + O(log(κ/ε)))` from the Lean
bound alone. That is consistent with `≥ d/8`, so there is no
contradiction. Threshold sets meet the 59.4 lower bound up to the factor `log(κ/ε)`, whereas
Bohr cubes pay `log(d/ε)`. In the language of §59, this is **(MA3) in part**: the
almost-periodicity is still translation-based, but L² rather than L∞, and it is charged to the
one boundary instead of `d` boundaries.

### 67.5 Angles (12), including counterexample attempts

1. **L∞ almost-periods** (Lean `thr_add_mem`). Width `η/Σ|w|`, i.e. `1/d` for flat weights.
   This is no better than Bohr sets.
2. **L² almost-periods** (Lean identity + crossing bound). The width is `d`-free and depends on
   the depth `κ`. This is the main structural gain.
3. **Transfer without containment** (Lean `exists_translate_ge_of_pairs`). A pair count
   suffices, so the L² version can be used in the ledger.
4. **Plugging into the Bohr ledger** (Lean `ThresholdStep.lean`). `ThresholdPairs` with constant
   `θ ≥ λ₀` gives paid `WidthStepAt` / `PaidUpgrade`.
5. **Obstruction inside the Bohr ledger (paper).** The pair set `P` includes the old directions
   `Γ` at width `θρ`. For `A` spread over the old cube `B`, the fraction of pairs leaving the
   increment region is `≈ |Γ|θ`. Constant `θ` then needs a gain `≥ e^{Ω(θ|Γ|)}`, which is
   Bourgain's `1/d` regularity again.
   * Taking `E = A` turns `ThresholdPairs` into "the `P`-average of `|A∩(A−p)|/|A|` is
     `≥ (1+g)α_B`", a constant-width self-correlation statement. KM-type spectral positivity is
     the natural source for it, and it is open at constant width.
   * Random `A` in `B` violates it, but random `A` is not 3AP-free. So this is not a
     counterexample: as with (PD_d), any proof must use 3AP-freeness.
6. **Counterexample attempt: planted nested cubes.** Take `A ⊆ B_k ⊂ … ⊂ B_1` with cube-shaped
   increments. A threshold set containing a rank-`d` cube has volume `≥ C^d` times the cube's
   (an ℓ²-ball around an ℓ∞-box), so cube-shaped increments cannot be represented by threshold
   sets. They force Bohr states. A 3AP-free version (Behrend content inside `B_k`) is
   consistent with the bound, so it is an obstruction to *threshold-only* iteration, not to the
   theorem.
7. **Single-scale count** (`scratch/r7/niveau_cv.py`, `N = 200003`). The linear-term size, the
   CV of `1_T∗1_T(2·)` on `T`, is:
   * `κ = 1`: 0.72, 0.39, 0.21, 0.107 at `d = 4, 16, 64, 256`, i.e. `≈ 1.4/√d`;
   * `κ = 2`: 1.65, 1.03, 0.77, 0.66.

   The 3AP density of `T` is `μ³(1 + O(e^{cκ²}/d))`. So threshold ambients are single-scale
   pseudorandom only to *polynomial* accuracy in `d`. An adversarial `A′` placed where
   `1_T∗1_T(2·)` is low makes the linear term an increment onto a weighted ambient, which is
   the §59.3 loop. (MA2) is not solved.
8. **Forgetting ambient: a single half-space ("Neyman–Pearson")** (`scratch/r7/np_halfspace.py`,
   `np_bigk.py`, Gaussian model). After a tilt `b` in a new direction, compare the next ambient
   as a quadrant `T ∩ {g ≥ t}` (two boundaries) with a single half-space
   `{F cos φ + g sin φ ≥ s}` (one boundary).
   * Minimal cost for gain 1.5 at `b = 0.3`: quadrant 1.74; half-space 2.52, 2.83, 3.13, 3.37,
     3.60, 3.52 at depth `k = 0, 1, 3, 6, 10, 20`.
   * So the one-boundary ambient costs about **2× per step and saturates in `k`**. Forgetting is
     affordable in this model. It is a model of a tilt, not of an arbitrary `A`.
9. **Isoperimetric lower bound (paper, classical tools).** In the CLT regime, Borell's noise
   stability (half-spaces are the most stable sets) shows that every ambient of Gaussian volume
   `e^{-V}` has relative boundary `≳ √(2V)`. So the companion width cannot beat `≍ ε/√V`.
   Threshold sets are optimal, and the depth cost `log √V` is intrinsic to translation
   companions in this regime.
10. **Bookkeeping in a threshold-state ledger (paper, conditional).**
    * The ambient volume `V` is paid by gains at rate `≈ 2` (angle 8), so `V = O(ℒ)` and
      `κ ≈ √(2V)`.
    * The companion `P` (all `D` directions, width `ε^{3/2}/κ` under (CV_T)) is not nested. Its cost
      `D log(κ/ε^{3/2})` enters each step's count but **does not accumulate**.
    * If a threshold-state KM step existed with `M = O(u⁴)` new directions per step, the final
      count would need `log N ≳ V + D log κ ≈ u⁵ log u`.
    * That beats both the target and the known exponents (Bloom–Sisask `1/9`), so the
      hypothesis is surely at least as hard as the problem. It is recorded as bookkeeping only.
11. **K-independence vs Chang dichotomy (paper).** (ISO) holds for `K`-independent directions.
    Strong additive relations among the directions mean low `K`-dimension, which is
    Chang-cheaper. A quantitative dichotomy "ISO or a cheaper rank" is not available.
12. **Gibbs (soft-threshold) ambients** `ν ∝ e^{tf}`. These have no boundary, but
    `‖ν(·+t) − ν‖₁ ≈ tδσ` with `t ≈ κ/σ` gives the same `ε/κ` width. They are equivalent to
    threshold sets for this purpose.

### 67.6 Status and exact remaining gap

* **Progress.**
  * Threshold-set geometry is in Lean: size, L∞ and L² almost-periods, regularity, transfer and
    step cost.
  * `ThresholdPairs ⟹ WidthKMStep ⟹` log-log-free `1/6` is in Lean, so a threshold step with a
    constant-`θ` pair count meets `PaidUpgrade`.
  * One-boundary L² almost-periods are `d`-free (Lean identity), which beats Bohr cubes (`1/d`).
* **Remaining gap**, either:
  1. **`ThresholdPairs` for 3AP-free `A`** in the Bohr-state ledger. That is a constant-width
     self-correlation / pair count that beats the old cube's `|Γ|θ` boundary loss. Random `A`
     violates it, so 3AP-freeness must be used; or
  2. **a threshold-state ledger**, with states that are threshold sets. Its pieces:
     * a KM step whose output is again a threshold set;
     * (ISO) and (CV_T) for the companion;
     * a two-scale count with the `d`-free companion.

     The depth cost `log(κ/ε)` is then non-accumulating, but by isoperimetry it is
     unavoidable.
  3. Separately, (a) `KMStepPoly` is still not in Lean.

*Plain language.* We built the theory of "threshold rooms": regions where a sum of many waves
exceeds a cutoff. Lean now checks how big such rooms are, how far you can shift them while
staying mostly inside, and how to hand a threshold room to the existing bookkeeping as a
cheap zoom-in. The good news is that a threshold room has a single wall, so the allowed shift
does not shrink as the number of waves grows. A box-shaped Bohr room has one wall per wave, and
that is where the extra `log log` has always come from. The catch is that the existing
bookkeeping still lives in box rooms, whose walls come back. Moving the bookkeeping entirely to
threshold rooms leaves a smaller cost: the deeper the room, the thinner its wall. A classical
geometric fact says no room shape avoids that cost. Unlike before, though, it no longer piles
up from step to step.

## 68. Round 8: hardened axiom audit; `ThresholdPairs` ⟺ paid translate increment; energy criterion; gap 1 attacked (2026-12-04)

**Headline.**
* **Audit hardened** (commits `8e4ff9b`, `876dbb1`). `scripts/check_axioms.py` now fails on:
  * any Lean error line, including `error(<code>):`, which the old `"error:"` count missed;
  * zero theorems;
  * a theorem count below the committed floor `scripts/axiom_floor.txt`, now 1151.

  CI already ran the script. Its step now sets `pipefail`.
  * *Correction to §67's tooling note:* the old script did exit non-zero on the truncated file,
    because of its zero-theorems check. It only miscounted the errors.
* **Lean, `KelleyMeka/PairEnergy.lean`.**
  * `thresholdPairsAt_iff_paidTranslateAt`: **`ThresholdPairs` is equivalent to a `(1+g)α_B`
    density increment on one translate of the constant-shrink Bohr set `P`**. Taking `E` to be a
    singleton loses nothing. So §67's pair-count hypothesis is *not* weaker than a paid step;
    it restates it. *Correction to §67:* the threshold machinery is a possible *method* for
    proving the step, not a weaker hypothesis.
  * `EnergyStepAt ⟹ PaidTranslateAt ⟹ WidthStepAt`: a collision lower bound
    `Σ_y #{a ∈ A : y−a ∈ P}² ≥ (1+g)α_B|A||P|²` suffices (Lean: `exists_ge_sum_sq_div_sum`,
    `sum_card_translate`, `exists_translate_ge_of_energy`).
* **Paper / numerics.**
  * Known 3AP-free constructions (Behrend type) have **paid constant-width increments**. These
    come from a constant shrink of the digit cube (gain ≈ 1.8 at `θ = 1/2`, independent of `d`)
    and from variance reduction.
  * The 3AP deficit at constant `θ` only constrains `A` on an exponentially small central
    sub-cube. So it does not by itself produce the constant-width correlation.
  * Gap 1 is exactly "3AP-free ⟹ non-uniform at constant width in `≤ M` new directions",
    which is (BH‴) + F5 + F6 in its cleanest form.
* **Correction to §66.**
  * The box-gain cap `e^{s²/2}` (`shell_box_gain_le`) is for the *equal-variance* Gaussian
    model, i.e. for the heavy-arc boxes of (PD_d).
  * *Narrow* boxes reduce variance. On `k` coordinates they gain
    `(1 − (k/d)(1 − v_h/v_u))^{-1/2}`, e.g. 1.29 at `k = d/2` with arc width 0.1, for any `d`.
  * So "no box of any size gains more than `e^{s²/2}`" was wrong as stated. What stands: (PD_d)
    for heavy-arc events fails, and within a budget `k ≤ M ≪ d` narrow boxes gain only
    `1 + O(M/d)`.

### 68.1 Lean (`KelleyMeka/PairEnergy.lean`, 7 theorems, axiom-clean)

| Lemma | Content |
|---|---|
| `card_pairs_singleton` | with `E = {y}` the pair count is `#{a ∈ A : y − a ∈ P}` |
| `PaidTranslateAt`, `thresholdPairsAt_iff_paidTranslateAt` | `ThresholdPairsAt ⟺` a paid translate increment |
| `exists_ge_sum_sq_div_sum` | `f ≥ 0` ⟹ some `f(i) ≥ Σf²/Σf` |
| `sum_card_translate` | `Σ_y #{a ∈ A : y − a ∈ P} = |A||P|` |
| `exists_translate_ge_of_energy` | collision count `≥ c|A||P|²` ⟹ a translate with `≥ c|P|` points of `A` |
| `EnergyStepAt`, `paidTranslateAt_of_energyStepAt`, `widthStepAt_of_energyStepAt` | energy step ⟹ paid `WidthStepAt` |

The axiom check covers 1151 theorems (floor 1151) with no disallowed axioms; `lake build
--wfail` is green.

### 68.2 Angles on gap 1 (12), including counterexample attempts

1. **General `E`** (Lean). `E` adds no generality: `ThresholdPairs ⟺ PaidTranslate`. Any proof
   must exhibit a dense translate of a constant-shrink Bohr set.
2. **`E = A`, i.e. energy** (Lean criterion). For `A` random in `B`, the collision ratio is
   `≈ (1 − |Γ|θ)_+` from the interior plus `1/(α_B|P|)` from the diagonal. That falls short of
   `1+g`. Random `A` is not 3AP-free, so this is a sanity check, not a counterexample.
3. **Spectral form.**
   * `Σ_y #(…)² = N⁻¹ Σ_γ |1̂_A(γ)|²|1̂_P(γ)|²`. The zero frequency contributes the ratio
     `|B||P|/N`, which is negligible.
   * So `P` must capture a `g`-fraction of `A`'s spectral energy *relative to `B`*.
   * The 3AP deficit puts cubic mass `≥ ½` on `Spec_{α/2}`, whose Chang dimension is
     `≍ α^{-2}ℒ`. L² capture with `≤ u⁴` directions is impossible in general; this is the
     Bourgain / Heath-Brown–Szemerédi regime.
4. **Using the 3AP deficit directly at constant `θ`.**
   * `Λ_B(B) = Σ_x w(x)` with `w(x) = |B′ ∩ (B−x) ∩ ½(B−x)|`. For constant `θ` this is
     dominated by the central sub-cube `B((1−2θ)ρ)`, of relative size `≈ (1−2θ)^{|Γ|}`.
   * 3AP-freeness therefore constrains `A` only there. The linear-term weight `w` is a product
     over the old coordinates, so a wall-concentration increment lives on a *threshold set* of
     `Σ_γ log h(x_γ)`, not on a Bohr box.
   * Its gain is tiny, because the `w`-mass sits on an exponentially small centre. The deficit
     does not by itself give a constant-width correlation.
5. **Dilate by 2.** 3AP-free means `1_A∗1_A` vanishes on `2·A` off the diagonal. KM's spectral
   positivity converts this into an `L^p` upward deviation of `μ_A∘μ_A`. Its level set lies in
   `A − A`, not in a `P`-translate; moving to `P` needs almost-periodicity, which costs width
   (angle 6).
6. **KM sifting output as `E`, then Croot–Sisask.**
   * The Chang step writes spectrum elements as `γ = Σ εⱼλⱼ`. That gives width `ε/d` in L∞, or
     `ε/√d` in L² under (ISO) (random-box phases add like a random walk).
   * So the `log` is halved, not removed.
7. **Threshold companion from `A`'s large spectrum.** Inside the ledger, `P` must be a `bohrW`
   set, and by angle 1 any `E` reduces to a translate increment. Nothing is gained over angle 6.
8. **Hybrid: smoothed walls.** This arises naturally in angle 4, since `w` is a product and gives
   a threshold envelope. But the ledger state stays a cube, and the envelope increment is tiny.
9. **Variance reduction** (`scratch/r8/shell_narrow.py`).
   * Narrow arcs (mean-centred) on `k = fd` coordinates give a `d`-independent gain
     `(1 − f(1 − v_h/v_u))^{-1/2}`:
     * arc width 0.1: 1.04, 1.29, 1.87 at `f = 0.1, 0.5, 0.9`;
     * arc width 0.05: 1.05, 1.38, 2.59.
   * This is a genuine constant-width mechanism, but it needs `k ≍ d` directions. Within the
     budget `k ≤ M` it gives `1 + O(M/d)`.
10. **Behrend sanity check** (`scratch/r8/behrend_box.py`, `m = 48`).
    * For the modal sphere in `[0,m)^d`, the best diagonal sub-cube with *every* old coordinate
      shrunk to relative width `θ = 1/2` has gain 1.92, 1.85, 1.80 at `d = 4, 8, 16`. That is a
      constant, so the step is paid in the ledger sense with `C₀ = 1`.
    * Restricting `M` digit directions to half-circles gives the cube increment `2^M` at cost
      `M log 2`.
    * Behrend-type sets are therefore not counterexamples, consistent with §63.
11. **Counterexample attempt: a φ-shell in `d ≫ u⁴` directions at modal radius.** It is uniform
    at constant width within budget (angles 9 and §66). But it is not 3AP-free, because a
    periodic `φ` is not convex. Making it 3AP-free in Behrend's way (convex `φ` on `[0,½)`)
    forces a box in the same directions, and that box is itself a paid increment (`2^M`). A
    counterexample would need a 3AP-free set whose 3AP-freeness does not come from a box. None
    is known to me.
12. **Clean reformulation.** Gap 1 is equivalent to: every 3AP-free `A` of relative density `α`
    in a regular `B` is **non-uniform at constant width**. That is, it has density `(1+g)α` on a
    translate of `B_{Γ∪Λ}(θρ ∧ δ)` with `θ ≥ λ₀`, `δ ≥ δ_min`, `|Λ| ≤ M`. This is
    `PaidTranslateAt` (Lean), or `EnergyStepAt` as a sufficient condition.

### 68.3 Status and exact remaining gap

* **Progress.**
  * The audit is hardened.
  * In Lean, `ThresholdPairs` is identified exactly (it is the paid translate increment), and
    the energy criterion is proved.
  * The Behrend family is checked to have paid constant-width increments.
  * The §66 cap is corrected and the variance-reduction mechanism identified.
* **Remaining gap.** Exactly `PaidTranslateAt` for all 3AP-free `A`: constant-width
  non-uniformity using `≤ M = O(u⁴)` new directions. Every route tried passes through
  almost-periodicity, whose Chang step costs width `1/d` (L∞) or `1/√d` (L², under (ISO)).
  Removing that factor needs one of:
  * a constant-width almost-periodicity;
  * a structure theorem saying that 3AP-freeness forces a box (as in all known constructions).

*Plain language.* First, the safety check on the proofs is tighter: it now refuses to pass if
Lean reports any error, if nothing was checked, or if the number of checked results drops. On
the mathematics, last round's "threshold" condition turned out to be just a different way of
saying "find a slightly smaller box where the set is denser". Lean now proves the two are
equivalent, and gives a simple counting test that guarantees such a box. Every known 3AP-free
construction passes this test: shrinking its box by half in every direction always raises the
density by a fixed factor, however many directions there are. What remains is to show that
*every* 3AP-free set behaves that way. All the standard tools lose a factor that grows with the
number of directions, and that factor is the `log log`.

## 69. Round 9: non-almost-periodicity angles on the paid step; three sufficient criteria and a localised equivalence in Lean; the global energy criterion is exponentially wasteful (2026-12-04)

**Headline.**
* **Lean, `KelleyMeka/EnergyCriteria.lean`** (12 theorems, axiom-clean, floor raised to 1163).
  * `sum_sq_card_translate_eq`: the collision count is a self-correlation of `A`, weighted by
    the overlap function of `P`:
    `Σ_y #{a ∈ A : y − a ∈ P}² = Σ_{a,a' ∈ A} #{p ∈ P : p + (a − a') ∈ P}`.
  * **Small-sumset criterion** (`sq_card_mul_le_card_sumset_mul_energy`,
    `energy_ge_of_small_sumset`, `SumsetStepAt ⟹ EnergyStepAt ⟹ WidthStepAt`):
    Cauchy–Schwarz on the support gives `(|A||P|)² ≤ |A + P| · Σ_y c(y)²`. So
    `(1+g)|A + P| ≤ |B|` already gives the paid step.
  * **Averaged (random-`P`) criterion** (`AvgEnergyStepAt ⟹ EnergyStepAt`): it is enough that
    the collision inequality holds *on average* over a finite family of admissible
    `(Λ, δ, θ)`, e.g. `Λ` drawn at random from the large spectrum. This is the first-moment form
    of the second-moment angle.
  * **Localised energy ⟺ paid step** (`exists_ge_of_local_energy`, `LocalEnergyStepAt`,
    `paidTranslateAt_of_localEnergyStepAt`, `localEnergyStepAt_of_paidTranslateAt`): summing
    `c(y)²` only over a chosen set `Y` of centres gives a criterion *equivalent* to
    `PaidTranslateAt` (for `α > 0`, `g > −1`).
* **Correction to §68 (normalisation of the energy criterion).** `EnergyStepAt` sums over *all*
  `y`, boundary translates included. For `A` uniform on a box-like `B` of rank `d` and
  `P = B_θ`, the per-coordinate ratio is `∫o²/(θ∫o) = 1 − θ/3`, where `o` is the overlap
  profile. So the baseline is `(1 − θ/3)^d`: checked exactly in `scratch/r9/energy_baseline.py`,
  where it is `0.8333` per coordinate at `θ = 1/2` and `1.1·10⁻⁴` at `d = 50`. The same holds
  for `SumsetStepAt`, since `|A + P| ≈ (1+θ)^d|B|`. At constant `θ` and large rank, the global
  criteria therefore ask for a gain `(1+g)(1 − θ/3)^{−d}` over their own baseline. They are
  sufficient but exponentially stronger than the paid step, and are the wrong target in the
  high-rank regime. The right target is the localised form, which is equivalent to the paid
  step: `Y` inside the interior `x + B_{1−θ}`, where the uniform baseline is exactly `1`.
  (When `Γ = ∅`, i.e. `B = G`, there is no boundary and the two forms agree.)
* **Gap (unchanged in substance, sharper in form).** `PaidTranslateAt` for every 3AP-free `A`,
  equivalently `LocalEnergyStepAt` with `Y` interior. This is exactly the constant-width
  ("paid") strengthening of Kelley–Meka's Question 6.2; see 69.2(11).

### 69.1 Lean table

| theorem | content |
|---|---|
| `sum_sq_card_translate_eq` | energy expansion over pairs `(a, a')` |
| `mem_add_of_card_ne_zero` | support of `c` lies in `A + P` |
| `sq_card_mul_le_card_sumset_mul_energy` | `(|A||P|)² ≤ |A+P| Σ c²` |
| `energy_ge_of_small_sumset` | `(1+g)|A+P| ≤ B ⟹` collision bound |
| `nonempty_bohrW_widthsW` | ledger Bohr set `∋ 0` |
| `energyStepAt_of_sumsetStepAt`, `widthStepAt_of_sumsetStepAt` | covering form ⟹ paid width step |
| `energyStepAt_of_avgEnergyStepAt`, `widthStepAt_of_avgEnergyStepAt` | averaged family ⟹ one member |
| `exists_ge_of_local_energy` | `K Σ_Y c ≤ Σ_Y c² ⟹ ∃ y ∈ Y, c y ≥ K` |
| `paidTranslateAt_of_localEnergyStepAt`, `localEnergyStepAt_of_paidTranslateAt` | localised energy ⟺ paid step |

### 69.2 Angles (12), none using almost-periodicity

Statements of papers were read from the arXiv HTML this round where cited as "read".

1. **Single-scale counting / dense model.** Green–Tao and RTTV-type dense-model transference
   turns a pseudorandomness hypothesis on the ambient into a counting lemma; it does not
   produce an increment. Using it contrapositively ("no paid increment ⟹ `A` is
   U²-uniform relative to `B` ⟹ many 3APs") needs a counting lemma for
   `x, x+t, x+2t` with `x ∈ B`, `t ∈ B_θ`. With convolution-based Fourier analysis that needs
   `B + 2B_θ ≈ B`, i.e. Bourgain regularity with `θ ≲ 1/d`. *Verdict:* reduces to angle 7, and
   the width loss reappears as regularity, not as almost-periodicity.
2. **Entropy / KL increment.** `D(μ_A ‖ μ_B) = log(1/α)`. Pushing forward to the cells of
   `Λ`-arcs, `1 + χ²(push μ_A ‖ push μ_B)` is the *cell* energy ratio. A χ² lower bound
   `≥ g` gives a cell with ratio `≥ 1 + g`: the partition form of `exists_ge_sum_sq_div_sum`.
   3AP-freeness enters through `(X+Y)/2 ∉ A` for independent `X, Y ~ μ_A`. To transfer this to
   cells one needs `φ((x+y)/2) = (φx + φy)/2` for the cell map `φ`. This fails for a fraction
   of pairs comparable to the cell-boundary mass, which for constant-width cells in `d` old
   directions is the §67 wall loss. Sub-additivity over
   directions gives a per-direction KL of `log(1/α)/d`, a gain of `1/d`, not a constant.
   *Verdict:* inherits the wall loss, or with threshold cells (§67) the depth cost.
3. **Polynomial method / slice rank.** Croot–Lev–Pach and Ellenberg–Gijswijt give
   `|A| ≤ 3·2.756ⁿ` in `𝔽₃ⁿ` with no increment at all. Over `ℤ/N` the slice rank of the
   3AP tensor is at least the size of any diagonal restriction, so `≥ r₃(N) ≥ N e^{−c√log N}`
   (Behrend). No power saving and no analogue. *What it suggests:* in `𝔽_qⁿ` subspaces have no
   boundary, which is why codimension-type increments are free. Raghavan's Thm 1.5
   (`𝔽_qⁿ`, read) has exponent `1/5` and no `log log`. The `log log` is a Bohr-boundary
   phenomenon.
4. **Spectral boosting (Bourgain, Sanders, Bloom 2016, Bloom–Sisask 2020).** Chang's lemma and
   additive energy of the large spectrum reduce the *number* of new directions or the *number*
   of steps. In the Bohr-set versions of these arguments the old widths still shrink through
   regularity by a factor with a `1/d` in it (compare Bloom–Sisask Thm 5,
   `ρ ≍ cδα/(dk)`, angle 11). *Verdict:* improves `ℒ` powers, not the per-step width factor.
5. **Random `P` from the spectrum (second moment).** Lean reduces this to the averaged
   criterion. With `E(P) = |G|^{-1}Σ_γ |1̂_A(γ)|²|1̂_P(γ)|²`, the old-frequency part of
   `E_Λ |1̂_P|²` is the `B`-boundary-weighted term. This is exactly where the `(1 − θ/3)^d`
   baseline sits, so the global (average-over-all-`y`) version fails at large `d` (correction
   above). The localised version is equivalent to the paid step. *Verdict:* the random choice
   helps on new directions only. The old-direction loss is the boundary again.
6. **Hypergraph removal.** Ruzsa–Szemerédi via triangle removal gives `r₃ = o(N)`. Fox's
   removal bound needs tower height `O(log 1/ε)`. It is single-scale but quantitatively far
   worse. *Verdict:* not competitive; no ledger shape.
7. **U² inverse with constant width.** On `G` (no old directions), `‖1_A − α‖_{U²}` large gives
   one Fourier coefficient and hence an increment on `Bohr({γ}, δ)` at **constant** `δ`, so the
   width is paid. But the gain is `1 + cα` (Roth/Meshulam), not a constant `1 + g`. Relative to
   `B` the counting lemma needs regularity (`θ ≲ 1/d`, angle 1). *Verdict:* constant width with
   gain `α`, or constant gain only via KM-sifting and almost-periodicity, which is excluded here.
8. **Dichotomy with the Behrend branch.** Branch 1: `A` correlates with a level set of a convex
   function of the old coordinates. Then a constant shrink is a paid increment (§68 numerics:
   gain ≈ 1.8 at `θ = 1/2`, any `d`). Branch 2 must show "3AP-free + spread at constant width"
   is impossible, which is the whole gap. *Verdict:* a clean reformulation; no new leverage.
9. **Counterexample attempt** (`scratch/r9/greedy_energy.py`, `control_random.py`). These are
   random-greedy maximal 3AP-free sets in `ℤ/4001` with `|A| ≈ 125`, `Γ = ∅` and `M = 1`.
   * At arc width `0.25`: best gain `1.64`, global energy ratio `1.08–1.11`, and
     `|A + P| = N`, so the sumset criterion is useless here.
   * At arc width `0.1`: gain `2.2–2.4`.
   * *Control:* random sets of the same size, not 3AP-free, give gains `1.7–2.7` and energy
     ratios `1.1–1.3`.

   At this size the fluctuations dominate, so these numerics are **no evidence either way**.
   No 3AP-free set failing the paid step was found.
10. **Covering / sumset angle.** Lean: `(1+g)|A + P| ≤ |B|` suffices. 3AP-free sets need not
    have small `A + P`: heuristically, Behrend shells thickened by a constant-width cube cover
    most of the cube (not checked), and the greedy sets above have `A + P = G` (checked). *Verdict:* valid but too weak.
11. **Kelley–Meka Question 6.2 and the Bloom–Sisask answer (read).** KM (arXiv:2302.05537,
    §6) ask for an increment `(1 + Ω(1))μ` onto a Bohr set of rank `r + poly(d)` and size
    `≥ 2^{−poly(r,d)}|B|`. Bloom–Sisask (arXiv:2302.07211) answer it affirmatively. Their
    Theorem 5 produces `B' = B_ρ` with `ρ ∈ (½, 1)·cδα/(dk)`, so the `1/d` is present. A
    constant-width shrink costs size `λ₀^r`, which fits inside `2^{−poly(r)}`. **The paid step
    is a strictly stronger, constant-width form of Q6.2.** I found no source that asks or
    answers this form (quick search; no novelty claimed for the question either).
12. **KM's `ℤ^r` Freiman-lift framework** (KM Def. 6.3, read). Containers are boxes
    `∏[N_i] ⊂ ℤ^r` with an order-2 Freiman injection, rank growth `≤ Kd^c` and size loss
    `≤ Kd^c + Kr^c` bits per step. Boxes in `ℤ^r` still have boundaries, and the size-loss
    allowance is polynomial in `r`, not `O(r)`. *Verdict (judgement, not a proof):* the same
    budget issue in different clothing.

### 69.3 Status

* Lean: `EnergyCriteria.lean`, 12 theorems; `lake build --wfail` green; audit OK at floor 1163.
* The remaining gap, stated precisely: **`PaidTranslateAt G α g λ₀ M δ_min D T` for all
  3AP-free `A`**. Equivalently: a localised collision bound
  `Σ_{y∈Y} c(y)² ≥ (1+g)α_B|P| Σ_{y∈Y} c(y)` for some interior set `Y` and some
  `P = B_{Γ∪Λ}(θρ ∧ δ)` with `θ ≥ λ₀` and `|Λ| ≤ M = O(u⁴)`. This is the constant-width
  strengthening of KM Q6.2.
* The obstruction met by every non-almost-periodicity angle is the same: on a Bohr set of rank
  `d`, the comparison "`A` against uniform on `B`" at a constant shrink is boundary-dominated,
  with factor `(1 − θ/3)^d` for energy and `(1+θ)^d` for sumsets. Fourier/counting arguments
  remove this only by shrinking to `θ ≲ 1/d` (regularity).
* No novelty claimed.

## 70. Round 10: where Raghavan's `𝔽_qⁿ` proof uses subgroups; smooth Bohr measures; weighted paid step in Lean (2026-12-04)

**Headline.**
* **Pinpointed (Raghavan, arXiv:2603.27045, §§3–4 and App. A, read this round).** The
  `𝔽_qⁿ` proof (Prop. 3.1, Thm 1.5) uses subgroups in four places, and the `ℤ/N` proof
  (Prop. 4.2, Thm 1.4) pays a factor `c/d` for each:
  1. **Iteration restarts in a group.** Prop. 3.1 is applied "with `V_J` in place of `G`". On
     `ℤ/N`, Prop. 4.2 needs nested regular Bohr sets `B¹ ⊆_{c/d} B`, `B² ⊆_{c/2d} B¹`
     (Def. 4.1) and the regularity lemmas A.5–A.7. These are `L¹`/pointwise forms of
     `μ_B ∗ μ_{B'} ≈ μ_B` at `B' = B_{O(1/d)}`.
  2. **Sifting with no localisation.** Lemma 3.3 sifts with `C₁ = C₂ = G` and then relative to
     `μ_{A^j} ∘ μ_{A^j}`. On `ℤ/N`, Lemma 4.8 needs `A₁ ⊆ B'`, `A₂ ⊆ B'' + t` with
     `B' = B¹_ρ`, `ρ ≥ (c/2d)²` and `B'' ⊆_{c/d} B'`: "one narrower than the other".
  3. **Almost periodicity with `X ⊆ G`.** Thm 3.4 needs no container. On `ℤ/N`, Thm 4.9
     (Schoen–Sisask) is applied with `X ⊆ B⁷ ⊆_{c/d} B⁶`.
  4. **Exact annihilator.** Lemma 3.5 gives `V = Δ_{1/2}(X)^⊥` of codimension `O(ℒ(ξ))`, with
     `|γ(t) − 1| = 0` on `V`. On `ℤ/N`, Lemma 4.10 (Schoen–Sisask Prop. 5.3) gives radius
     `Ω(ρν/(d²ℒ(ξ)))`.

  Together these give the per-step radius factor `(c/2dℒ(α))^{O(log σ)}` (Prop. 4.2(2)). With
  `J = O(ℒ)` steps and rank `d = O(ℒ⁵)`, `ρ_J ≥ exp(−O(ℒ log ℒ))` and, by Prop. A.4
  `|B_ρ| ≥ (ρ/4)^d|B|`, the final size is `exp(−O(ℒ⁶ log ℒ))`. This is the `log log`. In `𝔽_qⁿ`
  the total codimension is `O(ℒ⁵)`, which gives `1/5`. With a *constant* per-step shrink the
  integer bound would be `exp(−O(ℒ⁶))`, i.e. exponent `1/6`. This matches Raghavan's remark
  (§2.2) that one logarithm is lost between the two settings in any Bohr-set increment.
* **Lean, `KelleyMeka/WeightedStep.lean`** (10 theorems, axiom-clean, floor 1173).
  * The weighted energy expansion
    `Σ_y (Σ_{a∈A} w(y−a))² = Σ_{a,a'∈A} Σ_z w(z) w(z + (a − a'))`, for any real weight.
  * Mixture bookkeeping for `w = Σ_k c_k 1_{P_k}`.
  * `WeightedPaidTranslateAt`: a paid step on a smoothed Bohr weight, i.e. a mixture of
    constant-shrink ledger Bohr sets. Bourgain/Sanders-type averages of dilates are of this
    form, and so is any decreasing function of `max_γ ‖γx‖/width_γ`. It is **equivalent** to
    `PaidTranslateAt`.
  * `WeightedLocalEnergyStepAt ⟹ WeightedPaidTranslateAt`.
  * The bridge `⟹ WidthStepAt ⟹ WidthKMStep ⟹` the `log log`-free `1/6` bound
    (`rothNumberNat_le_of_weightedPaidTranslate`).

  Smoothing by dilates therefore neither weakens nor strengthens the target. It can only help
  inside a proof of the step.
* **Smooth Bohr measures, continuous model** (`scratch/r10/*.py`). Hard edges set the
  regularity scale `θ_crit` (the shrink at which `TV(μ ∗ μ_θ, μ) = 0.1`):

  | ambient | `θ_crit` | source |
  |---|---|---|
  | Bohr box | `≍ 1/d` | Bourgain; 1-D Hellinger `∝ θ^{1.0}` |
  | Fejér product `∏ K_δ(λ_i x)` | `≍ d^{−0.7}` (heavy tails) | 1-D Hellinger `∝ θ^{1.44}` |
  | single Gaussian `exp(−Σ‖λ_i x‖²/ρ²)` | `= 0.60·d^{−1/4}` | exact chi-square TV, `d = 10…10⁵` |
  | **scale mixture** `∫ N(0, t²ρ²I) dP(t)` | **`d`-free**: TV `0.196` (`θ = ½`), `0.050` (`θ = ¼`) for `d = 10…10⁴`, `log t ~ N(0, 0.3²)` | data processing: TV `≤ TV(P, law √(t²+θ²))` |

  The edge baseline `(1 − θ/3)^d` of §69 also disappears in the *measure* formulation (track
  `sup_y ⟨1_A, μ_P(· − y)⟩` without cutting `A`). For `1_A ≡ α` the localised weighted baseline
  is exactly `1` at every `y`.
* **But the trade-off of §16 angle 6 comes back, now measured** (`mixture_flatness.py`,
  `tradeoff.py`).
  * The scale mixture is far from flat: `Var log ν(X) ≈ (dσ)²`, against `d/2` for one
    Gaussian. This was checked for `d = 10²…10⁴` with ratio `0.99–1.05` at `σ = 0.3`.
  * Shrinking the spread `σ` restores flatness but raises the regularity error. At
    `d = 10⁴, θ = ¼` the TV is `0.05, 0.13, 0.39` for `σ = 0.3, 0.1, 0.03`.
  * The Hölder step against the ambient (§16 angle 5, factor `exp(c(q−1)·Var log ν)`) therefore
    forces `σ ≲ √p/d`, and then the TV forces `θ ≲ d^{−1/4}`-type shrinks again.
  * In addition, almost periods are single *translates*, and translation is not absorbed by
    scale mixing (§16 angles 4–5, `KL = π d x²`).
  * *Verdict:* smooth measures move the `1/d` to `d^{−1/4}`, i.e. a constant factor `4` in
    `log(1/θ)`. They do not remove it unless the flatness, translation and smoothness costs are
    paid together.
* **Correction / refinement of the "Gaussian ambient only saves a constant" caveat**
  (§§14–16). It is right for a single Gaussian (`θ_crit = 0.60 d^{−1/4}`, measured), and right
  for every translation-based route. It is *not* a statement about convolution regularity in
  general: scale mixtures have `d`-free convolution regularity. Their obstruction is
  flatness, not regularity.

### 70.1 Lean table

| theorem | content |
|---|---|
| `sum_sq_weighted_eq` | weighted energy expansion |
| `sum_mixture_translate`, `sum_mixture_mass` | count and mass of `Σ_k c_k 1_{P_k}` |
| `exists_of_weighted_sum_le` | weighted averaging with a `c_k > 0` witness |
| `paidTranslateAt_of_weightedPaidTranslateAt`, `weightedPaidTranslateAt_of_paidTranslateAt` | weighted paid step `⟺` paid step |
| `weightedPaidTranslateAt_of_weightedLocalEnergyStepAt` | localised weighted energy `⟹` weighted step |
| `widthStepAt_of_weightedPaidTranslateAt`, `widthKMStep_of_weightedPaidTranslate`, `rothNumberNat_le_of_weightedPaidTranslate` | bridge into the width ledger and the `1/6` bound |

### 70.2 Angles (12)

1. **Raghavan `𝔽_qⁿ` vs `ℤ/N`** (read): the four subgroup uses above. All four `ℤ/N`
   replacements carry `c/d`, three through regularity (items 1–3) and one through local Chang
   (item 4).
2. **Single Gaussian Bohr measure** (exact semigroup `μ_ρ ∗ μ_{θρ} = μ_{ρ√(1+θ²)}`). The
   regularity scale is `0.60 d^{−1/4}`, so the per-step shrink cost is `(d/4) log d + O(d)`.
   This confirms the earlier caveat and gives it a constant.
3. **Fejér products** `∏ K_δ(λ_i x)`. Heavy tails add scale almost linearly: 1-D Hellinger
   `∝ θ^{1.44}`, worse than Gaussian (`θ^{3.76}`) and close to the box (`θ^{1.04}`).
4. **Bourgain/Sanders smoothed Bohr sets** (dilate averages). Lean: the weighted step is
   equivalent to the paid step. Heuristic, not checked: an empirical-coordinate-profile test
   separates `∏` trapezoids from `∏` uniforms once `θ ≫ d^{−1/2}`, so dilate averaging moves
   `1/d` to about `d^{−1/2}`.
5. **Gaussian scale mixtures.** `d`-free convolution regularity (table above). This is the one
   construction this round where the `d`-dependence disappears.
6. **Flatness trade-off for scale mixtures.** `Var log ν ≈ (dσ)²` (measured). The Hölder cost
   rules out `σ` constant (§16 angle 5).
7. **Re-examining the Gaussian caveat**: see the correction above.
8. **Green–Sanders-type "Bohr sets as `𝔽_qⁿ`" models** (general principle, no paper statement
   relied on). The analogy `B + B' ≈ B` holds at width `c/d` in set form. In `L¹` form it holds
   at constant width only for radially mixed measures, which are not flat. A "Bohr set behaves
   like a subspace at constant width" lemma would need a flat *and* convolution-regular
   ambient. In `ℝ^d` this is impossible by the measured trade-off, at least in the Gaussian
   family.
9. **KM `ℤ^r` lift with smooth weights** (KM Def. 6.3, read in round 9). In `ℤ^r` the lattice
   is `ℤ^r`, so discrete Gaussians with widths `≫ √log r` behave continuously, and Gaussian
   volumes are determinants (no `k^{−k}` GAP-in-Bohr loss). The same flatness trade-off and
   the translation cost of almost periods remain. New Bohr constraints inside `ℤ^r` give
   lattice Gaussians whose smoothing depends on small relations among the new frequencies.
   This is a new technical condition, stated here only heuristically.
10. **Chang step with Gaussian measures.** `μ̂_P(Σ εᵢ dᵢ) ≈ exp(−2π²ν²|supp ε|)` forces
    new-direction widths `ν ≲ ℒ(ξ)^{−1/2}`. This touches only *new* directions, which the
    ledger already allows (`δ_min = 1/(X₀u⁴)` costs `M·O(log u) ≤ u⁵` per step). Raghavan's
    Lemma 4.10 uses one radius for all directions, so its `ρν/(d²ℒ)` also hits the old ones.
    *Heuristically*, in width-vector form the `ℒ` part belongs to the new directions and the
    `d²` to the regularity of the container. On that reading items 1–3 (old-direction
    regularity) are the obstruction and item 4 is not. This split is not proved.
11. **Edge baseline in the localised test.** It is gone in the measure formulation (baseline
    `1`). The Lean ledger tracks sets `A ⊆ x + B`, and its weighted step uses box mixtures, so
    there the edge persists. A measure-state ledger is not built.
12. **Counterexample attempt.** Behrend shells are radial structure. In a scale-mixture ambient
    they give radial increments onto a Gaussian of the matching radius at `O(1)` mass cost, so
    they are paid again (as in §§14, 16 and 68). No 3AP-free set failing the paid step was
    found.

### 70.3 Status

* Lean: `WeightedStep.lean`, 10 theorems; `lake build --wfail` green; audit OK at floor 1173.
* **Remaining gap (unchanged target, sharper location).** `PaidTranslateAt`, equivalently
  `WeightedPaidTranslateAt`, for all 3AP-free `A`. Concretely: Raghavan's Prop. 4.2 with the
  old-direction factors `c/d` of items 1–3 replaced by constants. The smooth-measure route
  needs an ambient that is at the same time
  * (F) flat: `Var log ν = O(d)` or better, for the Hölder steps;
  * (R) convolution-regular at constant `θ`, for the nestings;
  * (T) stable under the single translates produced by almost periodicity.

  In the Gaussian family (F)+(R) are incompatible beyond `θ ≍ d^{−1/4}` (measured trade-off),
  and (T) fails for every isotropic ambient (§16). A covariant (Mehler-type) almost-periodicity
  lemma (§16.4(a)) remains the most direct way around (T).
* No novelty claimed. Scale mixtures and smoothing parameters are standard objects; no source
  using them for Bohr regularity was found in a quick search.

## 71. Round 11: covariant (Mehler-type) almost periodicity; kernel paid step in Lean; where Raghavan's chain charges the ambient (2026-12-04)

**Headline.**
* **Lean, `KelleyMeka/KernelStep.lean`** (9 theorems, axiom-clean, floor 1182).
  * `sum_kernel_transpose`, `sum_mul_kernel_eq_of_reversible`: the adjoint identity and
    detailed balance `⟹` self-adjointness in `L²(ν)`.
  * `abs_sub_kernel_pairing_le`, `kernel_transfer`: if `‖ψ − Kψ‖_{L¹(μ)} ≤ εM` (the covariant
    almost-periodicity hypothesis) and `⟨μ, ψ⟩ ≥ (1+2ε)M`, then `⟨K^*μ, ψ⟩ ≥ (1+ε)M`. This is
    §16 angle 8's reduction, now proved.
  * `KernelPaidTranslateAt`: an averaged increment over moved centres `y_i` (weights
    `π_i ≥ 0`) on one constant-shrink ledger Bohr set. This is the output shape of a Mehler
    step on `ℤ/N`, whose rows are `μ_P(· − m(z))`. It is **equivalent** to `PaidTranslateAt`.
  * The bridge `⟹ WidthStepAt ⟹ WidthKMStep ⟹` the `log log`-free `1/6` bound
    (`rothNumberNat_le_of_kernelPaidTranslate`).

  So any covariant lemma whose kernel rows are translates of a constant-shrink Bohr set feeds
  the ledger with no further loss. The lemma itself is the open part.
* **Where Raghavan's chain charges the ambient** (Prop. 4.2, Lemma 4.4, Thm 4.9, Lemma 4.10,
  re-read this round from the round-10 copy of arXiv:2603.27045).
  * **The Hölder step of Lemma 4.4 costs nothing in any ambient.** It is
    `|⟨f, μ_C⟩| ≤ γ^{−1/p₀}‖f‖_{p₀(μ_{B'})}`, with `γ` the density of `C` *relative to the same
    measure*. For a non-flat ambient `ν'` with `μ_C = 1_C ν'/ν'(C)` it holds verbatim with
    `ν'(C)^{−1/p₀}`. The rest of Lemma 4.4 and Lemma A.7 uses `L¹` convolution regularity
    (Lemma A.5), which is `d`-free for scale mixtures (§70).
  * **The cost sits in Thm 4.9 (Schoen–Sisask, `L^∞`).** Its hypothesis `|A₂ + S| ≤ K|A₂|` is a
    *set* statement, and `log K` enters the density of `X` and, through Lemma 4.10, the rank
    increase `O(k²ε^{−2}ℒ(η) log 2K)`. For any ambient whose typical set is a union of shells
    (Gaussian, scale mixture), a set `S` of relative width `c` gives
    `|shell_r + S| / |shell_r| ≈ (1 + c²)^{d/2}`, so `log K ≈ c²d/2`. Set sizes see each shell's
    radial expansion, which measure-level mixing averages away. The box ambient has `K ≤ 2` only
    at width `c/d` (Raghavan's `B⁷ ⊆_{c/d} B⁶`).
  * **Refinement of §70.** Round 10 attributed the flatness cost to "the Hölder step against the
    ambient". That is right for §16's uniform-`L^p` Croot–Sisask route (factor
    `exp(c(q−1) Var log ν)`). In Raghavan's actual chain the Hölder step is free and the
    ambient is charged through Thm 4.9's set doubling `log K`. The conclusion, no
    constant-width step, is unchanged.
* **Covariant moves do not change that cost** (angles 3–4).
  * *Set level.* A Mehler move `z ↦ sz + cg` (`s² + c² = 1`) has Jacobian `s^d`. The doubling of
    the images `T_g(A₂)` inside the typical region is `s^{−d} = (1−c²)^{−d/2}`, so
    `log K ≈ c²d/2`, the same to first order as the translate sumset `(1+c²)^{d/2}`. Croot–Sisask
    holds in any group (Croot–Sisask arXiv:1003.2978 Prop. 1.1, read: `|B·S| ≤ K|B|`). In the
    affine group the Haar doubling includes this Jacobian.
  * *Measure level.* The pigeonhole pays the mutual information between the common parameter
    and the `k`-tuple. Per coordinate, translates `a_j + cg` give `½ log(1 + kc²)`, and
    common-noise Mehler tuples `s a_j + cg` give `½ log(1 + kc²/s²)`. Over `d` coordinates the
    cost is `(d/2) log(1 + kc²/s²)`, the same law. It forces `c ≲ (B/dk)^{1/2}` for a budget `B`.
    This is §16's posterior width `k^{−1/2}` in information form. Independent-noise Mehler moves
    have no common parameter, so there is nothing to pigeonhole (§23 angle 6).
  * *Common dilations* in a scale mixture cost only `½ log(1 + kσ_λ²/σ²)`, which is `d`-free.
    But their rows are radial smears, not Bohr translates, so they give no ledger increment
    (angle 6).
* **Two `d`-free positives, and the trade-off they hit.**
  * *Counting* (e-r11 N2). With a scale-mixture ambient (`log t ~ N(0, σ²)`), independent
    `x, z ~ ν_mix` and `y = (x+z)/2`, the fraction of triples with all three points in the
    central 95% radial window is `0.90` for `σ ≥ 1` at `d = 10², 10³, 10⁴`, and `y`'s law is
    within a factor 2 of `ν_mix` on `97%` of its mass. Differences have full ambient width.
    For `σ = 0` it is `0`, and at `σ = 0.1` it falls `0.125 → 0.006`. So §18 angle 3's
    parallelogram barrier, which assumed one common shell, is lifted at constant `σ`. The
    midpoint shell `t/√2` belongs to another component (cf. erratum X7).
  * *Discrete OU on the lattice* (e-r11 N3). Rows are discrete Gaussians on `hℤ` of width `c`,
    centred at the *real* point `s·x` (§18 angle 6). The per-coordinate stationarity defect is
    `5·10⁻⁹` at `h = c` and `8·10⁻¹⁴` at `h = 0.8c` (`s = 0.6`), consistent with
    `exp(−2π²c²/h²)`. A `d`-coordinate product chain has defect `≤ 10⁻²` for `d ≤ 10⁶` at
    `h = c`. Lattice smoothness at the noise width therefore suffices, with no `d`-dependent
    refinement, given a well-rounded lattice (Theorem Q type, §12).
  * *Trade-off.* Counting wants `σ = Ω(1)`. Thm 4.9 wants `log K ≲ ℒ^{O(1)}`, i.e. relative
    translate width `c ≲ ℒ^{O(1)}/√d`, whatever the ambient. The scale mixture does not touch
    the latter.

### 71.1 Lean table

| theorem | content |
|---|---|
| `sum_kernel_transpose` | `Σ_z μ(z)(Kψ)(z) = Σ_y (K^*μ)(y)ψ(y)` |
| `sum_mul_kernel_eq_of_reversible` | detailed balance `⟹ ⟨f, Kg⟩_ν = ⟨Kf, g⟩_ν` |
| `abs_sub_kernel_pairing_le` | `|⟨μ,ψ⟩ − ⟨μ,Kψ⟩| ≤ Σ μ|ψ − Kψ|` |
| `kernel_transfer` | covariant AP plus ambient gain `⟹` gain on `K^*μ` |
| `paidTranslateAt_of_kernelPaidTranslateAt`, `kernelPaidTranslateAt_of_paidTranslateAt` | kernel paid step `⟺` paid step |
| `widthStepAt_of_kernelPaidTranslateAt`, `widthKMStep_of_kernelPaidTranslate`, `rothNumberNat_le_of_kernelPaidTranslate` | bridge into the width ledger and the `1/6` bound |

### 71.2 Angles (12)

1. **Kernel transfer and ledger bridge** (Lean; positive). Above. Moved-centre rows are
   group translates, so the covariant route needs no new ledger notion.
2. **OU as dilation plus Gaussian averaging** (exact identity).
   * `Kψ(z) = E_g ψ(sz + cg) = (ψ ∗ γ_c)(sz)`. So
     `‖Kψ − ψ‖ ≤ ‖ψ∗γ_c − ψ‖_{L^p(D_s#ν)} + ‖ψ∘D_s − ψ‖_{L^p(ν)}`.
   * A function of the direction `z/|z|` alone is exactly dilation-invariant, so the second
     term only sees radial (scale) structure, which is paid (§18 angle 9).
   * The first term is Gaussian-averaged translation stability at constant `c`, i.e. the
     `(S)`-type statement of §23. **OU therefore fixes the radial drift (as §18 found) and
     reduces the rest to the existing gap.**
3. **Common-parameter information cost** (computation; negative). `(d/2) log(1 + kc²)` for
   translates and `(d/2) log(1 + kc²/s²)` for common-noise Mehler moves: the same law.
4. **Set-level doubling in Thm 4.9** (computation; negative). Shell sumsets and Mehler Jacobians
   both give `log K ≈ c²d/2`. The Croot–Sisask pigeonhole in a non-abelian (affine) group gives
   nothing new.
5. **Raghavan's Hölder steps with covariant moves.** Lemma 4.4's Hölder is measure-relative and
   free. The A.5/A.7 regularity uses are `d`-free for mixtures. The ambient is charged in
   Thm 4.9 (angle 4). If a covariant Thm 4.9 existed, its output (an increment on `K^*μ_{A₂}`)
   would feed the 3AP density increment by `kernel_transfer` and `KernelPaidTranslateAt`.
6. **Random dilations within the mixture** (negative). They are `ν_mix`-quasi-invariant
   (TV `O(|log λ|/σ)`), with `d`-free information cost. But the rows `δ_{λz}` averaged over
   `λ` are radial segments, not Bohr translates. They detect radial structure only, which is
   already paid.
7. **Croot–Sisask with the ambient as sampling measure** (partial). Standard entropy fact:
   `D(μ‖γ) ≥ D(N(m,Σ)‖γ) = ½(tr Σ + |m|² − d − log det Σ)`. So a set `X` of ambient density `ξ`
   has `|m| ≤ √(2ℒ(ξ))ρ` and `Σ_i (λ_i − 1 − log λ_i) ≤ 2ℒ(ξ)`. Hence the covariance is within
   constant factors of the ambient's except in `O(ℒ(ξ))` directions, `d`-free. Thus `μ_X^{∗k}`
   matches a constant-width Gaussian at Hermite levels `≤ 2`. Piece constancy needs the high
   levels (§21 angle 5), so this does not close the gap.
8. **KL-cost shifting, scale-mixture analogue** (computation). Shifting the mixing variable
   costs `(Δ log t)²/2σ²`, which is `d`-free. Translation costs `π d x²` (§16). The OU scale map
   `t'² = s²t² + c²` is a `d`-free move on the mixing law. This is consistent with §18 A and
   adds no new obstruction or gain.
9. **Discrete `ℤ/N` OU via Bohr-coordinate rescaling** (numerics N3; positive bookkeeping).
   Real-centred lattice Gaussians have stationarity defect `exp(−2π²c²/h²)` per coordinate. No
   rounding of `s·φ(z)` is needed, so there is no `d`-dependent rounding error. This property
   is weaker than detailed balance; §18 B measured detailed balance separately.
10. **Brascamp–Lieb / Prékopa–Leindler for log-concave ambients** (rigorous modulo cited
    theorems; negative).
    * Prékopa–Leindler: `ν ∗ ν_θ` is log-concave, with covariance `(1+θ²)Σ` when `ν_θ` is the
      `θ`-dilate.
    * Klartag–Lehec thin shell ("Thin-shell bounds via parallel coupling", Thm 1.1, read:
      `Var|X|² ≤ Cn` for isotropic log-concave `X`), applied to `Q = xᵀΣ^{−1}x`. With a threshold
      at `d(1 + θ²/2)` and Chebyshev,
      `TV(ν, ν∗ν_θ) ≥ 1 − 4C(1 + (1+θ²)²)/(θ⁴d)`. So `θ_crit ≤ C'd^{−1/4}` for **every**
      log-concave ambient: boxes, Gaussians, convex-body Bohr models.
    * Nguyen/Wang (stated as Thm 2.3 in Fradelizi–Madiman–Wang arXiv:1508.04093, read): the
      varentropy is `≤ d`, so these ambients are flat.
    * Scale mixtures have a density that is completely monotone in `|x|²`, hence log-convex in
      `|x|²` (Bernstein). They are never log-concave unless `P` is a point mass.

    The BL/PL tools are therefore unavailable exactly where `d`-free regularity holds. This
    upgrades §70's measured Gaussian-family trade-off to the whole log-concave class.
11. **3AP counting in wide mixtures** (numerics N2; partial positive). The barrier is lifted at
    `σ ≳ 0.3–1`, `d`-free, with full-width differences. It conflicts with angle 4, not with
    Hölder.
12. **Break attempts** (heuristic computations; no counterexample to the paid step).
    * (a) For `A₁` a point and noise-sensitive `F`, pointwise covariant AP fails. So the density
      `α₁ ≥ e^{−poly ℒ}` is essential.
    * (b) Block parities: `A₁ = {z : ∏_{i∈b} sign z_i = 1 ∀ b}` with `m = ℒ²` blocks of size `d/m`
      has density `2^{−m}`. Each parity is noise-sensitive at constant `c`, since
      `((2/π) arcsin s)^{d/m} → 0`. But `μ_{A₁} ∗ 1_L` for `L` of the same type is nearly
      constant: its block correlations are products of `d/m` factors `< 1`. So it is stable.
    * (c) A radial comb of radial spacing `c²√d ρ/2` survives ambient smoothing (radial
      smearing `O(ρ)`) and is dilation-unstable for `c ≫ d^{−1/4}`. It is radial, so it is paid.

### 71.3 Status

* Lean: `KernelStep.lean`, 9 theorems; `lake build --wfail` green; audit OK at floor 1182.
* **Remaining gap (same target, sharper form).** A *covariant replacement for Thm 4.9*: an `L^∞`
  (or `L^p`, `p ≍ L`) almost-periodicity statement for `μ_{A₁} ∗ μ_{A₂} ∗ 1_S` whose cost does
  not grow like `c²d`. Any such statement with moved-centre Bohr rows gives
  `KernelPaidTranslateAt` and hence the `1/6` bound. Both natural pigeonholes cost `Θ(c²d)` per
  step: the set-level one through the Jacobian or shell expansion, the measure-level one through
  mutual information. A proof must use a different source of structure than common-parameter
  sampling.
* No novelty claimed. The identities are elementary. The thin-shell and varentropy inputs are
  cited theorems. A quick search found no covariant (Mehler-type) Croot–Sisask lemma in the
  literature.

## 72. Round 12: replacing Thm 4.9 without a shared-shift pigeonhole; a doubling barrier in Lean (2026-12-04)

**Headline.**
* **Lean, `KelleyMeka/DoublingBarrier.lean`** (6 theorems, axiom-clean, floor 1188).
  * `piFinset_add_piFinset`, `card_piFinset_add`: sumsets of boxes in `ι → ℤ` are boxes.
  * `prod_le_card_piFinset_add`, `prod_doubling_le_card_piFinset_add`,
    `pow_doubling_le_card_piFinset_add`: by Mathlib's Cauchy–Davenport in `ℤ`,
    `|∏A_i + ∏S_i| ≥ ∏(|A_i| + |S_i| − 1)`. So a box container against a shift box of relative
    width `c` has doubling `K ≥ (1+c)^d`, i.e. **`log K ≥ d log(1+c)`**. This is a formal
    lower bound for every step whose cost is a function of a set doubling constant: the
    container hypothesis of Croot–Sisask / Schoen–Sisask (Raghavan Thm 4.9), and Sanders'
    Bogolyubov–Ruzsa lemma. It makes §71's `log K ≈ c²d/2` rigorous for boxes, with
    `log(1+c)` in place of `c²/2`.
  * `annulus_dichotomy`: a gain `g` on an annulus `B₁ ∖ B₂` with `2|B₂| ≤ |B₁|` gives a gain
    `g|B₂|/2|B₁|` on `B₁` or a decrement `g/2` on `B₂`.
* **The ten-plus angles split cleanly.**
  * *Measure-relative steps are `d`-free:* Kelley–Meka sifting (dependent random choice),
    Hölder lifting, Bloom–Sisask spectral positivity, and the Kelley–Lovett–Meka grid-norm
    sifting. Each costs a power of the *relative* density and never mentions a doubling
    constant.
  * *Structuring steps pay doubling or shared-shift information:* almost periodicity (§71),
    Bogolyubov–Ruzsa, BSG and energy, and the containers needed to iterate. In box ambients the
    Lean barrier gives `≥ d log(1+c)`.
  * Every route read this round that reaches a Bohr set passes through a structuring step.
* **Corners precedent (read: Jaber–Liu–Lovett–Ostuni–Sawhney, arXiv:2504.07006).**
  * Grid-norm sifting gives density increments on unstructured `(X, D)`-sets with no
    almost periodicity. The paper says that "to this point in the argument we have made no
    use of the tools of almost periodicity".
  * But to iterate, the paper applies almost periodicity (its Thm A.1, quoting Schoen–Sisask
    Thm 5.4 via Bloom–Sisask). That gives a Bohr set of radius `r₂·εβ/(24d³d′)`, so the
    `d`-dependence returns at the structuring step, here as `d³`.
* **Sanders, Bogolyubov–Ruzsa (arXiv:1011.0107, Thm 1.1, read).** From `|A + S| ≤ K min(|A|,|S|)`,
  `(A−A)+(S−S)` contains a `d(K)`-dimensional coset progression of size `exp(−h(K))|A+S|`, with
  `d(K) = O(log⁶ 2K)` and `h(K) = O(log⁶ 2K · log log 2K)`. For `A` dense in a rank-`d` box,
  `log K ≥ d log(1+c)` (Lean, product case) or `≈ d log 2` for `S = A` (Brunn–Minkowski
  heuristic). The rank becomes `O(d⁶)`, and `h(K)` carries its own `log log`.

### 72.1 Lean table

| theorem | content |
|---|---|
| `piFinset_add_piFinset`, `card_piFinset_add` | box sumsets are boxes; cardinality is a product |
| `prod_le_card_piFinset_add` | Cauchy–Davenport for boxes |
| `prod_doubling_le_card_piFinset_add`, `pow_doubling_le_card_piFinset_add` | doubling barrier `K ≥ ∏(1 + (|S_i|−1)/|A_i|)`, `≥ (1+c)^d` |
| `annulus_dichotomy` | shell increment `⟹` outer gain or inner decrement |

### 72.2 Angles (12)

1. **KM sifting straight to a spectral/Bohr conclusion.** Sifting gives `A₁, A₂` (relative
   density `α^{O(p)}`) with `⟨μ_{A₁}∘μ_{A₂}, 1_S⟩ ≥ 1 − ε`. That is an increment of
   `μ_A∘μ_A` on `A₁ − A₂`, an unstructured set. Kelley–Meka, Bloom–Sisask and Raghavan all
   then structure it by almost periodicity plus Chang. No spectral conclusion follows from
   sifting alone: the large spectrum of `A₁` relative to its container needs local Chang
   (Lemma 4.10, radius `ρν/d²ℒ`). Negative.
2. **Kelley–Lovett–Meka grid norms / spectral positivity (via JLLOS, read).** Increments on
   `(X, D)`-sets cost `exp(−O(ℒ²))` density, which is `d`-free. Structuring them uses Thm A.1,
   radius `∝ 1/d³`. Negative for the structuring step, positive evidence that the increment
   step itself never needs `d`.
3. **Iterating on unstructured containers** (Lean barrier; negative). Replace Bohr sets by
   arbitrary containers `C`. Hölder lifting relative to `C` needs a narrow `C′` with
   `μ_C ∗ μ_{C′} ≈ μ_C`. In set form that is `|C + C′| ≤ (1+ε)|C|`, which the barrier forbids at
   constant relative width for boxes. In measure form (TV), scale mixtures achieve it `d`-free
   (§70). So the iteration must be measure-relative throughout.
4. **Dependent random choice with a Bohr-coordinate sampler; multi-shift and polynomial
   shifts.** Any sampler with a common hidden parameter pays its mutual information (§71:
   `(d/2) log(1 + kc²)`). `m` independent shifts pay `m` times that. Polynomial shifts
   `(t, 2t, t²)` either reduce to translations (`2t`) or lose the group structure (`t²` on
   `ℤ/N` expands phases). Negative.
5. **Bogolyubov via Sanders / Konyagin with explicit `ℒ`.** See the headline: the doubling
   hypothesis gives `log K ≥ d log(1+c)`, so the rank is `O((d + ℒ)⁶)`. Negative.
6. **Energy / Balog–Szemerédi–Gowers in Bohr coordinates.** BSG loses `K^{O(1)}` and gains
   only `poly(α)` (Roth-type). With `K ≥ (1+c)^d` it is useless. Negative.
7. **Croot–Lev–Pach rank on Bohr cells.** Slice rank needs `𝔽_q`-linear structure. Bohr cells
   carry `ℤ`-structure, and Behrend's construction rules out power savings in `ℤ`. No rank
   statement relative to a cell was found that avoids reproducing Behrend-compatible bounds.
   Negative (heuristic).
8. **Local-to-global regularity in the new directions only.** New directions are already
   free in the ledger (`δ_min = 1/(X₀u⁴)`, §70 angle 10). The cost is entirely old-direction,
   so a regularity lemma confined to new directions does not touch it. Arithmetic regularity
   lemmas give tower-type bounds. Negative.
9. **Direct radial/shell increment** (Lean `annulus_dichotomy`; partial).
   * For a box `B₁ = B(ρ)` and `B₂ = B(ρ(1−η))`, the mass ratio is `(1−η)^d`. It stays `≥ ½` only
     for `η ≲ log 2/d`, i.e. for thin shells.
   * Since `A ⊆ B₁` has density exactly `α` on `B₁`, the dichotomy forces the decrement branch on
     `B₂`.
   * Turning a decrement on `B₂` into an increment on a translate of a narrower Bohr set needs
     regularity at the shell scale `η ≍ 1/d`, the barrier again.
   * In a scale-mixture ambient a shell *is* a mixture component, so radial increments are paid
     (§§18, 70). Radial structure is handled; general structure is not.
10. **Spectral positivity alone (Bloom–Sisask, §21 angle 2).** Small within-copy covariance gives
    a `C₀ = 0` energy increment. Large within-copy covariance needs off-ball mass, which costs
    shrink `≍ 1/p` (`log L` per step). No change.
11. **Barrier attempt for all shift-free methods.**
    * (a) Proved (Lean) for doubling-based steps in box ambients: `≥ d log(1+c)`.
    * (b) Computed for common-parameter pigeonholes: `(d/2) log(1 + kc²)`, for Gaussian components.
    * (c) **Not provable by these means for measure-relative methods.** Sifting, Hölder and
      positivity are `d`-free, and §70 shows `d`-free TV regularity exists (scale mixtures).
      A barrier for every method would amount to a 3AP-free set violating `PaidTranslateAt`.
      None was found.

    So the barrier result is: any replacement for Thm 4.9 must be stated and proved with
    measure (TV / relative-density) hypotheses only, never set doubling or shared-shift
    counting.
12. **Counterexample attempt in the product model `[m]^d`.**
    * Behrend spheres and thick shells gain `≍ 1/θ` on a box of width `θ` meeting the sphere, so
      they are paid.
    * Product sets `A₁ × [m]^{d−1}` reduce to one-dimensional Roth increments, also paid.
    * No 3AP-free set failing the paid step was found.

### 72.3 Status

* Lean: `DoublingBarrier.lean`, 6 theorems; `lake build --wfail` green; audit OK at floor 1188.
  No new ledger step this round: the round-11 bridge (`KernelPaidTranslateAt ⟹ 1/6`) is the
  target interface, and the barrier constrains how it can be supplied.
* **Remaining gap (sharper).** A *measure-relative structuring lemma*. Its input is Kelley–Meka
  sifting output (`A₁, A₂` of relative density `α^{O(ℒ)}` in an ambient `ν` with
  `TV(ν ∗ ν_c, ν) ≤ ε` at constant `c`, and `⟨μ_{A₁}∘μ_{A₂}, 1_S⟩ ≥ 1 − ε`). Its output is an
  increment of `A` on moved-centre translates of a constant-shrink Bohr set
  (`KernelPaidTranslateAt`) with `poly(ℒ)` new frequencies. Its proof may use no set doubling
  constant and no shared-shift pigeonhole: the first costs `≥ d log(1+c)` (Lean barrier), the
  second `(d/2) log(1+kc²)` (§71).
* No novelty claimed. The barrier is Cauchy–Davenport applied coordinatewise, a standard
  observation. Papers read this round: arXiv:2504.07006 (Def. 2.1, the sifting summary,
  Thm A.1) and arXiv:1011.0107 (Thm 1.1).

## 73. Round 13: entropic doubling as the weighing-only structuring currency; product additivity in Lean (2026-12-04)

Target (from §72.3): a structuring lemma using only weights (measures), no set doubling and no
shared-shift pigeonhole. The lead was entropic doubling `H(X+Y) − H(X)` (Ruzsa; Tao
arXiv:0906.4387; Green–Manners–Tao arXiv:2306.13403; Gowers–Green–Manners–Tao arXiv:2311.05762
and arXiv:2404.02244).

### 73.1 Answers

* **(a) Is entropic doubling `d`-free for the scale-mixture ambient? No.** It is extensive,
  even though the TV-regularity of the same ambient is `d`-free (§70).
  * *Lower bound for every law on `ℝ^d`* (entropy power inequality, Shannon–Stam). Let `Y = cX'`
    with `X'` an independent copy of `X`. Then `e^{2h(X+Y)/d} ≥ (1+c²) e^{2h(X)/d}`, so
    `h(X+Y) − h(X) ≥ (d/2) log(1+c²)`. Equality holds for Gaussians. This is a one-line
    *entropic barrier*, the analogue of the Lean set barrier `d log(1+c)` (§72). Per coordinate:
    Gaussian `½log(1+c²) = 0.112` at `c = ½`; uniform box `[0,1]+c[0,1]` gives exactly `c/2 = 0.25`;
    the set barrier is `log(1+c) = 0.405`.
  * *Numerics* (`scratch/r13/entdoubling.py`, `c = ½`). The ambient is the log-normal scale
    mixture `ν = law of e^{σZ}·G`, `G` standard Gaussian on `ℝ^d`. "Doubling" means
    `h(X + cX′) − h(X)`:

    | σ | d = 10 | 100 | 1000 | 10⁴ | doubling / d |
    |---|---|---|---|---|---|
    | 0 (Gaussian) | 1.11 | 11.19 | 111.5 | 1116 | 0.112 |
    | 0.3 | 1.29 | 14.10 | 139.8 | 1406 | 0.14 |
    | 1.0 | 3.50 | 38.4 | 376.5 | 3600 | 0.36–0.38 |

    The rate *increases* with σ. Mixing does not help.
  * *Why: doubling = drift − KL* (Lean, `entDoubling_eq_drift_sub_relEnt`). For any reference `ν`,
    `H(X+Y) − H(X) = (E_{X+Y}[−log ν] − E_X[−log ν]) − KL(P_{X+Y} ‖ ν)`. The KL term is `d`-free
    for the scale mixture. By data processing (`X + cX′ = s·G` with `s² = t² + c²t′²`),
    `KL ≤ KL(law log s ‖ law log t)`. This is `0.147` (σ = 0.3) and `0.114` (σ = 1), computed in
    `scratch/r13/kl_scale.out`. The KL column in `entdoubling.out` exceeds this at `d ≥ 10³`;
    those values are quadrature error from the 400-node scale grid and are not used. The drift
    term is extensive: the sum spreads out, which costs `≈ (d/2)log(1+c²)` of `−log ν`.
    **Regularity is the KL side and is `d`-free. Doubling also charges the drift, which is
    extensive.**
  * *KM sifting outputs.* `A₁, A₂` of relative density `α^{O(ℒ)}` in `ν` satisfy
    `H(μ_{A₁}) ≥ H(ν) − O(ℒ log 1/α)`, minus a drift correction. Their doubling is at least the
    EPI bound, so it is `≥ (d/2) log(1+c²)` again: no relief.
* **(b) Is there an entropic structure theorem polynomial in entropic doubling? Not one with a
  Bohr or coset-progression conclusion in our setting.** Statements read:
  * GGMT 2311.05762 Thm 1.8 (entropic PFR, `𝔽₂ⁿ`, constant 11) and Thm 1.3. Thm 1.3 is weak PFR
    over `ℤ^D`: `|A+A| ≤ K|A|` gives `A′ ⊆ A` with `|A′| ≥ K^{−C₁/2}|A|` and `dim A′ ≤ C₂ log K`.
    The output is a *dimension* bound only, with no progression or Bohr set. At `log K ≍ d` it
    gives density `e^{−Θ(d)}` and dimension `O(d)`: worthless here.
  * GGMT 2404.02244 Thm 1.1 (torsion `m`): the cost is `(2K)^{O(m³)}` cosets. For `ℤ/N` with
    `N` prime the torsion is `N`, so it is vacuous.
  * Tao 0906.4387: entropic inverse theorem. `Ent(X₁+X₂) = Ent(X) + O(1)` implies `X = U + Z`
    with `U` uniform on a bounded-rank coset progression. The bounds are qualitative in the
    `O(1)`. With doubling `Θ(d)` the rank conclusion is `≥ Θ(d)` anyway.
  * GMT 2306.13403: entropic doubling contracts under homomorphisms. It gives skew-dimension
    and dimension results over `ℤ^D`, and PFR(`𝔽₂`) ⟹ weak PFR(`ℤ`). Strong (coset-progression)
    PFR over `ℤ` remains open (Tao's slides). The best bounds are Konyagin's
    `log^{3+o(1)} K` rank (via Sanders).
  * So every known structure theorem takes doubling as input, and that input is `Θ(d)` here.
    Polynomial-in-doubling structure would give `poly(d)` frequencies, the same as sets.
* **(c) Can it feed `KernelPaidTranslateAt` with `poly(ℒ)` new frequencies? No**, by (a) and (b).
  The input currency is already extensive in `d`.

### 73.2 Angles (12)

1. **EPI / entropic barrier** (above). Any doubling-type quantity of a `d`-dimensional
   continuous-like ambient under a constant-`c` dilate-sum is `≥ (d/2)log(1+c²)`. This is a
   barrier for *every* entropic-doubling route, whatever the ambient.
2. **Discrete analogue in Lean.** `entDoubling_prodPmf`: entropic doubling is additive over
   coordinates. In a product ambient on `(ℤ/N)^d`-type coordinates, the doubling is `d` times
   the one-coordinate doubling. This is the exact entropic twin of
   `pow_doubling_le_card_piFinset_add`.
3. **Entropy Croot–Sisask.** Sampling `k` points of `X` and matching under a shift, the entropic
   cost is the mutual information between the samples and the shift. This is the round-11 law
   `(d/2) log(1 + kc²)` (§71). It is the same quantity, so nothing new.
4. **Entropic Plünnecke–Ruzsa** (Ruzsa; Tao 0906.4387; GMT). `H(nX) − H(X) ≤ O(n)·(H(X+X′)−H(X))`
   is *linear* in doubling. It propagates an extensive input linearly, with no gain.
5. **KL cost (round 11) vs entropy cost.** Identity in Lean: doubling = drift − KL.
   Round-11 regularity costs are KL/TV, hence `d`-free. Entropic doubling adds the drift.
   *Correction to the round-13 brief's hope:* entropic doubling is not a refinement of the KL
   cost. It is the KL cost plus an extensive term.
6. **Drift-free variant.** Replace `H(X+Y) − H(X)` by `KL(P_{X+Y} ‖ ν)` (stationarity defect).
   This is `d`-free, but it is just the TV/KL regularity hypothesis already in §72.3. No known
   theorem extracts Bohr structure from it. It is the open lemma restated.
7. **Ruzsa distance relative to the ambient.** `d_ent(X, ν) = H(X − ν′) − ½H(X) − ½H(ν)`. For
   `X = ν` this is the doubling of `ν`, which is `Θ(d)` (dilate `c = 1` gives
   `(d/2)log 2 ≈ 0.35d`). Ruzsa distance to the ambient is extensive. Closed.
8. **Entropic Bogolyubov.** Bogolyubov-type statements (`2A − 2A ⊇` Bohr) route through Chang /
   Sanders with rank `poly(log K)`. At `log K ≍ d` this is `poly(d)`, as in §72. No entropic
   version improves the rank dependence on doubling below polylog. Closed.
9. **Homomorphism contraction (GMT).** Doubling contracts under `π : ℤ/N → ℤ/N` only for
   homomorphisms. Dilations `x ↦ λx` are automorphisms, so the doubling is unchanged. Projection
   to a quotient by a Bohr set is not a homomorphism. No gain.
10. **Conditioning on the scale.** Given `s`, the component is Gaussian, so the conditional
    doubling is `(d/2)log(1+c²)` exactly. Mixing over `s` adds only the `d`-free `I(s; X)`. The
    conditional structure is Gaussian (no structure to extract beyond the ball).
11. **Low-entropy sifted sets.** Could a sifting output have *lower* doubling than the ambient?
    Only by concentrating. A relative density of `α^{O(ℒ)}` loses at most `O(ℒ log 1/α)` of
    entropy. That is too little to beat `Θ(d)` when `d ≫ ℒ`, so the EPI bound still applies.
12. **Barrier scope.** The EPI barrier is unconditional for entropic doubling. It does *not*
    obstruct KL-type (stationarity) hypotheses, which are `d`-free (§70). So the barrier
    family of rounds 12–13 is: set doubling ≥ `d log(1+c)` (Lean), shared-shift information
    `(d/2)log(1+kc²)` (§71), entropic doubling ≥ `(d/2)log(1+c²)` (EPI; Lean additivity).

### 73.3 Status

* Lean: `KelleyMeka/EntropyDoubling.lean`, 6 theorems: `ent_prodPmf`, `sum_conv`,
  `conv_prodPmf`, `entDoubling_prodPmf`, `ent_eq_crossEnt_sub_relEnt`,
  `entDoubling_eq_drift_sub_relEnt`. `lake build --wfail` is green and the audit is OK at floor 1194. No new ledger step: the target interface is still `KernelPaidTranslateAt` (§71).
* **Remaining gap (sharper).** A *KL-relative (drift-free) structuring lemma*. Hypotheses:
  sifting output plus `KL(ν ∗ ν_c ‖ ν) ≤ ε`. Conclusion: `KernelPaidTranslateAt` with
  `poly(ℒ)` new frequencies. The proof must not route through any doubling quantity (set,
  entropic, or Ruzsa distance to the ambient), since all are `Θ(d)`.
* No novelty claimed. The EPI bound and entropy additivity are textbook. The drift − KL
  identity is an elementary rearrangement. Papers read (statements): arXiv:2311.05762
  (Thms 1.2, 1.3, 1.8), arXiv:2404.02244 (Thm 1.1), arXiv:0906.4387 (abstract/main theorem),
  arXiv:2306.13403 (abstract).

## 74. Round 14: dense models and transference relative to the ambient; centre-dependent frequencies in Lean (2026-12-04)

Target (from §73.3): a structuring lemma that uses only KL/TV information about the ambient.
The lead was dense-model and transference theorems, whose cost depends on the distinguisher
class and on `ε`, not on dimension.

### 74.1 Statements read

* **Green–Tao–Ziegler dense model theorem**, as stated by Reingold–Trevisan–Tulsiani–Vadhan
  (arXiv:0806.0381, Thm 1.1). Fix `ε > 0`. Then there are `k = (1/ε)^{O(1)}` and
  `ε′ = exp(−(1/ε)^{O(1)})` such that the following holds. If `ν` is `ε′`-pseudorandom against
  `F^k` (products of at most `k` distinguishers) and `g ≤ ν`, then there is a bounded `g₁` with
  `E g₁ = E g` that is `ε`-indistinguishable from `g` against `F`. Here *pseudorandom means
  indistinguishable from the constant function `1_X`*, i.e. from the uniform measure. RTTV
  (ECCC TR08-045) give a proof whose reduction is polynomial in the distinguishing probability.
* **Gowers, arXiv:0811.3103.**
  * Prop 3.7: `‖f‖₂ ≤ 1` gives `f = f₁ + f₂ + f₃` with `‖f₁‖_* ≤ Cᵢ`, `‖f₂‖ ≤ η(Cᵢ)` and
    `‖f₃‖₂ ≤ ε`, for some `i ≤ ⌈2/ε⌉`.
  * Thm 3.8: given an inverse theorem (every bounded `f` with `‖f‖ ≥ ε` correlates `c(ε)` with
    some `σ ∈ Σ`), `f = Σ λᵢσᵢ + f₂ + f₃` with `Σ|λᵢ| ≤ C ≤ C₀(η, θ)`.
  * The constants depend only on `ε` and `η`, not on `n`.
* **Impagliazzo hardcore lemma, uniform version** (Barak–Hardt–Kale; restated by Vadhan–Zheng,
  ePrint 2013/437, Thm 3.1). Multiplicative weights plus KL projections take
  `S ≥ (log N − min H(V))/ε²` rounds, i.e. `O(KL/ε²)`. This gives the optimal
  `O(log(1/δ)/ε²)` complexity blow-up.
* **Conlon–Fox–Zhao, relative Szemerédi** (arXiv:1305.5440). The majorant must satisfy a
  *linear forms condition* relative to the uniform measure on `ℤ_N`. That is weaker than
  Green–Tao's correlation condition.
* **Conlon–Fox** (arXiv:1107.4829). A Frieze–Kannan weak partition may need `2^{Ω(ε^{−2})}`
  parts, so `Θ(ε^{−2})` distinguishers is tight in general.

### 74.2 Answers

* **(a) Does a dense model of the sifted measure exist at `d`-free cost? Yes. Does its
  structured part give `KernelPaidTranslateAt`? Not at `poly(ℒ)` frequencies.**
  * Lean: `weak_regularity` and `weak_regularity_ceil` work *relative to any weight `μ`*,
    including `ν`. For any `f` with `‖f‖²_μ ≤ 1`, at most `⌈1/ε²⌉` distinguishers model `f` to
    within `ε` against the whole class. The count is independent of `X`, `μ` and `|F|`.
  * Multiplicative weights (BHK) give `O(KL(f‖ν)/ε²) = O(log(1/α)/ε²)` instead.
  * The structured part is a function of `T` distinguishers whose advantages are *additive*,
    and `ε` must be `α^{O(1)}` before the model can see a 3AP deficit. So `T = α^{−O(1)}`
    frequencies: the Roth–Bourgain regime, not `poly(ℒ)`.
  * With distinguishers = rank-`r` Bohr translates and a *multiplicative* advantage `g`,
    boosting is just the density-increment iteration (`O(ℒ/log(1+g))` steps, already in the
    ledger). Each step needs a distinguisher to exist, which is the paid step itself.
    Dense-model theorems use up distinguishers; they do not produce them.
* **(b) Does transference need `ν` to be pseudorandom? Yes, and the condition fails.** It is
  not `d`-free for scale mixtures, in any of the three forms:
  * *Relative to uniform* (GTZ, CFZ). With characters as distinguishers, `F^k` is again
    characters, so the hypothesis is `|ν̂(γ)| ≤ exp(−(1/ε)^{O(1)})` for all `γ ≠ 0`. `ν`
    violates this by design: it correlates at constant level with the old frequencies `Γ`.
  * *Relative to `ν`, density-weighted count* (weights on all three points). The normalised
    linear-forms ratio `R₀ = E_ν[ν²]/(E_ν ν)²` (the `c → 0` limit) is `(4/3)^{d/2}` for the
    Gaussian. For the log-normal scale mixture it grows like `e^{Θ((dσ)²)}`.
    `scratch/r14/linforms.py` uses Laplace asymptotics, cross-checked by quadrature at small
    `d`:

    | σ | d = 10 | 100 | 1000 |
    |---|---|---|---|
    | 0 | 1.44 | 14.4 | 144 |
    | 0.1 | 1.61 | 31.1 | 1811 |
    | 0.3 | 2.94 | 164 | 1.5·10⁴ |
    | 1.0 | 18.1 | 1681 | — |

    (entries are `log R₀`). Mixing makes it worse. This is the non-flatness of rounds 10–11.
  * *Relative to `ν`, Kelley–Meka count* `E_{x∼ν, d∼ν_c} f(x)f(x+d)f(x+2d)` with bounded `f`.
    The Cauchy–Schwarz counting lemma needs the joint law of `(x+2d, d)` to be close to
    `ν ⊗ ν_c`, i.e. stability under a *fixed* shift. For a Gaussian component,
    `TV(τ_u γ, γ) = 2Φ(|u|/2) − 1`. With `|u| ≈ 2c√d` and `c = ½` this is 0.886, 1 − 6·10⁻⁷,
    1, 1 at `d = 10, 10², 10³, 10⁴` (`scratch/r14/shift_tv.out`). The `d`-free regularity of §70,
    `TV(ν ∗ ν_c, ν)`, averages over the shift and does not give this.
  * *Correction (round 13 framing):* "KL-only" hypotheses on `ν ∗ ν_c` are not enough to feed a
    transference counting lemma. Counting needs a covariant (moved-centre) triple measure, as in
    §71.
* **(c) Does the boosting count stay `poly(ℒ, 1/ε)`? Yes, it is `⌈1/ε²⌉`, independent of `d`
  (Lean).** But `poly(ℒ)` characters forces `ε ≥ ℒ^{−O(1)}`, while a 3AP deficit only certifies
  additive advantage `α^{O(1)}`. Conlon–Fox show that `Θ(ε^{−2})` is tight for weak regularity
  in general, so no accounting improvement is available. Only multiplicative advantages (the
  Kelley–Meka currency) can give `poly(ℒ)`.

### 74.3 Angles (12)

1. **GTZ/RTTV with characters as distinguishers.** The pseudorandomness hypothesis fails for
   `ν` by design. Closed.
2. **Dense model relative to `ν`** (Lean `weak_regularity`). Exists at `d`-free cost, but with
   additive advantages.
3. **Mirror descent / multiplicative weights / entropy-regularised boosting** (BHK).
   `O(KL/ε²)` rounds; the KL is `d`-free (`log 1/α`). The model is `ν·exp(Σ ηₜφₜ)/Z`: the
   structured part is an exponential family in the `φₜ`. Same additive-advantage limitation.
4. **Gowers' Hahn–Banach with a KL/Orlicz norm.** In the `L log L(ν)` ball of radius
   `log(1/α)` the dual is `exp L`, and the decomposition's structured part is again an
   exponential family: the multiplicative-weights model. Thm 3.8 needs an inverse theorem for
   the chosen norm. For the `ν`-relative `U²` norm on windows `x + B_c`, the inverse theorem is
   `d`-free (Parseval on each window), but the frequency depends on the window.
5. **Centre-dependent frequencies are harmless** (Lean `LocalFreqPaidTranslateAt ⟺
   KernelPaidTranslateAt`). An averaged increment over moved centres, each with its own
   `Λᵢ, δᵢ, θᵢ`, gives one paying centre. So local-character "patchwork" distinguishers feed
   the ledger, bridged to `rothNumberNat_le_of_localFreqPaidTranslate`.
6. **Impagliazzo hardcore.** Equivalent to the dense model (RTTV). Density `δ = α`, count
   `O(log(1/α)/ε²)`. Same as 3.
7. **Conlon–Fox–Zhao relative removal.** Needs the linear forms condition relative to uniform:
   fails. Relative to `ν`, density-weighted: `log R₀ ≍ d` (Gaussian) or `≍ (dσ)²` (mixture).
   Closed.
8. **Kelley–Meka-weighted counting.** Needs fixed-shift stability: `TV → 1` like
   `2Φ(c√d) − 1`. Only moved-centre (Mehler) triple measures avoid this (§71). Open.
9. **Arithmetic regularity in new directions only.** `ν` does not depend on the new directions,
   so there it is the classical lemma with a `d`-free count, as found in round 12
   (§72: new directions are free). All cost is in the old directions.
10. **Multiplicative-advantage boosting.** This is the density-increment iteration with
    `O(ℒ/log(1+g))` steps (ledger). It reduces to the existence of the per-step distinguisher,
    which is circular.
11. **Talagrand / transportation-cost for scale mixtures.** `T₁` is equivalent to Gaussian
    concentration of Lipschitz functions (Bobkov–Götze). `|X| = t|G| ≈ t√d` fluctuates by
    `≈ σ√d`, so any `T₁/T₂` constant is `≳ dσ²`. For untruncated log-normal scales, `|X|` is
    not sub-Gaussian at all. KL `≤ ε` then gives transport distance only `≲ σ√(dε)`, which is
    extensive. Closed.
12. **Barrier attempt for transference routes.** Additive-advantage routes need `Θ(ε^{−2})`
    pieces in the worst case (Conlon–Fox, for graphs). With `ε = α^{O(1)}` that is
    `α^{−O(1)} ≫ poly(ℒ)`. Fixed-shift counting pays `TV ≈ 1`. Density-weighted counting pays
    `e^{Θ(d)}`. This is a barrier for *the method's accounting* only. It is not a theorem about
    3AP-free sets: no 3AP-free set realising the Conlon–Fox lower bound was constructed.

### 74.4 Status

* Lean: `KelleyMeka/DenseModel.lean`, 8 theorems. `wip_self_nonneg`, `wip_energy_step`,
  `weak_regularity` and `weak_regularity_ceil` are the abstract dense model over any weight,
  with count `⌈1/ε²⌉`. `paidTranslateAt_of_localFreqPaidTranslateAt`,
  `localFreqPaidTranslateAt_of_kernelPaidTranslateAt`,
  `localFreqPaidTranslateAt_iff_kernelPaidTranslateAt` and
  `rothNumberNat_le_of_localFreqPaidTranslate` cover centre-dependent frequencies, bridged to
  the `1/6` bound. `lake build --wfail` is green and the audit is OK at floor 1202.
* **Remaining gap (sharper).** A *multiplicative-advantage local distinguisher*. From
  Kelley–Meka sifting output in `ν`, find a family of moved centres `yᵢ`, each with `poly(ℒ)`
  local frequencies `Λᵢ` (which may depend on `i`), whose averaged count beats `(1+g)α`. That
  is `LocalFreqPaidTranslateAt`. The counting behind it must use a moved-centre triple measure,
  because fixed-shift transference fails (`TV → 1`) and density-weighted transference costs
  `e^{Θ(d)}`. Dense-model and boosting machinery supply the iteration and the bookkeeping at
  `d`-free cost, but not the distinguisher.
* No novelty claimed. The energy-increment lemma is Frieze–Kannan / TTV. The centre-dependent
  bridge is an averaging (mediant) argument.

## 75. Round 15: local (moved-centre) analysis toward `LocalFreqPaidTranslateAt`; deficit-centre bridge in Lean (2026-12-04)

Target: `LocalFreqPaidTranslateAt` (§74), counted with a moved-centre triple measure (§71),
starting from Kelley–Meka sifting output in the scale mixture `ν`.

### 75.1 Statements read

* **Chang–Sanders local Chang lemma**, as stated in Bloom–Sisask arXiv:1810.12791,
  Lemma 6.6. Take `B = Bohr(Γ, ρ)` regular of rank `d` and `X ⊆ B`. There is `Λ` with
  `|Λ| ≪ δ⁻² log(2/μ_B(X))` and a radius `ρ′ ≫ ρνδ²/(d² log(2/μ_B(X)))` such that
  `|1 − γ(t)| ≤ ν` for all `γ ∈ Spec_δ(μ_X)` and all `t ∈ Bohr(Γ ∪ Λ, ρ′)`.
* **Bloom–Sisask Thm 6.7** (almost periodicity relative to Bohr-compatible measures). Needs
  `|A + S| ≤ K|A|`. Gives a radius `ρδη^{1/2}/(d²d′)` with
  `d′ ≪ mε⁻² log²(2/δη) log(2K) + log(1/μ_B(S))`.
* **Bloom arXiv:1405.5800.**
  * Thm 5.1: `|Λ| ≤ 2¹⁶ L(τ)(να)⁻¹`. If `B″` has `(4|Λ|)⁻¹`-control of `Λ`,
    `|(2B″ + B) \ B| ≤ 2⁻¹⁷ να|B|` and `|(B″ + B′) \ B′| ≤ 2⁻⁴ exp(−24 L(τ)L(να))|B′|`,
    then some translate has `|(A − x) ∩ B″| ≥ (1 + 2⁻¹⁶ν)α|B″|`.
  * Lemma 5.2 (`B̂(γ) ≥ |B|/2` from control) and Lemma 5.3 (control from
    `|(B + B′) \ B| ≤ cε|B|`).
  * §7: Bourgain regularity, `||B_{ρ(1+κ)}| − |B_ρ|| ≤ 2⁶ d|κ| |B_ρ|` for `|κ| ≤ 2⁻⁶/d`.
* **Maximal functions.**
  * Stein–Strömberg (Ark. Mat. 1983): Euclidean-ball maximal operator, `L^p` bounds
    dimension-free for `p > 1` (Stein), weak (1,1) `O(n)`.
  * Aldaz (Ann. Math. 2011): for cubes the weak (1,1) constant `→ ∞`.
  * Criado (arXiv:0907.4326, Thm 1.1): for finite measures with radially decreasing density,
    `C_{μ,p} > c αⁿ` for `1 ≤ p < p₀`.

### 75.2 Findings

1. **Local flatness: the old directions are absorbed by the centre's own component** (positive,
   `d`-free). Let `ν` be the log-normal scale mixture and let the window be a Gaussian of
   relative width `θ` at a typical centre `y` (`|y| = t√d`). The local ambient `ν·w_y` is
   then KL-close to **one** Gaussian window at the moved centre `y(1 − θ²)`, of width
   `θt√(1 − θ²)` (posterior-mode component `t′² = t²(1 − θ²)`). Convexity bound,
   `scratch/r15/window2.out`, `d = 10 … 10⁵`:

   | θ | σ = 0.3 | σ = 1 |
   |---|---|---|
   | 0.5 | 0.17 → 0.389 | 0.43 → 0.389 |
   | 0.25 | 0.043 → 0.069 | 0.067 → 0.069 |
   | 0.1 | 0.0067 → 0.0102 | 0.0097 → 0.0102 |

   The values saturate in `d`, at `≈ 1.0 θ²` for small `θ`. Gaussian windows are closed under
   products, so this holds at every scale (multiscale / wave-packet form).
2. **Average control is `d`-free** (positive). The increment in Bloom's Thm 5.1 and Lemma 5.2
   uses only `B̂″(γ) ≥ |B″|/2`, i.e. an average of `|1 − γ(t)|` over `B″`, not a supremum.
   Take `B″` Gaussian at relative width `r` of the window and `γ ∈ Spec_{1/8}(window)`, i.e.
   `|ξ| ≤ 0.325/w`. Then `E|1 − γ(t)| ≤ 2π·0.325·√(2/π)·r ≈ 1.63 r`, independent of `d`.
   New frequencies need `(4|Λ|)⁻¹`-control, which costs `δ ≍ 1/poly(ℒ)`. That is allowed in
   new directions.
   *Not checked:* whether the `1/d²` in Lemma 6.6 comes only from pointwise control and
   regularity in Sanders' proof. I did not re-derive it line by line.
3. **Obstruction: the local window must also be convolution-regular** (Bloom's
   `|(2B″+B) \ B| ≤ 2⁻¹⁷ να|B|`, with `B` the local window).
   * *Single Gaussian windows* fail at constant width:
     `KL(γ_w ∗ γ_{rw} ‖ γ_w) = (d/2)(r² − log(1+r²))`. At `r = ¼` this is
     0.0094, 0.094, 0.94, 9.4, 94 at `d = 10 … 10⁵` (`window.out`). This needs
     `r ≲ (να)^{1/2} d^{−1/4}`: the round-11 log-concave barrier, now local.
   * *Scale-mixture windows* are regular (`d`-free, §70), but they lose local flatness. By the
     Gaussian product formula, component `s` of the window has its centre at
     `−yθ²s²t²/(t′² + θ²s²t²)`. The centres spread along `ŷ` by `≈ 2θσ_w√d` window widths.
     The convexity bound to a single window is `0.15, 1.1, 10, 101` (`σ_w = 0.1`) and
     `0.97, 9.3, 92, 921` (`σ_w = 0.3`) at `d = 10 … 10⁴` (`mixwindow.out`; upper bounds).
   * So locally the conflict is concentrated in **one direction, the radial direction `ŷ` at
     the centre, together with scale**.
4. **Local three-window count.** Take `x ∼ N(y′, w²I)` and `u ∼ N(0, c²w²I)`. The triple
   `(x, x+u, x+2u)` then has *exact* marginals on three concentric windows of widths `w`,
   `w√(1+c²)` and `w√(1+4c²)`. One-point terms vanish when `h` is balanced on each window.
   * Unequal densities on the three windows give an increment on one of them. These are
     constant-width concentric windows, so the increment is paid; this is the local form of the
     round-12 annulus dichotomy.
   * A two-point term means `h` correlates with its own `g_{cw}`-smoothing. That gives an
     increment on sub-windows of relative width `c` at moved centres, which by item 1 is
     `d`-free (sketch).
   * A three-point term means a large local `U²` norm, which by Parseval on the window gives a
     local large spectrum.
5. **Local Chang dimension.** At level `η ≍ α` (Roth-type), Chang plus average control is
   `d`-free, with dimension `α⁻² log(1/α)`: the Bourgain regime. `poly(ℒ)` needs Kelley–Meka
   sifting plus structuring *inside the window*. That is Bloom–Sisask Thm 6.7, which needs
   `|A + S| ≤ K|A|` in a `d`-dimensional window, so the round-12 barrier
   (`K ≥ (1+c)^d` for boxes) and the round-11 information cost apply unchanged. *Local
   windows do not lower the structuring cost.*
6. **Pigeonholing over centres** (Lean). `heavy_deficit`: a global deficit `η` puts `η/2` of
   the expected mass on centres with local deficit `η/2`. There is no shared shift and the
   only loss is a factor `2`.
7. **Bourgain's local increment, re-read.** The regularity width `|κ| ≤ 2⁻⁶/d` is intrinsic to
   flat rank-`d` windows. Per-centre frequencies do not change it.
8. **Multiscale / wavelets.** Gaussian wave packets (window × character) are self-similar
   under products, so item 1 holds at every scale. Each scale's convolution step pays item 3.
9. **Stopping time / Calderón–Zygmund.** Maximal-function selection relative to `ν` is
   exponentially costly near `p = 1`: Gaussians and Gaussian scale mixtures have radially
   decreasing densities, so Criado's theorem applies. But the ledger needs one good centre,
   not a maximal inequality, and `heavy_deficit` makes the selection at factor 2. Closed as
   unnecessary.
10. **Toy numerics** (`scratch/r15/toy.out`). Setup: `ℤ/N`, `N = 100003`, random rank
    `d = 1 … 6` Bohr sets with `|B| ≈ 6000`, greedy 3AP-free `A` (random order and centre-out
    order). Best translate ratio `|A ∩ (y + P)|/(α|P|)` at `θ = ½`:

    | Order | no new frequency | one new frequency (top 30 Fourier coefficients) |
    |---|---|---|
    | random | 1.02–1.9 | 1.7–4.8 |
    | centre-out | 1.4–5.0 (radial structure) | — |

    Constant-width increments exist in every toy. *Caveat:* `|P| ≤ 107` at `d = 6` (`θ = ½`),
    so maxima are noisy, and this size cannot test the scaling in `d`.
11. **Break attempt.** A deficit carried by frequencies inside the window's dual ball
    (`|ξ| ≲ 1/w`, the old directions) produces a two-point smoothing increment (item 4).
    Radial (Behrend-type) structure produces a concentric-window increment. So a
    counterexample would need a deficit carried only by new frequencies whose structured part
    has `≫ poly(ℒ)` dimension at every centre. None was found.

### 75.3 Status

* Lean: `KelleyMeka/LocalDeficit.lean`, 4 theorems: `heavy_deficit`,
  `exists_deficit_centre`, `weighted_sum_le_of_forall` and
  `localFreqPaidTranslateAt_of_deficitCentres`. The last says that a moved-centre global
  deficit plus a per-centre step (local deficit ⟹ local increment with that centre's own `Λᵢ`)
  gives `LocalFreqPaidTranslateAt`, and hence the `1/6` bound via §74.
  `lake build --wfail` is green and the audit is OK at floor 1206.
* **Remaining gap (sharper).** The per-centre step at level `poly(ℒ)`: a *local
  Kelley–Meka structuring lemma*. On a moved-centre window it must turn a local deficit into a
  local increment with `poly(ℒ)` new frequencies. Its counting must tolerate the one-direction
  (radial `ŷ`) plus scale discrepancy between the convolution-regular window (a scale
  mixture) and the locally flat window (a single Gaussian), and it must use no set doubling
  inside the window. Everything else in the local chain is `d`-free: the selection of centres
  (Lean), local flatness, average control, and the two-point and concentric increments.
* No novelty claimed. The Gaussian product algebra and the Markov selection are elementary;
  the cited lemmas are as read above.

## 76. Round 16: per-centre structuring on hybrid and axial windows (Dec 4, 2026)

**Target.** The per-centre poly(ℒ) structuring step left open in §75: at each moved centre, find poly(ℒ) new frequencies and a paid increment without set doubling, using hybrid windows (Gaussian in the d−1 tangential directions, scale mixture only along ŷ and scale).

**Progress (Lean, `KelleyMeka/AverageControl.lean`, 8 theorems, axiom floor 1206 → 1214).** An average-form control toolkit: `avgCtrl μ γ = Σ μ(x)‖1−γ(x)‖`, subadditive under products of characters (`avgCtrl_mul_le`, `avgCtrl_prod_le`), invariant under inversion (`avgCtrl_inv`), `re Σ μγ ≥ Σμ − avgCtrl` (`re_sum_ge_of_avgCtrl`), and the average-form Bloom Lemma 5.2 (`avg_form_lemma52`): average control ≤ 1/8 for γ₀, γ₁ and ≤ 1/(4|Λ|) for each λ give `re Σ μ·(γ₀γ₁⁻¹∏τλ) ≥ ½Σμ`. This is dimension-free and has no Bohr-set or regularity hypothesis. It is **not** bridged into `localFreqPaidTranslateAt_of_deficitCentres`: the per-centre increment hypothesis is still open (see the gap below), and an unconditional bridge would just restate that hypothesis.

**Line-by-line check of the 1/d² (Sanders math/0605520 Prop 4.2, used as Bloom–Sisask 1810.12791 Lemma 6.6).** Prop 4.2 = Lemma 4.3 + Lemma 4.4.
1. *First factor d: regularity, not max-vs-average.* Lemma 4.4 (δ′ ≫ δ/(dk)) goes through the localized Rudin inequality (Lemma 4.12). It replaces β by β̃ = β_{(1+κ)δ} ∗ β_{κδ/L}^{∗L} (L = 2k) and needs (eq. (3)) \hat{g dβ̃} = (1+O(κd))\hat{g dβ}, and (eq. (6)) the ratio μ(B_{(1+κ)δ})/μ(B_δ) close to 1. So κ ≪ 1/d. This is a flat-Bohr boundary cost.
2. *Second factor d: max-vs-average.* Lemma 4.3 / 4.8(2) via Lemma 3.5 and Lemma 3.2 (‖(y+β)−β‖ ≪ dδ′/δ) give control "for all x ∈ B(Γ∪Λ, δ′)", i.e. pointwise.
So the 1/d² does **not** come only from max-vs-average. Exactly one of the two factors does.
3. *Gaussian windows (continuum model).* Both factors go away. A Gaussian is exactly β₀ ∗ β′^{∗L}, with β′ Gaussian of relative width κ, Lκ² ≤ 1 and β̂′ > 0. So β̃ = β with no ratio, and Claim 1 of Lemma 4.12 goes through. That gives κ ≍ 1/√k ≍ ε/√log(‖f‖₂/‖f‖₁). For γ ∈ {|β̂′| ≥ 1/3}, average control under a sub-window of relative width s is ≤ 1.18·s/κ (d-free), whereas pointwise control on ℓ² balls costs √d. The same holds for 2-D axial mixtures ∫N(aŷ, vI)dπ when all scales are ≥ Lκ²w². **No novelty claim.** Sanders' later "relative entropy" form (arXiv:1011.0104, Lemma 3.5 = [San10, Lemma 4.6]) is already stated for an arbitrary probability measure μ and is d-free; the d only enters when the spectrum is pushed into a Bohr set (Lemma 3.6 = [San10, Cor. 6.4]). Our remark is a re-reading of that, specialised to Gaussian windows.

**Hybrid windows, (a)–(c).**
- (a) *Flatness: yes, d-free.* The hybrid contains the round-15 best single component, so the local KL is ≈ θ² (0.069 at θ = .25). The ŷ/scale mixture adds only a 1-D factor.
- (b) *Regularity under the smoothing actually used: no.* The local KM/Bloom increment (Sanders Lemma 5.2 in measure form) needs TV(β ∗ β′ ∗ β′, β) ≤ c·α, where β′ is the increment window. β′ has to have all d old directions at width θρ, because that is the P in `KernelPaidTranslateAt`. So the smoothing cannot be chosen radial. The tangential part then costs KL = ((d−1)/2)(2r² − log(1+2r²)) (scratch/r16/numerics.out: 3.6 at d = 10³, 361 at d = 10⁵, r = .25). Average form does not help, because this condition is already an average (a TV) condition. *Comet* windows (centres sliding along ŷ with scale) are pushed off their line by √d·r² widths (19.8 at d = 10⁵).
- (b′) *2-D axial isotropic mixtures F = {∫N(aŷ, vI)dπ(a, v)} do pass.* F is exactly closed under products with ν's centred components and under isotropic Gaussian smoothing. By data processing, TV(W ∗ β′ ∗ β′, W) ≤ TV(π shifted, π), which is d-free: 0.059 / 0.032 / 0.016 / 0.008 for a log-scale spread of 2 / 4 / 8 / 16 (numerics.out). Bloom Lemma 5.1's counting-measure Parseval puts weight β² on the wrong shell (single Gaussian: KL(β²/Z ‖ β) = (d/2)(log 2 − ½) ≈ 0.0966d). It has to be replaced by the measure form of Sanders Lemma 5.2, ⟨(χ_A−α)∗β′, ((χ_A−α)dβ)∗β′⟩. Expanding that form needs only TV(β∗β′∗β′, β), and on F that is d-free. **So on F, three things are d-free: flatness, regularity, and the ℓ²→ℓ∞ increment.**
- (c) *Local KM structuring: still fails, at one identified step.* Sifting (round 12), average-form Chang (above), spectral positivity, and the Lemma 5.2/5.3 increment are all d-free on F. The step that is not is the **almost-periodicity step** (Bloom–Sisask Thm 6.7 / Croot–Sisask). It is needed because Chang applied directly to the sifting output has to run at level η ≍ εα (the spectrum mass Σ_{ξ≠0}\hat μ_{A1}\bar{\hat μ_{A2}}|\hat1_A|² ≥ εα²/2 is spread at that level). That gives (εα)^{-2}·poly(ℒ) frequencies, not poly(ℒ). AP produces a dense T for which Chang at level ½ gives log(1/μ(T)) frequencies. Its shared-shift sampling pays an information cost that does not depend on the window shape: conditioning on the k sample scales gives I(t; samples) ≥ (d/2)log(1 + c²Σ s_i^{-2}) − (k/2)log d − O(k). With k = 16 and c = .5 that is ≈ 750 at d = 10³ and 8·10⁴ at d = 10⁵. Covering by coarse buckets in old directions costs (√d/ε)^d. Shrinking S to an ℓ² ball of radius εcw makes μ(T) ≈ e^{−d log(1/ε)}. So log(1/μ(T)) ≳ d in every variant tried.

**Other angles (at least 10 in total).**
- Tangential-only AP: shifts in m ≪ d directions cost (m/2)log(…), but leave the other d−m directions uncontrolled, while P needs all of them.
- 2-D reduction: done above. The whole flatness/regularity conflict reduces to (a, v), but the AP cost does not reduce, because it is a per-coordinate information statement.
- Counterexample attempt with purely tangential new-frequency structure: a slanted Behrend set, the shell of the ellipsoid Q = |φ_Γ|² + (φ_λ − ⟨a, φ_Γ⟩)², ‖a‖₂ = 1. Q has eigenvalues 1 (×(d−1)) and (3±√5)/2. A sub-window meeting the surface sees thickness-scale density as in round 12, so it is paid. Not a counterexample. Rounding a non-integer slant a to a character costs √d·θρ, but that is never needed.
- Ratio-form increment on F: this needs A's relative density to be uncorrelated with the 2-D level sets (axial coordinate × tangential radius) of β∗μ. Non-uniformity gives shell increments (round-12 annulus dichotomy), with a d-dependent precision (≈ 1/(r²√d)). Tentative.
- Average-form Chang–Sanders, tangential-only smoothing, comet windows, Bloom 5.1 vs Sanders 5.2 weighting, numerics to d = 10⁵: all above.

**Precise remaining gap.** A *dense almost-period lemma* inside a d-dimensional window: given A₁, A₂ of relative density α^{O(ℒ)} in a window of F, find T with log(1/μ(T)) = poly(ℒ) such that μ_{A1}∗μ_{A2} is ε-almost invariant (in L^p(μ)) under T − T. By the information bound it must avoid shared-shift sampling in the old directions. Everything else in the per-centre step is d-free on F.

Scratch (uncommitted): scratch/r16/{sanders.pdf, sanders.txt, numerics.py, numerics.out}.

## 77. Round 17: the dense almost-period lemma (Dec 4–6, 2026)

**Target.** In a d-dimensional axial-mixture window, almost periods T (or a weight τ) with log(1/μ(T)) = poly(ℒ) for μ_{A₁}∗μ_{A₂}∗1_S, without sampling a shared shift in the old directions (the §76 gap).

**Outcome: no breakthrough.** We searched the literature: the exponent-1/6 bound with a log log loss is Raghavan, arXiv:2603.27045 (2026), and we found nothing that removes that loss. The round produced:
- a sharper and corrected account of where the log log comes from;
- a proved separation between per-shift and convolution almost periods;
- a reduction of the target to two precise lemmas (G1 and G2 below).

**Lean (axiom-clean, floor 1214 → 1221).**
- `AlmostPeriodBarrier.lean` (4 theorems): the Hammersley–Chapman–Robbins drift bounds `chapman_robbins`, `chiSq_ge_of_drift` and `drift_le_tv`, plus a centring lemma.
- `ConvolutionAP.lean` (3 theorems):
  - `sum_symm_sub_eq_second_diff`: for a symmetric τ, the convolution error is an average of second differences, so first-order drift cancels;
  - `abs_conv_sub_le_avg`: the convolution error is at most the average per-shift error;
  - `weight_ge_third_of_avg_ge_half`: a mixture with |bᵢ| ≤ 1 and average ≥ ½ puts weight ≥ ⅓ on components with |bᵢ| ≥ ¼. So the ½-spectrum of a scale mixture is governed by its bulk scales.
- Not bridged to `localFreqPaidTranslateAt_of_deficitCentres`: the per-centre step is still open.

**Statements read this round.**
- Raghavan arXiv:2603.27045:
  - Prop 4.2: rank +O(ℒ⁴); radius ≥ Ω((c/2dℒ)^{O(log σ)}ρ).
  - Proof of Thm 1.4: J = O(ℒ) steps, d ≤ O(ℒ⁵), ρ_J ≥ exp(−O(ℒ log ℒ)), μ(B′)μ(B″) = exp(−O(ℒ⁶ log ℒ)).
  - Thm 4.9 (Croot–Sisask): already in *convolution* form, ‖μ_X^{(k)}∗μ_A∗μ_M∗1_L − μ_A∗μ_M∗1_L‖_∞ ≤ ε. It needs |A+S| ≤ K|A| and is applied with S = B⁷ ⊆_{c/d} B⁶.
  - Lemma 4.10: radius ρν/(d²ℒ(ξ)).
- Sanders arXiv:1011.0104: Lemma 3.5 (μ-relative Chang entropy) and Lemma 3.6 = [San10, Cor 6.4], μ_B(B′) ≥ (η/2dk)^{O(d)}(1/2k)^{O(k)}.
- Schoen–Sisask arXiv:1408.2568: Thm 2.1, Thm 5.1 (L^∞ form, |A+S| ≤ K|A|) and Thm 5.4 (radius ρεη^{1/2}/(d²d′)).

**Accounting (correction).**
- The log log in Raghavan is log(1/ρ_J) = O(ℒ log ℒ), coming from a per-step radius factor (c/2dℒ)^{O(log σ)}.
- The ledger (`KernelPaidTranslateAt`: lam₀ ≤ θ) needs the *old-direction* width to shrink by at most a constant per step. New directions may have widths ≥ δmin.
- So the d-loss **and** every ℒ-polynomial loss in the old-direction radius must go.
- **Correction to §76:** the average-form Chang on Gaussian windows is d-free, but its old-direction width is ∝ κ ≍ 1/√k ≍ ε/√ℒ. That alone fails lam₀, costing log ℒ per step. §76 called it "d-free" without flagging this.
- *Graded dissociativity* (S_m = {|β̂| ≥ 3^{-|m|}}, so κ = 1) does not help: the s-parts then have norm up to √k window units, giving the same 1/√k.

**Main structural finding: per-shift versus convolution almost periods.**
- *Per-shift (first order).* Almost periods pay Fisher information. Chapman–Robbins / Cramér–Rao give χ²(f_t‖f) ≥ |t|²/s² for any f with covariance ≤ s²I. A typical shift from a sub-window of relative width c has |t|² = c²d·w², so per-coordinate scale ε/√d is forced (scratch/r17/ap.out: log 1/μ_S(T) = 129 at d = 100 and 2405 at d = 10³, c = .25, ε = .1).
- *Convolution (second order).* Almost periods with a symmetric τ pay only second differences. For a Gaussian, KL = (d/2)(r² − log(1+r²)) (χ² = 6.1 at d = 10³, r = .25). For axial scale mixtures χ²(f∗τ‖f) **saturates in d**: 0.053 / 0.060 at d = 10³ / 10⁴ (log-spread 4) and 0.027 / 0.030 (log-spread 8). Meanwhile the per-shift Cramér–Rao bound grows linearly (186 at d = 10⁴) (scratch/r17/conv.out).
- The increment step only uses the convolution form. Raghavan Thm 4.9 outputs it.
- **Correction to an unpublished draft from the paused run:** the drift barrier rules out per-shift almost periods only. It does not rule out the target.
- *Where Croot–Sisask pays.* Its proof pigeonholes on single shifts, Σ_{t∈S}|A∩(A−t)|^m ≥ |S|(|A|²/|A+S|)^m. For a window-profiled A this is E_t e^{−m|t|²/4w²}, which forces c ≲ 1/√(md). Rescaling by k-fold convolution needs k ≳ md, at cost k²ε^{-2}ℒ ≳ m²d²ℒ.
- So the d enters through the proof, not the statement.

**Angles (19).**
1. LP/duality τ costed by KL(τ‖ν): convolution form, fine for window-shaped f; the dual certificate gives no structure (reduces to G1/G2).
2. Shifts drawn from the window: importance weights have variance e^{χ²}, which is per-shift and extensive.
3. Per-point coupling shifts: KL(W∗σ‖W) is d-free on mixtures, but this yields smoothing, not invariance under structured shifts.
4. Spectral almost periods via average Chang: level εα gives α⁻² frequencies, and the old width is 1/√k (G2).
5. Schoen–Sisask L^∞: per-shift via Thm 2.1, needs doubling, radius loss 1/d².
6. OU / hypercontractivity: Mehler needs a dilation, which is not a group map in ℤ/N.
7. Polynomial method: no ℤ/N analogue (Raghavan §1; Behrend).
8. Kelley–Meka spread without almost periodicity: Raghavan's iterated sifting still calls Thm 4.9.
9. Information barrier: Chapman–Robbins (Lean), per-shift only.
10. Numerics: ap.out, conv.out.
11. 3AP-freeness inside the search: used only through sifted L^p mass; Behrend-type sets can be window-smooth, so there is no per-shift gain.
12. Two-scale (old directions via mixture randomness, new via sampling): shifts in ℤ/N do not split; restricting new phases still leaves old coordinates; conditioning on an old cell costs (d/2)log.
13. Recursion on dimension: Bohr rank only grows; passing to GAPs/APs costs size exponent 1/d.
14. 𝔽_qⁿ import: subgroups make per-shift = convolution (|A+V| free). Windows separate the two forms. The entire ℤ/N loss sits in that gap.
15. Chaining (Dudley/Talagrand): uniform control over a shift cloud costs γ₂(B₂^d) ≍ √d. Croot–Sisask needs density, not uniformity.
16. Fisher/Hessian separation: positive (Lean + numerics, above).
17. Mixture size amortisation: μ(∫B_θ dπ) ≥ w·θ^d, so weight loss is additive, not ×d. But the increment may live on small components (Markov cannot choose which).
18. Graded dissociativity: old width still 1/√k.
19. k-fold rescaling of the Croot–Sisask output: k ≳ md, extensive.

**Precise remaining gap.**
- **(G1) Measure-form Croot–Sisask by ensemble certification.**
  - Setting: A₁ and A₂ of density α^{O(ℒ)} in an axial-mixture window.
  - Find τ, a Bohr mixture with bulk old width ≥ lam₀·w and poly(ℒ) new frequencies at widths ≥ 1/poly(ℒ), with ‖τ∗μ_{A₁}∗μ_{A₂}∗1_S − μ_{A₁}∗μ_{A₂}∗1_S‖_∞ ≤ ε.
  - The proof must certify invariance for a d-dimensional cloud of shifts at once, never pigeonholing on a single shift.
- **(G2) Entropy-to-Bohr conversion with O(1) old-width loss.** The best known is (η/2dk) (flat); on Gaussian windows it is 1/√k.

Both are needed. Neither is known to be false. Scratch (uncommitted): scratch/r17/{ap.py, ap.out, conv.py, conv.out, rag.txt, san11.txt, ss.txt}.

## 78. Round 18: (G1), convolution-form almost periods without single-shift pigeonholing (Dec 7, 2026)

**Target.** (G1) from §77. Given A₁, A₂ of density α^{O(ℒ)} in an axial-mixture window, find τ with bulk old width ≥ lam₀·w and poly(ℒ) new frequencies, such that ‖τ∗f − f‖ ≤ ε for f = μ_{A₁}∗μ_{A₂}∗1_S.

**Outcome: (G1) is not proved.** It is reformulated exactly (Lean), and the routes asked for are each pinned to one of two costs:
- the counting-measure Parseval/Bessel constant K ≥ 2^{d/2}, or
- a circularity.

**Lean (`PairingTV.lean`, 4 theorems, floor 1221 → 1225).**
- `sum_conv_pairing`: the convolution/pairing exchange.
- `sum_filter_le_half_sum_abs`: if Σg = 0, every partial sum of g is at most ½Σ|g|.
- `sum_filter_pos_eq_half_sum_abs`: equality holds on {g > 0}.
- `abs_conv_pairing_sub_le_tv`: for f(x) = Σₐ ν(a)1_S(a+x) and Στ = 1, |τ∗f(0) − f(0)| ≤ ½Σ|ν∗τ − ν|.

By the equality case, this bound is sharp uniformly in S. **So (G1) in the uniform-in-S pointwise form is exactly: the difference measure ν = μ_{A₁}∘μ_{A₂} is τ-smooth in total variation.** This is the form the 𝔽_qⁿ Kelley–Meka step is stated in, e.g. |⟨μ_V∗μ_{A₁}∗μ_{A₂}, 1_S⟩ − ⟨μ_{A₁}∗μ_{A₂}, 1_S⟩| ≤ ε (Wigderson's exposition of almost periodicity). The window part of ν is TV-smooth with no dependence on d on axial mixtures (§§76–77).

**Angles (12).**
1. *Croot–Sisask sampling with the averaged second-difference functional: circular.*
   - With F_a(x) = m⁻¹Σg(x−aᵢ), we have F_{a+t}(x) = F_a(x−t), so E_{t∼τ}F_{a+t} = τ∗F_a. That is just the estimator for τ∗f.
   - Its variance is controlled with no dependence on d, but certifying τ∗f ≈ f needs an outside smoothness input.
   - Croot–Sisask gets that input only from shifted samples landing back in A, which is a per-shift event (§77).
2. *Heat semigroup / Dirichlet form.*
   - ‖P_s f − f‖₁ ≤ (s/2)‖Δf‖₁.
   - The window part costs ‖ΔW‖₁ = √(2d)/w² for a Gaussian (141 at d = 10⁴), but only O(1/spread) for a smooth scale mixture (by parts in v).
   - In ℤ/N, however, an old-direction heat kernel is convolution with a Bohr measure carrying arbitrary new phases, so it cannot be applied to f's new structure separately.
   - In the GAP model there is no fibre to separate, and Bohr → GAP costs d^{−d}.
3. *Poincaré / log-Sobolev on the mixture.* These control first-order (Fisher) quantities, i.e. per-shift costs, not the second-order cancellation. The mixture's Poincaré constant is set by its largest scale, which is free of d but irrelevant here; log-Sobolev fails for a wide log-scale law.
4. *Fourier side: τ̂ ≈ 1 on Spec in L²-average, with Chang on new directions only.*
   - The L² average is counting Parseval, and TV ≤ η√K with K the counting doubling.
   - Rényi-2 effective sizes give K = 2^{d/2} for a Gaussian, and ≥ 2^{d/2}/spread for a mixture, because the smallest scale dominates (the wrong-shell effect of §76; scratch/r18/routes.out).
   - The resulting Chang dimension is K ε⁻² ℒ.
5. *Measure-relative L²(W).*
   - Characters are not orthogonal there: ⟨γ, γ′⟩_W = Ŵ(γ − γ′).
   - The Bessel constant is ‖Ŵ‖_{ℓ¹} ≍ 1/(max relative density), which is e^{Θ(d)}, the same K.
6. *Matrix / Rudelson concentration.* The operator-norm error of the empirical convolution operator is a sup of empirical Fourier errors over the d-dimensional frequency blob. Chaining gives √(d/m), so m ≳ d.
7. *Density-increment fallback.* Large averaged second differences force Laplacian mass of ν, hence a correlation at level ≥ ε/√K outside {τ̂ ≈ 1}. Chang at that level costs K ε⁻² ℒ.
8. *Fourier sampling (Croot–Laba–Sisask, arXiv:1103.6000, Thm 1.2).*
   - The statement gives a Bohr set of rank Cp/ε² and radius cε, with **no d** (per-shift, error ε‖f̂‖_{ℓ¹}).
   - For f = μ_{A₁}∗μ_{A₂}∗1_S, ‖f̂‖_{ℓ¹} ≤ (|S|/|A₂|)^{1/2} ≍ α′^{−1/2}, so the rank is α^{−O(ℒ)}.
   - Lesson: radius loss is not intrinsic to almost periodicity. It can be traded for rank. This is relevant to (G2).
9. *Bounded VC-dimension (Sisask, Discrete Analysis 2018).* This gives Bohr-uniform continuity of 1_A∗1_{−A} with radius cεη^{1/2}/m in the whole group. It needs bounded VC-dimension, which general A₁, A₂ lack.
10. *Reducing (G1) to (G2), or back.* (G2) plus a d-free Bessel inequality would give (G1). (G1) in TV form does not give (G2). The common core is a measure-relative Bessel/Parseval bound with a d-free constant.
11. *Tight wave-packet frames (proposal, not checked).* Tensor products of tight 1-D Gabor frames are tight, so their frame bound is 1 in any d. Their elements are modulated windows at moved centres, which matches `KernelPaidTranslateAt`. A "Chang lemma for a tight wave-packet frame" is the most promising next angle. Untested; no claim.
12. *Bridge.* Not attempted, because (G1) is open.

**Precise remaining gap.**
- (G1) ⟺ (Lean, uniform in S) TV(τ∗μ_{A₁}∘μ_{A₂}, μ_{A₁}∘μ_{A₂}) ≤ ε, for structured τ (bulk old width ≥ lam₀·w, poly(ℒ) new frequencies).
- Every Fourier route pays the counting Bessel constant K ≥ 2^{d/2}.
- Every sampling route either pays the per-shift cost or is circular.
- The needed new ingredient: a spectral decomposition adapted to the window whose Bessel/frame constant is free of d (candidate: tight wave-packet frames), plus a Chang-type entropy bound for it.

**Statements read.** Croot–Laba–Sisask arXiv:1103.6000 (Thms 1.2, 6.1, 6.2); Sisask arXiv:1003.2978 (Props 1.1, 1.3); Sisask, *Convolutions of sets with bounded VC-dimension* (abstract and main statement); Wigderson's almost-periodicity exposition (Thm 1.2, the pairing form). Scratch (uncommitted): scratch/r18/{routes.py, routes.out}.

## §79. Round 19: window-adapted frames, modulated windows, and the Hosseini–Kelley–Lovett TV almost periods (Dec 7, 2026)

**Progress first.**
- New Lean file `Erdos142Lean/KelleyMeka/WindowFrame.lean` with 5 theorems, all axiom-clean (floor 1225 → 1230):
  - `isParseval_delta`: Parseval families exist on any finite set.
  - `parseval_transport`: if φ is Parseval and ν > 0, the atoms √ν·φᵢ are Parseval for the χ² norm Σh²/ν. The frame bound is exactly 1 in every dimension, which settles step 1 of the round-19 brief.
  - `sum_abs_le_sqrt_mass_mul`: Σ|h| ≤ √(Σν)·√(Σh²/ν), so TV ≤ √χ².
  - `sum_abs_sq_sub_sq_le`: Σ|a² − b²| ≤ ‖a − b‖₂‖a + b‖₂. This is the Hellinger step of HKL's Lemma 9.
  - `tv_modulated_le`: Σ_y|τ∗(νχ)(y) − ν(y)χ(y)| ≤ TV(τ∗ν, ν) + (Σν)·avgCtrl τ χ. **A modulated window νχ is an approximate eigenvector of τ∗ in total variation, with an error that does not depend on d** once ν is TV-smooth and χ has small average control.
- **Prior art found:** Hosseini–Kelley–Lovett, *Improvements and barriers on the Bogolyubov–Ruzsa theorem*, arXiv:2612.03344 (Dec 2 2026), Thm 2.
  - For A ⊆ 𝔽₂ⁿ of density α there is a subspace V of codim O(ε⁻⁴log³(2/α)) with ‖τ_vφ_A^{∗2} − φ_A^{∗2}‖₁ < ε for all v ∈ V.
  - In any finite abelian group the same holds with a Bohr set of rank d′ = O(ε⁻⁴log³) and radius Ω(ε/d′).
  - The method is Lee's exponential approximation (π ∝ e^{λφ_A∗g}), then exponential Croot–Sisask sampling, then L² almost periods of √π, then Chang.
  - **So the TV form of almost periodicity is proved in global groups at Croot–Sisask-type cost.** It is not an intrinsically harder target than the pairing form. This corrects the round-19 working worry. Round 18 claimed only the equivalence, which stands.

**Angles (13).**
1. *Existence of a frame with no dependence on d.* Yes, by transport (Lean). Wilson bases (Daubechies–Jaffard–Journé, SIAM J. Math. Anal. 1991) are orthonormal, and so are their tensor products. The canonical tight Gabor frame S^{−1/2}g in finite groups (Feichtinger–Kozek–Luef, arXiv:math/0703228) is tight. Balian–Low rules out Gaussian Gabor frames at critical density. Oversampled non-canonical Gaussian frames have bounds A^d and B^d. **Verdict: existence is not the obstacle.**
2. *Gaussian wave packets as approximate eigenvectors of τ∗: barred.*
   - For a packet of relative width θ and Gaussian τ of relative width r, ⟨τ∗ψ, ψ⟩/‖ψ‖² = (1 + r²/2θ²)^{−d/2}.
   - At (θ, r) = (½, ¼) the defect is 0.45 at d = 10 and 0.997 at d = 100 (scratch/r19/cert.out).
   - So the coefficients of τ∗h cannot be read off τ̂ at the packet frequencies unless r ≲ θ√(2/d).
3. *Heisenberg-type barrier for every translation-invariant L² certificate.*
   - In counting L², τ∗ is the Fourier multiplier τ̂, and ‖τ∗g − g‖²/‖g‖² = E_{|ĝ|²}|1 − τ̂|².
   - For g localized at scale w in d dimensions, the L² mass of ĝ sits at |ξ| ≍ √d/w (uncertainty: E|x|²·E|ξ|² ≥ d²/16π²). The certificate is then small only for r ≲ 1/√d.
   - This is a heuristic for general g, and exact for Gaussians.
   - Numerics on an isotropic log-scale mixture W (spread e⁴, r = ¼), scratch/r19/hell.out:
     - TV(τ∗W, W) = 0.004, 0.006, 0.007, 0.03 at d = 10, 10², 10³, 10⁴ (Monte Carlo; the d = 10⁴ value is noisy).
     - The Hellinger certificate 1 − ⟨τ∗√W, √W⟩ = 0.007, 0.08, 0.32, 0.61.
   - **TV/χ² smoothness of mixtures is d-free, but no counting-L² mechanism (frames, Parseval, Chang on √π) can see it.**
4. *"Poly(ℒ) atoms carry the mass": impossible.* The window's centres form a d-dimensional cloud, so ≥ 2^d packets of width ½ are needed (cert.out). The right target is per-centre frequency sets modulo the old blob.
5. *Per-centre localisation with measure-level atoms (Lean, `tv_modulated_le`).*
   - Replacing L² packets by the measures ν·χ restores approximate diagonality with no dependence on d.
   - Superposing gives: if ‖μ_{A₁}∘μ_{A₂} − Σ_j c_j νχ_j‖₁ ≤ ε, then TV(τ∗·, ·) ≤ Σ|c_j|(TV(τ∗ν, ν) + avgCtrl τ χ_j) + 2ε.
   - **So TV-(G1) reduces to an ℓ¹-sparse relative Fourier expansion** of the difference measure against window-modulated atoms, with Σ|c_j| = O(1) and χ_j generated by poly(ℒ) new frequencies plus the old blob.
   - Open. The naive ℓ¹ mass ‖f̂‖_{ℓ¹} ≍ α′^{−1/2} (round 18, angle 8) is far too large.
6. *Gaussian packets vs Wilson basis.* The two are equivalent for this purpose: both are L² systems, so angles 2–3 apply to both. Wilson's real-valued, compactly concentrated atoms do not change the multiplier defect.
7. *Operator-valued Chang (noncommutative Khintchine).* The constant is √log(dim), and dim ≥ #atoms ≥ 2^d, so the cost is √(d log 2): 26 at d = 10³.
8. *Croot–Laba–Sisask radius↔rank trade.* This needs the ℓ¹ coefficient mass: e^{Θ(d)} in a packet frame, α′^{−1/2} in Fourier. **No gain.**
9. *A frame tight only on the bulk scales.* Within each scale the atoms are packets, so angle 2 applies scale by scale. The mixture's smoothing is off-diagonal in scale (§77), so a scale-diagonal frame cannot capture it.
10. *HKL in the local (relative-to-window) setting.*
    - Lemma 8 (Lee) holds verbatim for any reference density, with no dependence on d.
    - Lemma 9 has two d-sensitive steps: (i) the orbit pigeonhole, which is per-shift and is the single-shift cost of §77; and (ii) the Hellinger→Parseval→Chang step on √π, which is an L² certificate and falls under angle 3.
    - So a local HKL needs TV-native replacements for both.
11. *Local exponential approximation π = νe^h/E_νe^h.*
    - TV(τ∗π, π) splits into a per-shift term for the factor e^h and a term Σ F|τ∗ν − ν| for the window.
    - The window term is weighted by F ≤ e^λ with λ = 8ℒ/ε. With Cauchy–Schwarz it is ≤ √(E_νF²)·√χ², and E_νF² can be e^{Θ(λ)}. Open.
12. *HKL Thm 4 barrier* (no fixed number of convolutions gives codim O(log 1/α) for TV almost periods). This does not bear on us: we need poly(ℒ), not O(ℒ).
13. *Bridge to `localFreqPaidTranslateAt_of_deficitCentres`.* Not attempted; (G1) local is still open.

**Corrections.**
- §78 angle 11 called tight wave-packet frames "the most promising next angle". Existence holds (Lean), but every L² frame mechanism fails at the certificate step (angles 2, 3, 6, 9). Its value is negative: it identifies L²-type certification as the barrier.
- The TV form is achievable in global groups (HKL). The open part is local, i.e. relative to a d-dimensional window with O(1) old-width loss.

**Precise remaining gap.** Local TV-(G1) would follow from either of:
- (a) an ℓ¹-sparse relative Fourier expansion of μ_{A₁}∘μ_{A₂} against modulated windows νχ_j, with Σ|c_j| = O(1) and poly(ℒ) new generators (angle 5 plus Lean `tv_modulated_le` would then finish); or
- (b) a local HKL in which the Hellinger/Chang step is replaced by a TV-native certificate, and the orbit pigeonhole by convolution-form sampling.

Then (G2) (entropy→Bohr with O(1) old-width loss) still remains.

**Read.**
- Hosseini–Kelley–Lovett arXiv:2612.03344: Thms 2–4, Lemmas 8–9, and the proof of Thm 2.
- Feichtinger–Kozek–Luef arXiv:math/0703228 (abstract and main statements).
- Daubechies–Jaffard–Journé 1991 (statement).

Scratch (uncommitted): scratch/r19/{cert.py, cert.out, hell.py, hell.out, br.pdf, br.txt}.

## §80. Round 20: a local Hosseini–Kelley–Lovett, lemma by lemma (Dec 7, 2026)

**Progress first.**
- New Lean file `Erdos142Lean/KelleyMeka/LocalHKL.lean` with 5 theorems, all axiom-clean (floor 1230 → 1235):
  - `gibbs_sum_le`: Σφ log(π/φ) ≤ Σπ − Σφ for π > 0.
  - `lee_upper_rel`: **HKL Lemma 8's upper bound relative to an arbitrary reference probability ν > 0.** For π = νeʰ/Z, Σ(φ − π)h ≤ KL(φ‖ν). No dimension enters.
  - `kl_le_log_of_le`: KL(φ‖ν) ≤ log R when φ ≤ Rν (R = 1/α′ for μ_A of relative density α′ in a window).
  - `tv_conv_contract`: ℓ¹ contraction under convolution, for HKL Thm 2 Step 2.
  - `affinity_avg_le_conv`: the averaged per-shift Hellinger affinity is at most the affinity of the convolution.
- Together these make HKL Lemma 8 and Thm 2 Steps 1–2 local-ready in Lean form, with the window ν as reference.
- **Numerics locate the remaining d-cost exactly.**
  - It sits in the orbit pigeonhole of Lemma 9, and only because the M samples share one shift.
  - For a single window sample, the shift-density loss is the convolution ratio (τ∗ν)(c)/ν(c). On log-scale mixtures it is 0.00 at d = 10², 10³ and 10⁴ (scratch/r20/orbit3.out, scale grid of 1000 points).
  - For an i.i.d. M-tuple with a common shift it is ≈ 0.022·d (2.1 / 22.3 / 227.5 at M = 50, r = ¼). For Gaussian windows it is exactly d·ψ(Mr²), with ψ(x) = ½log(1+x) − x/(2(1+x)), which importance sampling confirms (orbit2.out).

**HKL audit (from scratch/r19/br.txt): which steps are local-ready.**

| HKL step | Local-ready? | Note |
|---|---|---|
| Lemma 5 (Chang) | with loss | Bohr-relative Chang (Sanders): rank +O(log 1/δ), radius ÷ d². This is (G2). |
| Lemmas 6, 7 (Jensen, Hoeffding) | yes | |
| Lemma 8 (Lee) | **yes (Lean upper bound)** | `lee_upper_rel` with reference ν; KL ≤ log(1/α′) by `kl_le_log_of_le`. The maximiser exists by compactness, as in HKL (not formalised). |
| Lemma 9: Hoeffding → pointwise exp-moment → E‖f_a − f‖₂² < η² | yes | pure averaging |
| Lemma 9: orbit pigeonhole | **no** | i.i.d. common-shift tuples lose Θ(d) in log-density (numerics) |
| Lemma 9: Parseval/Chang on √π | **no** | per-shift L² certificate; Jensen gap (§79 angle 3, Lean `affinity_avg_le_conv`) |
| Thm 2 Step 1 (Lee → ‖φ_A^{∗2} − φ_A∗π‖₁ ≤ 2log(1/α)/λ) | yes | self-adjointness; A₁ ≠ A₂ fine |
| Thm 2 Step 2 (triangle + ℓ¹ contraction) | **yes (Lean)** | `tv_conv_contract` |
| Lemma 10 (bilinear Hoeffding) | yes | independent batches |
| Lemma 11 / Thm 3 (cubic estimator) | **no in ℤ/N** | the cubic term moves by 3t, and 3t = t needs characteristic 2 (HKL get a p-dependence over 𝔽_pⁿ) |

**Angles (14).**
1. *i.i.d. common-shift pigeonhole (HKL/Croot–Sisask as written).*
   - log(1/T-density) = d·ψ(Mr²) on Gaussians and ≈ 0.022d on mixtures (M = 50, r = ¼). Linear in d on mixtures too.
   - This loss enters Chang's rank, so it adds c·d_j per step: the rank grows geometrically unless c ≲ 1/ℒ.
   - At small x, ψ(x) ≈ x²/4, which forces r ≲ (ℒM²)^{−1/4}: a per-step radius loss polynomial in ℒ. Over J = O(ℒ) steps that is exp(−O(ℒ log ℒ)), **exactly the log log**.
   - So local HKL as written reproduces Raghavan's loss structure; only the exponents differ.
2. *Single-offset convolution ratio.* d-free on mixtures (orbit3.out). The convolution form costs nothing for one sample; the d-cost comes from tensorising M samples with a common shift.
3. *Common-offset sampling (a = c + b, one random offset).* The shift cost becomes the single-sample ratio, which is free. But E h_a = h then needs μ_A = law(c) ∗ φ_b, i.e. A already smooth along law(c). Circular: this is (G1).
4. *Independent shifts per sample.* Circular (§78): E_t F_{a+t} = τ∗F_a.
5. *Two-sided (second-difference) pigeonhole a₀ ± t.* The first-order terms cancel, but the curvature term −M|t|²/s² is deterministic. The cost is d·½log(1 + 2Mr²), which is worse.
6. *Blockwise composition* (TV(τ₁∗τ₂∗π, π) ≤ TV₁ + TV₂). Over d/k blocks each block needs error εk/d, so M ∝ d². Worse.
7. *Jensen gap (Lean `affinity_avg_le_conv`).* On mixtures, convolution H²/2 is 0.0001–0.003 at spread e⁴, r = ¼, while the averaged per-shift value is 0.008 / 0.08 / 0.33 / 0.61 at d = 10 / 10² / 10³ / 10⁴ (jensen.out). Every certificate that averages per-shift f-divergences is an upper bound by convexity, and its d-cost is exactly this gap.
8. *"TV ≈ Hellinger after reweighting".* H² ≤ TV ≤ √2·H always, with no d. So this avenue targets an inequality that is already free; the cost is per-shift vs convolution, not TV vs Hellinger. **Correction to the round-20 brief's framing.**
9. *Bounded ratio / near log-concave after Lee.* π/ν ∈ [e^{−λ}, e^{λ}] with λ = 8ℒ/ε, a ratio of α^{−O(1/ε)}. And h = λφ_A∗g is not concave. The bounded ratio is useful only in Lee's KL step (`kl_le_log_of_le`).
10. *Bounded likelihood ratio μ_A/ν ≤ 1/α′ on the bulk.* Its true role is KL ≤ log(1/α′) in Step 1. It does not imply smoothness: ν(1 + cos ξx) has ratio 2 and is smooth only if τ̂(ξ) ≈ 1, so spectral input is needed.
11. *ℓ¹ / atomic-norm Chang.* There is no ℓ¹ Parseval: ‖τ_vπ − π‖₁ is not a function of |π̂|. An atomic version is route (a), which stays open.
12. *Route (a) through Lee's Riesz products.* ‖(eʰ)^‖_{ℓ¹} ≤ e^{‖ĥ‖_{ℓ¹}} with ‖ĥ‖_{ℓ¹} ≲ λα′^{−1/2}. Hopeless.
13. *Bulk scales only, tail paid in TV.* Per-sample cost ∝ 1/s_i², so restricting to the bulk lowers the constant but stays linear in d (orbit3 uses a continuous log-uniform law).
14. *Pre-smoothed Lee class H = {λφ_A∗τ″∗f}.* h becomes τ-smooth in sup with error λ·TV(τ∗τ″, τ″), but Step 1 then approximates τ″∗ν₁₂ only. Circular.

**Corrections.**
- §79's mixture TV value at d = 10⁴ (0.03) was an artifact of the scale grid (200 points).
  - With 1000 or 4000 grid points the value is 0.0075 / 0.0072 (scratch/r20/grid.out), i.e. flat in d as at d ≤ 10³.
  - §79's Hellinger values at d = 10⁴ use the same grid and may also be inflated. The qualitative growth at d ≤ 10³ stands (jensen.out reproduces it).
- scratch/r20/orbit.out (plain Monte Carlo) is biased by rare aligned shifts. It is superseded by the importance-sampled orbit2/orbit3, which match the Gaussian formula to ≤ 1.5% at d ≥ 100.

**Precise remaining gap.** Local HKL now reduces to one sampling lemma.
- Needed: a family {h_a} with:
  - h_{a+t} = τ_t h_a, E h_a = h, and a pointwise exp-moment ≤ 1 + η²;
  - a good-tuple shift set whose τ-log-density loss is o(d_j/ℒ) at constant relative radius.
- The two obvious designs both fail: i.i.d. tuples pay Θ(d), and common offsets are circular.
- Separately, the Hellinger/Chang step must be replaced by a direct certificate for the Hellinger distance of the convolution (the Jensen gap).
- Then (G2) remains. The bridge was not attempted.

**Read.** HKL arXiv:2612.03344 (Lemmas 5–11, Thms 2–3, the proofs). Raghavan arXiv:2603.27045, intro (the radius-dilation remark). A prior-art search found no local (Bohr-relative) TV almost-periodicity result. No novelty is claimed.

Scratch (uncommitted): scratch/r20/{orbit.py/.out, orbit2.py/.out, orbit3.py/.out, jensen.py/.out, grid.py/.out}.

## §81. Round 21: the local-HKL sampling lemma, and a per-shift barrier (Dec 7, 2026)

**Progress first.**
- New Lean file `Erdos142Lean/KelleyMeka/SamplingBarrier.lean` with 6 theorems, all axiom-clean (floor 1235 → 1241):
  - `sum_sub_shift_eq`: shift invariance of sums.
  - `sum_sq_sqrt_shift_eq`: ‖τ_t√π − √π‖₂² = 2 − 2·BC(π, τ_tπ).
  - `affinity_le_of_le`: π ≤ Rν ⇒ BC(π, τ_tπ) ≤ R·BC(ν, τ_tν).
  - `le_exp_mul_of_tilt`: a Lee tilt π = νeʰ/Z with 0 ≤ h ≤ λ has π ≤ e^λν.
  - `per_shift_forces_window_affinity`: if ‖τ_t√π − √π‖₂ ≤ η, then 1 − η²/2 ≤ R·BC(ν, τ_tν).
  - `tv_mixture_le`: TV of mixtures ≤ TV of the mixing weights (data processing).
- **Per-shift barrier.** HKL Lemma 9 certifies each good shift t by ‖τ_t√π − √π‖₂ ≤ 2√2η. Its π is a Lee tilt of the window, so π ≤ e^λν. The Lean chain then forces BC(ν, τ_tν) ≥ e^{−λ}/2 for every certified shift, **whatever the tuple law**.
  - For a Gaussian window this means |t|² ≤ 8(λ + log 2). At constant relative radius r, the certified set has log τ-density ≈ −(d/2)[log(dr²/8λ′) − 1 + 8λ′/(dr²)] once d > 8λ′/r².
  - At r = ¼: λ = 100 gives 0 at d ≤ 10⁴, −5.9·10⁴ at d = 10⁵ and −1.7·10⁶ at d = 10⁶ (scratch/r21/barrier.out).
  - **So the round-20 target, a sampler losing o(d/ℒ) at constant radius, cannot be met by any sampler whose output is per-shift once d ≫ λ/r².** The obstruction is the per-shift form of the output, not the design of the sampler.
  - This is consistent with Bloom–Sisask's remark (arXiv:2309.02353) that the integer case has an extra Bohr-size loss of about dℒ(α), "responsible for losing two logs". No novelty is claimed.
- **Mixture certificate (`tv_mixture_le`).** If ν = Σ_u ρ(u)K_u with τ∗K_u = K_{u+r²} (the Gaussian semigroup), then TV(τ∗ν, ν) ≤ TV(ρ(· − r²), ρ). That is a one-dimensional quantity, so it is free of d. This proves the d-free TV smoothness of scale mixtures seen numerically in rounds 17–20.

**Angles (13).** Numerics are exact closed forms over mixing grids (no Monte Carlo over shifts): scratch/r21/designs.out and equicorr.out.
1. *Per-shift barrier* (Lean + barrier.out): above. It is inactive iff d ≲ 8λ′/r² = O(ℒ/(εr²)).
2. *Common latent scale* (correlated tuples; one shared scale, i.i.d. directions).
   - Loss at M = 50, r = ¼: 0.39 / 3.4 / 42 / 610 at d = 10 / 10² / 10³ / 10⁴. The i.i.d. Gaussian figure is d·ψ(Mr²) = 3.3 / 33 / 330 / 3297.
   - Better by a factor of 5–8, but still linear in d.
   - Its estimator also concentrates around φ_{A_s}∗g (one shell) rather than φ_A∗g, so the exp-moment fails.
3. *Equicorrelated, antithetic, negatively dependent or determinantal tuples.*
   - With correlation c, the cost per coordinate is ψ(Mr²/(1 + (M−1)c)): 1.25 at c = −0.018, 0.33 at c = 0 and 0.0032 at c = 0.5. Negative dependence and repulsion **raise** the cost.
   - Positive c lowers it, but the exp-moment needs λ²(1/M + c) ≲ η², i.e. Mc ≲ 1. That caps the diagonal variance at about 2, leaving a cost ≥ d·ψ(Mr²/2).
4. *Radius r/√M plus a k-fold convolution.*
   - Common scale at radius r/√M costs 0.002 / 0.006 / 0.013 / 0.18, which is nearly free.
   - But reaching radius r needs k ≈ M summands, and per-shift errors add by the triangle inequality. The second-order cancellation a symmetric τ would give is exactly what per-shift certificates cannot see (§80 angle 7).
   - η → η/k forces M → Mk², with no fixed point.
5. *Independent shifts per sample coupled through one shared measure (optimal transport).* The exact covariance h_{a+t} = τ_t h_a is lost. With only law-level covariance, the output is an estimator of τ∗h, which is circular (§78).
6. *Gaussian interpolation (Slepian / smart path)* between the common-shift and independent-shift estimators. Both endpoints already satisfy Hoeffding, and covariance holds only at the common endpoint, so the shift cost is untouched.
7. *Lee tilt of the sampling law.* Paying the shift in KL relative to the window gives E log LR = −M·KL(ν‖τ_tν), which is M d r²/2 on Gaussians: the same quantity. Importance weights also break the exp-moment unless they are bounded.
8. *Multiscale / renormalisation.* The barrier holds scale by scale (|t| ≤ s√(8λ′) at bulk scale s), and telescoping adds errors linearly.
9. *Decoupling (de la Peña).* Decoupled copies with independent shifts are not translates, so covariance is lost (as in angle 5).
10. *Common offset with a mixed diagonal variance.* The loss is −0.01 to −0.003 at every d, i.e. free: the anisotropic variance that τ adds along the diagonal is absorbed by the diagonal mixture. But concentration needs A smooth along the offset law, which is circular (§80 angle 3).
11. *The mixture certificate* (`tv_mixture_le`): proved and d-free for the window. Consequence: TV-(G1) for a Gaussian-semigroup family ⟺ μ_{A₁}∘μ_{A₂} is TV-close to κ∗W with W a semigroup scale mixture. The ⇐ direction is `tv_mixture_le` plus `tv_conv_contract`; ⇒ takes κ = ν₁₂ and averages. This is an exact reformulation, not a proof.
12. *Convolution-Hellinger certificate directly.* By joint convexity, H²(κ∗τ∗W, κ∗W) ≤ H²(τ∗W, W), which is ≤ the mixing-law term, so the Jensen gap closes exactly on κ∗W. Lee's π = ν·eʰ/Z is a product, not a convolution of that kind. Open.
13. *Rank-threshold reading.* For d ≲ λ/r², the i.i.d. sampler's loss d·ψ(Mr²) ≤ (λ/r²)·½log(Mr²) is additive O(ℒ log ℒ/ε) in rank, so local HKL is fine there. Raghavan's iteration reaches d = O(ℒ⁵) ≫ λ. **A per-shift route without log log would need total rank O(ℒ/ε)**, an 𝔽_qⁿ-type (PFR-strength) rank control in ℤ/N.

**Corrections.**
- §80 said the d-cost sits in the orbit pigeonhole "only because the M samples share one shift". That is right for the i.i.d. sampler at every d. But once d ≫ λ/r², even an ideal sampler fails, because Lemma 9's output is per-shift (angle 1).
- The round-21 target, as stated ("good shifts lose only o(d/ℒ) at constant radius"), is therefore unattainable for per-shift certificates in that range.

**Precise remaining gap.**
- The local sampling lemma must output a **convolution** certificate directly. Needed: a structured τ′ (bulk old width ≥ lam₀·w, poly(ℒ) new frequencies) with H(τ′∗π, π) ≤ η, for π the Lee tilt νeʰ/Z, or for any π with ‖μ_{A₁}∗(φ_{A₂} − π)‖₁ small.
- A sufficient form: π is TV-close to κ∗W (W a semigroup scale mixture). `tv_mixture_le` then finishes.
- Then (G2). The bridge was not attempted.

**Read.** Bloom–Sisask arXiv:2309.02353 (Lemma 8 and its remark on the dℒ loss); Croot–Laba–Sisask arXiv:1103.6000 Thm 1.2 (re-checked); HKL arXiv:2612.03344 Lemma 9 (re-read for the certificate form).

Scratch (uncommitted): scratch/r21/{designs.py/.out, barrier.py/.out, equicorr.out}.

## 82. Round 22: direct convolution certificates (2026-12-07)

**Progress first.**
- **Lean** (`ConvCertificate.lean`, 6 theorems, axiom-clean):
  - `donsker_varadhan`: s·E_w g ≤ KL(w‖P) + log E_P e^{sg} (finite form, via `gibbs_sum_le`).
  - `kl_tilt_le_of_opt`: Lee's maximiser satisfies KL(π‖ν) ≤ KL(φ‖ν) ≤ K, with no d-dependence (0 is in the class).
  - `tv_product_split`: τ′∗(νF) − νF = τ′∗(ν(F(·−t) − F)) + F·(τ′∗ν − ν), i.e. commutation term + weighted window term.
  - `indicator_crossing`, `card_band_le_one`, `threshold_crossing_le`: averaged over m thresholds spaced by η,
    the pairing loss ⟨ν, 1[g ≥ c] − τ∗1[g ≥ c]⟩ is ≤ P_{x∼ν, t∼τ}(|g(x+t) − g(x)| ≥ η) + 1/m (co-area / random threshold).
- **Counterexample families to TV-(G1) at constant radius** (d-free, but cost a power of ℒ in the radius):
  - *Anisotropic second-order bias* (scratch/r22/aniso.out). A = {R ≤ ½ − δ}, R = share of |x|² on half the coordinates;
    μ_A∘μ_A under an isotropic blur. TV lower bound (1-D statistic, noise ≈ 0.008):
    K = 10: 0.015 (r = ¼), 0.05 (r = ½); K = 40: 0.03, 0.105 — flat in d from 10³ to 10⁴, ≈ 0.05·r²·√(2K).
    A covariance-adapted blur cures it (0.008–0.019).
  - *Cubic tilt as a model Lee density* (scratch/r22/cubic.out). π_θ = ν·exp(θΣh(x_j/s))/Z, h = clip(u,−4,4)³.
    At d = 10⁴: K = 10: Gaussian blur 0.10 / 0.30 (r = ¼ / ½), self-similar 0.175 / 0.22;
    K = 40: Gaussian 0.19 / 0.58, self-similar 0.34 / 0.42 (d = 10³ similar).
    Theory ≈ 0.36·r²·√(2K): cumulants of order ≥ 3 are unchanged by a Gaussian blur, while the variance grows.
    Quartic tilts survive in difference measures (odd cumulants cancel when A₁ = A₂).
  - **Consequence:** the uniform-in-S TV form of (G1) forces r² ≲ ε/√K, a radius loss polynomial in ℒ, i.e. the log log.
    Structured (Bohr/Gaussian-shaped) τ′ cannot match higher cumulants. Lazy blurs ((1−p)δ₀ + pγ) are TV-close
    but put bulk at 0, which violates the ledger.
- **Pairing form survives these examples.** In KM, S = {μ_A∘μ_A ≥ (1+ε)·window} and ν₁₂ sits deep inside S.
  With g = log(μ_A∘μ_A / window∘window), the window's own per-shift variation cancels, and on the tilted
  families the per-shift change of g is ~ √(2K)·r (θ ~ √(K/d)), which is d-free. `threshold_crossing_le` turns this
  into a pairing bound once the sifting picks a random threshold.

**Angles (13).**
1. *Structure theorem π ≈ κ∗W* (then `tv_mixture_le`): false in TV at constant radius for tilted families (above).
2. *Lee maximisation over a pre-blurred class {τ′∗g}*: circular (needs τ′ first), or an energy increment that pays the K-cost (round 18).
3. *Few-character h / hypercontractivity* (checked carefully). Lee's h = λφ_{A₁}∗g is not few-character; making it so
   needs a spectral approximation of φ_{A₁}∗g, which has the K-cost. Even granting k = O(ℒ/ε²) characters,
   `tv_product_split` leaves (a) a commutation term, d-free when χ_j(t) ≈ 1 on supp τ′ (δ ≲ ε²/ℒ), and (b) a weighted
   window term E_π|τ′∗ν/ν − 1|. By `donsker_varadhan` with KL ≤ K, (b) needs the window likelihood ratio uniformly
   within γ of 1 off mass e^{−K/ε}; scale mixtures fail at the edges of the mixing law, forcing r ≲ √(γε/K). Also needs
   the new phases independent of the old coordinates off mass e^{−K/ε}. Verdict: polynomial radius loss.
4. *Fibre/complement product decomposition*: needs equidistribution with exponentially small exceptional mass. Open, no route.
5. *Rank-threshold restart*: rank never decreases, and the per-step increment ℒ⁴ ≫ λ.
6. *Bloom–Sisask rank bound*: gives the same O(ℒ⁴)-per-step rank; does not reach the threshold λ/r².
7. *Spectral gap / Metropolis*: rejection rate = averaged per-shift TV, so per-shift again (§81 barrier).
8. *Stein's method*: first-order (score) quantity, d-extensive pointwise; for scale mixtures reduces to the mixing-law shift.
9. *de Bruijn / Fisher information*: same as 8; d-extensive unless reduced to `tv_mixture_le`.
10. *Covariance-adapted blur*: cures second-order bias (aniso.out) but not third/fourth cumulants (cubic.out).
11. *Self-similar (scale-matched) blur*: better at r = ½ for large K, still ≈ 0.4 TV; no constant-radius cure.
12. *Hellinger via joint convexity*: same obstruction as TV (H ≥ TV²/2-type comparison).
13. *Pairing / random threshold* (Lean `threshold_crossing_le`): survives all examples; reduces to (G1-rel) below.

**Corrections.**
- §81 used λ = O(ℒ/ε). In the KM application A₁, A₂ have density α′ = α^{O(ℒ)}, so K = log(1/α′) = O(ℒ²) and
  λ = 8K/ε = O(ℒ²/ε). The rank threshold is ≲ ℒ²/(εr²), still far below rank O(ℒ⁴) per step; conclusions unchanged.
- The round-22 target in its TV/Hellinger form ("H(τ′∗π, π) ≤ η at constant radius") is false for tilted families.
  Only the pairing form is viable.

**Precise remaining gap.**
- **(G1-rel):** relative log-Lipschitz smoothness of μ_A∘μ_A along a structured τ (bulk old width ≥ lam₀·w,
  poly(ℒ) new frequencies) at ν₁₂-typical points: P_{x∼ν₁₂, t∼τ}(|g(x+t) − g(x)| ≥ η) ≤ ε, g = log of the relative
  density. Plus a random-threshold choice of S in the sifting (cost 1/m). Proof method open: Croot–Sisask sampling
  reintroduces the window cost.
- Then (G2) and the bridge to `localFreqPaidTranslateAt_of_deficitCentres`; neither attempted.

**Read.** Bloom–Sisask arXiv:2309.02353; HKL arXiv:2612.03344 (Lemmas 8–9); Wigderson's almost-periodicity exposition.
Cumulant invariance under Gaussian convolution is classical; no novelty is claimed for the counterexamples.

Scratch (uncommitted): scratch/r22/{aniso.py/.out, cubic.py/.out}.

## 83. Round 23: the relative form (G1-rel) (2026-12-07)

**Progress first.**
- **Lean** (`RelativeOscillation.lean`, 8 theorems, axiom-clean, floor 1247 → 1255):
  - `indicator_drop`, `threshold_drop_le`: the **one-sided** random-threshold step. Averaged over m thresholds
    spaced by η, the pairing loss is ≤ P_{x∼ν, t∼τ}(g(x) − g(x+t) ≥ η) + 1/m. Only drops of g count.
  - `exists_threshold_le`: some threshold is at least as good as the average.
  - `level_mass_antitone`: level sets are nested, so one sifting at the top threshold serves every lower one.
  - `clip_level_iff`, `clip_sub_le`: only g clipped to the threshold band matters, and clipping is 1-Lipschitz
    (so g = −∞ off the support is harmless).
  - `conv_le_of_le`, `kl_conv_le_log`: φᵢ ≤ Rᵢνᵢ ⇒ φ₁∘φ₂ ≤ R₁R₂·ν₁∘ν₂ and KL(φ₁∘φ₂ ‖ ν₁∘ν₂) ≤ log(R₁R₂).
    So F = μ_{A₁}∘μ_{A₂}/ν₁₂ ≤ 1/(α₁α₂) and the KL budget is ≤ log(1/(α₁α₂)), free of d.
- **Random thresholds are compatible with the KM increment** (paper, from the Lean pieces). Run the sifting once at
  c_max = 1 + ε/2, giving ⟨μ_{A₁}∘μ_{A₂}, 1_{S_{c_max}}⟩ ≥ 1 − δ. Every S_c with c ∈ [1 + ε/4, 1 + ε/2] contains
  S_{c_max}, so the same A₁, A₂ serve all m thresholds and the measure in `threshold_drop_le` is fixed. Pick the
  threshold by `exists_threshold_le`; the increment is ≥ (1 + ε/4)(1 − δ − loss). With m ≈ 1/δ, η ≈ εδ/4: the cost is
  polynomial in ε only.
- **Numerics** (scratch/r23/osc.out, 400 samples per row; radial.out). Tilted axial families f = ν₁₂·e^g
  (cubic, +He₄, −He₄ on the fibre coordinates z_j/√u), K = KL ∈ {2, 10, 40}, d ∈ {10², 10³, 10⁴}, blur N(0, r²I).
  - *Two-sided:* P(|g(y+t) − g(y)| ≥ 0.1) = 0.83–1.00 in **every** row, both windows. sd of the change ≈ r√(2K).
  - *One-sided at the KM threshold* c = log 1.05, scale-mixture window (u ∼ U[1,2]):
    loss ≤ 0.073 at r = ¼ in every row (noise ≈ ±0.02); at r = ½ it is 0.003–0.235, worst at K = 2
    (He₄−: 0.155 / 0.183 / 0.235 at d = 10² / 10³ / 10⁴, a mild rise not separated from noise), and it falls with K
    (K = 40: ≤ 0.117).
  - *Same, single Gaussian window:* −He₄ at r = ½ gives 0.30 / 0.47 / 0.79 (K = 2), 0.41 / 0.53 / 0.86 (K = 10)
    and 0.43 / 0.42 / 0.72 (K = 40) at d = 10² / 10³ / 10⁴. The mean change is −17 at K = 10, d = 10⁴, growing like
    √d (predicted θ·d·3r⁴ ≈ √(Kd/12)·3r⁴). The single-scale window fails d-extensively.
  - *Threshold near the bulk* (5% quantile of g under f, a stress test): loss grows with K (mixture −He₄, r = ½:
    0.6–0.78 at K = 40). The drift is ≈ −cKr² and the slack there is only √K; at the KM threshold the slack is ≈ K.

**Barrier check (asked: does the relative log-ratio form escape the §81 barrier?).**
- *Formally yes.* §81 needs π ≤ e^λν and an absolute ℓ² bound on √π. The relative form has F ≡ 1 for A = window,
  so zero oscillation for every τ; the window's own variation cancels.
- *But only on smooth, full-support windows.* (a) Compact (box/Bohr-type) windows: the blur leaves supp(B − B) even
  for A = B. Survival at lam₀ = 0.1 is 0.85 / 0.19 / 6·10⁻⁸ at d = 10² / 10³ / 10⁴ (radial.out) — Bourgain's
  ρ ≈ 1/d regularity loss in relative clothing. (b) Single-scale Gaussian windows: d-extensive drift for even tilts
  (above). (c) Gaussian scale-mixture (semigroup) windows: d-flat in all tests. Call this requirement **(G0)**.

**Angles (12).**
1. *Barrier check:* above. Escapes iff (G0).
2. *Two-sided (G1-rel) as stated:* false at constant radius (sd ≈ r√(2K), d-free but ≫ η). Correction below.
3. *One-sided drop + KM slack* (Lean `threshold_drop_le`): works on all tilt families on mixture windows at r = ¼.
4. *Random-threshold compatibility* (Lean `level_mass_antitone`, `exists_threshold_le`, clipping): yes, as above.
5. *Croot–Sisask on the ratio F:* relative Chernoff needs k ≳ 1/p(z), p(z) = P_{a∼A₁}(a − z ∈ A₂)
   = F(z)α₂·P_b(b − z ∈ window), which is e^{−Θ(d)} at typical z. Dead.
6. *Importance weights / fibre sampling:* F(z) = P(a ∈ A₁, b ∈ A₂ | a − b = z)/(α₁α₂). The fibres over z and z + t
   overlap in mass e^{−Θ(d)}, so no coupling. (G1-rel) ⇔ equidistribution of A₁ × A₂ across nearly disjoint fibres.
   An exact restatement, not a proof.
7. *KL budget / transport-entropy:* `kl_conv_le_log` gives KL ≤ log(1/(α₁α₂)), d-free. A T₂ inequality for
   bounded-scale Gaussian mixtures would give W₂(f, ν₁₂) ≲ √K, tiny against the blur length r√d. Right scale,
   but W₂ does not control indicator pairings. No proof.
8. *Bobkov–Götze:* E_f φ − E_ν φ ≤ √(2K)·Lip(φ); with φ = blurred 1_S, Lip ~ 1/r: bound √(2K)/r. Fails.
9. *Local KM sifting with bounded oscillation:* dependent random choice selects points, not smoothness of g. No route.
10. *Dyadic level sets, radial direction* (radial.out). The mixing variable is 1-D: a slab A = {u ∈ I}, |I| = α,
    gives loss ≈ r²/α (α = 0.05: 0.03 / 0.75 at r = 0.1 / 0.25). If ρ_A/ρ wiggles at scale r², A has a (1 + η)
    increment on a mixing slab of relative length ≳ r²; each such step shrinks the mixing spread by a constant
    factor, so O(ℒ/η) of them cost exp(−O(ℒ)) in radius: no log log. Paper only.
11. *Dyadic level sets, fibre directions:* level sets of g are not Bohr-structured, so an increment onto them is not a
    ledger step. Open.
12. *Energy-increment alternative:* the drift in tilt families is dilution (≈ −cKr², proportional to g's own size),
    not structure, so a dichotomy must be one-sided: "drops below the KM threshold are rare, or an increment".
    The proportional-dilution inequality is the open core.

**Corrections.**
- §82 said the per-shift change of g is ~ √(2K)·r, "d-free", and called the pairing robust. It is d-free but not
  small: the two-sided (G1-rel) bound, as stated for round 23, is false at constant radius for every tilt family
  tested, already at K = 2. What survives is the one-sided version at the KM threshold.
- The round-23 brief wrote g = log(μ_{A₁}∘μ_{A₂}/ν₁₂). In KM the level function is the one defining S, i.e.
  g = log(μ_A∘μ_A/ν₁₂), and y ∼ μ_{A₁}∘μ_{A₂}. (§82 had this right.)
- §82's model numerics used a scale-mixture window throughout; a single-scale window behaves differently (above).

**Precise remaining gap.**
- **(G0):** smooth full-support semigroup-mixture windows in ℤ/N (Gaussian-weighted Bohr windows averaged over
  scale) with the KM increment run relative to them.
- **(G1-one-sided):** for A of density α in such a window and A₁, A₂ sifted at c_max:
  P_{y∼μ_{A₁}∘μ_{A₂}, t∼τ}(g_A(y + t) < log(1 + ε/4)) ≤ δ, τ structured, at constant r — modulo radial
  (mixing-variable) increments, which are 1-D. A proportional-dilution inequality would suffice. Proof open.
- Then (G2) and the bridge to `localFreqPaidTranslateAt_of_deficitCentres`; neither attempted.

**Read.** Bloom–Sisask arXiv:2309.02353 (regular Bohr sets, ρ ≈ 1/d); HKL arXiv:2612.03344; Bobkov–Götze (1999)
and Otto–Villani for transport-entropy (standard statements only). No novelty is claimed.

Scratch (uncommitted): scratch/r23/{osc.py, osc.out, osc_q05_partial.out, radial.py, radial.out}.

## 84. Round 24: convolution windows and the one-sided target (2026-12-07)

**Progress first.**
- **Lean** (`ConvWindow.lean`, 9 theorems, axiom-clean, floor 1255 → 1264). For weights σ, κ on any finite abelian
  group, W = σ∗κ (`convW`) and the shared-component kernel J(z, z') = Σ_X σ(X)κ(z − X)κ(z' − X) (`mehlerJ`):
  - `mehlerJ_symm`, `mehlerJ_marginal`, `mehlerJ_stationary` (with `sum_sub_right_eq`): J is symmetric with both
    marginals W. **W is exactly invariant** — no regularity, no TV-smoothness, no scale mixture.
  - `moved_measure_eq`: the moved measure of f = F·W is Σ_X w_F(X)κ(· − X), rows of κ at moved centres X with
    weights w_F(X) = σ(X)Σ_z F(z)κ(z − X). With κ = μ_P this is exactly the output shape of `KernelPaidTranslateAt`.
  - `moved_mass_eq`, `moved_loss_eq`: the pairing loss is Σ_{z,z'} F(z)J(z, z')(φ(z) − φ(z')).
  - `conv_window_mass_eq`: density on σ∗κ is the σ-average of row densities.
  - `exists_slab_increment`: the 1-D radial increment (an L¹(ρ) deviation 2ηα of a profile with mean α gives a slab
    with D_i ≥ (1 + η)α).
- **(G0) answer.** Smooth windows are not needed: any convolution window σ∗κ is exactly invariant under the
  shared-component kernel. In the Gaussian model this kernel is Ornstein–Uhlenbeck with correlation ρ = 1 − b
  (b = variance share of κ). It preserves the radial variable to O(1/√d), so the round-23 radial obstruction
  disappears at scales ≫ 1/√d (numerics below).

**API check.**
- `KernelPaidTranslateAt` (one Bohr set P, weighted moved centres) is exactly the moved-measure shape
  (`moved_measure_eq` with κ = μ_P), and is equivalent to `PaidTranslateAt` in Lean.
- `WeightedPaidTranslateAt` covers mixtures of dilates of boxes; §70 already records that Gaussian weights are not
  of that form. Also equivalent to `PaidTranslateAt`.
- Both are **output-side**. The input of every paid step is A inside a box `bohrW Γ ρ`. Density on σ∗μ_P ⇒ density
  on one row is free (`conv_window_mass_eq` + `exists_of_weighted_sum_le`). The converse, box density ⇒ density on a
  convolution window σ∗μ_P with P narrower, costs |B + P|/|B|, i.e. Bourgain regularity (width ≈ 1/d).
- `KmStepSupplyPaid` already carries regular radii (`IsRegularRadius Γ ρ (ρ/(2J))`) and lets a step lose radius
  (gain)^{C₀}·lam: large increments pay for their own radius loss. A radial slab step fits this clause.
- **Verdict:** a convolution window slots in on the output side today; on the input side it needs either a
  weighted-input ledger (windows carried as σ∗κ between steps) or regularity. Not built this round.

**Numerics** (scratch/r24/mehler.out, radial24.out; 300 samples; d = 10², 10³, 10⁴; K = 2, 10, 40; one-sided loss
at the KM threshold log 1.05; additive blur z + N(0, bI) versus Mehler with resampled share b).
- *Gaussian window, −He₄, b = ¼:* additive 0.34 / 0.45 / 0.73 (K = 2) and 0.45 / 0.39 / 0.70 (K = 40), drifting in d;
  Mehler 0.56 / 0.50 / 0.47 (K = 2) and 0.95 / 0.96 / 0.98 (K = 40), flat in d but large.
- *Gaussian window, b = 1/16, Mehler:* 0.06–0.17 (He₄±, K = 2, 10), ≤ 0.013 (K = 40), flat in d.
- *Mixture window, b = 1/16:* additive ≤ 0.053, Mehler ≤ 0.153 in every row.
- *Radial slabs* (a = 0.98, period 0.4, d = 10⁴, b = ¼): additive 0.34, Mehler 0.013. Period 0.1, b = 1/16:
  additive 0.24, Mehler 0.00. At d ≤ 10³ the radial variable is not resolved and both are noise.
- *Dilution law.* Under Mehler the mean change of g is large and negative: He₄+, K = 40, b = ¼: −50 (g goes from
  40 to ≈ −10); b = 1/16: −17. A degree-k Hermite component is multiplied by ρ^k (OU eigenvalue), and the
  moved measure drifts toward the **window's** typical log-ratio (≈ −K), not toward 0.

**Angles (13).**
1. *Convolution windows + shared-component kernel* (Lean): exact invariance. (G0) solved in this form.
2. *API check:* above. Output side fits; input side needs a weighted ledger or regularity.
3. *Additive vs Mehler:* Mehler removes the d-drift; additive is gentler on fibre structure.
4. *Radial reduction:* Mehler preserves the radial variable, so 1-D radial increments are unnecessary at scales
   ≫ 1/√d; `exists_slab_increment` is the fallback for slower radial structure.
5. *Proportional dilution:* **false as stated**. Dilution is degree-dependent (ρ^k) and aims at the window value.
   The one-sided loss is small iff ρ^k stays well above ≈ ½ (heuristic), i.e. b ≲ (log 2)/k.
6. *Log-concavity / Prékopa–Leindler:* g_A is not concave for sets. No.
7. *Ratio-of-mixtures monotonicity (Karlin TP2):* the heat kernel preserves monotone likelihood ratios in 1-D only:
   a radial statement, nothing in the fibre.
8. *Harnack (Wang's dimension-free Harnack for OU):* compares P_βF at z, z' with factor exp(c|z − z'|²/β); points of
   one row are at |z − z'|² ≈ βd, so the factor is e^{cd}. Fails.
9. *One-sided Chernoff / Donsker–Varadhan with the KL budget:* Q(E) ≤ (KL(Q‖W) + log 2)/log(1/W(E)) with
   W(S^c) = Θ(1). Useless.
10. *Row coverage* (Lean `moved_measure_eq`): the loss is Σ_X w_f(X)·κ-fraction of row X outside S. So
    (G1-one-sided) ⟺ one-sided relative almost-periodicity of μ_A∘μ_A along κ-rows: the KM statement itself with the
    window cost removed. Exact restatement.
11. *Density increment on the drop set:* rows carrying f-mass outside S mean μ_{A₁}∘μ_{A₂} is non-uniform inside
    rows; that is spectral structure of A_i relative to the rows, i.e. a local Chang step, where Bloom–Sisask's dℒ loss
    lives. Open.
12. *Degree budget* (heuristic, Gaussian model): with X ± Y independent, the relative density of μ_A∘μ_A is, to first
    order in F_A − 1, an OU smoothing at ρ = 1/√2, so degree-k parts are damped by 2^{−k/2}. But χ²(μ_A‖ν) ≤ 1/α
    = e^{ℒ}, so degrees up to ≈ ℒ/log 2 can survive: no O(1) degree bound from this alone.
13. *New directions:* the Mehler factorisation is exact only for components known before the step; new frequencies
    Λ found during the step are not a convolution factor of the current window. Needs equidistribution of Λ-phases
    on κ (a Fourier-decay condition on κ̂ along small combinations of Λ, free of d). Open.

**Corrections.**
- §83 said the relative form escapes the §81 barrier "only on smooth semigroup-mixture windows (G0)". Sharper:
  the single-window failure was caused by the additive blur's variance growth. Any convolution window with the
  shared-component kernel is exactly invariant; scale mixtures are not needed.
- §83's suggested route "proportional dilution" is false as stated: dilution is degree-dependent and moves g toward
  the window's typical value (≈ −K), so constant radius needs bounded effective degree.

**Precise remaining gap.**
- **(G1-deg):** on f-typical points, g_A has bounded effective Hermite/spectral degree relative to the row kernel,
  or else a density increment (with radius loss paid by its gain, as `KmStepSupplyPaid` allows). Equivalently,
  angle 10's one-sided relative almost-periodicity along rows.
- **(G0-in):** a weighted-input ledger carrying σ∗κ windows between steps, plus equidistribution of new phases.
- Then (G2) and the bridge to `localFreqPaidTranslateAt_of_deficitCentres`; neither attempted.

**Read.** F.-Y. Wang's dimension-free Harnack inequality (1997, standard statement); Karlin's total positivity;
Bloom–Sisask arXiv:2309.02353 (local Chang, regular Bohr sets); HKL arXiv:2612.03344. No novelty is claimed: the
shared-component kernel is the standard Gaussian/Mehler coupling.

Scratch (uncommitted): scratch/r24/{mehler.py, mehler.out, radial24.out}.


## §85. Round 25: a degree dichotomy for (G1) and a weighted-input ledger for (G0)

**Progress.** (G0-in) is reduced to the box ledger plus one analytic input. `WeightedLedger.lean` (9 theorems,
floor 1264 → 1273) proves: convolution windows of probabilities are probabilities (`convW_nonneg`,
`convW_sum`); windows associate (`convW_assoc`), so a window built as `σ ∗ κ₁ ∗ κ₂` carries an exact Mehler
factor for the next step; a box translate is `δ_x ∗ μ_P` (`convW_point`), so the weighted ledger contains
the box ledger; densities on a probability window are ≤ 1 (`dens_le_one`); a density on `σ ∗ κ` is carried by
a row `X + κ` with `σ(X) > 0` (`exists_row_of_dens`, weighted input ⟹ box input); the ledger recursion
(`ledger_iterate`: density ≥ (1+g)^J α, rank ≤ r₀ + JM, width ≥ λ^J w₀; `ledger_gain_le_one`); and
new-frequency phase equidistribution on a row kernel (`phase_equidist`: |κ ∗ φ − c₀| ≤ Σ_k |c_k| |κ̂(ψ_k)|).

(G1-deg) is **not** proved. Numerics in a toy model show the one-sided Mehler loss is flat in d and roughly
linear in b, with no visible growth in ℒ over the tested range. The proposed dichotomy as stated fails, and
a corrected form is recorded below.

**Numerics** (scratch/r25/degree.py; Gaussian window, A = {T_k ≥ c}, T_k = Σ_j He_k(x_j)/√(d·k!);
F_AA by a bivariate CLT; Mehler kernel on N(0,2I)). One-sided loss at b = 1/16, 1/8, 1/4:

| k | α | d = 10² | d = 10³ | d = 10⁴ | mean_f g (d=10³) |
|---|---|---|---|---|---|
| 2 | 0.1 | .10/.18/.30 | .08/.17/.35 | .07/.15/.34 | +1.67 |
| 2 | 0.01 | .09/.15/.39 | .10/.18/.45 | – | +3.68 |
| 4 | 0.1 | .08/.13/.23 | .06/.13/.21 | .08/.14/.19 | +0.46 |
| 4 | 0.01 | .10/.16/.30 | .08/.20/.24 | – | +1.51 |
| 6 | 0.1 | .03/.07/.18 | .11/.12/.16 | .04/.08/.18 | +0.20 |
| 6 | 0.01 | .07/.19/.35 | .10/.13/.28 | – | +1.26 |
| 8 | 0.1 | .02/.05/.06 | .03/.03/.06 | .02/.06/.06 | −0.22 |
| 8 | 0.01 | .07/.17/.34 | .07/.13/.25 | – | +1.41 |

Readings: (i) no drift in d at fixed b (the Mehler kernel is dimension-free here, as in §84); (ii) the loss
is ≈ 1–1.6·b at b ≤ 1/8, so loss ≤ δ needs b ≍ δ, a constant; (iii) at α = 0.1 the surviving tilt (mean g)
decays with k (1.67, 0.46, 0.20, −0.22), consistent with the predicted 2^{1−k/2}λ survival; at α = 0.01 the
decay is much weaker and finite-d skew of T_k is visible (k = 8, d = 10²: mean 3.4), so the clean decay law is
**not** confirmed at small α. Moving α from 0.1 to 0.01 (ℒ ≈ 2.3 → 4.6) changes the b = 1/16 loss by ≤ 0.04 —
too narrow a range to say anything about ℒ-dependence.

**Angles (≥ 10).**
1. *Energy dichotomy* (bounded Mehler-degree energy or an energy increment): fails. A random A has χ² ≈ e^ℒ of
   high-degree energy, no loss and no increment — the same obstruction that bars L² certificates.
2. *Fine stripes* (one new character at high frequency): a single new frequency, legal in the ledger at
   constant δ (rank +1). Not an obstruction.
3. *Spread even-degree product structure* A = {T_k ≥ c}: the tilt survives in μ_A∘μ_A as ≈ λ·2^{1−k/2} with
   λ ≈ Φ⁻¹(1−α) ≤ √(2ℒ); odd k cancel at first order. Supported by the α = 0.1 numerics, not cleanly at 0.01.
4. *Degree budget*: if (3) holds, effective degree ≲ log₂ ℒ + O(log 1/ε), so b ~ 1/log ℒ and the radius loss
   per step would be exp(−O(log log ℒ)) multiplicatively → total exp(−O(ℒ log log ℒ)). This would replace
   log log by log log log in the toy model. **Heuristic**; the numerics show constant b suffices at tested ℒ,
   which is better than this budget, but over a range too small to separate the two.
5. *Pointwise bound* F_A ≤ 1/α: rules out unbounded tilt families; any tilt has log-size ≤ ℒ.
6. *MOO invariance*: transfers Gaussian noise stability to low-influence functions on product spaces; in ℤ/N
   the analogue of "degree" is harmonics of characters, and the invariance step needs low influences, which a
   3AP-free set need not have. Not usable directly.
7. *Noise-stability increment onto low-degree level sets*: gives density increment on {h ≥ t} for a
   low-degree h, which is not a Bohr set; the ledger (`KmStepSupplyPaid`) only accepts Bohr outputs. Dead
   unless level sets of degree-k harmonics are themselves covered by O(k)-rank Bohr sets — false in general.
8. *Paid clause*: `KmStepSupplyPaid` already absorbs big gains (ρ′ ≥ lam·(ratio)^{C₀}ρ), so any high-degree
   mass that converts to a gain ≥ e^{O(1)} pays for itself; the danger is only gains in (1, 1+1/2000).
9. *Weighted-input equivalence*: via point masses (`convW_point`) and row extraction (`exists_row_of_dens`)
   a weighted step is equivalent to a box step — so weighted inputs do not by themselves lose anything.
10. *Self-similar windows*: output density on σ′∗μ_{P′}∗μ_{P′_θ}; associativity (`convW_assoc`) gives the
    Mehler split at the next step without re-blurring.
11. *New-phase equidistribution*: the error from new characters on the narrow factor is ≤ Σ|c_k||κ̂(ψ_k)|
    (`phase_equidist`); for regular Bohr κ with ψ_k outside its spectrum this is the standard small-coefficient
    bound, so it costs only a regularity condition already in the ledger.

**Corrections.** §84's remark that χ² ≤ e^ℒ "allows degree ≈ ℒ" is superseded: the relevant budget is the
threshold height λ ≤ √(2ℒ), which (heuristically, angle 3) limits effective degree to O(log ℒ). Angle 4 is a
toy-model heuristic, not a theorem; the α = 0.01 numerics do not show the predicted clean decay in k.

**Precise remaining gap.** (G1-deg′): for A 3AP-free of density α on a window σ∗κ, with Mehler kernel at
parameter b, either the one-sided loss P_f(g ≥ τ) − P_{f′}(g ≥ τ) ≤ δ at b ≥ b(δ, ℒ), or there is a Bohr-set
increment with gain ≥ 1 + c and radius ratio ≥ (gain)^{−C₀}. Needed: b(δ, ℒ) ≥ ℒ^{−o(1)} for a full
removal of log log, or b ≥ 1/polylog ℒ for a log log log result. In addition, (G0-in) needs only the
analytic input that the output of a step can be written as σ′∗κ′ with κ′ a regular Bohr measure — the
combinatorial bookkeeping is now in Lean. (G2) and the bridge to `localFreqPaidTranslateAt_of_deficitCentres`
were not attempted, as (G1-deg) did not yield.

**Read.** Raghavan arXiv:2603.27045 v3 (sifting, §1 outline); Kelley–Meka arXiv:2302.05537; Mossel–O'Donnell–
Oleszkiewicz (Ann. Math. 2010, invariance); Bloom–Sisask arXiv:2309.02353. No novelty is claimed: the
lemmas are standard convolution/Fourier facts, and the degree heuristic is a toy-model computation.

Scratch (uncommitted): scratch/r25/{degree.py, degree.out, build.log, audit.log}.


## §86. Round 26: the degree budget, wide-ℒ numerics, and the box-to-window transfer

**Progress.** (1) The threshold-height budget is now a theorem, and so are the algebraic parts of the
degree budget. `DegreeBudget.lean` (10 theorems, floor 1273 → 1283) proves:
* `height_le_of_mgf` and `threshold_height_le`: if KL(w‖P) ≤ K and g is s-sub-Gaussian under P, then
  E_w g ≤ √(2Ks). For w = μ_A this gives λ ≤ √(2ℒ).
* `spread_var_coeff` and `spread_cov_coeff`: the Hermite-addition coefficients give conditional variance
  1 − 2^{−k} and conditional covariance −(−1)^k 2^{−k}.
* `mehler_rate_le`: 1 − (1−b)^k ≤ kb.
* `degree_budget`: 8ℒ ≤ η²2^k ⟹ 2√(2ℒ) ≤ η·2^{k/2}.
* `convW_eq_of_interior`, `convW_eq_zero_of_exterior`, `dens_close_of_agree` and `bohr_conv_dens_close`:
  a density on a Bohr box transfers to μ_{B(Γ,ρ)}∗κ, with κ a probability measure on B(Γ,δ), at additive
  cost (|B_{ρ+δ}| − |B_{ρ−δ}|)/|B_ρ|.

(2) **The toy model is solved exactly.** Spread degree-k structure reduces exactly, in the d → ∞ limit,
to a one-dimensional problem. The wide-ℒ numerics there show the tolerable Mehler parameter scales like
**b(δ, ℒ) ≍ δ / log ℒ**, not like a constant. So in this model the Mehler route cannot remove log log
completely. Its best possible outcome is a log log log shape, and that is not proved (see the gap below).

**Exact reduction** (scratch/r26/exact.py, exact_log.py). Take A = {T_k ≥ c} with
T_k(x) = Σ_j He_k(x_j)/√(d·k!), and the Gaussian convolution window, z = √2·w with w ∼ N(0, I_d).
By Hermite addition, He_k((a ± w)/√2) = 2^{−k/2} Σ_m C(k,m) He_m(a) He_{k−m}(±w). So as d → ∞, given w,
the pair (T(x), T(y)) is Gaussian with:
* means (2^{−k/2}U, (−1)^k 2^{−k/2}U), where U = U_k(w) ∼ N(0,1);
* variance 1 − 2^{−k} (`spread_var_coeff`);
* covariance −(−1)^k 2^{−k} (`spread_cov_coeff`).

So F_AA depends on z only through U. The Mehler kernel moves U to ρ^k U + √(1 − ρ^{2k}) ξ, at rate
≤ kb (`mehler_rate_le`). Everything is one-dimensional, so it can be computed in log space down to
α = e^{−295}. The normalisation is Z = 1.0000 throughout, which checks the reduction; the round-25
finite-d values (k = 2, α = 0.1) are reproduced.

**Numerics.** The table gives the worst one-sided loss over even k ≤ 24, at threshold log 1.05.

| ℒ | 9.2 | 18.4 | 36.8 | 73.7 | 147 | 295 |
|---|---|---|---|---|---|---|
| worst k | 4–6 | 6 | 6 | 8 | 8 | 10 |
| loss at b = 1/1024 | .0021 | .0027 | .0030 | .0036 | .0039 | .0045 |
| loss at b = 1/64 | .034 | .044 | .050 | .058 | .066 | .073 |
| loss / b (b = 1/1024) | 2.2 | 2.8 | 3.1 | 3.7 | 4.0 | 4.6 |

* **Scaling.** Loss/b ≈ 0.48·log₂ℒ + 0.6, linear in b for small b. So b(0.05, ℒ) runs from about 1/43
  at ℒ = 9 to about 1/93 at ℒ = 295.
* **Universality in kb.** k = 10 at ℒ = 295 and k = 8 at ℒ = 74 have nearly equal tilt (mean g 1.14 and
  1.11). Their losses at b = 1/256 are 0.0182 and 0.0145, a ratio of 1.26 against kb's ratio of 1.25.
* **Worst degree.** It moves up by 2 for every factor of 4 in ℒ, i.e. k* ≈ log₂ℒ + O(1), matching the
  budget.
* **Large tilt is safe.** For k = 2 the loss tends to 0 as ℒ grows (mass sits far above the threshold).
  Odd k cancel at first order: loss ≤ 0.055 even at b = 1/4, flat in ℒ.
* **The linear case k = 1.** The loss grows like λ (0.032 → 0.135 at b = 1/64 as ℒ goes 2.3 → 18.4).

**Angles (≥ 10).**
1. *Level-k inequality.* For density α, W^{=k} ≤ (2eℒ/k)^k α² for k ≤ 2ℒ. This bounds the effective
   degree only by O(ℒ), and that is tight, because halfspaces attain it. Halfspaces are a single new
   character, i.e. k = 1 in the toy model, but in Hermite degree they are spread over all levels up to ℒ.
   Even b ~ 1/ℒ does not follow: turning weights into a loss through Cauchy–Schwarz meets the amplitude
   χ² ≤ e^ℒ. If b ~ 1/ℒ were available it would give B ≍ log ℒ ≍ log log N, Raghavan's shape. So Hermite
   degree is the wrong measure; degree should be counted after removing O(1) linear (character)
   directions.
2. *Hypercontractivity on the lower tail* (Bonami/Nelson). It gives the same level-k bounds. On the
   one-sided crossing event it adds nothing beyond angle 3.
3. *KL change of measure on the crossing event.* loss ≤ (KL + log 2)/log(1/P_ν(crossing)), so it needs
   crossing probability e^{−ℒ/δ}, i.e. b exponentially small. This fails badly, but it is the rigorous
   fallback.
4. *Threshold-height budget.* λ ≤ √(2ℒ), rigorous (Lean).
5. *Exact one-dimensional reduction* for spread degree-k structure, with Lean coefficient identities.
6. *Degree budget.* The coupling is ≤ η once 2^k ≥ 8ℒ/η² (Lean). Above that k the tilt is too small to
   matter (the base mass of S tends to 0). Below it the loss is ≈ kb·ψ(θ_k) with k ≤ log₂(8ℒ/η²).
7. *Universality in kb* (numerics, above). This is why the worst case is k ≈ log₂ℒ.
8. *Wide-ℒ scan.* b(δ, ℒ) ≍ δ/log ℒ over a factor of 32 in ℒ. Constant b is **false** in the toy model.
9. *Odd degree.* Cancels at first order; small loss.
10. *Linear components (k = 1).* These are a single new character. Projecting KL(μ_A‖ν) onto the
    direction gives mean shift m and a slab with gain ≥ e^{m²/2} at width ~1/m. That is paid in
    `KmStepSupplyPaid` when e^{−C₀m²/2} ≤ 1/m, i.e. m ≥ m₀(C₀); for m < m₀ the loss is O(b). Heuristic,
    not formalised.
11. *Large tilt.* Contraction from θ to ρ^kθ stays above the threshold, so no loss (k = 2 numerics).
12. *(G0-in) analytic input* (Priority 3). `bohr_conv_dens_close` turns box output into window output
    σ′∗κ′, with σ′ = μ_{B_ρ} and κ′ a probability measure on B_δ, at additive cost
    (|B_{ρ+δ}| − |B_{ρ−δ}|)/|B_ρ|. A multiplicative transfer needs this to be ≤ εα, i.e.
    δ/ρ ≲ εα/rank. That is the same narrow-scale cost as the B′ = B_{cδα/dk} of Kelley–Meka and
    Bloom–Sisask, but whether it fits the ledger's lam budget has not been checked.

**End-to-end, conditional.** Suppose (G1-deg″) below holds with b ≍ δ/(1 + log ℒ), and
`LogLogFreePaidStep` is generalised to an ℒ-dependent lam(ℒ) = (1+ℒ)^{−c}. That needs a new variant: the
current one takes a constant lam₀. Then B = 5·10⁶⁰(1 + log(1/lam) + C₀) becomes ≍ log log ℒ_max
≍ log log log N, giving r₃(N) ≤ N·exp(−c (log N)^{1/6} (log log log N)^{−1/6}). That would be a
log log log shape. **It is not claimed.** It rests on an unproved general (G1-deg″), on the linear-component
paid lemma, and on the ledger variant.

Prior-art search (Dec 7):
* Raghavan v3 (abstract says log log^{−1}, Theorem 1.4 says log log^{−1/6}).
* Kelley–Meka, Bloom–Sisask, Bloom's survey page.
* Krause–Mousavi–Tao–Teräväinen 2608.19525, Teräväinen–Wang 2603.09281. These have log log log bounds,
  but for other problems (polynomial or prime configurations, k ≥ 4 in the primes).
* Keevash–Lifshitz–Long–Minzer (sharp hypercontractivity for global functions).
No 3AP bound of log log log shape was found, and none is claimed here.

**Corrections.**
* §85 said the numerics "show constant b suffices at tested ℒ". Superseded: over ℒ ∈ [9, 295], loss/b grows
  like log ℒ, so constant b fails in the toy model.
* §85 said the α = 0.01 decay in k was "not confirmed". That was a finite-d effect. In the d = ∞ limit,
  mean g ∝ 2^{−k}λ² exactly up to small corrections (7.92, 1.96, 0.49, 0.12 at ℒ = 9.2, k = 2, 4, 6, 8).
* §85's degree heuristic b ~ 1/log ℒ is now confirmed in the exact toy model. It is still not a theorem for
  general A.

**Precise remaining gap.**
* **(G1-deg″).** For general A (any mixture of spread structures across degrees, not a single chaos), with
  F ≤ 1/α: show loss ≤ C·b·(1 + log ℒ) + δ/2 after removing linear components by paid slab increments.
  This needs (a) the linear-component paid lemma in Bohr form, and (b) a rigorous version of
  "loss ≲ sup_k kb·ψ(θ_k)" valid beyond the one-chaos model.
* **(G0-in′).** The multiplicative box-to-window transfer at δ/ρ ≍ εα/rank inside the ledger's lam budget.
* **(G-chain).** A `LogLogFreePaidStep` variant with lam depending on ℒ.
* **Full removal of log log via the Mehler route.** Ruled out in the toy model; would need a different
  mechanism for spread degree-log ℒ structure (no Bohr increment is available for it).

Scratch (uncommitted): scratch/r26/{exact.py, exact.out, exact_log.py, exact_log.out, build.log,
audit.log, rag.html}.


## §87. Round 27: the log log log bookkeeping, slab increments, and the one-sided split

**Progress.**

**(G-chain) is done (Lean, conditional on its step hypothesis).** `LogLogLogPaid.lean` has 5 theorems:
* `rothNumberNat_le_of_paidStep_upTo`: the 1/6 bridge only needs the step at levels with
  ℓ·log 2 < log(4N+2), so λ₀ may depend on N.
* `LogLogLogPaidStep C₀ c` / `rothNumberNat_le_of_logLogLogPaidStep`: with λ ≥ c/(1 + log(ℓ+1)),
  r₃(N) ≤ 12N·exp(−log 2·(log N/B_N)^{1/6}), where B_N = 5·10⁶⁰(1 + log((1 + log U_N)/c) + C₀) and
  U_N = log(4N+2)/log 2 + 1.
* `WidthLogKMStep` / `rothNumberNat_le_of_widthLogKMStep`: the same through the width ledger, with
  K_N = widthK g C₀ (c/(1 + log U_N)) M₀ X₀. Supporting lemmas: `rothNumberNat_le_of_card_bound_at`
  (the generic wrapper at one N) and `widthK_anti` (widthK is antitone in λ₀). Levels with
  ℓ·log 2 ≥ log(4N+2) are handled trivially.

Since log U_N ≍ log log N, both constants are ≍ log log log N. This is a log log log **shape conditional on
the step**; the step itself is not proved.

**(Slab) is proved in abstract form (Lean).** `SlabSplit.lean` has 12 theorems:
* `slab_tail_mass` and `slab_gain`: a statistic φ ≤ R with mean ≥ m > 0 under μ_A, and window tail
  ν(φ ≥ m/2) ≤ e^{−m²/8}, gives μ_A(φ ≥ m/2) ≥ m/(2R) and gain ≥ (m/(2R))·e^{m²/8} on the slab.
* `exists_piece_ratio`: cutting the slab into pieces keeps the gain on some piece (positive mass). So
  the width in the new character's direction is free.
* `paid_of_gain_ge_inv`: gain G ≥ max(1, 1/θ) pays a radius ratio θ in the paid clause
  (λG^{−C₀} ≤ θ for λ ≤ 1, C₀ ≥ 1).
* `eff_degree_split`: Σ p_k k x^k ≤ T·Σ p_k x^k + Σ_{k≥T} k x^k.

**(G1-deg″) is reduced, in the symmetric case, to one analytic statement (Lean reduction).**
`pair_symm_identity`, `abs_exp_sub_exp_le`, `clip_sub_abs_le`, `clip_bounds`, `clip_of_mem`,
`pair_split_pointwise` and `onesided_split` give, for any symmetric pair kernel J (the Mehler pair
measure) and density e^g:

  Σ J e^{g(y)}·(h(g y) − h(g y')) ≤ ½ e^{τ₁+1}·Σ J (ĝ(g y) − ĝ(g y'))²
      + (τ₁ − τ₀)·Σ J e^{g(y)}·1[|g y − g y'| ≥ 1, h(g y) ≠ h(g y')],

where h = clip to [τ₀, τ₁] and ĝ = clip to [τ₀−1, τ₁+1]. The left side is (τ₁ − τ₀) times the one-sided
loss averaged over thresholds τ ∈ [τ₀, τ₁] (random thresholds are legal, §83). The right side is the
Dirichlet energy of the clipped level function plus the mass of jumps of size ≥ 1 that cross the band.
For the Mehler kernel the Dirichlet energy of a bounded function is ≈ b·Σ_k k‖ĝ^{=k}‖², i.e. b times its
variance times its effective degree.

**Numerics** (scratch/r27/mix.py, mix2.py; the exact d → ∞ model of §86).
* **(a) Superpositions** A = {√(1−p)·T_{k₁} + √p·T_{k₂} ≥ c}. Exactly one-dimensional, with coupling
  s² = Σ p_k 2^{−k} and Mehler β = (Σ p_k 2^{−k} ρ^k)/s². Loss/b at b = 1/1024, scanning p ∈ [0, 1],
  never exceeds the single-degree worst at the same ℒ:

  | ℒ | worst superposition | worst single degree |
  |---|---|---|
  | 18.4 | 2.78 (k = 6, p = 0) | 2.8 |
  | 73.7 | 3.71 (k = 8, p = 0) | 3.7 |
  | 295 | 4.65 (k = 10, p = 1) | 4.6 |

  Interior mixtures peak at 3.04 at ℒ = 73.7 and 4.01 at ℒ = 295.
* **(b) Unions** {T_{k₁} ≥ c} ∪ {T_{k₂} ≥ c} (exact two-dimensional). Loss/b = 1.07–1.55 for ℒ ≤ 13.8,
  below the single-degree worst (2.2 at ℒ = 9.2).
* **(c) The split holds in all 36 cases** (ℒ ∈ {9.2, 36.8, 147}, k = 2–12, b ∈ {1/1024, 1/64}):
  - the Dirichlet term is ≈ 100× the loss, with the same log ℒ scaling (worst Dir/b = 249, 352, 458 against
    worst loss/b = 2.2, 3.1, 4.0);
  - the crossing-jump term is ≤ 5.3·b, and ≤ 0.5·b at b = 1/1024.

**Angles (≥ 10).**
1. *Localised bridge* (Lean). The paid step is only used for ℓ ≤ log₂(4N+2), so an N-dependent λ₀ is
   legal. This is the key to (G-chain).
2. *Width-ledger version* (Lean). `widthK` is antitone in λ₀, and the out-of-range levels are trivial.
3. *Slab gain* (Lean). Gain ≥ (m/2R)·e^{m²/8} from a one-sided mean shift m and a sub-Gaussian window tail.
4. *Width freedom* (Lean, `exists_piece_ratio`). Cutting the slab keeps the ratio, so the new character
   (rank +1) can take any width ≥ δmin; this goes through the width ledger's δmin channel, which allows
   polynomial widths.
5. *Paid-clause fit.* Moving the slab increment onto a sub-Bohr set shrinks the old frequencies by the
   regularity ratio θ ≍ ε/rank ≍ u^{−4}. By `paid_of_gain_ge_inv` this is paid once
   (m/2R)e^{m²/8} ≥ u⁴/ε, i.e. m ≥ m* ≈ √(32 log u + 8 log(1/ε)). For m < m* the Mehler loss of a linear
   component is ≈ C·b·m (§86: the k = 1 loss ∝ λb) ≤ C·b·√(log ℒ), which is inside the b ≍ δ/log ℒ budget.
   So linear components fit at the target budget. *Caveat:* the sub-Bohr averaging step is the standard
   regular-Bohr argument and is not formalised here.
6. *Superpositions.* Exact one-dimensional reduction plus `eff_degree_split`: the coupling-weighted degree
   exceeds the coupling degree by at most Σ_{k≥T} k2^{−k}. Numerics: no superposition beats the
   single-degree worst.
7. *Unions.* Exact two-dimensional; milder than single structures.
8. *Generator / Dirichlet split* (Lean, `onesided_split`). This turns the d/db derivative heuristic into a
   finite inequality. Random thresholds supply the coarea averaging, and reversibility supplies the
   cancellation.
9. *Fisher information is too crude.* The unclipped bound b·E_f|∇g|² ≈ b·kθ² blows up for strongly tilted
   structures (k = 2 at large ℒ) whose actual loss is 0. Clipping to the band and the crossing-jump
   refinement fix this (numerics (c)).
10. *Asymmetric measures.* Sifting gives y ∼ μ_{A₁}∘μ_{A₂}, while the level set comes from μ_A∘μ_A, so
    f₁₂ ≠ e^g. `pair_symm_identity` still applies, but `pair_split_pointwise` needs f to be monotone in g.
    The asymmetric case is open. Options: symmetrise the sifting output, or take the level set from f₁₂
    itself.
11. *(G0-in′) check: does not fit as stated.*
    - Additive transfer (`bohr_conv_dens_close`, §86) relative to density α needs δ/ρ ≲ εα/rank,
      i.e. λ ≈ α, which is fatal.
    - A ring dichotomy removes α: if A carries more than its share of the ring B_{ρ+δ}∖B_{ρ−δ}, there is
      an increment on a translate of B_δ with gain ≈ ε/(δ·rank/ρ); this is paid for C₀ ≥ 2 when
      δ/ρ ≈ (ε/rank)².
    - But the window's narrow factor then has old-frequency ratio ≈ (ε/rank)² ≍ u^{−8}. The next step's
      increment lands on rows of κ (§84), so the per-step λ is ≈ u^{−8} and log log comes back.
    - The only escape seen: confine the narrow factor κ′ to the **new** frequencies (δmin channel). Then
      the Mehler kernel moves only along new directions, and (G1) would have to be proved for that partial
      kernel.

**Corrections.**
* §86 said (G0-in′) was "the same narrow-scale cost as Kelley–Meka and Bloom–Sisask, but whether it fits the
  ledger's λ budget has not been checked". Now checked: it does **not** fit with a full-rank narrow factor
  (see angle 11).
* §86 and the round-26 LOGLOG note listed three pieces for the conditional log log log route. There are
  more: the asymmetric-measure case (angle 10) and the new-frequency-only window (angle 11) are additional
  requirements.
* §86 wrote λ ≍ (log ℒ)^{−O(1)}. The Lean statement covers λ ≥ c/(1 + log(ℓ+1)); any (1 + log u)^{−O(1)}
  gives the same B ≍ log log log N shape.

**Precise remaining gap (for the conditional log log log route).**
* **(D) Dirichlet bound.** For the clipped level function ĝ = clip_{[τ₀−1, τ₁+1]}(g),
  E_b(ĝ) ≤ C·b·(1 + log ℒ), i.e. effective degree O(log ℒ). This must hold after linear components are
  removed by paid slab increments (angle 5), and is supported only by the toy models.
* **(Jmp) Crossing jumps.** Jumps of size ≥ 1 that cross the band have f-mass ≤ δ/4.
* **(Asym)** Extend `onesided_split` to y ∼ μ_{A₁}∘μ_{A₂}.
* **(G0-in″)** Windows whose narrow factor uses only new frequencies, with (D)/(Jmp) for the corresponding
  partial Mehler kernel; or another α-free, λ ≥ c/log ℒ transfer.
* **(Bohr-slab)** Formalise the regular-Bohr averaging that places the slab increment on a translate of
  bohrW(Γ ∪ {γ}, ·).
* **Bridge.** If all of these hold, the result is `WidthLogKMStep` and hence the Lean bound
  `rothNumberNat_le_of_widthLogKMStep`.

**Read.** Raghavan arXiv:2603.27045 v3; Kelley–Meka; Bloom–Sisask arXiv:2309.02353 (regular Bohr sets,
B′ = B_{cδα/dk}); Ledoux's Ornstein–Uhlenbeck semigroup notes (generator and integration by parts, standard).
The prior-art search of §86 was repeated: no 3AP bound of log log log shape was found. **No improvement is
claimed:** the r₃ statement here is conditional on an unproved step, exactly as the existing 1/6 bridge is.

Scratch (uncommitted): scratch/r27/{mix.py, mix2.py, mix_a.out, mix_b.out, mix_b2.out, mix_c.out,
build.log, axioms.out, audit.log}.

## §88. Round 28: partial Mehler kernels, the factor-splitting obstruction, and (D)

**Progress.**

**Prior art first (correction to the 2026-12-03 literature check).** A preprint by B. C. Kıral, *Removing a
Logarithmic Loss in a Bound for Roth's Theorem* (Zenodo, DOI 10.5281/zenodo.24643029, published
2026-11-29), claims r₃(N) ≤ CN·exp(−c(log N)^{1/6}), i.e. exactly the goal of this repository. Its mechanism
is different from ours: it keeps Raghavan's radius bound and lowers the **total rank** from O(L⁵) to
O(L⁵/log L), by splitting the last step of Raghavan's Prop. 4.2 according to the L²-mass of μ_{A′} on the
large spectrum of the almost-period set (local Chang at a lower threshold vs. a large direct increment).
The Zenodo record was **removed on 2026-12-02 08:37 CST with removal reason "retracted"** (the API
returns 410 with that tombstone). We have not seen the reason, and we have not checked the argument.
Searches of arXiv found no version there. Status for this repo: the goal is not known to be achieved; a
retracted attempt exists and should be cited in any write-up. The rank lever it used is lever (R) of §1.3
(rank), not the radius lever this BJ track has pursued since §80.

**(G0-in″) in Lean.** `PartialWindow.lean` (10 theorems, all axiom-clean):
* `partialJ σ κo κn := mehlerJ (σ∗κo) κn` keeps the centre and the κo-component and resamples only κn.
  `partialJ_symm`, `partialJ_marginal`, `partialJ_stationary`: the window σ∗κo∗κn is exactly invariant.
  `partialJ_moved`: the moved measure is rows of κn at centres weighted by (σ∗κo)(X)·Σ_z F(z)κn(z−X).
* `prodK_stationary`, `idK_stationary`: on a product X × Y (old × new), the tensor of stationary kernels
  is stationary for the product weight; the identity kernel on the old factor gives a kernel that
  never moves old coordinates.
* `loss_zero_of_fixed`: if the kernel never changes a coordinate p and the test function depends only
  on p, the pairing loss is exactly 0.
* `pair_split_pointwise_eta`, `onesided_split_eta`: the §87 split with margin 1 replaced by any η.
* `ring_paid`: a ring increment of gain ε/(Cdη) at width ratio η is paid with C₀ = 2 once
  η ≤ ε²/(lam·C²·d²).

**Width-ledger check.** With the partial kernel, the output is σ′∗κn with σ′ ≤ (max F)·(σ∗κo). Old widths
of the output are the old widths of κn, so if κn is narrow only in new directions the old-width ratio of
the step is 1, and the new directions take the δmin channel of `WidthStepAt`. This fits `WidthLedger` and
`WidthLogKMStep` with a constant lam. **But** it only moves new coordinates, so (next item) it cannot by
itself produce an increment from old-direction structure.

**Is old-direction structure harmless or fatal?** Exact two-block union model (A = {T_{k_old} ≥ c₁} ∪
{T_{k_new} ≥ c₂}, α split old-share : 1 − old-share), loss/b at b = 1/1024 (`scratch/r28/num_a.out`):

| ℒ | k_old, k_new | old-share | full kernel | partial (new only) | old only |
|---|---|---|---|---|---|
| 9.2 | 4, 8 | 0.1 | 1.48 | 1.29 | 0.19 |
| 9.2 | 4, 8 | 0.9 | 1.94 | 0.009 | 1.93 |
| 13.8 | 4, 12 | 0.5 | 1.27 | 0.026 | 1.25 |
| 13.8 | 2, 6 | 0.5 | 1.31 | 0.78 | 0.53 |

The loss splits almost additively: the partial kernel's loss is the new-direction share. So freezing old
directions is **harmless for the loss** (`loss_zero_of_fixed` makes this exact for pure old structure).
It is **fatal for the gain** if the sifted structure lives in old directions: rows are unchanged there, so
no localisation, so no increment. Those steps need an old-narrowing kernel with b_old ≲ δ/log ℒ (§86),
i.e. an old-width ratio ≈ √b_old ≍ (log ℒ)^{−1/2}. That is inside the c/(1 + log ℒ) budget of
`WidthLogKMStep`. So the width bookkeeping is fine either way. The obstruction is elsewhere:

**The factor-splitting obstruction (new, precise).** Every step consumes the Mehler factor (the output is
σ′∗κ, rows of κ at reweighted centres), so the next step must split κ ≈ κ_a ∗ κ_b with κ_b narrower by s.
* In ℤ/N there are **no pure new-direction factors**: the annihilator of Γ is trivial for prime N, so
  every factor moves old phases too, and "narrow only new frequencies" cannot be realised exactly. In
  𝔽_pⁿ it can (annihilator subspaces), which is why the finite-field ledger has no such loss.
* **Boxes cannot be split at a constant ratio in high rank.** In the continuum, TV(μ_B ∗ μ_{B_s}, μ_B)
  = 1 − (1 − s/4)^d exactly for a rank-d box (the trapezoid leaks s/4 per coordinate). On ℤ/N
  (`num_b.out`): d = 2, 3, 4 at s = 1/2 give 0.234, 0.329, 0.409 vs the formula's 0.234, 0.330, 0.414. With
  d ≈ u⁴ this forces s ≲ 1/d: the Bourgain-regularity loss, i.e. log log again. The ring dichotomy
  (`exists_row_of_dens` + `ring_paid`) only helps when the ring mass is ≪ ε, i.e. again s ≲ ε/d.
* **Theta (Gaussian-Bohr) windows split exactly up to wrap-around.** w_ρ(x) = Π_γ θ_ρ(γ·x) has
  w_ρ ∗ w_s = w_{√(ρ²+s²)} up to aliasing terms. On ℤ/N the measured TV is ≤ 7·10⁻⁶ in all 12 cases (d ≤ 4,
  with and without the short relations γ₁ = 2γ₀ and γ₂ = γ₀ + γ₁), against 0.06–0.41 for boxes. It is
  limited by the theta-series truncation. Short relations just lower the effective rank; the real error
  is wrap-around, i.e. GAP properness at the larger scale.

Theta windows were considered before (§51–52, table row F3, and §70 for `WeightedPaidTranslateAt`). The
new point is only that the **carry-over** step is free for theta windows and costs 1 − (1 − s/4)^d for
boxes. Whether a theta ledger closes end to end (F3: a theta-Bohr `km_group_bound_of_paid_supply`, plus
almost-periodicity costs in theta windows, §52/e52) is still open.

**Priority 2, (D).** Not proved. Angles:
1. *Borell / Ehrhard rearrangement:* **wrong direction.** For fixed law of ĝ, Gaussian rearrangement
   *minimises* noise sensitivity (halfspaces are the most stable; Gaussian Pólya–Szegő). So the 1-D
   model is the *best* case for given marginals, not the worst, and the numerics cannot become a proof
   this way. Measured (`num_c.out`): E_actual/E_rearranged = 1.9, 3.9, 7.9, 12 at k = 2, 4, 8, 12 (ℒ = 9.2).
   The constraint that would help (F is an autocorrelation, F ≤ 1/α) is not rearrangement-invariant.
2. *Level-k on the clipped function:* the clipped function has mean of order 1, not α, so the level-k
   inequality is vacuous.
3. *η-margin split (Lean, `onesided_split_eta`):* with η < τ₀ the band excludes g ≈ 0. Numerics
   (`num_d2.out`): RHS/avg is 110×, 107×, 23× at η = 1 and 6.6×, 15×, 5.3× at the best η ∈ [0.05, 0.25].
   Small η moves the mass into the jump term. Better constants, no proof.
4. *OU integration by parts / coarea:* E_b(ĝ) ≈ b∫_band |∇g|²; bounding it needs the Gaussian perimeter
   of the level sets, which has no a priori bound.
5. *Reverse hypercontractivity:* it lower-bounds stability, which is the wrong direction for an upper
   bound on energy.
6. *Hamilton / Li–Yau gradient estimate* |∇ log P_t u|² ≤ (2/t)log(‖u‖∞/P_t u): this would give exactly
   |∇g|² ≲ log(1/α), but F is a conditional expectation of 1_A(x)1_A(y) onto x − y, not P_t of anything. It
   does not smooth in z. It applies to the *moved* F (after one Mehler step), which suggests a two-step
   argument. Not carried out.
7. *Lift to A:* loss = α⁻²⟨1_A⊗1_A − T1_A⊗T1_A, 1_S∘(x − y)⟩. This reduces to A's own noise sensitivity,
   which can be ≍ α. No.
8. *Positive-definiteness of F* (Bochner) controls ‖F‖∞ but not the degree.

**Priority 3.** *(Asym)* by Cauchy–Schwarz needs 1̂_S ≥ 0, which fails for general S, so it remains open.
(Jmp) and the Bohr-slab placement were not attempted.

**Remaining gap (precise).**
(i) A window class closed under factor splitting at constant ratio in ℤ/N: theta-Bohr windows, with
the F3 port of the ledger and almost-periodicity to theta windows. Boxes provably cannot do it (TV
1 − (1 − s/4)^d).
(ii) (D): the Dirichlet energy of clipped g is ≤ C·b·(1 + log ℒ), and this cannot come from
rearrangement.
(iii) (Jmp), (Asym), the Bohr-slab placement.
(iv) Read, or obtain the retraction reason for, Kıral's rank-lever argument, since it targets the same
bound by a different lever.

No improvement is claimed.

## §89. Round 29: a theta-window ledger (F3), a two-step Hamilton check, and the Kıral record

**Progress.**

**Lean.** `ThetaWindow.lean` has 13 theorems, all axiom-clean.
* `char_conv`, `theta_conv`: for a theta window w_a = Σ_{m∈S} a(m)ψ_m, w_a ∗ w_b = |G|·Σ_{m,m'}[ψ_m = ψ_{m'}]a(m)b(m')ψ_{m'}.
* `theta_split_exact`: if ψ is injective on S and a·b = c, then w_a ∗ w_b = |G|·w_c exactly. Gaussian coefficients
  a(m) = e^{−2π²s²|m|²} give Θ_s = Θ_{s₁}∗Θ_{s₂} with s² = s₁² + s₂².
* `theta_split_err`: in general the error is ≤ |G|·Σ over colliding pairs m ≠ m' of |a(m)||b(m')|.
  This is the wrap-around (aliasing) term.
* `PosChar`, `posChar_mul`, `posChar_one`, `posChar_pow`, `posChar_sum_nonneg`, `posChar_moment_nonneg`,
  `thetaW_posChar`: **spectral positivity relative to a theta window.** If the window μ and h both have
  nonnegative Fourier coefficients, then Σ_x μ(x)h(x)^k is a nonnegative real for every k. Theta windows with
  a ≥ 0 qualify, and so does any autocorrelation (u − αW)∘(u − αW).
* `dens_sub_le_l1`: densities on two windows differ by at most their L¹ distance.
* `ledger_iterate_err`: steps d_{j+1} ≥ (1+g)d_j − e with e ≤ (g/2)d₀ give (1+g/2)^J d₀ ≤ d_J. So wrap-around
  errors of at most (g/2)·α₀ per step are harmless over any number of steps.
* `harnack_holder`: a discrete Wang-type Harnack inequality,
  Σ K₂u ≤ M^{1/p}(Σ K₁u)^{1/q}(Σ K₁(K₂/K₁)^p)^{1/p} for kernel rows K₁ > 0, K₂ ≥ 0 and 0 ≤ u ≤ M. With
  Gaussian rows and p → 1 this is Hamilton's |∇ log P_t u|² ≤ (2/t)·log(M/P_t u).

**The theta split in the lattice picture.** A theta window is the pullback of a periodised Gaussian along
x ↦ (γ·x)_γ ∈ T^d. Lift the image to a lattice L ⊇ ℤ^d. The convolution is then a discrete-Gaussian
convolution on L. That is exact up to the Poisson / smoothing-parameter error once both widths exceed the
smoothing parameter η_ε(L) ≲ λ_d(L)·√log(d/ε). This is Micciancio–Regev's smoothing parameter and the
discrete-Gaussian convolution lemmas of Peikert and of Micciancio–Peikert; it is known lattice material,
and only its use for Bohr windows is in question here. Short relations among the frequencies are harmless:
they only lower the effective rank (§88, measured). The real constraint is the **successive minima of L**.
1-D numerics (`scratch/r29/wrap.out`) give the per-direction TV of D_s vs D_{s√(1−θ²)}∗D_{θs} on rℤ:

| spacing/(θs) | ≤ 0.7 | 1.0 | 1.5 | 2.0 | 3.0 |
|---|---|---|---|---|---|
| θ = 1/2 | ≤ 4·10⁻¹⁴ | 2·10⁻⁷ | 8·10⁻⁴ | 0.014 | 0.079 |
| θ = 0.3 | ≤ 8·10⁻¹⁷ | 1·10⁻⁸ | 2·10⁻⁴ | 0.004 | 0.017 |

So the isotropic split fails exactly in directions whose lattice spacing is ≳ θs.

**Anisotropic (fine-sublattice) split.** Let L_f be the sublattice generated by the vectors of L of length
≤ θs/√(ℒ + log dJ), with span V. Every sheet ℓ₀ + L_f carries the isotropic Gaussian restricted to it, which
is an exact Gaussian on V. So W = σ′∗κ′ with κ′ = D_{θs} on L_f and σ′ = sheet weights × D_{s√(1−θ²)} on
each sheet. This is exact up to e^{−Ω(ℒ + log dJ)} ≤ gα₀/(2J). Coarse directions (spacing above
θs/√(ℒ + log dJ)) are frozen: κ′ does not move them, which is harmless for the loss (`loss_zero_of_fixed`).
A direction becomes coarse once and stays coarse. Localising it later to one sheet costs a width factor
≤ √(ℒ + log dJ)/θ, once per direction, so log(1/volume) grows by O(d log ℒ) in total. That is ≪ d·ℒ, the
budget the 1/6 exponent allows.

**Verdicts for the other Kelley–Meka steps relative to theta windows.**

| step | verdict | cost |
|---|---|---|
| carry-over (split) | exact up to smoothing error (Lean: `theta_split_*`; anisotropic split above) | constant θ; O(d log ℒ) once in total for coarse directions |
| wrap-around over O(ℒ) steps | negligible: per-step TV ≤ gα₀/(2J) with the fine threshold θs/√(ℒ + log dJ); `ledger_iterate_err` | gain g → g/2 |
| sifting (dependent random choice) | measure-agnostic; the comparison measure W∘W = Θ_{√2·s} is exact | none |
| Hölder lifting (3AP deficiency to L^p) | needs the midpoint window Θ_{s/√2} (dilation by 2 is exact up to a half-period alias e^{−Ω(1/s²)}); the exact split Θ_s = Θ_{s/√2}∗Θ_{s/√2} gives a dichotomy: increment at ratio 1/√2, or midpoint density ≈ α | constant ratio (vs Bourgain's c/d); every comparison must be arranged as wide = narrow∗narrow, never narrow∗narrow ≈ narrow |
| spectral positivity | **exact** for any positive-definite window (Lean: `posChar_moment_nonneg`); boxes need regularity because μ̂_B changes sign | none |
| almost periodicity (one-sided Mehler) | native: Mehler on theta windows is the discrete OU | b ≍ δ/log ℒ (§86), so θ = √b ≍ (log ℒ)^{−1/2}, conditional on (D), (Jmp), (Asym) |
| Chang / Bohr conversion (G2) | in theta windows a spectral character Σ m_iλ_i has phase spread θs·‖m‖₂ (ℓ², not ℓ¹). New frequencies enter at width ≍ 1/‖m‖₂ ≳ ℒ^{−2}, through the δmin channel (counted once per frequency: O(d log ℒ) in total). On old directions the cost is the (D) degree budget, not an extra loss. A **local Chang lemma relative to Θ** (Riesz products against Θ̂ ≥ 0, which needs Θ̂ small at nonzero combinations, i.e. new widths ≍ 1) is plausible but **not proved** | δmin on new frequencies; (D) on old |
| density-increment transfer | exact: the output is σ′∗κ′, rows of the Mehler factor at moved centres (`partialJ_moved`), i.e. a theta window again | none |
| final conversion to ℤ / counting | standard (theta window ⊂ Bohr box of radius O(s√ℒ) up to e^{−ℒ}) | constant |

**Net.** In theta windows every step except the Mehler almost-periodicity step runs at constant ratio. The
remaining per-step radius cost is θ ≍ (log ℒ)^{−1/2}, set by the one-sided Mehler loss (b ≍ δ/log ℒ). So even
with every theta piece in place the conditional outcome is the **log log log shape** of §87, not log log removal,
unless (D) can be done at constant b, which the §86 toy-model numerics speak against. Three things are
unproved: the local Chang lemma relative to Θ; the anisotropic split as a Lean statement on lattices (only
the character-sum form is in Lean); and (D), (Jmp), (Asym).

**Priority 2: two-step Hamilton.**
* Hamilton's bound (from `harnack_holder` with p → 1) gives, after a preliminary Mehler step at b₀,
  |∇ log F₁|² ≲ log(M/F₁)/b₀ with M ≤ 1/α in the group. Hence E_b(clip g₁) ≲ (b/b₀)·E_ν[1_band·log(M/F₁)]
  ≤ C·b·ℒ/b₀. That is **only ℒ**.
* It cannot see that linear components were removed: Hamilton is sharp for halfspace-type u. Clipping does
  not help, because the bound is in terms of log(M/F₁) and F₁ ≈ 1 on the band, so log(M/F₁) ≈ ℒ there. The
  threshold-height lemma controls f-averages of g, not sup F. So neither recovers log ℒ.
* **Circularity.** The preliminary step at constant b₀ has its own one-sided loss, and bounding that is the
  original problem. Toy model (`scratch/r29/ham.out`): loss₀ = 0.05–0.96 at b₀ ∈ {1/16, 1/4}.
* Toy numbers: the bound holds, loose by 3–71×; E_b(clip g₁)/b ≤ 1.5; the mean of log(M/F₁) on the band is
  5–278 (≈ 2ℒ for k = 2, because the Gaussian toy has sup F ≈ 1/α², while the group has F ≤ 1/α).
* Verdict: two-step Hamilton gives C·b·ℒ, i.e. Raghavan's shape; no log ℒ.

**Priority 3: the Kıral record.**
* The Zenodo record (10.5281/zenodo.24643029, version 10.5281/zenodo.24643030) returns 410 with removal
  reason "retracted", 2026-12-02 14:37 UTC (8:37 AM CST).
* Wayback Machine has only a 410 snapshot (2026-12-03). The PDF
  `Removing_a_Logarithmic_Loss_in_Roths_Theorem_Review_Draft.pdf` (named in OpenAlex) redirects to the deleted
  record. Not on arXiv; not on the aiXiv front page.
* DataCite still lists the DOI as "findable" (updated 2026-12-02).
* The public search-index text of the record contains, besides the abstract and introduction already quoted
  in §88, a "Note on the use of AI tools". It states that AI tools generated, revised and checked the proof and
  manuscript, and that the named author "did not contribute to the mathematical argument, write the manuscript,
  or independently verify the proof".
* No public statement of the reason for the retraction, and no public discussion, was found. We do not
  speculate on the reason.

**Remaining gap (precise).**
(i) A local Chang lemma relative to theta windows, and the anisotropic split stated on lattices.
(ii) (D) at the scale needed. Even with (D) at b ≍ δ/log ℒ the theta ledger gives log log log, not log-log
removal. Removal needs the one-sided Mehler loss ≤ δ at constant b, which the §86 numerics contradict for
the toy family; so the almost-periodicity step itself would have to change.
(iii) (Jmp), (Asym), the Bohr-slab placement.

No improvement is claimed.

## §90. Round 30: 3AP counts of the degree-k toy sets, and the product transplant

**Question.** The §86 toy that forces b ≍ δ/log ℒ uses spread even-degree-k threshold sets A = {T_k ≥ c},
k ≈ log₂ℒ. It ignores the facts that A is 3AP-free (or 3AP-poor relative to the window) and that
Kelley–Meka only calls almost periodicity on the sifted sets A₁, A₂ and on S = {μ_A∘μ_A large}. Can the
worst case occur in that setting?

**Progress.**

**Lean.** `ThreeAP.lean` has 8 theorems, all axiom-clean (floor 1323 → 1331).
* `pair_sum_le_pointwise`, `pair_sum_le`: for 0 ≤ u ≤ 1,
  autoc u t + autoc u (2t) ≤ Σu + Σ_x u(x)u(x+t)u(x+2t). So a 3AP-free set has
  |A ∩ (A−t)| + |A ∩ (A−2t)| ≤ |A| at every t ≠ 0.
* `ap3_prod`, `autoc_prod`: on G₁ × G₂ both the 3AP form and the autocorrelation of a product weight factor.
* `ap3_of_free`: a 0/1 indicator with only trivial 3APs has ap3 u = Σu. `ap3_transplant`: for A₁ × R with R
  3AP-free, ap3 = ap3(A₁)·|R|.
* `three_point_expand`: the mean/pair/trilinear expansion of Σ p(a+u)(b+v)(c+w).
* `pd_quadratic_nonneg`: Σ_{x,z} f(x)f(z)k(x−z) is a nonnegative real for any positive-definite (PosChar) k.
  So over steps drawn from a theta window the pair terms of the 3AP form are ≥ 0.

**Numerics** (`scratch/r30/ap3.py`, exact 1-D Gauss–Legendre quadrature in log space; d → ∞ Gaussian model).
For spread degree-k chaos, T_k at the midpoint is r(U₁+U₃) + √(1−2r²)ξ with r = 2^{−k/2}.

* (W1) Wide 3APs (X, Z iid, midpoint (X+Z)/2), cone sets: log(Λ/α³) is large and positive. For example
  ℒ = 9.2: 8.75 (k=2), 7.29 (k=3), 1.80 (k=8); ℒ = 36.8, k=5: 19.38; ℒ = 147.4, k=7: 45.09;
  ℒ = 589.5, k=9: 97.12. The first-order value is ≈ 4ℒ·2^{−k/2}, i.e. ≈ 4√ℒ at k = log₂ℒ.
* (W2) Fixed threshold: Λ/α³ is tiny only because the midpoint density α_mid = Φ̄(c·2^{k/2}) is tiny.
  Relative to α²α_mid the count is ≈ e^{2ℒ} (17.0, 72.3, 293.4, 1177.6). That is a scale mismatch, i.e. a
  density change between scales (an increment at the midpoint scale), not a genuinely 3AP-poor set.
* (S) Small steps t at Mehler scale b, the regime where the toy loss lives: P(x, x+t, x+2t ∈ A)/α =
  0.45–0.77 at b = 2⁻¹⁰, and P₁₂₃/α³ = e^{13}–e^{27}. The 3AP-free pair test (P₁₂ + P₁₃ − α)/α ≤ 0 is
  **violated** at b = 2⁻¹⁰ (0.15–0.65), and holds only at b ≥ 2⁻⁶.

So, **literally, case (ii):** the toy sets carry a large 3AP surplus at the scales where they force small b,
and they cannot be 3AP-free there (`pair_sum_le`).

**But the structure transplants into 3AP-poor sets, so no general (ii) statement holds.** Take
A = A_s × R ⊂ G_s × ℤ/q, with A_s the toy set and R ⊂ ℤ/q 3AP-free of Behrend density β
(log 1/β ≈ 2√(2 ln 2 · ln q)). By `ap3_prod` / `ap3_transplant`, normalised,
Λ/α³ = (Λ_s/α_s³)·1/(qβ²). Choosing log q = surplus + 2 log(1/β) + 1 gives Λ/α³ = e^{−1}, and any smaller
value is available (`scratch/r30/crt.out`):

| ℒ_s | k | log surplus | log q | log 1/β | ℒ_total/ℒ_s |
|---|---|---|---|---|---|
| 9.2 | 3 | 7.29 | 36.9 | 14.3 | 2.56 |
| 36.8 | 5 | 19.38 | 55.5 | 17.5 | 1.48 |
| 147.4 | 7 | 45.09 | 91.0 | 22.5 | 1.15 |
| 589.5 | 9 | 97.12 | 157.2 | 29.5 | 1.05 |

Asymptotically log q ≍ √ℒ_s and log(1/β) ≍ ℒ_s^{1/4}, so ℒ_total = ℒ_s(1 + o(1)) and log ℒ is unchanged.
For a window that does not resolve the ℤ/q factor (such as the initial window, or any Bohr set without
q-frequencies), the Mehler kernel never moves the q-coordinate. So the almost-periodicity loss of A equals
the toy loss of A_s (`loss_zero_of_fixed`, §88), and b ≍ δ/log ℒ is still forced. Windows that do resolve
ℤ/q need a q-coset increment, which is unpaid: the gain is exp(c√log q) at radius 1/q.

**Sifted sets and S.** Sifting commutes with products (`autoc_prod`; intersections of translates of a product
are products), so A₁, A₂ = (sifted A_s) × (sifted R). On the A_s factor, translates of {T_k ≥ c} by
Mehler-scale shifts are degree-≤k threshold sets again, so the sifted factor carries degree-≤k structure of
the same kind. μ_A∘μ_A = (μ_{A_s}∘μ_{A_s}) ⊗ (μ_R∘μ_R), so on the fibre t_R = 0 (where the R factor is at its
maximum 1/β), S restricts to S_s. I have not computed the sifted loss numerically; this paragraph is
qualitative.

**The ten angles.**
1. Hermite expansion of the 3AP form: the degree-k chaos at the midpoint has correlation r = 2^{−k/2} with
   each endpoint (wide model), so the 3AP form reduces to the 3-variable Gaussian (U₁, U₃, U_m) computed
   above.
2. Gaussian noise stability: Λ = α³ + pair terms + trilinear term (`three_point_expand`). With PD step windows
   the pair terms are ≥ 0 (`pd_quadratic_nonneg`), so any deficit must come from the trilinear term.
3. Borell / Mossel–Neeman multi-set isoperimetry: it identifies **maximisers** of positively correlated
   3-point forms (half-spaces), the wrong direction for forcing a surplus on a given structure.
4. Cauchy–Schwarz count: it gives upper bounds Λ ≤ α·‖·‖ and no lower bound for a fixed degree structure.
5. Inclusion–exclusion (3AP-free constraint, `pair_sum_le`): it rules out the literal toy at b ≤ 2⁻⁶, but
   not the product transplant, whose step-t overlap in the R coordinate is ≤ β.
6. The KM L^p-mass dichotomy: the transplant's L^p mass comes from the R factor, ‖μ_R∘μ_R‖_p ≈ β^{−1+1/p}.
   It is usable only through a q-coset increment, which is unpaid.
7. Midpoint dichotomy (§89, Hölder lifting): (W2) is the increment branch, while cone sets and transplants
   are the "midpoint density ≈ α" branch.
8. A density-increment check on cone sets: the surplus does not give a paid increment, since the toy sets'
   structure is non-Bohr (degree k ≥ 2).
9. Scale-free check: the (W1) surplus decays like 2^{−k/2}. For k ≫ 2 log₂ℒ the toy sets are 3AP-typical
   even literally, while their Mehler loss persists at degree k.
10. Prior art: product/CRT constructions crossing with a Behrend set are standard (Behrend-type lower-bound
    constructions, and products in ℤ/N₁ × ℤ/N₂ ≅ ℤ/N₁N₂). The use here, as a test of the §86 toy, is
    routine; nothing new is claimed.

**Verdict.** (ii) holds for the literal toy sets, but only because they are not 3AP-free. The obstruction
survives in 3AP-poor sets through the product transplant, so no argument that uses only "A is 3AP-poor"
can revive constant b. This does **not** show that the KM iteration on A_s × R actually pays the toy loss:
the iteration may take the R branch first. What it shows is that excluding the toy needs more than the
3AP count, for example control of the iteration's trajectory. Full log log removal is **not** back in reach
by this route, and no improvement is claimed.

**Correction.** §86 presented the toy as the worst case without checking its 3AP count. The literal toy sets
are 3AP-rich at the relevant scales. The conclusion b ≍ δ/log ℒ stands only through the transplant
(erratum X12 in LOGLOG).

## §91. Round 31: iteration-path control (an adaptive scheduler) and the log log log pieces

**Progress.** Round 30's product transplant A_s × R is **defeated** by scheduling the R factor first, and
that step pays. This corrects §90 (erratum X13). Every structured 3AP-poor family tried this round is
resolved by a paid scheduler step, after which the remaining toy factor is 3AP-rich and the iteration
stops. No scheduler-defeating counterexample was found, and no proof that the scheduler always pays
was found either.

**Lean.** `Scheduler.lean` has 6 theorems, all axiom-clean (floor 1331 → 1337).
* `fibre_exists`: some fibre G × {y} carries at least the average mass (the pigeonhole for coset steps).
* `fibre_prod`: for u₁ ⊗ u₂ with u₂(y) = 1 the fibre is u₁ and the total is Σu₁·Σu₂. So for A_s × R the
  fibre step multiplies the density by exactly 1/β.
* `ledger_paid_total`: if every step costs ≤ K × its gain and the gains sum to ≤ L, the total cost is ≤ K·L.
* `window_parseval_expand`, `window_parseval`: the second moment of Σ cᵢχᵢ against a window Σ a_mψ_m is
  |G|·Σ over the triples with ψ_m + χᵢ = χⱼ. Under dissociativity relative to the window spectrum it is exactly
  |G|·a_{m₀}·Σ|cᵢ|². This is the second-moment core of a local Chang lemma relative to Θ.
* `coset_mass_conv`: a kernel supported on ker π preserves the mass of every fibre of π. This is the exact
  "frozen coarse directions" statement of the fine/coarse split, in group form.

**P1(a). The transplant, scheduled R-first.** In ℤ/N ≅ ℤ/N_s × ℤ/q the fibre G_s × {r} is a coset of a
subgroup of index q (a rank-1 Bohr set at radius < 1/q). Restricting to it, for r ∈ R, raises the density
from α_sβ to α_s (`fibre_prod`; `fibre_exists` for general weights). The step costs log q in log-volume
and gains log(1/β) in ℒ. With Behrend parameters (`scratch/r30/crt.out`):

| ℒ_s | log q | log 1/β | cost/gain |
|---|---|---|---|
| 9.2 | 36.9 | 14.3 | 2.58 |
| 36.8 | 55.5 | 17.5 | 3.16 |
| 147.4 | 91.0 | 22.5 | 4.05 |
| 589.5 | 157.2 | 29.5 | 5.32 |

Asymptotically cost/gain ≍ log(1/β) ≍ ℒ^{1/4}, and the total is log q ≍ √ℒ. That is less than the
log-volume cost of a single standard KM step (≳ ℒ). The resulting set A_s on the full window G_s has
Λ/α³ = e^{surplus} ≫ 1 (§90), so the iteration ends by counting. **The toy loss is never incurred.** The
§90 remark "q-coset increment unpaid (gain exp(c√log q) at radius 1/q)" was wrong: the step is a subgroup
restriction, and the ledger pays it (X13).

**P1(b). The new-frequency route.** A linear hiding A_s ∩ φ⁻¹(R), for a character φ : G → ℤ/q, has the
same 3AP count as the product. Its spectrum is concentrated on ⟨φ⟩. Numerics in (ℤ/p)², with R a greedy
Salem–Spencer set in [0, p/3) (`scratch/r31/hide.out`): Λ/α³ = 0.82, 0.39, 0.59 (p = 211, 401, 601), and the
largest nontrivial Fourier coefficient is 0.91, 0.79, 0.90 of |A|. So the scheduler finds φ as a single new
frequency, and the δmin channel of the theta ledger (§89) admits it at width 1/q. **Nonlinear hiding loses
the poorness:** R∘(x₁² + x₂²) gives Λ/α³ = 1.003, 1.009, 1.045, and R∘(x₁³ + x₂) gives 0.999, 0.999, 0.999,
with spectra ≤ 0.12. Nonlinear compositions do not transport 3AP-freeness.

**P1(c). The adaptive scheduler (formulation).** At each step, with current window W and set A:
1. if A has many 3APs relative to W, stop;
2. otherwise, if some factor or character family Φ not resolved by W carries the L^p mass of μ_A∘μ_A
   (the large spectrum of A outside Spec(W), above threshold η), take the fibre / new-frequency step on Φ
   at radius ≍ η / |Φ|;
3. otherwise take the KM almost-periodicity step (where the toy loss can arise).

`ledger_paid_total` reduces "the scheduler pays" to a per-step ratio bound cost ≤ K·gain with
K ≤ ℒ^{O(1)}. Steps of type 2 satisfy it, with K ≍ log(1/ρ) ≲ log ℒ + log q / log(1/β). The toy loss can
only arise in branch 3, that is, on sets whose 3AP deficit is **not** carried by spectrum outside the window.

**P1(d). Attempts to defeat every scheduler.**
1. *Many incommensurable factors.* A_s ∩ ⋂_{j≤m} φ_j⁻¹(R_j). These are resolved together by one rank-m
   step at radius ≍ 1/max q_j, with the same cost/gain ratio as (a). Weak factors (density 1/2, deficit
   ε_j ≈ ℒ^{−1/2}, m ≈ ℒ) are resolved together at constant radius on the m characters, with a gain
   Π(1 + cε_j) = e^{Θ(√ℒ)} for an O(m) = O(ℒ) rank cost. Paid.
2. *Nonlinear hiding.* It is not 3AP-poor (numerics above).
3. *A "virtual product" with a curved factor:* A = {T_k ≥ c} ∩ {(|x|² − d)/√(2d) ∈ [s, s+η]} in the
   Gaussian model. Chaoses of different orders are asymptotically independent (the Peccati–Tudor theorem),
   so in the d → ∞ limit A behaves like a product, with no group factor to resolve. The shell is 3AP-poor at
   Mehler-scale steps because the midpoint loses |t|² ≈ bd. A translation-invariant step cannot act on the
   shell without acting on T_k. This is the **candidate scheduler-defeating structure**. Against it: a
   theta window of radius ρ centred on the shell turns it into a slab, a single frequency (the centre
   direction), once ρ² ≲ η√d. That costs O(d log(√d/η)) in log-volume, which the d·ℒ budget of the 1/6
   exponent allows when d ≤ ℒ^{O(1)}. The slab ∩ cone set is 3AP-rich (slabs are convex). So the shell is
   also resolved, heuristically. I have not checked that the theta window can be centred on the shell with
   the T_k factor's density preserved, so this is **open, not a proof either way**.
4. *Entangling the poorness with the T_k chaos itself*, for example {T_k ∈ R′}: the values of T_k along a
   3AP are not an AP, so this is again not 3AP-poor.

**Verdict on P1.** Within every family tried, the toy loss arises only after the scheduler has removed the
3AP deficit, and there the set is 3AP-rich and the iteration stops. The open statement is:

> **(Sched)** If A is 3AP-poor relative to a theta window W, then either the large spectrum of A outside
> Spec(W) carries a constant fraction of the KM L^p mass, so a branch-2 step pays, or the almost-periodicity
> step can be run at constant b on A's sifted sets.

(Sched) together with §89 would remove the log log. It is not proved. A generic 3AP-poor set (for example a
random subset of a Behrend-type set crossed with a toy set) need not have a clean factor, and no argument
excludes the toy structure in branch 3. So log log removal is **not** established, and no improvement is
claimed.

**P2. The log log log pieces.**
* *Local Chang relative to Θ.* Sanders' local Chang lemma (Sanders, *Ann. Math.* 2011, Lemmas 4.6 and 6.3,
  and Sanders' Lemma 5.3, as restated in Shkredov et al., *Electron. J. Combin.* 32(3) (2025) P3.18,
  Lemma 17) holds for regular Bohr sets with a loss ρ·dim²(B). For theta windows the Rudin-type moment bound
  holds whenever the frequencies are dissociated relative to Spec(W) at the relevant order.
  `window_parseval` is the order-2 case. The order-2m case is the same expansion with 2m-fold sums and is
  not in Lean. Whether the ρ·dim² loss disappears (exact theta splitting in place of regularity) is open.
  This is an adaptation of known methods, not a new result.
* *Lattice anisotropic split.* `coset_mass_conv` is the exact group-level statement: kernels on the fine
  sublattice (ker π) preserve the sheet masses. The quantitative part (discrete-Gaussian smoothing on
  L_f) is still only the §89 numerics.
* *(D), (Jmp), (Asym).* No progress this round. If (Sched) held, (D) would only be needed in branch 3.

**Angles (≥ 10).** 1 fibre step on the transplant; 2 ledger ratio for Behrend parameters; 3 linear hiding
and its new-frequency step; 4 nonlinear hiding (quadratic, cubic); 5 many strong factors; 6 many weak
factors; 7 the virtual-product shell; 8 shell localisation to a slab; 9 entangled poorness {T_k ∈ R′};
10 local Chang via window Parseval; 11 coset-mass preservation for the anisotropic split.

**Corrections.** X13: §90's "q-coset increment is unpaid" and "the obstruction survives in 3AP-poor sets
through the transplant" are withdrawn. The transplant is defeated by the R-first scheduler.

## §92. Round 32: the shell candidate settled, radial Behrend, and an attempt at (Sched)

**Progress.** The shell candidate is **settled: it is not a counterexample to (Sched)**, and neither are
multiple shells, mixed chaos orders, or a Behrend set in the radius coordinate. Each of them becomes 3AP-poor
only at a fine feature width w. One zoom step to radius √w, centred at a point of A (a narrower theta window,
followed by a rank-1 slab), then makes **both** the radial factor and the degree-k toy factor dense, at
log-volume cost ≈ (d/2)·log(1/w) ≤ d × (gain). Constant-b almost periodicity fails on all of them (shell
Mehler loss 0.94–0.999). So they need the zoom branch, and the zoom branch pays. (Sched) itself is not
proved: the remaining candidate is soft spread degree-k structure on a fine-scale pseudorandom 3AP-poor
background, where zooming costs log k = log log ℒ per gain of δ, which is the log log log shape again. No
improvement is claimed.

**Lean.** `ZoomStep.lean` has 5 theorems, all axiom-clean (floor 1337 → 1342).
* `exists_point_increment`: for weights u ≥ 0 and any window w, some p in the support of u has
  Σ_y w(y)u(p+y) ≥ (Σ_x u(x)Σ_y w(y)u(x+y))/Σu. This is the zoom step: the autocorrelation of A on a
  narrow window is realised as a density on a translate of that window centred at a point of A.
* `deficit_in_trilinear`, `deficit_trilinear_nonpos`: if Λ = α³ + P + T with P ≥ 0 and Λ ≤ (1−ε)α³, then
  T ≤ −εα³ − P ≤ −εα³. The deficit lives in the trilinear term (with `three_point_expand` and
  `pd_quadratic_nonneg`).
* `char_pow_expand`, `window_moment_expand`: the 2m-th moment of Σcᵢχᵢ against a window Σa_jψ_j is |G| times
  the sum over (j, f, g), with f, g : Fin m → κ and ψ_j + Σ_r χ_{f r} = Σ_r χ_{g r}. This is the order-2m
  expansion behind a Rudin-type bound relative to the window spectrum, i.e. the order-2m core of a local
  Chang lemma relative to Θ. The counting step (only trivial solutions under relative dissociativity, giving
  ≤ m!·(Σ|cᵢ|²)^m) is not in Lean.

**Model** (`scratch/r32/shell.py`, `shell.out`; exact d → ∞ limit). The radial coordinate is
R(y) = (|y|² − d)/√(2d). Along x, x+t, x+2t with t ∼ N(0, bI), R_j = R₀ + jv + j²δ, with v = √(2b)Z and
δ = b√(d/2) (concentrated). Degree-2 and degree-k chaoses are asymptotically independent (Peccati–Tudor), so
3-point probabilities factor and log(Λ/α³) adds. Regularity of the window needs √(bd) ≲ 1, so δ ≤ √(b/2).

**(N1) Shell [0, η] × toy.** In the regular regime (δ ≤ η/2) the shell is **3AP-rich**, being a 1-D
interval and hence convex: log(Λ_sh/α_sh³) = 6.5–13.7 for η = 10⁻²–10⁻⁴ and b = 10⁻³–10⁻⁴. Added to the toy's
small-step surplus (18.1 at ℒ_T = 9.2; 72.6–73.3 at ℒ_T = 36.8), the totals are 24.6–87.0. The shell is
3AP-free only in the curvature regime δ ≥ η (it gives −∞ at δ = 2η), which needs η < √(b/2).

**(N2) Radial Behrend.** The radial set is a union of intervals [aD, aD+w], a ∈ S, with S a greedy
Salem–Spencer set in [0, N) and D = 1/N. For N = 64, 256, 1024 (|S| = 16, 39, 112), w = D/4 or D/50 and
b = 10⁻³ or 10⁻⁵: log(Λ/α³) = 2.3–8.2, so it is **rich**. Small steps inside one interval dominate, since
Λ ≈ α·w/√(4πb) against α³. It becomes poor enough to cancel the toy surplus e^{2ℒ_T} only when
w ≲ √b·α_rad²·e^{−2ℒ_T}, i.e. log(1/w) ≈ 2ℒ_T + 2ℒ_rad + ½log(1/b) and log N ≈ 2ℒ_T. Mehler loss at
b = 1/64 is 0.94–0.998.

**(N3) Zoom.** Centre the window at p ∈ A with radius ρ. Then T_k(p + ρg) = T_k(p) + √((1+ρ²)^k − 1)·ξ.
* Toy gain log(local density/α_T) at ρ = 0.3/(c√k): 9.09 of 9.2, 36.69 of 36.8, 147.29 of 147.4.
  Cost/d = log(1/ρ) = 3.2, 4.2, 5.1. So cost/(d·gain) = 0.35, 0.12, 0.034.
* Shell [0, η]: zoom to ρ = √η, then a rank-1 slab of width η. Gain log(1/α_sh) = 5.5, 10.1, 19.3, 37.8 for
  η = 10⁻², 10⁻⁴, 10⁻⁸, 10⁻¹⁶; isotropic cost/d = ½log(1/η); (cost/d)/gain = 0.42–0.49; plus a rank-1 slab
  cost of ½log(1/η).
* Radial Behrend at the poor width: zoom to √w costs (d/2)log(1/w) ≈ d(ℒ_T + ℒ_rad + ¼log(1/b)) and gains
  ℒ_T + ℒ_rad (both factors become dense). The ratio is ≈ d per unit, i.e. constant ratio.

**(N4) Almost periodicity at constant b.** Single shell, one-sided Mehler loss: η = 10⁻²: 0.936, 0.984,
0.992 at b = 2⁻¹⁰, 2⁻⁶, 2⁻⁴; η = 10⁻³: 0.994–0.999. On sifted sets (intersections of translates of the
shell, thinner lenses) the loss is at least as large. So constant-b AP fails on all of these, and the zoom
branch is what pays.

**The radial slab increment (`exists_slab_increment`, round 24).** The radial profile of the radial
Behrend set has mean absolute deviation ≈ 2α(1−σ), so the lemma gives a radial shell of relative density
1/σ. That shell is not a window, though. Its realisation is the zoom-plus-slab above, at cost
(d/2)log(1/w). **On its own it does not pay:** the gain is only ℒ_rad ≈ c√(log N), against
log(1/w) ≥ log N, so the ratio is ≍ d·ℒ_rad. It pays here only because the same zoom also delivers the
toy's gain ℒ_T.

**Other variants.** Multiple shells are the radial unions of (N2). Mixed orders Σ_j T_j have local variance
Σ_j jρ², so the same zoom resolves them. Entangled poorness is ruled out (§91). In the smooth d → ∞ model,
every construction from finitely many chaos or radial thresholds of feature width w is resolved by one zoom
to √w. 3AP-poorness against the toy surplus forces log(1/w) ≍ ℒ, so the zoom costs O(d·ℒ) for a gain of ℒ.
**The smooth Gaussian model cannot produce a (Sched) counterexample of this type.**

**Priority 2: towards (Sched).**
1. *Deficit identity.* Lean: T ≤ −εα³ − P, so the deficit sits in the three-way term.
2. *Three-way term vs Mehler loss.* A one-sided Mehler loss ε at parameter b means F = μ_{A₁}∘μ_{A₂} has
   excess mass ε on peaks narrower than √b. For spread degree-k structure the peak scale is ≈ √(b/k).
   `exists_point_increment` turns such a peak at z₀ into a density (1 + ε′) on a translate of z₀ + W_ρ with
   ρ ≈ √(b/k), at cost (d/2)log(k/b). For threshold-type structure (gain ≈ ℒ at once) that pays. For soft
   structure (gain ≈ δ per step) it costs log k = log log ℒ per step, the log log log shape. This is a
   heuristic chain; the step "loss ⇒ peak at scale √(b/k)" is not proved.
3. *Energy increment.* The KM L^p mass (p ≈ ℒ) is not captured by L² energy on Spec_η at constant η for
   generic sets. That is exactly why Croot–Sisask / Mehler almost periodicity is needed. So branch 3 of the
   scheduler is non-empty in general, and (Sched) is a real statement, not a tautology.
4. *Order-2m local Chang.* The expansion is in Lean (above); the counting step and the ρ·dim² question
   remain.

**Remaining gap, made precise.**

> **(Sched-soft)** Let A be 3AP-poor relative to (W, W_b) with no zoom, fibre or single-frequency increment
> paying at constant ratio. Then AP runs at constant b on the sifted sets of A.

The candidate counterexample is a fine-scale pseudorandom 3AP-poor background carrying soft
(constant-amplitude) spread degree-k structure, k ≈ log₂ℒ, afresh at every step. If it can be realised, the
Mehler route's expected answer is log log log. Realising it needs a 3AP-poor background whose KM increments
come only from almost periodicity. That is the generic case, and constructing it explicitly was not
achieved, so this is **not** a counterexample yet.

**Angles (≥ 10).** 1 shell 3AP ratio in the regular regime; 2 curvature regime δ ≥ η; 3 shell × toy totals;
4 radial Behrend counts; 5 zoom on the toy; 6 zoom + slab on the shell; 7 `exists_slab_increment` realisation
and its standalone cost; 8 constant-b Mehler loss on shells; 9 multiple shells and mixed chaos orders;
10 deficit identity (Lean); 11 Mehler loss ⇒ narrow peak ⇒ zoom (heuristic chain); 12 energy-increment
limits; 13 order-2m window moment (Lean).

**Corrections (X14).** §91 said the shell is "3AP-poor at Mehler-scale steps because the midpoint loses
|t|² ≈ bd". That holds only in the curvature regime δ = b√(d/2) ≥ η. With a regular window (√(bd) ≲ 1, so
δ ≤ √(b/2)) and η > δ, a thin shell is 3AP-rich. §91's zoom cost "O(d log(√d/η))" is refined to
(d/2)log(1/η) isotropic plus ½log(1/η) rank-1.

## §93. Round 33: the soft candidate (Sched-soft) in the d → ∞ model; Rudin-type order-2m count in Lean

**Lean.** `Erdos142Lean/KelleyMeka/SoftLayer.lean` (5 theorems, axiom floor 1342 → 1347):
* `autoc_selfconv_eq`, `autoc_selfconv_ge`: Σ_t (u∘u)(t)(w∘w)(t) = Σ_e (Σ_s u(s)w(s+e))² ≥ (Σu)²(Σw)²/|G|.
  Against a self-correlation window (theta windows are of this form) the background factor of a zoom gain
  is never below 1.
* `perm_count_le`: Σ_f Σ_g [g = f∘σ for some σ] Π_r e(f r) ≤ m!·(Σe)^m for e ≥ 0.
* `window_moment_le`: if ψ_j + Σ_r χ_{f r} = Σ_r χ_{g r} forces j = j₀ and g a rearrangement of f
  (dissociativity relative to the window spectrum at order m), then
  ‖Σ_x W(x)|Σ_i c_i χ_i(x)|^{2m}‖ ≤ |G|·‖a_{j₀}‖·m!·(Σ_i ‖c_i‖²)^m. This is the counting step of a local
  Chang lemma relative to theta windows, under that hypothesis. Turning it into a dimension bound (and the
  ρ·dim² question of Sanders' local lemma) is not done.
* `he2_rate_le`: 1 − e^{−2kb} ≤ 2kb (Mehler rate of the degree-k He₂ footprint).

**Priority 1: the soft candidate, d → ∞ model** (scratch/r33/soft.py, exact in log space). Density
α(1 + c·h_k), h_k a normalised spread degree-k chaos, k = round(log₂ℒ), p = ℒ. In the wide-window
Hermite-addition reduction (§86), the footprint of the modulation in μ_A∘μ_A is
F_mod(U) = 1 + 2c·2^{−k/2}U + c²2^{−k}(U² − 1), U ~ N(0,1) moved by the Mehler kernel at rate kb.
* *(C1) Not washed out.* log‖F_mod‖_p = 0.060–0.067 (c = 0.25), 0.21–0.23 (c = 0.5), 0.36–0.39 (c = 0.7) at
  ℒ = 9.2, 36.8, 147.4, 589.5; prediction (p−1)a²/2 with a = 2c·2^{−k/2} gives 0.064–0.072, 0.26–0.29,
  0.50–0.56. Against a background with log‖F_bg‖_p = log 1.25 the modulation carries 21–23%, 49–51%,
  62–64% of the KM L^p mass, independent of ℒ. S = (F ≥ λ) is a halfspace-like set in (V, U), so it is
  U-sensitive: the sifting step keeps the modulation.
* *(C2) Constant-b one-sided loss is large.* Loss/b at b = 1/1024 on S (sifted mass 0.95): background only
  0.23, 0.44, 0.88 (ℒ = 9.2, 36.8, 147.4; k = 4, 6, 8); with c = 0.5: 0.85, 2.22, 5.62; with c = 0.7: 1.17,
  3.03, 7.54. At b = 1/16, ℒ = 147.4, c = 0.7 the loss is 0.94. The excess grows ≈ linearly in k, so the
  admissible b is ∝ 1/k: AP costs a log k factor per unit gain.
* *(C3) One layer is harmless.* Zooming onto a point of A at relative scale ρ = 0.3/√k gains
  E log(local/α) = 0.032, 0.133, 0.225 (≈ c²/2) at cost (d)·log(1/ρ) = 1.90–2.36 per d, so
  (cost/d)/gain = 8.4–73, growing like log k. Paid once, this is O(d·log log ℒ) total, harmless.
* *(C4) 3AP compatibility.* The modulation's 3AP factor is ≤ 1 + 3c² (≤ 2.47 at c = 0.7), so 3AP-poorness
  relative to the window has to come from the background, and can.
* *(C5) Adversarial cascade.* If a fresh soft layer appears at each scale ratio 1/√k (J ≈ ℒ/(c²/2) layers),
  the total zoom cost is d·ℒ·(7.17, 8.32, 9.21, 10.56) at c = 0.5 and ℒ = 36.8, 147.4, 589.5, 10⁴; the excess
  factor tracks log k/c² (ratio 10.56/7.17 = 1.47 = log 14/log 6). Under AP the same cascade costs the same
  log k via b ∝ 1/k. **This is the log log log shape, conditional on realisability.**
* *What realisability needs.* If the background's poorness lives on coordinates disjoint from the
  modulation, a kernel on those coordinates fixes U (`loss_zero_of_fixed`), and if it is a fibre or one
  frequency, the scheduler's other branches pay (§91). So the candidate needs a *generic* 3AP-poor background
  that is co-spread with the modulation and admits no zoom, fibre or frequency increment, and the cascade
  must regenerate at ratio 1/√k rather than at fixed geometric scales θ^j (for fixed θ a deep zoom pays log k
  once). No such background was constructed. Finite simulation is infeasible in the KM regime (a Behrend set
  at N ≈ 1.6·10⁶ has ≈ 220 elements; random-deletion sets have ℒ ≈ ½ log N), and by Kelley–Meka "random-looking
  and 3AP-poor at KM density" is itself excluded at scale, so the candidate must be structured at some scale.
  **Verdict: not ruled out, not constructed.**

**Priority 2: loss ⇒ narrow peak ⇒ zoom, made precise in the model.**
1. One-sided loss ε at b on S ⇒ Σ_j k_j·s_j ≳ ε/b, where s_j is the L^p share of the degree-k_j footprint
   (C2: loss ≈ b·(γ² + k a²)/(γ² + a²) per unit tilt).
2. Constant share at degree k ⇒ amplitude c² ≈ 2^k·s/(2(p−1)) (C1 inverted). Only k ≈ log₂p carries
   constant c; lower degrees have small Mehler rate and are handled by AP at constant b.
3. Amplitude c ⇒ a peak of μ_A∘μ_A of relative height ≈ 1 + c² at width ≈ 1/√k (correlation of h_k at
   displacement z is ≈ e^{−k|z|²/2}): a narrow autocorrelation peak.
4. Peak ⇒ zoom: `exists_point_increment` picks p ∈ A with local density ≥ α(1 + c²/2 + …); by
   `autoc_selfconv_ge` the background factor is ≥ 1. Cost (d/2)log k + O(d).
Hence the zoom pays up to a factor log k per unit gain, and that factor recurs only if the structure
regenerates (C5). Steps 1–3 are model computations, not theorems for general A.

**Angles (≥ 10).** 1 footprint formula; 2 L^p share at p = ℒ (C1); 3 sifting wash-out (halfspace geometry
of S); 4 constant-b loss on S (C2); 5 single-layer zoom (C3); 6 3AP factor (C4); 7 adversarial cascade (C5);
8 fixed-ratio vs 1/√k cascades (deep zoom); 9 separable vs co-spread backgrounds (`loss_zero_of_fixed`);
10 finite ℤ/N and (ℤ/p)^n feasibility; 11 self-correlation windows never lose (Lean); 12 Rudin-type order-2m
count (Lean); 13 Mehler He₂ rate (Lean).

**Correction (X15).** §92 Priority 2 said soft structure gives "gain ≈ δ per step" and that a soft modulation
might be washed out by sifting. In the model the modulation is visible at first order through the
conditional-mean term 2c·2^{−k/2}U, carries a constant L^p share, and a zoom gains ≈ c²/2 (constant) per layer
at cost (d/2)log k + O(d). The log log log shape arises only from regeneration, not from a single layer.

**Remaining gap.**
> **(Sched-soft′)** There is no 3AP-poor A, relative to (W, W_b), whose background is co-spread with a soft
> degree-k modulation (k ≈ log₂ℒ, c constant), has no zoom/fibre/frequency increment at constant ratio,
> and regenerates the modulation at scale ratio 1/√k at every step.
If (Sched-soft′) holds, the scheduler runs at constant ratio and (with §89) the log log would go; if it fails,
log log log is the expected answer for this route. Neither is proved. No improvement is claimed.

## §94. Round 34: the regenerating cascade (Sched-soft′), smoothing before sifting, and the KL budget

**Lean.** `Erdos142Lean/KelleyMeka/SmoothSift.lean` (7 theorems, floor 1347 → 1354):
* `ap3w_avg`: Σ_{a,b,c} π(a)π(b)π(c)·Λ_w(f_a, f_b, f_c) = Λ_w(f̄, f̄, f̄), with f̄ = Σ_a π(a) f_a. If the layer values
  at the three points of a progression are independent, the 3AP count only sees the layer-averaged density.
* `smooth_transfer`, `conv_mass`: Σ_x u(x)(K⋆f)(x) = Σ_z (u⋆K)(z) f(z), and u⋆K has mass (Σu)(ΣK). An increment
  of the smoothed function on the window u is an increment of f on the window u⋆K (a theta window when u
  and K are, `theta_conv` §89), with no regularity loss.
* `multiplier_le`: (1 − e^{−bq})e^{−2tq} ≤ b/(2t) for b ≥ 0, t > 0 and all q.
* `kl_uniform_eq`: KL(μ_A ‖ μ_G) = log(|G|/|A|) = ℒ. `kl_prod_eq`: KL is additive over independent layers.
  `layer_count_le`: J layers each using ≥ g of a budget L number at most L/g.

**Numerics** (scratch/r34/cascade.py; Gaussian quadrature, log1p for products).
* *(N1) KL per bounded soft layer* (h clipped at 0.95/c): 0.0324, 0.1282, 0.2083 at c = 0.25, 0.5, 0.7, so
  J ≤ ℒ/KL (287 to 7.8·10⁶ for ℒ = 36.8 to 10⁶ at c = 0.5). The best-point zoom gain is log(1 + c‖h‖_∞) = 0.668,
  capped by log 2 for any layer with 0 ≤ 1 + ch.
* *(N2) The cascade is 3AP-invisible.* Degree-m chaos values at the three AP points have correlations
  2^{−m/2}, 2^{−m/2}, 0. Layer j has relative degree k^j, so its 3AP factor is 1 + 2c²2^{−k^j/2} ≥ 1. Summed over
  all J layers, log(Λ/α³) = 0.085, 0.043, 0.022, 0.0055, 0.0005 (c = 0.5; ℒ = 36.8, 147.4, 589.5, 10⁴, 10⁶). The
  same layers' L^p footprint at p = ℒ is 0.56–0.61. The ratio of 3AP share to L^p share is
  0.15, 0.076, 0.038, 0.009, 0.001 → 0. The cascade's L^p mass is not driven by any 3AP deficit.
* *(N3) Smoothing before sifting.* Replacing 1_A by g = 1_A ∗ W_t (window kernel, constant t) scales the
  degree-m footprint by e^{−2mt}. The AP loss/b proxy k·share drops from 2.0–10.0 (raw, k = 4–20, c = 0.5) to
  1.21–0.82 at t = 1/16, 0.74–0.07 at t = 1/8, 0.27–0.0003 at t = 1/4. It is always ≤ share/(2et) uniformly in k
  (`multiplier_le` with q = degree).
* *(N4) Deep zoom (b).* Zooming to layer j's scale collects j layers. (cost/d)/gain falls from 14.8 (j = 1) to
  5.55 (j = 64) at k = 4, and to 8.26 and 10.44 at k = 8 and 14 (c = 0.5): the asymptote (½log k)/KL, the same
  log k per layer.
* *(N5) Degree dichotomy (a).* A deficit ε carried at degree m needs relative L² mass M ≥ ε2^{m/2}/2. A zoom
  then gains ≳ min(M/2, log M) at cost (d/2)log m + O(d): (cost/d)/gain = 6.2, 3.8, 1.4, 0.62, 0.30, 0.16
  (ε = 0.5; m = 2–64) and 30.9 → 0.17 (ε = 0.1). Bounded in m, so deficit-carrying structure pays at a ratio
  O_ε(d).

**Answers to (a)–(d).**
* *(a) Amortisation.* For a scheduler that sifts the raw μ_A∘μ_A, no: 3AP-poorness does not force a larger
  layer gain (the layer is 3AP-neutral, N2), and a bounded layer gains at most log 2 per zoom (N1). Cost/gain
  stays ≥ (½log k)/log 2. Deficit-carrying structure does pay (N5), but the cascade carries no deficit.
* *(b) Deep zoom.* Same ratio (N4). For coherent, self-similar layers renormalisation gives nothing extra,
  because the layer count is fixed by KL.
* *(c) Regeneration.* Not excluded by the KL budget (exact, Lean: J ≤ ℒ/KL₁), by F ≤ 1/α, or by 3AP counts.
  The cascade only adds 3APs. Volume cost cannot be paid in KL. A cascade at ratio 1/√k is self-consistent
  in the model.
* *(d) Explicit cascade.* α_bg(V)·Π_j(1 + c·h_{(j)}), with layer j at scale k^{−j/2}. It beats a
  raw-sifting scheduler (cost d·ℒ·log k/c², §93 C5). In the model it does **not** beat a scheduler that
  sifts g = 1_A ∗ W_t: the deficit is the background's (N2, `ap3w_avg`), g keeps the background and
  suppresses every layer's footprint by e^{−2kt}, constant-b AP has loss O(b/t) (N3), and increments transfer
  back to A (`smooth_transfer`).

**Model verdict.** In the d → ∞ model the regenerating soft cascade is not an obstruction. The log log log
shape of §93 belonged to the raw-sifting scheduler, not to the sets.

**Correction (X16).** §93 said the cascade gives the log log log shape "conditional on realisability" and
read constant-b loss ∝ k as forcing b ∝ 1/k. Both statements hold only for a scheduler that sifts the
unsmoothed μ_A∘μ_A at p ≍ ℒ. Sifting at p ≍ ℒ amplifies a pair correlation of size 2^{−k/2} that the 3AP
count never sees. With smoothing first, the cascade costs nothing extra in the model.

**What does not transfer to ℤ/N (the remaining gap).**
> **(Smooth-sift)** Let A ⊆ ℤ/N be 3AP-poor relative to (W, W_b), with no paid zoom, fibre or frequency step.
> Then for some constant t, (i) g = 1_A ∗ W_t is still 3AP-poor, Λ(g) ≤ (1 − ε/4)α³; and (ii) on the sifted
> sets of g, almost periodicity holds at constant b with one-sided loss ≤ ε/8.
* (i) is the substantive half. In the model it is the degree dichotomy N5, so deficit at high degree pays a
  zoom. In ℤ/N, a fine-scale 3AP-poor background (Behrend-type) can lose its deficit under smoothing at a
  constant scale. An analogue of N5 for off-window spectrum ("fine-scale deficit ⇒ paid step") is
  needed and not proved. It is close to the original difficulty that Kelley–Meka's sifting addresses.
* (ii) holds frequency by frequency (`multiplier_le`, dimension-free). The passage to the one-sided L^p
  statement on a sifted indicator 1_S, which is not positive definite, is not proved. Sifting for bounded
  functions g rather than sets is standard in spirit, but its exact form was not checked here.
If (Smooth-sift) holds, (Sched) holds with constant ratio, and with §89 the log log would go. If (i) fails,
the obstruction is a fine-scale deficit, not soft structure. No improvement is claimed.

**Angles (≥ 10).** 1 KL per layer and layer cap; 2 best-point vs average zoom gain; 3 amortisation under raw
sifting; 4 deep zoom j layers; 5 coherent / self-similar layers; 6 3AP factor of the explicit cascade;
7 deficit share vs L^p share; 8 fibre averaging identity (Lean); 9 smoothing before sifting, footprint
suppression; 10 window-convolution transfer (Lean); 11 frequency multiplier bound (Lean); 12 degree
dichotomy for deficit-carrying structure; 13 what fails to transfer to ℤ/N (fine-scale deficits, PD vs 1_S).

## §95. Round 35: (Smooth-sift) in ℤ/N — fine deficits, Behrend tests, symmetric sifting and a PD error bound

**Lean.** `Erdos142Lean/KelleyMeka/FineDeficit.lean` (6 theorems, floor 1354 → 1360):
* `ap3w_telescope`: Λ(f,f,f) − Λ(g,g,g) = Λ(f−g,f,f) + Λ(g,f−g,f) + Λ(g,g,f−g).
* `ap3_le_sup_mul_sq`: 0 ≤ g ≤ m ⇒ Σ_x Σ_t g(x)g(x+t)g(x+2t) ≤ m(Σg)².
* `drc_moment`: |G|·Σ_x (g∘g)(x)^p = Σ_{s∈G^p} (Σ_y Π_i g(y+s_i))². This is dependent random choice for
  functions: the sifted products g_s appear in squares, so the almost-periodicity object g_s∘g_s is positive
  definite.
* `multiplier_le'`: (1 − e^{−bq})e^{−2tq} ≤ (b/t)e^{−tq}.
* `pd_error_le`: for a_ξ ≥ 0, q_ξ ≥ 0, |c_ξ| ≤ C,
  |Σ a_ξ e^{−2tq}(1 − e^{−bq})c_ξ| ≤ C(b/t)Σ a_ξ e^{−tq}.
* `energy_le_sup`: Σu² ≤ mΣu for 0 ≤ u ≤ m.

**Part 1: does the deficit survive 1_A ∗ W_t?**
1. *The formulation of §94 (i) is false as stated (X17).* At the first step W is the whole group, so
   1_A ∗ W_t ≡ α and Λ = α³ for every A. More generally, whenever the deficit-carrying frequencies lie
   outside Spec W, smoothing by the current window removes the deficit. The smoothing kernel has to be
   built after the step that finds those frequencies.
2. *Splitting.* By `ap3w_telescope` the fine part enters through three terms ⟨f − f∗K, Φ_j⟩. Here Φ_j is a
   two-fold convolution of f and f∗K, evaluated along the progression. So "the fine part carries the deficit"
   is the same as "some Φ_j is not K-almost-invariant in L¹(μ_A)".
3. *Linear Fourier branch: Roth strength only.* Bounding Λ(f−g,f,f) by sup_ξ (1−Ŵ_t)|f̂| · ‖f‖₂² gives an
   off-window coefficient ≥ εα²/3. That is a density gain ≈ εα per frequency, ratio ≍ 1/(εα): unpaid.
4. *Energy pigeonhole over scales t_j = 2^{−j}t₀.* The band deficits are ≤ E_j/α² with Σ_j E_j/α² ≤ 1/α. So up
   to J/(εα) bands can carry ε/J each. No O(1)-scale pigeonhole is available from linear energy. The
   adaptive choice t* = the largest t keeping (1 − ε/4) of the deficit costs d·log(1/t*) per step, which is
   paid only if log(1/t*) = O(1).
5. *Concentration (zoom) branch, rigorous.* If the smoothed count has a surplus,
   Λ(1_A ∗ K) ≥ Q·α³·(comparator), then `ap3_le_sup_mul_sq` forces ‖1_A ∗ K‖_∞ ≥ Qα: a translate of K with
   relative density Q, i.e. a zoom with gain log Q at cost rank·log(1/ρ).
6. *Croot–Sisask branch.* The three Φ_j are convolutions with one set factor, so Croot–Sisask in L¹(μ_A)
   (moment O(log 1/ε)) should give an almost-period set T with poly(ℒ) new frequencies, on which
   ⟨f − f∗K_T, Φ_j⟩ ≤ εα³/4. Then smoothing by W ∩ T keeps the deficit. This is the standard Bohr-set
   Croot–Sisask lemma, not re-derived here, including the dilated factor f(2·). Standard Bohr Croot–Sisask, however,
   shrinks the old directions by ≍ ε/rank, which is exactly the origin of the log log (LOGLOG §0.1).
7. *Behrend tests in ℤ/N* (scratch/r35/behrend.py, crossing.py). The sets are
   A = {Σ a_i B^i : a_i < M, Σa_i² = r} in ℤ/B^{d+1}, with B = 2M − 1 and (d, M) = (3, 25), (4, 12), (5, 7):
   |A| = 54, 204, 340, α = 9.4·10⁻⁶ to 7.0·10⁻⁵, and only trivial 3APs.
   * The top Fourier coefficients are ≈ |A| (ξ = 1 and ξ ≈ N/2), because A sits in an interval of
     length N/(2B). The frequency branch fires at constant ratio.
   * Relative to the digit box P, after smoothing by a theta window: Q = Λ(1_A∗K)/(dens_P³·Λ(1_P∗K)).
     Rank 1 (ξ = 1): Q = 1.0002–1.019, so the deficit is gone. All d + 1 digit frequencies at
     ρ = 0.25–2 digit units: Q = 42.4 → 2.03, 7.93 → 1.22, 4.18 → 1.00. For ρ ≤ 0.2 (d = 4) Q saturates at
     7.97.
   * Q ≥ 1 at every tested scale, so **the deficit never survives smoothing**, and the concentration branch
     fires: zoom gain log max(1_A∗K/(dens_P·1_P∗K)) = 4.62 = log(1/dens_P), at cost log(1/ρ) = 1.39–3.51 per
     rank.
   * Caveat: at feasible N these sets are tiny and the smoothed counts are dominated by trivial progressions.
     This is not the Kelley–Meka regime. The d → ∞ sphere is §92: 3AP-rich in the regular regime, and a zoom
     pays.

**Part 2: almost periodicity at constant b on the sifted sets of the smoothed function.**
1. *Symmetric sifting* (`drc_moment`). The sifted object is g_s ∘ g_s, which is positive definite (ĝ ≥ 0),
   for functions as for sets.
2. *PD error bound, no majorant needed* (`pd_error_le` with c = 1̂_S, |1̂_S| ≤ μ(S)). For
   F = (μ_{A′}∘μ_{A′}) ∗ W_{2t}: |⟨F − F∗W_b, 1_S⟩| ≤ μ(S)·(b/t)·E_{A′}(t/2), where
   E_{A′}(s) = ‖μ_{A′} ∗ W_s‖₂². Equivalently ≤ μ(S)·[E(t) − E(t + b/2)], the energy drop. This is
   dimension-free, up to the theta aliasing F3.
3. *Smoothed sifted weight* 1_S ∗ W_b: ⟨F∗W_b, 1_S⟩ = ⟨F, 1_S∗W_b⟩, the same estimate. A PD majorant of 1_S is
   not needed.
4. *Re-roughening by sifting.* The functional sifted products g_s = Π_i g(·+s_i) of a t-smooth g are smooth
   only at scale t/m_eff. For g = α(1 + ηh), m_eff = pη²/(1+η²) exactly (scratch/r35/meff.py). At constant
   KM excess log‖F‖_p = λ (η² ≈ 2λ/p), m_eff ≈ 2λ: 0.43–0.45 (λ = log 1.25), 1.22–1.39 (log 2), 1.67–2.00
   (λ = 1) for p = 10 to 10⁴. So the PD error factor is (b/t)(1 + m_eff) ≈ 1.4–3.0: bounded. The worst
   case (η² ≍ 1) is m_eff ≍ p/2, i.e. b ∝ t/p (log log returns). This is a model computation (independent
   factors), not a theorem.
5. *Energy dichotomy* (`energy_le_sup`). Either E_{A′}(t/2) ≤ M, or ‖μ_{A′} ∗ W_{t/2}‖_∞ ≥ M, an increment
   for the *sifted* set A′. That transfers to A only if M ≥ (α/α′)(1+η), and α′ ≈ α^{O(p)}. So E_{A′} can be
   as large as α/α′ without a paid step.
6. *Croot–Sisask on the smoothed function.* Valid (one set factor), but its almost-period set is a new Bohr
   set with old-direction shrink ε/rank, the same cost as raw. It does not give constant b.

**Remaining gap.**
> **(CS-Θ, L¹)** Part 1: there is a theta window K = W′ ∩ T, with poly(ℒ) new frequencies and old directions
> shrunk by a constant only, such that ⟨f − f∗K, Φ_j⟩ ≤ εα³/4 for the three convolutions Φ_j. This is
> low-moment Croot–Sisask relative to Θ.
> **(Energy)** Part 2: the sifted function's energy E_{A′}(t/2) and effective order m_eff are O(1) unless a
> paid step exists.
With both, (Smooth-sift) holds in the corrected form, and with §89 the log log would go. Neither is proved.
(Energy) is a statement about sifted sets that the PD bound reduces almost-periodicity to. (CS-Θ, L¹) is a
low-moment form of the original theta-window question. No improvement is claimed.

**Angles (≥ 10).** 1 telescoping split (Lean); 2 Fourier bound for the fine part (Roth strength); 3 energy
pigeonhole over scales; 4 adaptive t* and its price; 5 concentration ⇒ zoom (Lean); 6 Croot–Sisask in L¹(μ_A)
for the three convolutions; 7 rank-0 counterexample to §94 (i); 8 Behrend sets in ℤ/N, three sizes;
9 crossing scale and zoom gain (Behrend); 10 symmetric functional sifting (Lean); 11 PD error bound
without a majorant (Lean); 12 smoothed sifted weight; 13 re-roughening m_eff; 14 energy dichotomy and
transfer from A′ to A; 15 Croot–Sisask on the smoothed function.

**Correction (X17).** §94's (Smooth-sift)(i) used the current window W_t as the smoothing kernel. That
form is false (at rank 0, smoothing gives Λ = α³), and Behrend tests confirm that the deficit never survives
smoothing at window scale. §94's N3 also ignored the re-roughening of sifted products (factor 1 + m_eff;
bounded in the model at constant KM excess, ≍ p in the worst case). The corrected target is
(CS-Θ, L¹) + (Energy).


## §96. Round 36: (Energy) via the sifting identity, the flat lemma, and where Croot–Sisask needs ε/rank

**Progress (Lean, `SiftEnergy.lean`, 6 theorems, axiom-clean).**
* `sift_pointwise`, `sift_avg`: Σ_{s∈G^p} (g_s ∘ g_s)(x) = |G|·(g ∘ g)(x)^p with g_s = Π_i g(· + s_i), and so
  Σ_s ⟨g_s ∘ g_s, h⟩ = |G|·⟨(g ∘ g)^p, h⟩ for every weight h.
* `l1_of_onesided`, `ap3_flat` (flat lemma): if 0 ≤ g ≤ (1+η)a with mean a, then Σ|g − a| ≤ 2ηa|G| and
  |Σ_x Σ_t g(x)g(x+t)g(x+2t) − |G|²a³| ≤ 6η(1+η)²a³|G|².
* `pow_sub_pow_le'`: x^p − y^p ≤ p·x^{p−1}(x − y) for 0 ≤ y ≤ x.
* `mix_shift_ge`: for antitone π and α ≥ 0, Σ_{u<n} α(u+1)π(u) ≥ Σ_{u≤n} α(u)π(u) − α(0)π(0). This is
  the discrete one-sided shift inequality for scale mixtures of theta windows.

**Target A, (Energy).**
1. *Sifting identity ⇒ the α/α′ weighting.* Weight the sifting choice s by P(s) ∝ ‖g_s‖₁². Then
   `sift_avg` gives E_P⟨G_s, h⟩ = E[F^p h]/E[F^p], where G_s is the normalised self-correlation of g_s and
   F = g∘g normalised. In particular E_P[E_s(t/2)] = E_{W_t}[F^p]/E[F^p]. The averaged sifted energy is a
   tilted p-th moment of F on the window. This replaces the raw-density threshold α/α′ of §95 (5): the
   comparison is now made against the sifting measure itself, not against α. Checked numerically (N2,
   brute force over G^p, relative error ≤ 1e−14).
2. *Smoothed sifting is a dichotomy.* For g = 1_A ∗ W_t, F_g is positive definite, so
   F_g ≤ F_g(0) ≤ ‖g‖_∞/a =: 1+η. With Hölder lifting ‖F_g‖_p ≥ 1+ε this gives
   E_P[E_s(t/2)] ≤ ((1+η)/(1+ε))^p. Either η ≥ ε, which is a density increment ≥ 1+ε of A on a translate
   of W_t (paid), or E_P ≤ 1. The AP error from smoothing at b is ≤ (b/t)·p·((1+ε/2)/(1+ε))^{p−1} ≤
   (b/t)·O(1/ε) (`pd_error_le`, `pow_sub_pow_le'`; N4: max over p is 2.4, 4.6, 8.3 at ε = 0.5, 0.2, 0.1).
   N3 (clustered set in ℤ/4001) respects the bound at every p tested. The bound itself grows with p
   (2.6 → 69), because that set has an increment at scale t, so the paid branch applies.
3. *The flat lemma makes (2) unnecessary.* By `ap3_flat`, a 3AP deficit ε of the smoothed g already forces
   ‖g‖_∞ ≥ (1 + cε)a with c ≍ 1/6, a direct increment, with no sifting. So for smoothed functions,
   (Energy) and §95 Part 2 are moot. Everything reduces to **Part 1**: does a deficit of 1_A that
   disappears under smoothing at constant scale (a fine-scale deficit) force a paid step? (N5: in 200
   random tests the ratio to the bound was ≤ 0.002, so the constant 6 is far from tight.)
   Caveat: `ap3_flat` is stated in the whole group with uniform marginals. Inside a window the three
   marginals are μ_W, μ_W ∗ μ_{W_b}, μ_W ∗ μ_{W_{4b}}, and Gaussian 3AP measures never have equal
   marginals. Using the lemma relative to a window needs marginal comparability (line L1 below).
4. *Raw sifting (heuristic only).* Fine clusters make the raw sifted energy large (N3: 7.5 → 28). Pricing
   their zoom at ≤ (p/d)·gain per direction suggests this is paid once d ≥ p. That is not proved.

**Target B, (CS-Θ, L¹): the lines that need ε/rank.**
* *(L1) Regularity / marginal comparability.* Bohr sets need ρ ≲ 1/d for ‖μ_B ∗ μ_{B_ρ} − μ_B‖₁ to be
  small (Bloom–Sisask, "Breaking the logarithmic barrier in Roth's theorem", Definition 4.2 and Lemma 4.5:
  ≪ ρd). Their almost-periodicity theorem (Theorem 5) takes B′ = B_ρ with ρ ≈ cδα/(dk). There the α comes
  from absolute total variation. For theta windows the total variation is ≍ b√d (Gaussian), so exactness
  (θ_s ∗ θ_b = θ_{s+b}) does not by itself remove the rank dependence.
  *Scale-mixture attempt.* Take μ_π = ∫θ_s π(s)ds with π(s) = e^{−(s−s₀)/δ}/δ on [s₀,∞). Then
  μ_π ∗ θ_b = μ_{π(·−b)} exactly, and (`mix_shift_ge`, continuous analogue) the marginal density is
  ≥ (1 − (b/δ)(1+η))·D, where D is the density on μ_π and 1+η = max_{s∈[s₀,s₀+b]} α(s)/D. This gives a
  dichotomy: either η ≤ η₀ (one-sided regularity with constant loss, independent of d), or a pure window θ_s
  has density ≥ (1+η₀)D.
  *Numerics (N1, Gaussian model, radial sets, d = 10…10⁴).* η grows with d (≈ 0.4–1.2 at d = 10,
  8–21 at d = 1000, 55–122 at d = 10⁴). The mixture's marginal ratio is about the pure-theta ratio, and
  both decay like a power of d. So in these tests the increment branch always fires, and the mixture
  does not improve the marginal itself. The increment also lands on a pure window θ_s, while the
  density being tracked is the mixture density D. Restarting the mixture at s need not keep D′ ≥ D. So
  the dichotomy is **not** yet an iteration-ready paid step. No novelty is claimed. Two web searches found
  no prior use of exponential scale mixtures of Gaussian Bohr windows, and that is not a broad search.
* *(L2) k-fold iteration of the almost-period kernel.* k ≍ p ≍ ℒ. Theta exactness gives θ_b^{∗k} = θ_{kb},
  so the radius shrink is 1/√k, still log ℒ (round 26). In the L¹ (low-moment) version, k = O(log 1/ε) is
  constant.
* *(L3) Local Chang/Bogolyubov conversion* (Sanders' ρ·dim² loss). `window_moment_le` gives only the
  counting step. This line is open.
* *Radial (Li–Yau) analysis.* ∂_s log α(s) ≥ −d/(2s). A first-order radial bias can be removed by moment
  matching: a dilation with O(1) log-volume cost, and the Jensen gain is ≥ dγ²/4. A second-order radial
  variance deviation κ ~ 1/d still gives a constant marginal drop at constant b with no paid zoom. This is
  the case the scale mixture was meant to handle, and N1 shows it handles it only through the unresolved
  increment branch.

**Remaining gap (precise).**
> **(Fine-Θ)** Inside a theta window W (density α on W), if 1_A has 3AP deficit ε relative to W but 1_A ∗ W_b
> (b a constant fraction of W's scale) has none, then there is a paid step: a window with poly(ℒ) new
> frequencies, old directions shrunk by a constant, and density ≥ (1 + cε)α relative to its own
> marginal.
Via low-moment Croot–Sisask this needs (L3) without ρ·dim² loss, (L2) only when moments are high, and (L1)
an iteration-ready form of window-relative marginal comparability (the scale-mixture dichotomy plus density
monotonicity under restart). (Energy) is no longer part of the gap. No improvement is claimed.

**Angles (≥ 10).** 1 sifting identity (Lean, N2); 2 tilted-measure form of E_P (resolves α/α′); 3 smoothed
functional sifting dichotomy; 4 error factor p·((1+ε/2)/(1+ε))^{p−1} (N4); 5 flat lemma (Lean, N5);
6 raw sifting zoom pricing (heuristic); 7 L1 via Bloom–Sisask Lemma 4.5 / Theorem 5; 8 Gaussian TV ≍ b√d;
9 exponential scale-mixture windows (Lean discrete lemma, N1); 10 L2 via θ_b^{∗k} = θ_{kb}; 11 L3 and
window_moment_le; 12 radial Li–Yau first and second order; 13 window-relative marginal mismatch of 3AP
measures.

**Correction (X18).** §95 listed (Energy) as half of the remaining gap. For the smoothed function it is
moot: `ap3_flat` turns a smoothed deficit into an L^∞ increment directly, and smoothed sifting is a
dichotomy (item 2). §95 (6) and earlier rounds' "standard CS shrinks old directions by ε/rank" is refined:
the ε/rank comes from three lines (L1 regularity, with ρ ≈ cδα/(dk) in Bloom–Sisask Theorem 5; L2 k-fold
iteration; L3 local Chang conversion), and theta exactness alone fixes only part of L2. The
scale-mixture fix for L1 sketched while working this round is a dichotomy, not a paid step (N1).


## §97. Round 37: (Fine-Θ) — maximal-scale selection for L1, and where Sanders' d² comes from (L3)

**Progress (Lean, `ScaleSelect.lean`, 6 theorems, axiom-clean).**
* `geom_restart`: the exact restart identity r·Σ_{u<n} α(u+1)rᵘ = Σ_{u≤n} α(u)rᵘ − α(0).
* `iter_step_ge`: r·D(u+1) ≤ D(u) for all u implies rʲ·D(u+j) ≤ D(u).
* `max_scale_marginal`: if m maximises D·w on [0,n], then for j ≤ k ≤ m,
  r^{k−j}·(w(m−k)/w(m))·D(m−k) ≤ D(m−k+j).
* `potential_count`: a gain of (1+η) per step with x₀ ≥ 0 and xₙ ≤ 1 gives (1+η)ⁿx₀ ≤ 1.
* `shift_tv_antitone`: Σ_{u<n} |π(u+1) − π(u)| = π(0) − π(n) for antitone π.
* `semigroup_annihilate`: e^{−sq} ≥ κ implies 1 − e^{−s′q} ≤ (s′/s)·log(1/κ).

**(1) L1: iteratable form.**
1. *Re-mixing the increment branch (idea 1): no in general.* By `geom_restart`, D(u+1) = (D(u) − (1−r)α(u))/r.
   Restarting the mixture one step later lowers its density exactly when the pure window at u is denser
   than the mixture, which is the increment branch. For a density decreasing in scale (ball-like sets),
   every later restart lowers D. So no bound of the form "density drops by at most (1 − b/δ)" holds.
2. *Large η (idea 2).* The increment branch gains a factor 1+η and `potential_count` bounds the number of
   such steps by log(1/α)/log(1+η₀). But each step lands on a pure window, which must be re-mixed (item 1).
   So a restart count alone does not iterate.
3. *Other weights (idea 3).* No mixture has a b√d term. Because μ_π ∗ θ_b = μ_{π(·−b)} exactly, the shift's
   total variation is ‖τ_bπ − π‖₁, which is 2(1−r) ≤ 2b/δ for the exponential weight (`shift_tv_antitone`)
   and ≤ 2b·max π for any unimodal weight. Round 36's framing ("a weight with no b√d term") was off: the
   one-sided loss always sits in the boundary layer where π increases. That layer is [s₀, s₀+b) for the
   exponential weight and [s₀, mode] for Gamma(k), where the boundary mass is O((b/δ)^k) but the layer is
   wider. Changing the weight does not remove it.
4. *What works in a single frame: one-shot maximal-scale selection.* Let the ambient window be an
   exponential mixture starting at scale u_amb. Pick u* maximising Φ(u) = log D(u) + κ·log s_u over
   u ≤ u_amb, and start the working mixture at u₀ = u* − k.
   * By `max_scale_marginal`, every shifted marginal D(u₀+j), j ≤ k, is ≥ r^{k−j}(s_{u₀}/s_{u*})^κ·D(u₀). This
     is dimension-free.
   * Since w = s^κ is increasing, D(u*) ≥ D(u_amb), so D(u₀) ≥ r^k·D(u_amb): density is not lost.
   * The zoom from u_amb to u₀ gains density ≥ r^k(s_amb/s_*)^κ against a per-direction shrink
     (s₀/s_amb)^{1/2}. In the model this is a paid step with C₀ = 1/(2κ), provided s_* ≥ 2kb.
   * N1 (Gaussian radial model, δ = 0.5, b = 0.01, k = 4, κ = 1, d = 10…10⁴; ball, thin shell, radial bias,
     outer shell): min_j log marginal ratio ∈ [−0.082, +0.020], always above the proved bound (−0.12 to
     −0.17). The pure window at the ambient scale reaches −13.9 at d = 10⁴. Two d = 10⁴ shell cases underflowed
     (NaN) and are not evidence.
5. *Caveats.* (a) The ambient must itself be a single-parameter mixture, so the iteration has to carry mixtures,
   not pure windows. (b) After a frequency step the frame changes. With product (multi-block) mixtures the
   loss adds over the K blocks (N2: K·4·log r), which brings back a rank-type dependence on the number of
   frame blocks. Avoiding it needs each step to re-mix in a single parameter over the combined frame, and
   needs the KM increment to land on such a mixture. (c) Aliasing (F3) in ℤ/N.

**(2) L3: where Sanders' d² enters.** The source is Sanders, "Additive structures in sumsets" (arXiv math/0605520),
Proposition 4.2 (local Chang): |Λ| ≪ ε^{−2}·log L and δ′ ≫ δηε²/(d²·log L), with L = ‖f‖₂²/‖f‖₁². It is
assembled from two lemmas:
* Lemma 4.4 (local dissociativity count) passes to a regular β′ at radius δ′ ≫ δ/(dk). The d is
  regularity, used so that β ∗ β′ ≈ β.
* Lemmas 4.3 and 4.8 annihilate ⟨Λ⟩ + {γ : |β̂(γ)| ≥ η′} pointwise on B(Γ∪Λ, δ′) with
  δ′ ≫ min{η/|Λ|, η′ηδ/d}. The η/|Λ| is the ℓ¹ triangle inequality on the new characters and touches only
  new directions. The η′ηδ/d is regularity again (Lemma 3.3: ‖(y+β) − β‖ ≪ dδ′/δ).

So d² is two uses of translation regularity (L1-type), one per lemma. The theta replacements:
* *Lemma 4.8's d.* Pointwise annihilation of a frame-near γ₀ is replaced by averaged annihilation, which is
  exact for theta windows and dimension-free (`semigroup_annihilate`). For L² arguments the averaged form is
  enough, since ‖f − f∗ν‖₂² = Σ|f̂|²|1 − ν̂|², and E_ν|1 − γ₀| ≤ (2(1 − Re ν̂(γ₀)))^{1/2} costs only a square
  root. N3: the averaged deficit is 0.104 or 0.011 at s′/s = 0.1 or 0.01 for every d, while the pointwise sup
  over the typical set saturates (→ 2) as d grows.
  The catch is that ν is the *intersection* θ^Γ_{s′}·θ^Λ_σ, not θ^Γ_{s′}. In the Gaussian model, adding
  frames only lowers the variance (Loewner/Brascamp–Lieb ordering of covariances; N3 max ratio 0.9998
  over 200 random frames). In ℤ/N this is a separate claim, (Int-Θ). N4 (ℤ/20011, d ≤ 3, wrapped-Gaussian
  windows): 47 of 47 trials had intersection deficit ≤ frame deficit (median ratio 0.21). That is evidence
  only, at tiny rank.
* *Lemma 4.4's d.* This is the marginal comparability of L1, handled by maximal-scale selection in a single
  frame. The counting step itself is `window_moment_le`.
* *Bloom–Sisask spectral boosting* ("Breaking the logarithmic barrier", arXiv 2007.03528) improves the
  *strength* of the increment ([δ, d] quality) using additive structure of the spectrum. It runs on the same
  Bohr machinery and does not address the radius loss. I did not read Schoen–Sisask this round, so no comparison
  is made.

**(3) Conditional assembly (model).** The pieces are: smoothed sifting and the flat lemma (§96);
low-moment Croot–Sisask relative to mixtures (L2 in its L¹ form, k = O(log 1/ε)); L1 by maximal-scale
selection; and L3 by averaged semigroup annihilation plus Loewner. In the single-frame Gaussian model,
each KM step would then add poly(ℒ) frequencies, shrink old directions by a constant and gain density
(1+cε). That is the shape of `LogLogFreePaidStep`. This is a model-level assembly, not a proof.

**Remaining gap (precise), for ℤ/N.**
> **(L1-frame)** Carry a single-parameter scale mixture across frequency steps. Re-mix over the combined
> frame Γ ∪ Λ so that the increment found by the KM step lands on a combined-frame mixture, with no loss
> that adds over frame blocks.
> **(Int-Θ)** Averaged annihilation under intersections in ℤ/N: if θ̂^Γ_{s}(γ₀) ≥ κ, then
> 1 − Re ν̂(γ₀) ≤ C·(s′/s)·log(1/κ) for ν ∝ θ^Γ_{s′}·θ^Λ_σ. The model analogue is Brascamp–Lieb.
> **(L2-high)** Confirm that no step needs high-moment Croot–Sisask (k ≍ ℒ). §96's smoothed lifting needs
> only p = O(log(1/ε)/ε), but Part 1 still starts from the raw 1_A.
> **(F3)** Aliasing of theta windows in ℤ/N.
No improvement is claimed.

**Angles (≥ 10).** 1 exact restart identity (Lean); 2 re-mixing the increment branch (fails in general);
3 large-η increment counting (Lean `potential_count`, does not iterate alone); 4 TV of mixture shifts,
dimension-free (Lean); 5 Gamma/polynomial weights (boundary layer moves, not removed); 6 maximal-scale
selection (Lean, N1); 7 paid-zoom accounting C₀ = 1/(2κ); 8 multi-block frames (N2, K-fold loss);
9 Sanders Proposition 4.2 / Lemmas 4.3, 4.4, 4.8 line audit; 10 averaged vs pointwise annihilation
(Lean, N3); 11 intersections in the model (Loewner/Brascamp–Lieb); 12 intersections in ℤ/N (N4);
13 Bloom–Sisask spectral boosting comparison; 14 conditional assembly.

**Correction (X19).** §96 said the mixture's marginal ratio "decays like a power of d" and that the
scale-mixture dichotomy is not iteration-ready. The first statement holds only for a mixture with a fixed
start. With the start chosen by maximal-scale selection, the marginal comparison is dimension-free in a
single frame (`max_scale_marginal`, N1). The obstruction moves to frame changes (L1-frame). §96 also
attributed the L3 loss to "local Chang without ρ·dim²". The audit of Sanders' Proposition 4.2 shows that
d² is two uses of regularity (Lemmas 4.4 and 4.8), so L3 is L1-type except for the intersection step
(Int-Θ).


## §98. Round 38: (L1-frame) by a single combined form, (Int-Θ) is aliasing, and what selection does for L2

**Progress (Lean, `FrameStep.lean`, 6 theorems, axiom-clean).**
* `net_gain`: y ≤ x/(2(1+x)) implies 1 + x/2 ≤ (1+x)(1−y).
* `step_telescope`: Ψ_i + g ≤ Ψ_{i+1} for all i < n implies Ψ_0 + n·g ≤ Ψ_n.
* `mix_annihilate`: Σ π_i(1 − e^{−t_i q}) ≤ q·Σ π_i t_i for π ≥ 0.
* `gauss_frac_pow`: e^{−s′q} = (e^{−sq})^{s′/s}.
* `alias_ratio`: |(m+e₁)/(1+e₂) − m| ≤ ε for 0 ≤ m ≤ 1 and e₁, e₂ ∈ [0, ε].
* `select_regular`: at a maximiser of M·w, M(t) ≤ M(t*)·w(t*)/w(t).

**(1) (L1-frame).**
1. *Single combined form.* After a frequency step, put the new characters Λ into the quadratic form at
   the current scale: Q_{k+1} = Q_k + (s′/σ)·Λ. The windows θ^{Q_{k+1}}_s form a one-parameter semigroup,
   so maximal-scale selection (§97) applies to Q_{k+1} unchanged.
2. *The Chang window can be a mixture.* By `mix_annihilate`, a scale mixture ν_π of combined-form windows
   satisfies 1 − ν̂_π(γ) ≤ q(γ)·E_π[t]. So averaged annihilation (§97) holds with the mean scale, and the
   exponential weight has mean t₀ + δ.
3. *The increment lands on a mixture.* The KM increment is ⟨μ_{x+M}, 1_A ∗ ν_π⟩ ≥ (1+cε)D_k. Pigeonholing a
   translate gives density ≥ (1+cε)D_k on y + ν_π, which is an exponential mixture in Q_{k+1}. Then
   select in Q_{k+1}.
4. *It telescopes.* With Ψ_k = log D_k (working-mixture density), Ψ_{k+1} ≥ Ψ_k + log(1+cε) − kb/δ. One
   selection loss is paid per step, not per block. If kb/δ ≤ cε/(2(1+cε)), `net_gain` gives a net factor
   ≥ 1 + cε/2, and `step_telescope` with Ψ ≤ 0 caps the step count at 2ℒ/(cε)-ish.
5. *Is log D + κ log s monotone? No.* At each frequency step the scale drops by the Croot–Sisask constant
   c_CS, so log D + κ log s loses κ·log(1/c_CS) there. The monotone quantity is log D. The scale term is
   ledger cost (idea 2): the zoom factors (s_amb/s*)^κ multiply into density ≤ 1/α, so
   Σ κ·log(zoom) ≤ ℒ. The per-direction cost is ½·log(zoom), which totals ≤ dℒ/(2κ), plus one constant
   c_CS shrink per step.
6. *N1 (multi-block test, K blocks of dimension 50, random radial sets and weights).* One combined form
   gives min log marginal ratio −0.057, −0.007, +0.005, +0.020, +0.020 for K = 1, 4, 16, 64, 256 (bound about
   −0.14 throughout). Product mixtures, one per block, sum to −0.06, −0.11, −0.94, −4.35, −17.2.
7. *Caveats.* The combined form needs weighted frequencies (Λ enters at weight s′/σ). The c_CS constant is
   the §97 averaged-annihilation step, assumed. F3 applies to the combined lattice (item 2 below).

**(2) (Int-Θ) in ℤ/N is aliasing.**
1. *Exact Poisson formula.* Let ν ∝ Π_j ϑ_{s_j}(γ_j t/N) over the combined set Γ ∪ Λ, with ϑ_s the
   periodised Gaussian on ℝ/ℤ. Let L = {m ∈ ℤ^D : Σ m_jγ_j ≡ 0 (mod N)} and ρ(m) = exp(−2π²Σ s_j m_j²).
   Expanding in Fourier series on the torus,
   Σ_t ν(t)γ₀(t) / Σ_t ν(t) = ρ(c + L)/ρ(L),
   where γ₀ = Σ c_jγ_j (c is zero on Λ). The ξ = 0 term is ρ(c) = e^{−2π²s′|c|²}, the frame value. It does
   **not depend on Λ**, so intersecting does not change the averaged character beyond aliasing.
2. *Error.* By `alias_ratio`, |E_ν[γ₀] − ρ(c)| ≤ ε whenever both the unshifted sum Σ_{ξ∈L∖0} ρ(ξ) and the
   shifted sum Σ_{ξ∈L∖0} ρ(c+ξ) are ≤ ε. With `gauss_frac_pow` and `semigroup_annihilate` this gives
   (Int-Θ) with constant C = 1 plus aliasing. No correlation inequality (Brascamp–Lieb) is needed in ℤ/N.
   Poisson summation over lattices and the lattice smoothing parameter are standard (Micciancio–Regev).
   Nothing here is new beyond the bookkeeping.
3. *N3 (ℤ/1000003, total rank 5–8, ≥ 458 window points).* Max |E − ρ(c)| was 3e−10, 1.4e−3, 3.1e−4 and
   2.1e−3 at ranks 5–8. The intersection/frame deficit ratio was in [0.997, 1.000]. The bound
   |E − ρ| ≤ 2·(unshifted alias) + 1e−3 held in 95% of trials. The misses are cases where the shifted alias
   exceeds the unshifted one, which is why the lemma takes both. N4 (aliased regime, < 1 point): errors
   0.04–0.05 with an alias proxy up to 14.5.
4. *Remaining.* The smoothing condition ρ(L∖0) ≤ ε, shifted and unshifted, for the combined lattice at the
   working scale. A short annihilator vector is a small integer relation among the frequencies. In
   Bohr-set language that is rank exceeding dimension. Handling it by passing to the quotient is not done
   here: **(F3-lattice)**.

**(3) (L2-high): starting Part 1 at a selected scale.** Smoothing at the selected scale t* cannot be the
starting point. Relative to the zoomed window it is the rank-0 situation of X17, and it erases the deficit.
What selection does buy: choose t* maximising M(t)·t^κ with M(t) = ‖1_A ∗ W_t‖_∞/α. The zoom is paid, and
by `select_regular` every finer scale has M(t) ≤ M(t*)(t*/t)^κ. So the sup-to-mean ratio that sets the
Croot–Sisask moment is ≤ (t*/t)^κ, and p ≍ κ·log(t*/t_def) + O(1), where t_def is the scale at which the
deficit lives. That moment is low iff log(t*/t_def) = O(1/κ). Deficits that survive to scale ≥ c·t* are
paid directly by the flat lemma (§96). So L2-high reduces to **(Scale-gap)**: after selection, the
deficit lives within O(1) octaves of t*, or a paid step exists.

**Remaining gap (precise).**
> **(F3-lattice)** Smoothing of the combined annihilator lattice at the working scale, or passing to a quotient
> when there are short relations. This now carries both (Int-Θ) and the aliasing of combined-form mixtures.
> **(Scale-gap)** After maximal-scale selection, a fine 3AP deficit lives within O(1) octaves of t*, or a
> paid step exists.
> **(c_CS)** The constant old-direction shrink in averaged Croot–Sisask (§97, conditional on the above).
(L1-frame) is closed in the model, conditional on these. No improvement is claimed.

**Angles (≥ 10).** 1 single combined form; 2 mixture-valued Chang window (Lean); 3 pigeonhole onto a
mixture translate; 4 telescoping density potential (Lean); 5 monotonicity of log D + κ log s (fails;
charged to the ledger); 6 scale-budget accounting; 7 N1 multi-block test; 8 exact Poisson formula;
9 Λ-independence of the main term; 10 alias ratio (Lean); 11 shifted vs unshifted aliasing; 12 rank 5–8
numerics; 13 aliased regime; 14 Part 1 from a selected-scale smoothing (fails as a start); 15 κ-regularity
and the Croot–Sisask moment (Lean `select_regular`); 16 semigroup power identity (Lean).

**Correction (X20).** §97 listed (L1-frame) as open because of block-additive losses. In the model those
losses disappear with a single combined form and a mixture-valued Chang window (N1). §97 named the model
analogue of (Int-Θ) as Brascamp–Lieb and reported a ℤ/N median deficit ratio of 0.21 (N4). Those N4 windows
were exp(−‖x‖²/s), which is not Fourier-exact. With periodised (Fourier-exact) theta windows the ratio is
0.997–1.000, as the Poisson formula predicts. (Int-Θ) in ℤ/N is an aliasing statement, not a correlation
inequality.


## §99. Round 39: (F3-lattice) dichotomy, the scale gap is the log log, and the c_CS audit

**Progress (Lean, `LatticeAlias.lean`, 7 theorems, axiom-clean).**
* `coset_lower`: 1 − (m+e₁)/(1+e₂) ≤ (1−m) + e₂ for m ≤ 1 and e₁, e₂ ≥ 0.
* `sq_norm_le_shift`, `gauss_shift_le`, `gauss_shift_sum_le`: ‖y‖² ≤ 2‖y+c‖² + 2‖c‖², so
  e^{−π‖y+c‖²} ≤ e^{π‖c‖²}e^{−π‖y‖²/2}, termwise and summed.
* `alias_scale`: R ≤ ‖y‖ on S and a ≥ 1 imply Σ_S e^{−πa‖y‖²} ≤ e^{−π(a−1)R²}Σ_S e^{−π‖y‖²}.
* `flat_octave`: Def ≤ 6η(1+η)², 0 ≤ η and 1+η ≤ X imply Def ≤ 6(X−1)X².
* `octave_pigeonhole`: Σ_{i<J} a_i ≥ ε with J > 0 gives some a_i ≥ ε/J.

**(1) (F3-lattice).**
1. *Only the unshifted alias matters for annihilation.* The coset sum contains its ξ = 0 term, so
   E_ν[γ₀] = ρ(c+L)/ρ(L) ≥ ρ(c)/ρ(L). By `coset_lower`, 1 − E_ν[γ₀] ≤ (1 − ρ(c)) + e₂ with
   e₂ = ρ(L∖0). The shifted sum only affects the upper side, which averaged annihilation never uses. N1:
   the lower bound held in 36 of 36 trials.
2. *The alias can be measured.* By Poisson summation, e₂ = Z/Z_pred − 1, the window's mass over the Gaussian
   prediction NΠ√(2πs_j). Since ρ(L) ≥ 1, aliasing never makes a window smaller than predicted. The
   ledger, which prices window volume, never loses to aliasing. Only the additive annihilation error e₂
   does.
3. *Dichotomy.* Normalise L′ = A·L with A = diag(√(2πs_j)). Banaszczyk's Lemma 1.5, as stated in
   Micciancio–Regev ("Worst-case to average-case reductions based on Gaussian measures", Lemmas 2.10 and
   3.2), gives the following. Either λ₁(L′) ≥ √D, in which case e₂ < C^D/(1−C^D) with C = √(2πe)e^{−π} < 1/4.
   Or there is a short relation m ∈ L, Σm_jγ_j ≡ 0 (mod N), with Σ 2πs_j m_j² < D. For fixed ε, use c_ε√D
   in place of √D, with c_ε constant. The shifted tail is bounded the same way (their (6):
   ρ((Λ+v)∖c√nB) < 2C^n ρ(Λ)), and `gauss_shift_sum_le` gives an elementary half-scale version.
4. *Does √D cost per step? No.* The smoothing threshold is a state condition: per-direction window radius
   ≳ C × the lattice scale, which for random-like lattices means window volume ≳ C^D. It does not
   accumulate across steps. Under the single combined form it is one constant per direction, absorbed
   once. It does not bring back the log log.
5. *Pricing short relations: not done.* A short relation means the embedding of ℤ/N into the torus lies near a
   codimension-1 subtorus. The window is then larger than predicted (free for the ledger), but e₂ is not
   small. Scaling up (`alias_scale`) helps only if λ₁ is bounded below. A quotient or sub-progression step
   that removes the relation at constant cost is the open piece, **(F3-short)**.
6. *N1 (ℤ/1000003, D = 5–7, random frames and planted relations g_D = g₁+g₂ and g_D = 2g₁).* The dichotomy
   (alias ≤ 0.05, or a relation with |m_j| ≤ 3 and weighted norm² < D) held in 34 of 36 trials. Both misses
   are random frames at s = 0.004, with about 2.5 window points. Their relations have coefficients
   outside the search box |m_j| ≤ 3 (norm² < D allows |m| ≲ 16 there). That is a limit of the search,
   not a counterexample.

**(2) (Scale-gap).**
1. *Lower octave bound.* By the flat lemma and `select_regular`, a deficit Def at scale t gives
   Def ≤ 6((t*/t)^κ − 1)(t*/t)^{2κ} (`flat_octave`). So log(t*/t) ≳ Def/(6κ): deficits cannot sit within
   ≪ Def/κ octaves of t*. This matches X17.
2. *Maximality is not contradicted (idea 2 fails).* A fine deficit gives, via the flat lemma, only
   M(t) ≥ 1 + c·Def. Maximality allows M(t) up to M(t*)(t*/t)^κ. Once log(t*/t) ≥ c/κ there is no
   contradiction and no paid flat-lemma increment.
3. *Octave telescope.* `octave_pigeonhole` and `ap3w_telescope` give an octave i with a band-pass
   correlation ≥ ε/(3J). The band energies sum to O(1/α), which allows J up to about 1/(εα) (as in round 35).
   No contradiction.
4. *The trade-off (N2).* With selection exponent κ the zoom is paid with C₀ = 1/(2κ). A deficit J octaves
   below t* needs Croot–Sisask moment p ≍ κJ, whose theta-exact radius cost is ½·log p per direction.
   Paying it needs ½·log(κJ) ≤ C₀·log(1+cε) + log(1/λ₀). Optimising κ, the minimal C₀ is 0.5, 1.0, 4.9,
   12.3, 21.5 and 42.0 at J = 1, 10, 10², 10³, 10⁴, 10⁶ (cε = 0.1, λ₀ = 1/2): it grows like log J. So if
   J = O(1) everything is constant, and if J ≍ ℒ then C₀ ≍ log ℒ, which is the log log again. In this
   framework, **(Scale-gap) is the log log**.
5. *N3 (Behrend multi-octave profile in ℤ/N): inconclusive.* The Behrend sets that fit at N ≤ 2¹⁷ have
   8–84 points, and smoothed counts are dominated by digit clustering. Even the finest-scale deficit
   against random same-support baselines came out negative. Not reported as evidence.

**(3) The c_CS audit.** Averaged Croot–Sisask needs a constant old-direction shrink in exactly three
places. None is dimension-dependent once L1 and F3 hold.
* (i) Sampling. The Croot–Sisask lemma holds for any probability measure and uses k = O(p/ε²) samples.
  The almost periods must lie in a sub-window b, so that shifted marginals stay comparable. With
  selection that costs r^k, so kb/δ ≤ cε.
* (ii) Annihilation of the frame-near part. `mix_annihilate` with `semigroup_annihilate` needs
  E_π[t]/s ≲ η²/log(1/κ), i.e. δ ≲ η²s.
* (iii) Aliasing. `coset_lower` adds e₂ ≤ η²/2.
So c_CS ≍ min(εδ/(ks), η²/log(1/κ)), which is constant when k = O(log 1/ε) (the L¹ version).
`mix_annihilate` already gives (ii). The audit is conditional on low moments, i.e. on (Scale-gap).

**Remaining gap (precise).**
> **(Scale-gap)** After maximal-scale selection, a fine 3AP deficit lives within J = O(1) octaves of t*, or
> a paid step exists. Otherwise the accounting costs C₀ ≍ log J (N2): the log log in its sharpest form here.
> **(F3-short)** A constant-cost quotient or sub-progression step for short relations among the frame
> frequencies (the window-volume side is free).
No improvement is claimed.

**Angles (≥ 10).** 1 coset lower bound (Lean); 2 unshifted alias suffices; 3 window mass as an alias
meter; 4 Banaszczyk / Micciancio–Regev dichotomy; 5 shifted tail (MR (6), Lean half-scale); 6 scaling up
(Lean `alias_scale`); 7 √D as a state condition; 8 aliasing enlarges windows; 9 planted-relation numerics;
10 lower octave bound (Lean); 11 maximality contradiction attempt (fails); 12 octave pigeonhole and
telescope (Lean); 13 C₀–moment trade-off (N2); 14 Behrend multi-octave numerics (inconclusive);
15 c_CS audit.

**Correction (X21).** §98 said (Int-Θ) needs both the shifted and the unshifted alias sums ≤ ε. For averaged
annihilation, which only needs a lower bound on Re ν̂(γ₀), the unshifted sum alone suffices
(`coset_lower`). The shifted sum matters only for two-sided statements such as approximate convolution
exactness. §98 also listed (c_CS) as an independent assumption. The audit shows it is constant given L1, F3
and low moments, so it folds into (Scale-gap).

## §100. Round 40: averaged annihilation is alias-free; the octave depth J is the wrong invariant

*Lean.* `KelleyMeka/CosetPair.lean` (6 theorems, floor 1391): `exp_add_exp_neg_ge`, `gauss_pair_ge`,
`coset_ge`, `coset_ratio_ge`, `sum_log_le`, `mul_log_div_le`. Numerics: `scratch/r40/n1.py`, `scratch/r40/n2.py`
(uncommitted).

### 100.1 Headline (proved; elementary)

For any lattice `L` (any frequencies, any scales, any amount of aliasing) and any real `c`,
`ρ(c+L) ≥ ρ(c)·ρ(L)`, where `ρ(y) = exp(−π‖y‖²)` in the window's metric. Proof: pair `y` with `−y`;
`ρ(c+y) + ρ(c−y) = ρ(c)ρ(y)(e^{−2π⟨c,y⟩} + e^{2π⟨c,y⟩}) ≥ 2ρ(c)ρ(y)` (`gauss_pair_ge`, `coset_ge` on symmetric
finite truncations; the lattice sum is the limit over symmetric balls). With the round-38 Poisson formula
`E_ν[γ₀] = ρ(c+L)/ρ(L)` for periodised theta windows in ℤ/N, this gives
`E_ν[γ₀] ≥ ρ(c) = (torus value)` exactly (`coset_ratio_ge`). So averaged annihilation in ℤ/N holds with **no alias
term at all**. The round-39 F3-lattice dichotomy, the √D smoothing threshold and `coset_lower`'s `e₂` are not
needed for annihilation. N1: 54 configurations (N ∈ {101, 1009, 10007}, D ∈ {3, 5, 8}, s′ ∈ {0.002, 0.02, 0.1},
with and without a planted short relation γ_D = 2γ₁ − γ₂), 40 trials each; min(E − ρ) = −4·10⁻¹⁴ (rounding).
The pairing inequality is elementary and is very likely folklore in the lattice-Gaussian literature; a short
search did not find it stated in this form, and no novelty is claimed.

### 100.2 (F3-short)

1. *Rank reduction is bookkeeping.* A primitive exact relation `m` (Σ m_jγ_j ≡ 0) puts the frequency subgroup
   inside `ker(m) ≅ T^{D−1}` (complete `m` to a unimodular basis). The window is the same measure. Its profile on
   `T^{D−1}` has Fourier coefficients `F̂(n) = Σ_k ρ((n,0) + k·m)`, which are theta sums along the relation and
   not Gaussian.
2. *For annihilation, moot* by 100.1. Short relations only help: they sit in the numerator coset sum.
3. *For two-sided statements, still open.* The L1 selection in ℤ/N uses the exact semigroup
   `ν_s ∗ ν_b = ν_{s+b}` (shift identity behind `max_scale_marginal`). On ℤ/N that identity has aliasing, and the
   reduced profile `F` is not a semigroup. Rank potential: drops ≤ total rank added (poly ℒ), and each drop costs
   no volume, so the *count* is harmless. What is unpriced is the semigroup defect. New name: **(F3-semi)**.

### 100.3 (Scale-gap): ten-plus angles

1. *(a) Two-stage zoom.* Zooming to `t_def` gains at most `1 + c·Def` (flat lemma) and costs `J` octaves, i.e.
   `d·J·log2/2` volume. Paid iff `J ≲ 2C₀·log(1 + c·Def)/log 2`. Fails for deep deficits.
2. *(a′) Re-select below t_def.* This does not refund the unpaid zoom. `select_regular` bounds M(t_def) above,
   never below.
3. *(b) Jensen amortisation* (Lean: `sum_log_le`, `mul_log_div_le`): if `Σ_i J_i ≤ S`, then
   `Σ_i log J_i ≤ K·log(S/K) ≤ S/e`. So the per-direction cost `½ Σ log(κJ_i)` would be O(S) for every step
   count K. This is the right shape *if* deep deficits consume scale.
4. *(b′) They do not.* In the CS + Chang route, fine structure is captured by new frequencies, not by shrinking
   old directions. So `Σ J_i` is not charged to the scale budget. Correction to the premise: the old-direction
   scale range is `≍ log|B|/d` octaves, not ℒ. At KM parameters that is poly(ℒ), so the only bound is
   `Σ log J_i ≤ K·O(log ℒ)`, which is the log log again.
5. *(c) Band-pass CS.* The band `1_A∗(W_{t/2} − W_{2t})` has sup ≤ 2·M(t_def/2)·α, the same sup/mean ratio as the
   smoothed function. So the moment is still `p ≍ κJ`. The L² variant loses `2^{κJ/2}` in precision (`k ≍ 2^{κJ}`).
   Fails.
6. *(d) Radial/shell models.* For a shell of width w, `M(t) ≈ w/(α√(w²+t))`. With κ < 1/2, selection lands at
   `t ≈ w²`, the deficit scale. Nested shells: it lands at the finest shell. **J = O(1)**.
7. *(d) Periodic-lift construction (exists).* `A = {x : x mod m ∈ S}` with `S` a 3AP-poor set in ℤ/m, dilated so
   that it is physically spread (generally `A = {x : ξ·x mod m ∈ S}` with ξ a frequency far from the frame).
   Smoothing at any old-direction scale above the period averages `S` out exactly, so `Def(t) = 0` and
   `M(t) → 1`, while `Def(0)` is the full deficit of S. N2 (`m = 2·3⁷+1`, S = dilated base-3 {0,1}-digit set,
   q = 241, N ≈ 1.05·10⁶, α = 0.029): Def = 0.73, 0.29, 0.16, 0.06, 0.003, 0 at sd = 0, 1, 2, 4, 8, ≥ 16; M = 1.17
   at sd 128 and 1.00 by sd 2048. Selection picks sd* = 32768 (the top) for κ = 0.25 and 0.4, which is
   **≈ 12 sd-octaves (24 t-octaves) above the deficit, i.e. the whole range**. For κ = 0.1 it picks sd* = 1,
   because the dilation leaves residual clumping.
8. *(d) What the construction says.* The same set has |Â(r)| = 0.85·|A| at multiples of q. That is one new
   frequency of Fourier mass far above Roth strength, so a frequency step catches it at constant cost, and then
   the problem recurses inside ℤ/m in one new direction. So **old-frame octave depth J can be ≍ the whole range
   while the structure is cheap**. The round-38/39 moment `p ≍ κ·log(t*/t_def)` is only an upper bound from
   κ-regularity, not the true moment.
9. *Consequence for C₀.* N2-of-round-39 ("minimal C₀ grows like log J") measures the upper-bound route, not a
   lower bound. It is not evidence that the log log is forced.
10. *Ledger shape.* The right invariant must be measured after the CS/Chang frequency step, in the combined form.
    **(Scale-gap′)**: in the combined form after the step, the residual fine deficit lies within O(1) octaves of
    the re-selected scale, or a paid step exists. Equivalently, bound the CS moment by an invariant that is O(1)
    for the periodic lift (for example the L^p norm of μ_A∘μ_A smoothed in the *new* frame) rather than by J.
11. *Amortisation revisited.* If (Scale-gap′) gives `J′_i` with `Σ J′_i` charged to the combined-form scale
    (which *is* consumed by paid zooms), then items 3 and `mul_log_div_le` give total cost O(ℒ) per direction.
    This is conditional.

### 100.4 Remaining gap (precise)

* **(Scale-gap′)** as in 100.3(10), together with the charge of `J′_i` to consumed scale (100.3(11)).
* **(F3-semi)**: approximate semigroup `ν_s ∗ ν_b ≈ ν_{s+b}` on ℤ/N for the L1 shift identity, with short
  relations reduced as in 100.2.
* (Int-Θ) for averaged annihilation is **closed** (100.1). No improvement on Erdős 142 is claimed.

## §101. Round 41: the ℤ/N semigroup up to the harmonic alias; compound-Poisson windows; absorption depth

*Lean.* `KelleyMeka/SemiAlias.lean` (6 theorems, floor 1397): `quad_split`, `gauss_split`, `sum_mul_le_mul_sum`,
`semi_ratio`, `poisson_annihilate`, `card_large_mul_le`. Numerics: `scratch/r41/n1.py`, `scratch/r41/n2.py`
(uncommitted).

### 101.1 (F3-semi)

1. *Poisson formula for `ν_s ∗ ν_b`.* Complete the square (Lean: `quad_split`, `gauss_split`):
   `ρ_s(k+m)ρ_b(k) = ρ_{s+b}(k+λm)ρ_σ(m)`, with `λ = s/(s+b)` and `σ = sb/(s+b)`. Summing over `m ∈ L` and
   Poisson in `k` gives
   `ν_s∗ν_b(t) = Σ_n g_{s+b}(x+n)·P_σ(−λ(x+n)) / (N ρ_s(L) ρ_b(L))`, where `P_σ(z) = Σ_{m∈L} ρ_σ(m)e(m·z)`
   is the theta function of `L` at the *harmonic* scale σ. Compare `ν_{s+b}(t) = Σ_n g_{s+b}(x+n)/(N ρ_{s+b}(L))`.
2. *Two-sided pointwise bound.* `|P_σ − 1| ≤ e_σ := ρ_σ(L∖0)`, and `1 ≤ ρ_{s+b}(L) ≤ ρ_s(L)ρ_b(L)`
   (`sum_mul_le_mul_sum`). Then `semi_ratio` gives `(1−e_σ)/(1+e_σ)² ≤ ν_s∗ν_b / ν_{s+b} ≤ 1+e_σ`. N1: 108/108
   configurations (N ∈ {1009, 10007}, D ≤ 3, s, b from 2·10⁻⁶ to 0.02, planted relations) are inside the
   bounds. Only the *unshifted* alias, at the finer scale σ ≥ min(s,b)/2, enters.
3. *Which direction L1 needs.* In `max_scale_marginal`, the step `r·D(u+1) ≤ D(u)` uses only the mixture
   recursion `μ_u = (1−r)ν_u + rμ_{u+1}` (no semigroup). The semigroup enters where `D(u+j)` is read as the
   density on `μ_u ∗ ν_{jb}`. Selection controls actual windows `μ_{u+j}`, so the transfer needs the **lower**
   bound `ν_s ∗ ν_b ≥ c·ν_{s+b}` pointwise (on the support that matters).
4. *The unconditional lower bound is false.* 1D, `g = 1`, `v = sN²` small: the ratio at `t = 1` is
   `≈ 2e^{−1/(4v)}` (N1: 0.887, 0.186, 0.0137 at v = 0.3, 0.1, 0.05). In aliased ℤ/N rows the minimum ratio drops
   to 1.4·10⁻⁶. The ±y pairing controls Fourier coefficients (positive definiteness), not physical pointwise
   ratios, so it cannot give this.
5. *Upper side.* Always ≤ 1 + e_σ (proved), and empirically ≤ 1.6 even for e_σ ≫ 1. It is not needed.
6. *Compound-Poisson windows (exact semigroup).* `P_s := exp((s/s₀)(ν_{s₀} − δ₀))`. These are positive measures and
   `P_s ∗ P_b = P_{s+b}` exactly on ℤ/N. By `coset_ratio_ge` and `poisson_annihilate`,
   `P̂_s(γ) ≥ exp(−2π² s|c|²)` for any representative `c`, the torus-model value. N1b: min(P̂ − model) ≥ −6·10⁻¹⁴.
7. *Their price is volume and needs a smoothed base.* Volume `1/(N‖·‖₂²)` ratio Poisson/theta at the same s:
   * base unaliased and `K = s/s₀ ≥ 10`: 0.82–0.998;
   * base aliased (e = 1.4): 0.02–0.08, worsening with K;
   * `K = 2` (atom `e^{−K}` at 0): 0.02–0.11.
   So F3 moves from every pair `(s,b)` to **one base scale**: (F3-base).
8. *What Poisson windows lose.* Exact Gaussian integrals (Mehler, `window_moment_le`) are torus-model tools. In
   ℤ/N they were already approximations, so the loss is that the volume comparison is now numerical, not proved.

### 101.2 (Scale-gap′)

9. *Definition.* `J′ = log₂(t*′/t′_def)` (in variance units), computed in the combined frame (the interval plus
   absorbed frequencies, one isotropic phase scale). Here `t′_def` is the largest scale with Def ≥ Def_raw/2.
10. *N2 constructions (N ≈ 3·10⁴–8·10⁴):*
    * Old frame: J = 13.5–15, i.e. the whole range, for every lift (C1 pure lift, C2 lift + noise, C3 undilated
      digit set in a lift, C4 two-level lift with coprime periods 487·163).
    * After one round absorbing the top 3 global frequencies: J′ = 4.0–4.5 (κ = 0.25, 0.4) for C1–C3, and
      0.5–1.0 for C4.
    * After one residual round (one more frequency, chosen by |Â|·(1 − ν̂_{t*})): J′ ≤ 0 for C1–C3. C6 (digit set
      directly in ℤ/N, rank 0) needs both rounds and ends at J′ ≤ −1.
    * C5 (random) has no deficit.
    * **No construction kept a deep residual after two rounds and ≤ 4 frequencies.**
11. *The energy potential does not count rounds.* Parseval gives `Σ|Â|²/|A|² = 1/α`, and
    `card_large_mul_le` then gives `#{θ-large} ≤ 1/(αθ)`. A deep residual guarantees only Roth-level energy
    `θ ≍ ε²α²`, so conversions ≤ `O(1/(ε²α³)) = e^{O(ℒ)}`, not poly(ℒ). Chang bounds the dimension per round
    (`ℒ/δ²`), not the number of rounds.
12. *Paid branch visible.* In C4 after absorption, mid scales show Def < 0 (a 3AP surplus, i.e. concentration).
    That is the density-increment branch.
13. *Literature (short search, publicly accessible sources only).* The Bloom–Sisask exposition of Kelley–Meka
    (arXiv 2302.07211 v3, 2025) runs sifting, almost periodicity and regular Bohr sets, and does not track scale
    depth. Bloom–Sisask's spectral boosting (arXiv 2007.03528) turns additive structure in the spectrum into a
    stronger increment, in an L² setting. It is the closest analogue to "deep residual ⇒ stronger increment".
    No lemma of the (Absorb-O(1)) form was found. The search was not broad.

### 101.3 Remaining gap (precise)

* **(F3-base)**: the base window `ν_{s₀}` of the Poisson family has unshifted alias ≤ ε (or is replaced by its
  rank-reduced form), maintained across frequency steps. Plus a proof of the constant-factor volume comparison
  `vol(P_s) ≥ c·vol(ν_s)` for `K = s/s₀ ≥ K₀` (numerical only so far).
* **(Absorb-O(1))**: after a Chang absorption of `Spec_δ` relative to the frame at `t*`, either a paid density
  increment exists, or after O(1) rounds the residual depth is `J′ = O(1)`. Equivalently, the number of *unpaid*
  absorption rounds per KM step is O(1). Energy alone gives only `e^{O(ℒ)}`.
* No improvement on Erdős 142 is claimed.

## §102. Round 42: convolution-power windows close (F3-semi)/(F3-base) up to a mild alias condition; absorption is paid in every test

*Lean.* `KelleyMeka/PowerWindow.lean` (6 theorems, floor 1403): `pow_annihilate`, `pow_core_le`, `atom_sq_le`,
`one_sub_exp_neg_ge`, `poisson_core_le`, `decay_iter`. Numerics: `scratch/r42/n2.py` (absorption rounds),
`n3.py` (Poisson-vs-theta in the torus model), `n4.py` (convolution powers in ℤ/N). All uncommitted.

### 102.1 (F3-base) and a better window family

1. *The compound-Poisson atom.* Every continuous-time convolution semigroup on a finite group is compound Poisson
   (bounded generator; standard), so `P_s ≥ e^{−K}δ₀` and `‖P_s‖₂² ≥ e^{−2K}` (`atom_sq_le`). A volume comparison
   with theta at `s` therefore needs `K ≥ ½ log|B_s|`. This is a hard requirement, not a proof artefact.
2. *The compound-Poisson core.* `e^{−K(1−e^{−u})} ≤ e^{−Ku}e^{Ku²}` on `[0,1]` (`one_sub_exp_neg_ge`,
   `poisson_core_le`). In the torus model the ℓ² volume ratio is `R(d,K) ≈ exp(d²/(16K))`. N3 for d = 2 … 64:
   R within 1–2% of that for `K ≥ d²`; R = 15.2 at d = K = 32 and 181 at d = K = 64. So Poisson windows need
   `K ≳ d²` *and* `K ≳ log|B_s|`.
3. *Convolution powers avoid both.* The selection lemmas index scales by `u ∈ ℕ` (`s₀ + u·b`). So the discrete
   semigroup `W_u := ν_b^{∗u}` is enough: it is exact (`W_u ∗ W_v = W_{u+v}`), positive, and has no atom.
   Annihilation is `Ŵ_u(γ) = ν̂_b(γ)ᵘ ≥ e^{−2π²ub|c|²}` (`pow_annihilate` with `coset_ratio_ge`). On the core,
   `(e^{−x}+ε)ᵘ ≤ e^{−ux}e^{uεe^x}` (`pow_core_le`), so **if the base alias is ε_b ≤ 1/u_max, W_u matches the torus
   Gaussian up to a constant**.
4. *N4 (ℤ/N, D = 2–4, N up to 10⁶):*
   * base alias ≤ 3·10⁻⁴: vol(W_u)/vol(θ_{ub}) = 0.995–1.000 for u = 4, 16, 64;
   * aliased base (ε_b = 0.68, 2.29): 0.69 down to 0.012, decreasing in u;
   * annihilation ≥ the model value in every case (min −2.5·10⁻¹⁴, rounding).
5. *Price of the alias condition.* `u_max ≍ (δ/b)·O(ℒ)` for the geometric mixtures, so `ε_b ≤ 1/poly(ℒ)`. By the
   round-39 Banaszczyk / Micciancio–Regev threshold this is a *state* condition on the working window:
   smoothing at `ε = 1/poly(ℒ)` costs a factor `√(log poly ℒ)` in the smoothing parameter. That is log-volume
   `O(d·log log ℒ)` once, at the smallest window, which is lower order than the `dℒ` ledger. It is not per step.
6. *Rank reduction does not substitute.* Quotienting by a short-relation sublattice is bookkeeping (round 40): the
   aliased base still gives a walk that does not spread (N4 ratio 0.012). The condition must be met by working
   at scales above the smoothing threshold, which is (5).
7. *Correction to round 41.* Compound-Poisson windows are unnecessary and worse. Their volume comparison needs
   `K ≳ max(d², log|B_s|)`, whereas convolution powers need only `ε_b ≤ 1/u_max`.

### 102.2 (Absorb-O(1))

8. *Deficit decay per round fails as stated.* The hidden deficit `H_k = Def_raw − Def(t*_k)` is not monotone.
   Per-round ratios run 0.04–1.81, and are > 1 in 4 of the 9 first rounds, because re-selection can move t* to a
   finer scale. `decay_iter` (Lean) is the bound one would use if decay held.
9. *The right stopping rule is J′ = O(1).* H can stay large at O(1) depth: C7 has H ≈ 0.32 with J′ ≤ 1.5. That
   costs only a constant moment.
10. *Chang-sized rounds.* Absorbing all residual frequencies above 0.15 (at most 8) gives **J′ ≤ 1 after one round
    in all five constructions**:
    * C1 pure lift: −0.5;
    * C4 two-level coprime lift: −1.5;
    * C7 three-level coprime lift (19, 55, 163): +1.0;
    * C8 lift-in-lift (1141 over 163): 0;
    * C9 digit set directly in ℤ/N: −1.0.
    With 3 frequencies per round it takes 1–2 rounds.
11. *Those rounds are paid.* Every round that lowered J′ from > 1.5 to ≤ 1.5 raised the sup density by ×1.26–×290.
    The effective exponent `C₀_eff = log(1/vol(t*))/log(sup)` was 1.98–2.43 in every round that raised the
    density. That is a paid step at a fixed C₀ in these tests.
12. *The L^p potential does not pay later rounds.* M2 and M4 jump in the paid round, then plateau (C4: M2 =
    124 → 132 over four further rounds). Rounds that cut H without raising density barely move the L^p norm. Those
    rounds were not needed under the J′ rule. Pricing "rounds ≤ ℒ/log c" would multiply the rank by ℒ, which
    changes the exponent, so it is not acceptable.
13. *DRC / spectral positivity in the new frame.* This turns a surviving residual ε′ into a (1+cε′) increment at
    moment `p ≍ log(1/ε′) + κJ′`. It is paid exactly when J′ = O(1), which is consistent with (10)–(11) but
    circular as a proof.
14. *Adversarial attempts.* Three coprime levels (C7) needed the most frequencies (the frame grew to 33 with
    residual frequencies still above threshold), but J′ stayed ≤ 1.5. Lift-in-lift was easy. No construction
    needed more than one Chang-sized round. These are small, structured test sets, so this is evidence, not proof.

### 102.3 Remaining gap (precise)

* **(Absorb-1)**: after one Chang absorption of the residual spectrum relative to the frame at t*, either the sup
  density on the new selected window rises by a factor with `vol ≥ λ₀·(sup)^{−C₀}` (paid), or J′ = O(1). This is
  a structural lemma of the form "deep residual ⇒ concentration in the absorbed frame". It is supported by all
  tests but not proved.
* **(F3-base′)**: base alias `ε_b ≤ 1/u_max` at the working scale. This is a state condition of lower-order cost
  given Banaszczyk / Micciancio–Regev, but the bookkeeping that it holds at every step (through frequency steps)
  is not written out.
* No improvement on Erdős 142 is claimed.

## §103. Round 43: (Absorb-1) reduced to fine-scale concentration; C₀ ≈ 2 explained as a test-set dimension; (F3-base′) bookkeeping and its interlock with (Absorb-1)

*Lean.* `KelleyMeka/AbsorbGvN.lean` (7 theorems, floor 1410): `ap3form_add_sub`, `abs_sum_mul3_le`,
`spec_level`, `sum_sq_le_sup_mul_sum`, `absorbed_gap`, `alias_update`, `prod_one_add_le_exp`. Numerics:
`scratch/r43/n1.py` (C₀ against test-set dimension; exact check of the alias-update identity), `n1a.py`
(generalised-von-Neumann check in the absorbed frame). All uncommitted.

**Headline.** (Absorb-1) does **not** close. The contrapositive/GvN route reduces it to a single quantitative
statement about fine-scale concentration, and that statement still carries the moment-vs-rank trade-off. The
round-42 "C₀ ≈ 2" observation is a property of the test sets (corrected in LOGLOG X25), not of Chang's lemma.

### 103.1 The contrapositive via a generalised von Neumann telescope

1. *Telescope (exact).* For the 3AP form `Λ(g₁,g₂,g₃) = Σ_x Σ_d g₁(x)g₂(x+d)g₃(x+2d)`,
   `Λ(f+h) − Λ(f) = Λ(h,f+h,f+h) + Λ(f,h,f+h) + Λ(f,f,h)` (`ap3form_add_sub`). Take f the coarse (t*-frame)
   average and h = 1_A − f the residual. Each of the three terms has exactly one h.
2. *Fourier bound.* Each term is ≤ ‖ĥ‖_{∞,band}·Σ|ĝ||ĝ′| (`abs_sum_mul3_le`), and by Cauchy–Schwarz /
   Parseval Σ|ĝ|² ≤ sup|g|·Σ|g| (`sum_sq_le_sup_mul_sum`). The relevant L² mass is ≤ α²·M_fine, where M_fine is
   the relative sup density at the fine scale.
3. *Spectral level.* A hidden deficit H (a shortfall of Hα³ in the normalised count) therefore forces a band
   coefficient `|ĥ(r)| ≥ Hα/(3·M_fine)` (`spec_level`).
4. *Absorbed frequencies cannot carry it.* If γ was absorbed at t*, so that 1 − Ŵ_{t*}(γ) ≤ η, then for every finer
   u ≤ t* the window difference is ≤ η (`absorbed_gap`: 0 ≤ x ≤ 1 and 1 − xᵛ ≤ η imply xᵘ − xᵛ ≤ η). Unabsorbed
   frequencies are below the Chang threshold δ. Hence **H ≤ 3·M_fine·max(δ, η)**.
5. *Numerical check (n1a).* The bound holds in all constructions with large slack. In C1, max|ĥ|/α = 0.852
   against the required 0.0115; in C9, 0.491 against 0.0013–0.0051. In the absorbed frame the argmax frequency has
   Ŵ ≈ 1 whenever it is captured, as item 4 predicts.

### 103.2 Why this does not close (Absorb-1)

6. *Where depth enters.* Depth J′ enters only through M_fine. L1 selection controls M_fine ≤ M*·2^{κJ′}, where κ
   is the selection exponent. Then a Chang threshold δ ≍ H/(3M*·2^{κJ′}) makes the Chang rank
   ≍ δ⁻²·log(1/α) exponential in κJ′. The contrapositive turns "deep deficit" into "large rank", and large rank
   is exactly the cost the ledger cannot absorb.
7. *The κ interpolation.* With κ = D/(2C₀), selection coincides with the paid-zoom criterion (M^{C₀}·vol), so deep
   deficits become paid. But then the Croot–Sisask step needs b ≲ s/κ ~ s/D, which is the Bohr ε/rank regularity
   loss again. With κ = O(1), CS is free, but deficits can be deep. (Absorb-1) asks for an intermediate regime that
   none of the tools reached provide.
8. *Precise residual statement.* (Absorb-1) would follow from **(M-fine)**: in the absorbed frame, the relative
   density at depth J′ satisfies M_fine ≤ C·M*, with no 2^{κJ′} loss, unless a paid increment exists. This is
   "no concentration without increment" at fine scales. It is not proved.

### 103.3 What the numerical C₀ is

9. *Dimension formula.* C₀_eff ≈ 1/(1−θ), where θ = log|S|/log m is the "dimension" of the test set S at the zoom
   ratio m. This is the cost of localising to a point of a θ-dimensional set; it is not Chang's exponent.
   Prediction against observation: C1 2.27 / 2.43; C4 2.24 / 2.22; C7 2.07 / 2.03; C9 2.44 / 2.42; C8 3.03 / 2.36
   (C8's deficit is only partly absorbed).
10. *Consequences.* Behrend-type sets (θ → 1) make the total-volume C₀ unbounded. The ledger is per direction, and
    there the exponent is ≈ C₀_total/D′ ≈ 0.25 in the tests. So the round-42 "paid with C₀ ≈ 2" was measured in
    the wrong currency and on low-dimensional examples. See X25.

### 103.4 Comparison with Kelley–Meka and Bloom–Sisask

11. Kelley–Meka's spectral positivity and Bloom–Sisask's "unbalancing" (exposition arXiv 2302.07211 v3) turn a 3AP
    deficit into an Lᵖ density increment on a *single* Bohr set, with p ~ log(1/α), and then use sifting/dependent
    random choice. Bloom–Sisask spectral boosting (arXiv 2007.03528) boosts large-spectrum mass relative to a Bohr
    set. Neither is phrased relative to a multi-scale frame, and neither gives (M-fine): their increments are paid
    at Lᵖ with p ~ log(1/α), which is the kind of moment the log log factor comes from. In a short search, not a
    broad one, I did not find an existing lemma that implies (Absorb-1) once windows are exact semigroups.

### 103.5 (F3-base′) bookkeeping

12. *Alias update (exact).* If a frequency γ′ is added with weight profile ρ′, the new base alias satisfies
    (1+e′) = (1+e)(1+A) with A = Σ_{k≠0} ρ′(k)·ν̂_old(kγ′) (`alias_update`). Checked exactly in n1
    (1.403555 = 1.403555; 9.405741 = 9.405741).
13. *Product bound.* Across steps, 1+e_final = (1+e₀)Π(1+A_j) ≤ (1+e₀)exp(ΣA_j) (`prod_one_add_le_exp`). So the
    base alias stays ≤ 1/u_max as long as ΣA_j ≤ log(1+1/u_max) − log(1+e₀), for example ΣA_j ≤ 1/(2u_max) when
    e₀ ≤ 1/(4u_max).
14. *Interlock.* An absorbed γ′ that was only moderately annihilated at t* has
    ν̂_b(γ′) = Ŵ_{t*}(γ′)^{b/t*} ≈ 1 at the base scale, so A_j is large. Absorbed frequencies split into:
    (a) far at base scale (q(γ′)·b ≥ log(4D·u_max)): A_j is tiny, they are added as new directions, and
    bookkeeping holds;
    (b) intermediate (b ≲ 1/q ≲ t*): they live inside the old frame at depth ≤ log₂(t*/b), which are exactly
    the scale-gap cases.
    So (F3-base′) holds automatically only if t*/b = O(1). Otherwise it reduces to the same depth question as
    (Absorb-1).

### 103.6 Conditional chain (all assumptions listed)

The chain is *not* assembled, because (Absorb-1) did not close. Its status:
* L1 selection with power windows: exact (rounds 41–42).
* Averaged annihilation: exact (`coset_ge`, round 40).
* Chang / L3 averaged annihilation: standard, with the round-40 pairing.
* (F3-base′): holds for far absorbed frequencies (item 14a); open for intermediate ones (14b).
* **(Absorb-1)**: open; reduced to (M-fine) (item 8).
* Low-moment Croot–Sisask given J′ = O(1): conditional on (Absorb-1).
* Ledger telescoping: Lean (earlier rounds).
* Final counting: standard.

### 103.7 Remaining gap

* **(M-fine)**: fine-scale concentration in the absorbed frame without the 2^{κJ′} selection loss, or a
  selection exponent κ strictly between O(1) and D/(2C₀) that keeps both Croot–Sisask and the zoom paid.
* **Intermediate frequencies**: show t*/b = O(1) after absorption, or price frequencies with b ≲ 1/q ≲ t*.
* Both are the same depth question seen from two sides.
* No improvement on Erdős 142 is claimed.

## §104. Round 44: (M-fine) becomes an energy/zoom dichotomy; the unpaid regime is near-full-dimensional residuals; intermediate frequencies reduce to depth

*Lean.* `KelleyMeka/EnergyZoom.lean` (7 theorems, floor 1417): `exists_ge_energy_ratio`, `energy_mono`,
`abs_sum_mul3_le_cs`, `paid_of_energy`, `unpaid_rank_le`, `aniso_alias_ge`, `geom_growth`. Numerics:
`scratch/r44/n1.py` (energy profiles in the frame [1], C1/C4/C7/C9 and Behrend-type toys), `n2.py` (absorbed
frames), `n3.py` (an intermediate frequency as its own direction). All uncommitted.

**Headline.** (M-fine) does **not** close, but it sharpens. (i) The three-term split needs only the fine
*energy* E_fine, never the sup. (ii) Energy always converts into a zoom, so either the zoom is paid or
E_fine ≤ M*·(2^{J′}/λ₀)^{1/C₀}. The rank inflation is then ≤ 4^{J′/C₀}·λ₀^{−2/C₀}, still exponential in J′ but with
κ = 1/C₀ fixed by the ledger rather than by a selection rule. (iii) A fixed C₀ pays every residual whose energy
grows at ≥ 1/C₀ bits per octave. The unpaid regime is exactly *slow energy growth*, that is, near-full-dimensional
residuals. (iv) Intermediate frequencies cannot be made alias-free new directions while still annihilating
anything, so they reduce to the same depth question.

### 104.1 (a) Energy instead of sup

1. *Only energy enters.* Each of the three terms of `ap3form_add_sub` is ≤ ‖ĥ‖_∞·√(Σ|ĝ|²)·√(Σ|ĝ′|²)
   (`abs_sum_mul3_le_cs`). By Parseval this is ‖ĥ‖_∞·α²·E_fine, where E_fine = E[(1_A∗W_fine)²]/α²
   (energies at coarser scales are smaller, `energy_mono`). So **H ≤ 3·E_fine·max(δ, η)**. Round 43 passed
   from E_fine to the sup unnecessarily (X26).
2. *The energy ceiling is Roth's.* The unconditional ceiling E_fine ≤ 1/α gives the threshold Hα²/3 and a Chang
   rank ≍ ℒ/(H²α²). That is Roth/Bourgain-level, not poly(ℒ). The L^p potential does not help directly either:
   if Hölder plus Hausdorff–Young is used to interpolate the Fourier-side sum, the threshold becomes
   (H/3)^{1/θ}α^{1+1/θ} for θ ∈ (0,1], and the best value is θ = 1, the L² case. In this family, a density-only
   L^p bound adds nothing. Kelley–Meka gain from L^p in *physical* space (sifting), which is a different mechanism.

### 104.2 (b) The energy/zoom dichotomy

3. *Energy is a zoom.* For f ≥ 0, max f ≥ Σf²/Σf (`exists_ge_energy_ratio`). So some fine-window translate has
   relative density ≥ E_fine: the zoom branch is always realised by an actual translate.
4. *Paid threshold.* Under the per-direction ledger, a zoom of J′ octaves in every frame direction is paid once
   the gain reaches (2^{J′}/λ₀)^{1/C₀} (`paid_of_energy`). This threshold does not depend on the frame dimension
   D. Round 43's κ = D/(2C₀) belongs to total-volume accounting (X26).
5. *Unpaid branch.* Otherwise E_fine/M* < (2^{J′}/λ₀)^{1/C₀}, and the Chang rank (3E_fine/H)²·ℒ is at most
   9M*²·4^{J′/C₀}·λ₀^{−2/C₀}·ℒ/H² (`unpaid_rank_le`). This makes the selection rule irrelevant: the effective κ
   is 1/C₀. It does **not** remove the exponential in J′.
6. *Anisotropic selection (κ_j per direction).* Under the per-direction ledger, the paid threshold for a zoom
   in any subset of directions is the same (2^{J}/λ₀)^{1/C₀}. Anisotropy changes nothing here; it helps only
   under total-volume accounting.
7. *Choice of C₀.* C₀ is a free constant, and the ledger budget scales by C₀. A residual whose energy grows at
   rate g bits per octave is paid at every depth once g ≥ 1/C₀ (up to λ₀). For a θ-dimensional self-similar
   residual, g = 1 − θ. In n1/n2, C9 grows at 0.38/octave (1 − θ = 0.37). So **any fixed θ < 1 is paid with
   C₀ > 1/(1−θ)**, matching the round-43 formula C₀_eff = 1/(1−θ). The unpaid regime is g < 1/C₀, i.e.
   near-full-dimensional residuals (θ → 1, Behrend-like).

### 104.3 (c) Multi-scale selection

8. *Per-octave profiles are worse.* If every single octave is unpaid, the growth per octave is
   ≤ c = (2/λ₀)^{1/C₀}, which gives E_J ≤ c^J·E₀ (`geom_growth`). Here λ₀ is paid J times, against once for the
   one-shot zoom. Weighted profiles (Σ w_j log E_j) do not give summable losses either, because the rank at depth
   J needs E_J itself. No gain from (c).

### 104.4 (d) Intermediate frequencies as their own directions

9. *Alias lower bound.* All terms of the alias increment are nonnegative (theta windows; `coset_ge`). So
   A ≥ ρ′(1)·ν̂_old(γ′) (`aniso_alias_ge`), and ν̂_old(γ′) ≈ 1 for an intermediate frequency. Keeping
   A ≤ 1/u_max forces ρ′(1) = e^{−2π²s′} ≤ 1/u_max, i.e. the new direction's phase variance is
   s′ ≥ log(u_max)/(2π²). At that width the new direction annihilates nothing beyond what the old frame
   already does.
10. *n3 (N = 100003, q = 2, 7, 31; s′ = 10⁻³ … 0.4).* A ≥ ρ′(1)ν̂_old(γ′) in every case, with A ≈ 2ρ′(1)
    (±1 terms). A ≤ 10⁻³ needs s′ ≈ 0.4. The combined base's coefficient at γ′ equals the old one to six digits.
    **So (d) collapses to (b):** an intermediate frequency is captured only by the old frame at its own depth
    J_γ ≈ log₂(q·t*), which is an energy/zoom dichotomy at depth J_γ.

### 104.5 Numerics on the constructions

11. *Frame [1] (no absorption, n1).* The deficit depth is J′ = 15–16 for C1/C4/C7 and 10 for C9. The actual
    rank factor (E_fine/E*)² is 131, 5768, 5215 and 193, against the worst-case 4^{J′/C₀}/λ₀^{2/C₀} (C₀ = 2,
    λ₀ = ½) of 65536–131072 and 2048. So depth without absorption is real, but energy grows well below the
    worst case.
12. *Absorbed frames (n2).* C1 with the round-43 frame: J′ = 2, rank factor 3.3 (bound 8). C9 with the top
    k = 1, 2, 3, 4, 6 digit frequencies: J′ = 6, 4, 2, 0, 0, rank factor 21.4, 7.6, 2.8, 1, 1. Each absorbed digit
    frequency removes about two octaves of depth. **In this example depth is traded linearly for rank**, not
    exponentially, while the growth rate stays at 0.38–0.46 < ½ (unpaid at C₀ = 2, paid at C₀ ≥ 3).
13. *Behrend-type toys (n = 3–6 digits, N ≤ 10⁵).* Too small to be high-dimensional: ≤ 1000 points, the
    selection picks the point scale, and J′ = 0. The test is **inconclusive** for the regime where 4^{J′/C₀}
    would bite. A meaningful test needs N far beyond brute-force FFT sizes.

### 104.6 Kelley–Meka comparison

14. The unpaid regime (slow energy growth over many octaves, near-full-dimensional) is the regime Kelley–Meka
    handle with physical-space L^p sifting at p ~ ℒ. That is where the log factors enter their argument. A short
    search found no lemma giving "slow energy growth below t* ⇒ J′ = O(C₀)" relative to a multi-scale frame. The
    search was not broad.

### 104.7 Remaining gap

* **(Depth-energy)**: after a Chang round in the absorbed frame, either some zoom is paid, or
  log₂(E_fine/M*) = O(1), i.e. J′·g = O(1) with g the energy growth rate below t*. Equivalently, for a large
  constant C₀, near-full-dimensional residuals cannot hide a deficit more than O(C₀) octaves deep.
* A candidate route suggested only by C9: a **depth–rank exchange**, where each Chang frequency removes ≥ c
  octaves of depth unless the residual's growth rate is ≥ 1/C₀. This is not proved and not tested at scale.
* Intermediate frequencies reduce to the same statement at depth J_γ.
* No improvement on Erdős 142 is claimed.

## §105. Round 45: octave bands bound deficits by band energy; slow growth forces deep (not shallow) deficits; the depth–rank exchange is not monotone

*Lean.* `KelleyMeka/BandEnergy.lean` (7 theorems, floor 1424): `sq_sub_le_sq_sub_sq`, `band_energy_le`,
`band_need`, `band_telescope`, `two_rpow_sub_one_le`, `band_sum_le`, `depth_lower`. Numerics:
`scratch/r45/n1.py` (per-band checks and greedy one-frequency absorption on C1, C9 and four new constructions),
uncommitted. Also fixed: the stray `|` in the LOGLOG X24 row (now `log\|B\|`).

**Headline.** (Depth-energy) does **not** close. The octave-band route gives a clean per-band bound, H_j ≤
3√(B_j·E_{j+1}), where the band energy B_j is at most the energy increment. Summed over octaves, it bounds depth
from **below**: a deficit in a slowly growing residual must be spread over many octaves. That is the opposite of
what (Depth-energy) needs. Entropy/Pinsker charging gives the same direction and is weaker. The depth–rank
exchange holds at 1.2–16 octaves per frequency in four of six constructions, but it is **not monotone**:
absorbing a frequency can increase the measured depth.

### 105.1 (a) Octave telescope and per-band bounds

1. *Telescope.* Def(t_fine) − Def(t*) = Σ_j H_j over the J′ octaves (`ap3w_telescope` per octave), and
   `octave_pigeonhole` gives an octave j* with H_{j*} ≥ H/J′.
2. *Per-band bound by band energy.* In the three-term split for octave j, put the band function h_j = f_{j+1} − f_j
   in ℓ² and the other factors in ℓ²/ℓ^∞ on the Fourier side, using ‖ĝ‖_∞ ≤ ‖g‖₁ = 1 for relative densities
   and N odd so that r ↦ 2r is a bijection. This gives **H_j ≤ 3√(B_j·E_{j+1})** with B_j = E[h_j²]. So a band
   carrying deficit H_j has B_j ≥ H_j²/(9E_{j+1}) (`band_need`).
3. *Band energy ≤ energy increment.* For semigroup windows Ŵ_j = Ŵ_{j+1}·Ŵ_v with 0 ≤ Ŵ_v ≤ 1 (theta/power
   windows have nonnegative coefficients), B_j = Σ|1̂_A|²(Ŵ_{j+1} − Ŵ_j)² ≤ E_{j+1} − E_j
   (`sq_sub_le_sq_sub_sq`, `band_energy_le`). Increments telescope (`band_telescope`). If the growth over an
   octave is g_j ≤ 1 bit, then B_j ≤ g_j·E_j (`two_rpow_sub_one_le`).
4. *Depth lower bound.* Combining, H ≤ 3Σ√(B_jE_{j+1}) ≤ 3√(E_fine − E*)·√(J′E_fine) (`band_sum_le`), so
   **H² ≤ 9·J′·E_fine·(E_fine − E*)** (`depth_lower`). In the unpaid branch with J′ ≲ C₀ and E* ≈ M*,
   E_fine − E* = O(M*(J′ + log₂(1/λ₀))/C₀), which gives roughly J′ ≳ H·√C₀/(3M*). **Slow growth forces the deficit
   deep or spread.** In particular, a large C₀ does not make unpaid deficits shallow; it pushes them deeper.
   This qualifies round 44 §104.2 item 7 (X27).
5. *Numerics (n1).* H_j ≤ 3√(B_jE_{j+1}) held in every octave of every construction. The worst ratios were
   0.92 (C1, nearly tight), 0.15 (C9), 0.19 (C12, C13) and 0.02 (C10, C11). The largest single band carries 73%
   of the hidden deficit in C1 (concentrated: pigeonhole loses little) but only 17% in C9 (spread: pigeonhole
   loses about J′).
6. *Rank via bands.* At the pigeonholed octave, |ĥ_{j*}(r)| ≥ Hα/(3J′E_{j*+1}), at a frequency inside that
   octave's band. Absorbing a band removes ≥ H/J′ of the deficit at Chang rank ≍ 9J′²E²ℒ/H². Over ≈ J′ bands the
   cost is polynomial in J′ in the threshold, but E_{j+1} ≤ M*·(2^{j+1}/λ₀)^{1/C₀} keeps the exponential.
   Bands alone do not remove it.

### 105.2 (b) Kelley–Meka sifting relative to a band

7. `drc_moment` gives N·Σ_x (h∗h̃)(x)^p = Σ_s (Σ_y Π_i h(y+s_i))² ≥ 0 for every real h, so even moments of the
   band autocorrelation are positive, which is the input KM need. Heuristically, run with deficit ε = H_{j*} ≥
   H/J′ and p ~ ℒ/ε. KM sifting then gives a (1+cε) density increment on a Bohr set whose rank grows by
   poly(J′ℒ/H). That would turn the exponential depth dependence into a **polynomial** one. But a (1+ε) increment
   is not paid at C₀ (the radius loss is polynomial, not (1+ε)^{−C₀}), so the iteration count ~ ℒJ′/H multiplies
   the rank. This is the standard KM log-loss, now with a factor J′. Not proved relative to a band, and not
   depth-free.

### 105.3 (c) Entropy / KL

8. *Pinsker charging.* With relative densities, ‖f_{j+1} − f_j‖₁ ≤ √(2·KL_j) (Pinsker, valid for any two
   probability densities), and a physical-space bound gives H_j ≤ 3M²·√(2KL_j). Numerics: the slack is
   10²–10⁴ (max ratio 6·10⁻⁴ to 2·10⁻², because of the M²). Summed over octaves with total KL ≤ J′/C₀ bits, this
   gives H ≤ 3M²·J′·√(2 ln2/C₀), again a *lower* bound on depth.
9. *The entropy budget does not bound depth.* Σ KL_j ≤ J′/C₀ ≤ ℒ caps the *product* depth × growth, not depth.
   A residual with growth → 0 can be arbitrarily deep within budget. The chain rule is exact only for nested
   σ-algebras; for convolution windows it is a data-processing heuristic, not formalised.

### 105.4 (d) Depth–rank exchange on more constructions (greedy one-frequency absorption, C₀ = 2)

10. J′ after 0, 1, …, 6 absorbed frequencies:
    * C1 lift: 16, 6, 4, 2, 1, 0, 0 (3.2 octaves/frequency);
    * C9 digits: 10, 6, 5, 3, 0, 0, 0 (2.5);
    * C10 2D-digit lift (CRT 61·67): 11, 0, 1, 1, 1, 1, 0 (one frequency; deficit below t* is only 0.002);
    * C11 random half of C1: 16, 0, 2, 1, 0, 0, 0 (one frequency; thinning does not hurt);
    * C12 base-5 digit lift: 0, 1, 4, 1, 2, 2, 2. **Absorption increased depth.** The coarse-scale deficit
      exceeds the raw one here (H = −3.9), so the half-deficit depth measure is ill-posed;
    * C13 base-4 digits (θ = ½, growth exactly 1/C₀): 8, 10, 8, 6, 4, 3, 1 (1.17/frequency, with a first step
      that *increased* depth).
11. *Reading.* Where it works, the exchange is linear: 1.2–16 octaves per frequency. It is not monotone, because
    absorbing frequencies moves t*, and a coarser t* can expose a deeper measured deficit. The slowest case (C13)
    sits exactly at the paid threshold 1 − θ = 1/C₀. A monotone "each Chang frequency removes ≥ c octaves"
    lemma is **false as stated** in C12/C13. Any true version must allow t* to move, e.g. measure depth from a
    fixed reference scale or use a potential that includes t*.

### 105.5 Remaining gap

* **(Depth-energy)** stands. The band route shows that deficits in slowly growing residuals are deep or spread
  (H² ≤ 9J′E_fine(E_fine − E*)), so the gap is now sharply about **upper**-bounding depth for near-full-dimensional
  residuals. A candidate replacement is a **potential version of the exchange**: a quantity Φ(frame, t*), for example
  log-energy at a fixed reference scale plus rank, that every Chang round either decreases by Ω(1) or pays for.
* (b) KM sifting relative to a band would make depth dependence polynomial. It needs a proof, and it would still
  lose factors that change the exponent.
* No improvement on Erdős 142 is claimed.

## §106. Round 46: compounding shallow steps is the Roth/KM iteration and needs C₀ ≍ J′E/H; the selection value V is a monotone bounded potential in every test

*Lean.* `KelleyMeka/CompoundSteps.lean` (7 theorems, floor 1431): `energy_ratio_ge`, `one_add_sum_le_prod`,
`sq_sum_le_card_mul'`, `log_one_add_ge_half`, `paid_block`, `unpaid_block_depth`, `potential_rounds`. Numerics:
`scratch/r46/n1.py` (per-octave gains, cheapest paid block, fixed-reference potentials) and `n2.py` (candidate
potentials across greedy absorption rounds). Uncommitted.

**Headline.** (1) does **not** work at constant C₀. Per-octave gains from the energy route are quadratic in H_j,
and the linear gains (1+cH_j/E) need a Fourier/Roth step per octave. A block of k octaves is paid only if
c·C₀·H_block/E ≥ k·ln2 + ln(1/λ₀), so a deficit spread over J′ octaves needs C₀ ≍ J′E/H. The numerics need
C₀ = 53–224. This is the structure of a log-loss: the number of shallow steps times the cost per step. (2) The
suggested reference-scale potentials saturate and fail. However, the **selection value**
V = max_j (log₂M_j − j/C₀) was nondecreasing in all five constructions, and it rose by ≥ 0.33 bits per round
while J′ > 1 in four of them. That reformulates (Absorb-1) as "ΔV ≥ c whenever J′ > 1"; it does not prove it.
Since (1) fails, the conditional chain is not rerun (item 13).

### 106.1 (1)(i) Does one octave's deficit pay at constant depth?

1. *Energy route: quadratic gain.* From H_j ≤ 3√(B_jE_{j+1}) and B_j ≤ E_{j+1} − E_j (round 45),
   E_{j+1}/E_j ≥ 1 + H_j²/(9E_{j+1}E_j) (`energy_ratio_ge`). Compounding gives
   Π ≥ 1 + Σ H_j²/(9E²) (`one_add_sum_le_prod`), and for a spread deficit Σ H_j² ≥ H²/J′ (`sq_sum_le_card_mul'`).
   So the compounded log-gain is ≳ H²/(9E²J′), not cH. Numerically the floors sum to 10⁻⁴ in log, against an
   actual log-energy growth of 2.7–3.7. The bound holds but is very weak.
2. *Fourier route: linear gain.* The band coefficient |ĥ_j(r)| ≥ H_jα/(3E_{j+1}) (checked in every octave in
   n1) gives a Roth-type increment 1 + cH_j/E on a Bohr set with one more direction. So linear compounding,
   Π(1 + cH_j/E) ≈ e^{cH/E}, is available, at the price of **one new direction per octave** (rank +J′ per round).

### 106.2 (1)(ii) Ledger cost

3. *Paid-block condition.* A block of k consecutive octaves with deficit H_block gains log(1+cH_block/E) ≥
   cH_block/(2E) (`log_one_add_ge_half`) at radius cost 2^{−k} per direction. It is paid iff
   c·C₀·H_block/E ≳ k·ln2 + ln(1/λ₀) (`paid_block`).
4. *Unpaid ⇒ deep.* If no block is paid, then J′ > (cC₀H/E − ln(1/λ₀))/ln2 (`unpaid_block_depth`). This is again
   a lower bound on depth, consistent with round 45.
5. *Numbers (c = ½, λ₀ = ½).* The cheapest paid block needs C₀ = 107 (C1), 53 (C9) and 224 (C11), each at a
   2-octave block. C12 and C13 have no hidden deficit below t* (H ≤ 0), so (1) is vacuous there.
6. *Comparison with the log-loss accounting.* Shallow steps each gain ε ≈ cH_j/E and cost a constant in every
   direction, so the ledger needs C₀ ≳ ln(2/λ₀)/ε ≍ J′E/H, and the budget C₀·d·ℒ inflates by J′E/H. If J′ is the
   O(log ℒ) octaves of a Bohr radius shrink by poly(ε/d) per step, this inflation is a log ℒ factor. That is the
   *shape* of a log log loss in the final bound. I have not checked this against Raghavan's proof, so it is a
   heuristic consistency, not an identification.

### 106.3 (1)(iii) Interaction

7. The H_j are averages over translates. A sub-step zooms to a single translate (the argmax), and the remaining
   octaves' deficits there are not controlled; there is no inheritance lemma. Standard increment arguments
   restart with a fresh von Neumann step at the new frame. So "compounding" is literally J′ separate Roth/KM-type
   iterations, and it carries their accounting (item 6).

### 106.4 (2) Potentials across absorption rounds (greedy one frequency per round, C₀ = 2)

8. *Fixed-reference energy/KL (round 45's suggestion) fails.* At the reference scale (the round-0 deficit scale),
   log₂E_ref saturates at log₂(1/α) after 1–3 rounds. After that ΔΦ = 0 while J′ keeps falling (C1 rounds 2–4,
   C9 rounds 3–4, C13 rounds 2–6). KL at the reference scale behaves the same way. (X28)
9. *Unpaid energy gap.* log₂(E_fine/E*) is non-monotone in C1, C11, C12 and C13. It is monotone in C9 only.
10. *Selection value V (sup form) and V_E (energy form).* Both were **nondecreasing in all five constructions**
    (C1, C9, C11, C12, C13). Minimum ΔV over rounds with J′ > 1: 0.33 (C1), 0.59 (C9), 0.64 (C11), 0.90 (C13).
    C12 is the exception at 0.013, in a round with J′ = 2 (a borderline O(1) depth). V ≤ log₂(1/α) always.
11. *What V gives.* If ΔV ≥ c whenever J′ > 1, then `potential_rounds` bounds the number of such rounds by
    log₂(1/α)/c. That is O(ℒ) Chang rounds over the **whole** argument, with no per-step depth loss. But a rise
    in V is exactly a paid density gain at the selected scale (V is the paid criterion), so "ΔV ≥ c or J′ = O(1)"
    **is** (Absorb-1) in potential form. The numerics support it; nothing proves it. Monotonicity of V is not
    proved either: adding a frequency narrows each window, but the sup over translates need not rise in general.
12. *Rank accounting.* V does not charge the new directions' volume. Round 43's framing (new directions are paid
    by Chang) would cover them, but whether O(ℒ) absorbed frequencies fit the exponent-1/6 ledger has not been
    checked.

### 106.5 (3) Conditional chain

13. Not rerun, because (1) did not work. The status is unchanged from §103.6, with (Absorb-1) now restated as
    (V-step): every Chang round with J′ > 1 raises V by ≥ c, accounting for t* moving (V already includes the
    choice of t*).

### 106.6 Remaining gap

* **(V-step)**: prove that a Chang round with J′ > 1 raises the selection value V by an absolute constant, plus
  monotonicity of V under absorption. This is equivalent to (Absorb-1) and avoids the t*-moving problem. It held
  in four of five constructions (≥ 0.33 bits) and was borderline in C12 (J′ = 2).
* Spread deficits handled by shallow steps cost a factor J′E/H in C₀. That route reproduces log-loss accounting
  and should be dropped unless J′ = O(1).
* No improvement on Erdős 142 is claimed.

## §107. Round 47: V is monotone only up to one octave, and only for well-mixed frequencies; the Roth step gives a uniform rise only when E_fine = O(1); C12 is an artefact

*Lean.* `KelleyMeka/VStep.lean` (7 theorems, floor 1438): `avg_le_of_le`, `exists_ge_avg`, `balanced_pos_part`,
`exists_ge_half_l1`, `abs_coeff_le_l1`, `roth_needs_C0`, `V_shift`. Numerics: `scratch/r47/n1.py` (greedy and
random absorption, rank-charged V, C12 diagnostics), uncommitted.

**Headline.** (V-step) does **not** close.
* (1) M_j **is** a sup over translates (`f.max()` in every script). V is monotone *up to one octave* (ΔV ≥ −1/C₀)
  whenever the old window factors as the new window one octave finer convolved with a probability measure. That
  factorisation holds when the new frequency equidistributes on the old frame, the same "far frequency" condition
  as (F3-base′). With random added frequencies V fell in 2 of 60 cases (−0.134, −0.043), so exact monotonicity is
  false. Round 46's "nondecreasing in all five" held only for greedy absorption (X29).
* (2) The Roth step does give a rise of log₂(1 + cH/E_fine) at constant depth in the old directions. But it needs
  a new direction of radius δ ≍ H/E_fine, which is paid at C₀ only if C₀δ ≥ log(1/δ). So the rise is uniform only
  when E_fine = O(1): the round-44/45 (Depth-energy) condition again.
* (3) C12 is an artefact: it has a 3AP surplus, not a deficit.

### 107.1 (1) Monotonicity of V under absorption

1. *M is a sup over translates.* M_j = max_x (1_A∗W_j)(x)/α in all scripts (r42–r47). So averaging arguments apply.
2. *Averaging lemma.* If W_old,s = W_new,s′ ∗ μ for a probability μ, then 1_A∗W_old = (1_A∗W_new)∗μ, and its sup is
   ≤ the sup at the new scale s′ (`avg_le_of_le`; existence of a good point: `exists_ge_avg`).
3. *One-octave loss.* With s′ one octave finer, every old level j is dominated by new level j+1, so
   V_new ≥ V_old − 1/C₀ (`V_shift`).
4. *When does the factorisation hold?* In frame phases the new window is G_{s′}(φ_old)·g_{s′}(φ_γ). Take μ = the old
   window at variance s − s′. Then W_new ∗ μ ≈ G_s(φ_old)·(g_{s′} ∗ law of φ_γ under μ). This equals W_old iff φ_γ is
   equidistributed under μ, i.e. Σ_{k≠0} ρ′(k)·Ŵ_old,s−s′(kγ) ≈ 0. That is exactly the alias-update quantity A of
   round 43 (`alias_update`). It holds for far frequencies and fails for intermediate ones (round 44, n3). So
   **monotonicity up to one octave holds under the same condition as (F3-base′)**.
5. *Numerics: greedy absorption.* V never decreased (C1, C9, C11, C12, C13), matching round 46.
6. *Numerics: random frequencies (3 seeds × 4 additions × 5 constructions).* Two decreases: C12 −0.134 and
   C13 −0.043. Both are within the one-octave bound −1/C₀ = −0.5; C1, C9 and C11 had none. **Exact monotonicity is
   false.**
7. *Rank charge.* With V_r = V − κ·rank, the minimum per-round ΔV_r is: κ = 0.1: +0.08 (C1), +0.48 (C9),
   +0.10 (C11), +0.80 (C13), −0.09 (C12, artefact round). κ = 0.25: −0.07 (C1), −0.05 (C11). κ = 0.5: negative
   except C9 and C13. So a uniform rise survives a rank charge of about 0.1 bit per direction, not 0.25. The
   per-direction ledger itself charges new directions through the budget d·ℒ rather than through V, so κ is a
   modelling choice, not forced.

### 107.2 (2) A uniform rise when J′ > 1

8. *Roth L¹ → L^∞.* A Fourier coefficient bounds the L¹ mass of the balanced function (`abs_coeff_le_l1`). A
   weighted mean-zero function has positive part equal to half its L¹ mass (`balanced_pos_part`), so some translate
   gains at least ‖g‖₁/2 (`exists_ge_half_l1`). With the round-43/44 coefficient |ĥ(r)| ≥ Hα/(3E_fine), refining by r
   at phase width ≍ δ gives density gain 1 + cδ on some translate at scale t*, with δ = H/(3E_fine). So
   ΔV ≥ log₂(1 + c′H/E_fine) at constant depth in the old directions.
9. *The new direction's price.* Making e(r·x) nearly constant needs the r-direction at radius ≍ δ. A gain 1 + δ
   paying for one direction at radius δ requires C₀δ ≥ log(1/δ) (`roth_needs_C0`). With H ≥ ε fixed per KM step,
   the rise is uniform **iff E_fine = O(1)**. Otherwise δ shrinks with E_fine (up to α at the point scale, which is
   classical Roth).
10. *Round count against the ledger, if E_fine ≤ K.* The rounds are ≤ log₂(1/α)/log₂(1 + c′ε/K) ≍ Kℒ/ε. Each adds one
    direction at radius ≍ ε/K, so the rank grows by O(Kℒ/ε) at log-radius cost log(K/ε) each. With K and ε
    constants, both are O(ℒ) with **no log ℒ factor**, so this part does not generate a log log. A log log appears
    if δ ~ ℒ^{−c}, since then log(1/δ) ~ log ℒ. Whether O(ℒ) extra directions fit the exponent-1/6 ledger has not
    been checked.
11. *So (V-step) ⇔ (Depth-energy) + (F3-base′).* The rise needs E_fine = O(1), and monotonicity needs the
    absorbed frequencies to be far. Both are the open conditions from rounds 43–45.

### 107.3 (3) C12

12. C12's raw deficit is −3.887 (a 3AP **surplus**). The lift by m = 1251 contributes all progressions with
    d ≡ 0 (mod m). The hidden H is negative in every round (−0.70 … −0.004). The 0.013 rise is in the round where
    the energy gap is 0.028 bits, i.e. nothing is hidden. With an energy-gap stopping rule (gap > 0.25 bits) the
    minimum ΔV over all five constructions is 0.18 (C1), 0.58 (C9), 0.20 (C11), 0.20 (C12) and 0.90 (C13). **C12 is
    not a counterexample**, and it should be dropped from deficit tests, along with its round-45 depth entries.

### 107.4 (4) Conditional chain

13. Not rerun: (1)+(2) do not close. The status is §103.6, with (Absorb-1) ⇔ (V-step) ⇔ (Depth-energy) for the
    rise plus (F3-base′) (far absorbed frequencies) for monotonicity.

### 107.5 Remaining gap

* **E_fine = O(1) after absorption** (unpaid branch), i.e. (Depth-energy). Given that, the Roth step gives a
  uniform V-rise and O(ℒ) rounds with constant radius cost.
* **Far absorbed frequencies** (F3-base′ / equidistribution), for V-monotonicity up to one octave. Intermediate
  frequencies are exactly where both fail.
* No improvement on Erdős 142 is claimed.

## §108. Round 48: intermediate frequencies hold little energy but much of the hidden deficit; anisotropy and quotients price them at log K, which the tests do not pay

*Lean.* `KelleyMeka/Intermediate.lean` (6 theorems, floor 1444): `paid_each_of_max`, `quotient_paid`,
`log_q_lt_log_inv`, `exp_neg_comb`, `comb_var_scale`, `energy_split`. Numerics: `scratch/r48/n1.py` (classes at
t*, torsion orders, phase-class splits) and `n2.py` (deficit carried by intermediate frequencies), uncommitted.

**Headline.** The crux does **not** close, but it is now measured.
* After 1–3 absorption rounds, intermediate frequencies (0.1 < Ŵ_{t*} < 0.9) hold only 4–21% of the unpaid energy,
  yet they carry 29–100% of the hidden deficit (C1, C9, C11).
* So (c), "small energy ⇒ small deficit", fails. The band bound 3√(B_int·E) is vacuous (6–40 against deficits
  ≤ 0.9), because E is the raw energy, up to 1/α.
* (a) and (b) coincide. Under the per-direction ledger, absorbing an intermediate frequency by splitting the window
  into K phase classes (K = q for torsion) costs (log₂K + log₂(1/λ₀))/C₀, which is cheaper than the Roth cost
  log(1/δ) when Kδ < 1. But no single split was paid in the tests: gains 0–1.24 bits against costs 1.0–2.08.

### 108.1 (a) Anisotropic selection

1. *Product windows.* In the torus model, W_{(u_i)} = ∗_i ν_{b_i e_i}^{∗u_i} (one 1D window per direction) is an exact
   semigroup in each u_i separately, with Ŵ = Π_i ν̂_{b_i e_i}^{u_i}. On ℤ/N the cross-alias terms are the
   round-43 quantity A per direction, so (F3-base′) applies per direction.
2. *Annihilating a combination.* For γ ≈ Σ m_kγ_k the Gaussian annihilation factorises,
   e^{−2π²Σm_k²s_k} = Π_k e^{−2π²m_k²s_k} (`exp_neg_comb`). Shrinking the scales on supp(m) by t shrinks the phase
   variance by t (`comb_var_scale`). So an intermediate γ (Σm_k²s_k ≍ 1) becomes annihilated after shrinking only the
   directions in supp(m) by a factor ≍ ‖m‖⁻², or becomes far after enlarging them.
3. *Ledger.* Under the per-direction ledger an anisotropic zoom is paid in every direction once the gain pays the
   most-shrunk one (`paid_each_of_max`). The cost is log(shrink)/C₀, independent of |supp m|. **Joint anisotropic
   selection keeps the per-direction ledger**, with a cost set by the single worst direction.
4. *But it costs depth in supp(m).* A shrink by ‖m‖⁻² is about 2·log₂‖m‖ octaves in those directions: the same depth
   question, now localised to the support.

### 108.2 (b) Quotients

5. *Torsion type.* If qγ is annihilated at t* (n1 tests Ŵ_{t*}(qγ) ≥ 0.9 for q ≤ 16), then γ·x clusters near the q
   residues j/q on the window, and splitting into the q phase classes is a coset refinement of index q. The cost is
   log₂q in log-volume, i.e. one direction shrunk by q.
6. *Gain and price.* The class densities are uneven, with L¹ variation ≳ |ĥ(γ)|/α (round 47:
   `abs_coeff_le_l1`, `exists_ge_half_l1`), so the best class gains 1 + δ. That is paid once C₀δ/2 ≥ log(q/λ₀)
   (`quotient_paid`). This is cheaper than a new direction at radius δ exactly when qδ < 1
   (`log_q_lt_log_inv`). **For torsion-type frequencies the quotient beats the Roth step.**
7. *How common is torsion?* Rare in the tests. Among the top 6 intermediate frequencies of each case, only C11
   after 2 rounds had q = 9 (two frequencies); all others are spread type (no q ≤ 16).
8. *Spread type.* For q = 1 with phase variance ≍ 1, the cheapest split is into K arcs, costing log₂K/C₀ with
   K ≍ 1/δ to make e(γx) nearly constant. That is the Roth price again.
9. *Event count.* Each quotient multiplies the lattice index by q. The number of events with q ≥ 2 is at most
   log₂ of the total index, which is bounded by the log-volume budget, not by the rank. That bound is not O(1).

### 108.3 (c) Energy of intermediate frequencies

10. *Energy share (n1, at t* after 2 greedy rounds).* Unpaid energy Σ|1̂_A|²(1 − Ŵ²), split as annihilated /
    intermediate / far: C1 0.02/0.17/0.82; C9 0.00/0.04/0.96; C11 0.01/0.21/0.79; C13 0.00/0.06/0.94
    (`energy_split`). Before any absorption the share is 0–6%. **Most hidden energy is in far frequencies.**
11. *Deficit share (n2).* H_tot against the deficit with the intermediate part of h removed:
    * C1 after 2 rounds: 0.882 of which 0.350 intermediate (40%); after 3: 49%.
    * C9 after 1, 2, 3 rounds: 29%, 30%, 32%.
    * C11 after 1, 2, 3 rounds: 84%, 53%, about 100%.
    * C13 has no hidden deficit (H ≈ 0), so it is excluded.
    * After one round, removing the intermediate part can *raise* the deficit (C1 −0.43, C9 −0.42), because the
      form is cubic and the parts interact.
12. *(c) is false as stated.* The alias increment does not depend on A. In n1 its correlation with the energy share
    over intermediate frequencies is −0.19 … +0.16. The band bound 3√(B_int·E) gives 6.6–40.9, against the actual
    0.12–0.35: vacuous. **Intermediate frequencies are deficit-dense: little energy, much deficit.**

### 108.4 (d) Tests of the splits

13. *Phase-class splits on the top intermediate frequencies (n1, C₀ = 2, λ₀ = ½).* Best-translate gains:
    C1 0.02–0.67 bits (K = 2, cost 1.0); C9 0.00–0.88 (cost 1.0); C11 1.05–1.10 (K = 4 or 9, cost 1.5–2.08);
    C13 0.33–1.24 (cost 1.0–1.5). **None paid.** The best margins were −0.12 (C9, K = 2) and −0.26 (C13, K = 4).
    With C₀ ≥ 3 several would pay (the cost scales as 1/C₀), but a larger C₀ inflates the budget.

### 108.5 Remaining gap

* **(Int)**: the intermediate frequencies at t* carry a large share of the hidden deficit with little energy.
  Absorbing them one by one (anisotropic or quotient) costs log K per frequency at fixed C₀, which is not paid in
  the tests.
* A route would need a *joint* split over all intermediate frequencies, i.e. a single anisotropic refinement of
  supp(m) for the whole intermediate set, whose gain adds up while its cost is set by the worst direction
  (`paid_each_of_max`). That is the next thing to test. The individual gains (up to 1.24 bits) suggest it could
  pay if they compound.
* No improvement on Erdős 142 is claimed.

## §109. Round 49: the ledger sign of λ₀ was wrong in round 48; with it fixed, single phase splits are paid on every construction, joint gains are sub-additive, and the cubic and sifting routes do not price the intermediate band

*Lean.* `KelleyMeka/JointSplit.lean` (12 theorems, floor 1444 → 1456): `norm_add_sq_of_orth`, `norm_sq_sum_orth`,
`norm_sq_le_of_orth`, `joint_energy_ge`, `joint_margin`, `cube_le_max_mul_sq`, `exists_large_of_cubic`,
`amgm_cubic`, `moment_mono`, `sift_paid_needs`, `quotient_paid_sharp`, `roth_below_frame`. Numerics (uncommitted):
`scratch/r49/n1.py` (joint product splits and joint Bohr windows, exact ledger), `n2.py` (cubic bounds, Roth on the
strongest intermediate frequency, KM sifting of the band), `n3.py` (energy additivity), `n4.py` (re-pricing of
round 48 and scaling along the C9 and C13 families).

**Headline (correction first).**
* **Erratum X31.** The paid condition is ρ′ ≥ λ₀(α/α′)^{C₀}ρ, i.e. a split of relative frame size x with gain g is
  paid iff C₀·log₂g ≥ log₂(1/x) − log₂(1/λ₀) (§16, "Exact requirement"). Round 48 priced a K-class split at
  (log₂K **+** log₂(1/λ₀))/C₀. The correct price is (log₂K **−** log₂(1/λ₀))/C₀. At λ₀ = ½, C₀ = 2 every round-48
  cost was overstated by 1 bit. Round 48's `quotient_paid` is still true, but it proves the stronger q/λ ≤ (1+δ)^C;
  the sharp form q·λ ≤ (1+δ)^C is `quotient_paid_sharp`. The λ₀ terms in §105/§106 bound the gain *in the unpaid
  branch* from above, where the + sign gives a weaker but still valid bound.
* **Re-priced (n4a).** Of the 34 single splits in round 48's table, 18 are paid at λ₀ = 1 (no slack) and 34 at
  λ₀ = ½. Round 48 reported none. Its "best margins −0.12 and −0.26" become +0.38 and +0.24 at λ₀ = 1.
* Because the round-48 gains used a tiny cell threshold (den > 10⁻³), round 49 re-measures with the **exact ledger**:
  for every class and translate, margin = log₂(dens/M*) − log₂(1/den)/C₀, with den the window mass of the class at
  that translate and λ₀ = 1 (the strictest choice; any constant λ₀ < 1 adds log₂(1/λ₀)/C₀ of slack). All figures
  below are in this form.
* **Single splits are paid on every tested construction** (best single margin at λ₀ = 1, C₀ = 2): C1 +0.20,
  C9 +0.17 (rank 1) and +0.19 (after 2 rounds), C11 +0.25, C13 +0.28 to +0.30. Along the C9 family (n = 6…10,
  N up to 118 099) the best single margin is +0.17 at every size; along C13 (k = 5…8, N up to 131 073) it is
  +0.27 to +0.29. **This is a property of these structured constructions, not a proof for arbitrary sets.**
* **Joint gains do not add.** The joint-split gain saturates at 0.6–1.9 bits while the sum of single gains grows
  to 1.7–5.0 bits (ratio 0.17–0.50 at L = 6). The joint margin beats the best single margin only on C13.
* **(2) The cubic route** gives a bound 1.3–4.2 times smaller than the ℓ²·ℓ²·ℓ^∞ bound but still vacuous
  (1.35–83 against carried deficits 0.12–0.43), so the coefficient it forces is 10⁻⁹–3·10⁻⁴. A global Roth step on
  the strongest intermediate frequency has gain below the selected frame (−1.2 to −5.3 bits).
* **(3) KM sifting of the band** needs C₀ ≈ 56–3000 at p = 2, 4, 8: its cost α^{O(p)} is set by α, not by the
  band energy, and small band energy makes the increment smaller.
* No improvement on Erdős 142 is claimed.

### 109.1 Ledger sign (erratum X31)

1. *Sign.* ρ′/ρ = x ≥ λ₀(α/α′)^{C₀} ⇔ g^{C₀} ≥ λ₀/x ⇔ C₀ log₂ g ≥ log₂(1/x) − log₂(1/λ₀). A constant λ₀ < 1 is
   slack, not cost. Formal: `quotient_paid_sharp` (if log(qλ) ≤ Cδ/2 and 0 ≤ δ ≤ 1 then qλ ≤ (1+δ)^C) and
   `sift_paid_needs` (a paid sifting step forces C log(1+e) ≥ m log(1/α) − log(1/λ)).
2. *Consequence for joint splits.* With slack c = log₂(1/λ₀), `joint_margin` gives
   joint margin = Σ single margins − (L−1)c/C₀ when gains add. A joint step uses the per-step slack once, L separate
   steps use it L times. So, even when gains add, a joint split is no better than L separate steps once λ₀ < 1.
   Round 48 expected the opposite (it treated λ₀ as a cost that a joint step would share).
3. *Asymptotic reading.* λ₀ only enters the final bound additively (B = 1 + log(1/λ₀) + C₀,
   `km_card_lt_exp_of_paid_supply`). So a split into O(1) effective classes whose gain stays ≥ c > 0 uniformly is
   paid for some constant λ₀. The real question is a *uniform* lower bound on the gain, not the constant.

### 109.2 (1) Joint anisotropic split

4. *Product of phase classes (n1).* Top L ∈ {1,2,3,4,6} intermediate frequencies (one per ± pair), K ∈ {2,4} classes
   each, K^L ≤ 256 classes. Best joint margins (λ₀ = 1, C₀ = 2): C1 −0.01; C9 +0.17 (that is the L = 1 split;
   L = 2 gives +0.01) and +0.02 after 2 rounds; C11 +0.21 (L = 2, K = 4); C13 +0.45 (L = 4, K = 2) and +0.41 after
   2 rounds. Against the best single margins (+0.20, +0.17/+0.19, +0.25, +0.30/+0.28) the joint split is better
   only on C13.
5. *Sub-additivity of the sup gain.* Joint gain against the sum of the L single gains at L = 6: C1 0.63/1.72,
   C9 0.68/1.91, C11 0.84/5.00, C13 1.92/3.82 and 1.63/4.26. The gain is a maximum over cells and translates; one
   cell cannot sit on the favourable phase of every direction at once. The best cell has den 0.13–0.42, so the
   effective index 1/den is 2.4–7.7, far below K^L. **The price is set by the actual cell, not by K_total.**
6. *Energy additivity (n3).* Increment of the smoothed conditional energy, joint against the sum of singles:
   K = 2: 0.79–1.12 (C1, C9, C11) and 1.33–1.95 (C13); K = 4: 0.60–0.87. So the proposed inequality
   "joint energy increment ≥ Σ single increments" holds for C13 and for L = 2 with K = 2, and fails otherwise.
   It does hold when the single increments are mutually orthogonal and orthogonal to the base
   (`joint_energy_ge`, via `norm_sq_sum_orth` and `norm_sq_le_of_orth`); smoothed phase classes of related
   frequencies (e.g. r and 2r, or neighbours) are not orthogonal, which is where it fails.
7. *Joint Bohr window.* Adding the L directions to the window at radius s ∈ {1/16, 1/64, 1/256}: best margins
   −0.09 (C1, C9), 0.00 (C9 rank 1, C11), +0.06 and +0.05 (C13). Never better than the product split.

### 109.3 (2) Cubic quantities

8. *Cubic bound.* With ĥ the intermediate part (ĝ(1 − Ŵ) on I) and ĝ the normalised transform, Hölder gives
   |carried| ≤ 3‖ĥ‖₃‖ĝ‖₃² (each term has one ĥ factor; `amgm_cubic` gives the cube form a²b ≤ (2a³ + b³)/3).
   Values: 1.35–83 against carried 0.12–0.43 (ratio 0.00–0.10). The same expression in ℓ²·ℓ²·ℓ^∞ form is 5.5–158,
   so the cubic bound is 1.3–4.2× tighter but still vacuous: for these sets ‖ĝ‖₃ is large because of many
   coefficients near 0.47 (C9) or 0.69 (C13).
9. *ℓ³ ≤ ℓ^∞ℓ² (`cube_le_max_mul_sq`, `exists_large_of_cubic`).* Holds with slack 0.29–0.90. The coefficient it forces
   from the carried deficit is 10⁻⁹ to 3·10⁻⁴, while the actual max |ĥ| on I is 0.05–0.48. The chain loses the
   ‖ĝ‖₃² factor twice.
10. *Roth on the strongest intermediate frequency.* Normalised coefficient η = 0.47–0.69 gives the textbook increment
    α(1 + η/4), 0.16–0.23 bits over α. But the frame selected at t* already has density M*α with M* = 2.5–46, so
    the gain over the frame is −1.2 to −5.3 bits (`roth_below_frame`). A Roth step must run *inside* the selected
    frame, where it is the single phase split of item 4, not a separate route.

### 109.4 (3) KM physical-space sifting of the band

11. *Band autocorrelation (n2).* c = h ∘ h for the intermediate band has ‖c‖_∞ = B_int (0.16–12.9), ‖c‖_p = 0.01–4.9
    for p = 2, 4, 8, much smaller than for the full balanced function (1.6–70). Spectral positivity E c³ ≥ 0 holds
    (c has coefficients |ĥ|²). `moment_mono` is the power-mean step ‖c‖₂^{2k} ≤ ‖c‖_{2k}^{2k}.
12. *Price.* Modelling the sifted frame at relative density α^{2p} with increment 1 + ‖c‖_p/2, the C₀ needed
    (`sift_paid_needs`, λ₀ = 1) is 56–3000 across constructions and p. Sifting at constant p is never paid at
    C₀ = 2: its cost is p·log(1/α), independent of the band, and a small band makes the increment smaller.
    So the small energy of the band hurts this route.

### 109.5 Remaining gap

* **(Int′)**: after the sign fix, intermediate frequencies are *not* an obstruction on any tested construction: a
  single phase split is paid with margin +0.17 to +0.30 at λ₀ = 1, stable in N along two families. What is missing is
  a **proof** that, for an arbitrary set whose intermediate band carries deficit H_int, some split into O(1)
  effective classes inside the selected frame has gain ≥ (log₂(1/den) − log₂(1/λ₀))/C₀, uniformly in N and along
  the iteration.
* The routes tried do not give it: energy increments roughly add but the sup gain does not (items 5–6); the cubic
  bound forces only tiny coefficients (items 8–9); Roth outside the frame is below M* (item 10); KM sifting costs
  p log(1/α) (item 12).
* The constructions are highly structured (Cantor-type and lifted sets), so their positive margins are weak
  evidence. No improvement on Erdős 142 is claimed.

## §110. Round 50: stress tests do not discriminate (sparse frames and trimming), and (Int′) reduces to a cell-share inequality that the first Fourier coefficient does not control

*Lean.* `KelleyMeka/CellShare.lean` (8 theorems, floor 1456 → 1464): `pos_part_eq_half_abs`, `exists_paid_cell`,
`mul_rpow_neg_sub`, `paid_of_le_rpow`, `sum_sqrt_le_card`, `sum_sqrt_le_concentrated`, `share_paid`, `trim_paid`.
Numerics (uncommitted): `scratch/r50/lib.py` (constructions and the full pipeline), `n1.py` (108 stress runs),
`n2.py` (frame diagnostics), `n3.py` (random controls, frame size), `n4.py` (sets built directly in ℤ/p, lifts,
selection restricted to frames of effective size ≥ 64), `n5.py` (model thresholds), `summ.py`.

**Headline (progress and correction first).**
* **The exact ledger has a clean cell-share form.** With F_c the share of the frame's A-mass in cell c and μ_c its
  share of the window mass, cell c is paid (λ₀ = 1) iff **F_c ≥ μ_c^{1−1/C₀}**; for C₀ = 2, F_c ≥ √μ_c
  (`share_paid`). A sufficient pigeonhole condition is Σμ_c(δ_c)₊ > Σμ_c^{1−1/C₀} − 1, a Rényi-type threshold
  (`exists_paid_cell`, `mul_rpow_neg_sub`, `pos_part_eq_half_abs`). For C₀ = 2 the threshold is ≤ √K − 1
  (`sum_sqrt_le_card`), and ≤ √((K−1)ε) when one cell holds all but ε of the window (`sum_sqrt_le_concentrated`).
* **Stress tests (108 runs, N up to 235 299).** At λ₀ = 1, C₀ = 2, two best single margins were negative:
  C9 ∪ random (−0.04; that run has no intermediate deficit, H_int ≈ 0) and C13 ∪ random (−0.06; H < 0). At λ₀ = ½
  every run is positive (minimum +0.44). Margins do not decrease with thinning (C1 at rates 1, ½, ¼, ⅛: +0.13 to +0.28
  after 2 rounds) or with N (C9 thinned by ½, n = 6…10: +0.12 to +0.22).
* **But the tests do not discriminate (erratum X33 qualifies round 49).** Three effects drive the positive margins:
  1. *Sparse regime.* Every 3AP-free set reachable at these N has |A|·α ≤ 10 except C1 and the lifts. Then trivial
     3APs dominate and H < 0 for the C13 thinnings, the Behrend sets and C9 thinned by ¼ or more.
  2. *Degenerate frames.* After absorption the selection often picks a frame of effective size 1–14 (C1 thinned,
     products, lifts, greedy sets in ℤ/p). Random sets with no structure then also give positive margins
     (+0.03 to +0.27 in 5 of 6 runs).
  3. *Trimming.* In the non-degenerate frames (C9: size 5281, C1: 1173, random greedy: 13 069) the best arc cell holds
     F ≥ 0.95 (mostly ≥ 0.999) of the frame's A-mass in 71–96% of the window: the split cuts off an empty tail of
     the window (`trim_paid`). For sets embedded in [0, M) ⊂ ℤ/(2M+1) this reflects the embedding or Cantor
     structure, not the intermediate-frequency mechanism.
* **Partial annihilation does not by itself make the split cheap.** In a model (wrapped-Gaussian frame with |Ŵ| = w,
  f-density μ(1 ± κ′cos)), a paid arc needs κ = |F̂ − Ŵ| ≥ 0.21–0.34 (aligned) or 0.25–0.75 (anti-aligned) for
  w = 0…0.9, and a margin ≥ 0.1 is unreachable for the aligned case once w ≥ 0.5. Observed frame coefficients are
  0.13–0.36. The splits that pay do so through trimming (higher harmonics), not through the first coefficient.
* Condition (3) of the brief (uniform positivity) is **not** met in a meaningful sense, so the inequality below is
  recorded as the precise remaining gap, not as an established reduction. No improvement on Erdős 142 is claimed.

### 110.1 (1) Stress tests

1. *Thinnings (n1).* Best single margins (λ₀ = 1) over 0, 1, 2 absorption rounds:
   * C9 (n = 10): rate 1 +0.17/+0.19/+0.19; ½ +0.13 to +0.20; ¼ and ⅛ +0.05 to +0.28 (H < 0 there).
   * C13 (k = 8): +0.28 to +0.34 at every rate (H < 0 except unthinned, where H ≈ 0); one +0.04.
   * C1 (N = 118 341): rate 1 +0.17/+0.20; ½ +0.15 to +0.28; ¼ +0.02 to +0.24; ⅛ +0.02 to +0.14. The +0.02 runs have
     H_int ≈ 0 and gain 0.04 bits (a near-whole-window cell, den 0.97).
2. *Unions and intersections.* C9 ∪ random(α): +0.08, +0.15, **−0.04**; C13 ∪ random(α): +0.03, **−0.06**, +0.07;
   C1 ∪ random(α/2): +0.11, +0.17. Intersection with a random set is a thinning (C9 ∩ random(¾): +0.13 to +0.17).
3. *Behrend sphere sets* (d = 4, k = 6, N = 235 299; d = 3, k = 7; d = 5, k = 5 thinned): +0.06 to +0.29, all with
   H_int < 0 (|A|·α < 1).
4. *Greedy 3AP-free sets.* Random-order greedy in [0, 40 000): +0.01, −0.00, +0.03, +0.04 (gains 0.07–0.13 bits,
   H_int 0.05–0.08); ordered greedy with 5 random seeds: +0.01 to +0.10. Greedy directly in ℤ/p (p = 10 007, 30 011,
   100 003): +0.03 to +0.20 (standard selection, frame size 1–3).
5. *Products and lifts.* C9(5) × greedy(200): +0.09, +0.19; Behrend(3,4) × C9(4): +0.14 to +0.48; greedy × greedy:
   +0.13, +0.27; lifts of greedy sets mod 1009 and 4001: +0.03 to +0.15 (frame size 2–14).
6. *λ₀ = ½.* Every margin is ≥ +0.44. Because λ₀ = ½ grants ½ bit of slack per step, this is not informative.

### 110.2 Why the tests do not discriminate

7. *Sparse regime.* 3AP-free sets at feasible N have α ≈ N^{−0.4…−0.6}, so |A|·α = α²N is 0–10 except for C1 (511) and
   the lifts (104–314). Then the trivial 3APs (x, x, x) dominate Λ and the deficit is negative.
8. *Degenerate frames (n3, n4).* The selection value log₂M − j/C₀ favours a single point once log₂(1/α) exceeds
   j/C₀. Frames of effective size 1–14 then appear, and n_eff (effective number of A-points in the frame) is 1–15.
   Random sets of density 0.003–0.03 (no structure, H ≈ 0) gave margins +0.12, −0.03, +0.27, +0.09, +0.03, +0.17.
   Restricting the selection to frames of size ≥ 64 (S64) does not cure it for the ℤ/p greedy sets (n_eff 4–8;
   arc margins up to +1.4 by isolating a few points).
9. *Trimming (n2).* Non-degenerate frames: C9 (n_eff 249), C1 (417), random greedy (203). The best arc has
   F_cell = 1.000 at μ_cell = 0.71 (C9), 0.74 (C1), 0.87 (random greedy). The window has an A-free phase tail.
   `trim_paid` shows such a cell is always paid. The random greedy set is the only non-degenerate one with a
   near-zero class margin (−0.003 and +0.038; arc +0.09 to +0.10).

### 110.3 (2) Proof attempt

10. *The exact criterion.* Frame μ (the selected translate of the window), F = μ·f/E_μ f, a split of the γ-phase
    circle into cells. Cell c is paid at λ₀ ≤ 1 iff F(c) ≥ λ₀^{1/C₀}μ(c)^{1−1/C₀} (`share_paid`, `paid_of_le_rpow`).
11. *Pigeonhole route.* If no cell is paid, Σμ_c(δ_c)₊ ≤ Σμ_c^{1−1/C₀} − 1 (`exists_paid_cell`, `mul_rpow_neg_sub`).
    With Σμ_cδ_c = 0 the left side is ½Σ|F(c) − μ(c)| (`pos_part_eq_half_abs`), i.e. the total-variation
    distance TV_K between the cell laws of F and μ. So a sufficient condition is
    **TV_K(F, μ) > Σμ_c^{1−1/C₀} − 1**. It held in only one tested frame (Behrend(3,4) × C9(4)); it is lossy
    because it averages over cells.
12. *Fourier link.* κ(γ) = |F̂(γ) − Ŵ(γ)| (the frame-relative coefficient of the balanced function). Arcs of width
    1/K give 2·TV_K ≥ κ − (π/K)E_μ|b|. Measured: κ/H_int = 0.38–3.7 in the non-degenerate frames, so a frame-relative
    "deficit ⇒ coefficient" bound with constant about ⅓ is consistent with the data (not proved).
13. *Does partial annihilation make the split cheap?* For K = 2 the cost is ≤ ½ log₂2 = ½ bit whatever Ŵ is, and the
    Rényi threshold drops to √ε when one cell holds 1 − ε of the window (`sum_sqrt_le_concentrated`). But the gain
    side needs F to deviate from μ, and the model of n5 shows that a deviation of size κ in the first harmonic pays
    only if κ ≥ 0.21–0.75 depending on w and alignment. So partial annihilation lowers the cost but does not supply
    the gain. The splits that pay in the data use higher harmonics (trimming).

### 110.4 Remaining gap

* **(Cell-share).** For the selected frame μ (with n_eff ≫ 1), if the intermediate band carries deficit ≥ σH, then for
  some intermediate γ there is an arc J of γ-phase with F(J) ≥ 2^{c}·λ₀^{1/C₀}μ(J)^{1−1/C₀} (paid with gain ≥ c > 0),
  with c depending only on σ and H.
* The pieces: the cell-share form and its pigeonhole and concentration bounds are proved (Lean). Missing: a
  frame-relative "deficit ⇒ arc discrepancy" inequality. The first-coefficient route (κ ≥ cσH, then κ ≥ κ_min(Ŵ))
  does not close numerically: κ ≈ 0.13–0.36 against κ_min ≈ 0.21–0.75.
* The stress tests cannot test (Cell-share) at feasible N because frames are sparse or degenerate. A meaningful test
  needs 3AP-free-like sets with |A|·α ≫ 1 and n_eff ≫ 1 in the selected frame, for example dense non-periodic
  models (Behrend-type sets in ℤ/N with N ≥ 10⁷, or sets with few 3APs rather than none).
* No improvement on Erdős 142 is claimed.

## §111. Round 51: "no paid arc" is a bounded-ratio (D_∞) condition; the selected phase laws carry no 3AP deficit; dense 3AP-poor sets pay only by trimming

*Lean.* `KelleyMeka/CellDivergence.lean` (5 theorems, floor 1464 → 1469): `lt_two_mul_of_unpaid_compl`,
`lower_of_unpaid_compl`, `kl_le_entropy`, `le_sqrt_of_perturb`, `trilinear_ge`.
Numerics (uncommitted): `scratch/r51/lib2.py` (torus-shell and annealed constructions, phase-circle Λ, arc and dyadic
statistics, `cs_test`), `n0.py` (test-set deficits), `n1.py` (Cell-share test, standard selection), `n2.py` (same with a
non-degenerate selection: windows with S·(M_jα)² ≥ 16 only), `n3.py` (circle model).

**Headline (progress and correction first).**
* **(1) Divergence form, proved.** Notation: a frame cell or arc T has window share μ(T) and A-share F(T); "paid" at
  C₀ = 2, λ₀ = 1 means F(T) ≥ √μ(T) (`share_paid`, round 50). If neither T nor its complement is paid then
  1 − √(1 − μ) < F < √μ, hence μ(T) < 2F(T) − F(T)² < 2F(T) (`lt_two_mul_of_unpaid_compl`). For general C₀ = C,
  an unpaid complement gives (1 − 1/C)·μ(T) < F(T) (`lower_of_unpaid_compl`, via Bernoulli). So, applied to the
  finest cells of a partition, "no paid cell and no paid co-cell" is exactly a **bounded-ratio condition**
  μ/F < C/(C−1) pointwise, i.e. the Rényi divergence of order ∞ satisfies **D_∞(μ‖F) < log(C/(C−1))** (= log 2 for
  C = 2), independently of μ. Every D_α(μ‖F), α ≤ ∞, and the Hellinger distance are then bounded by the same constant.
  In the other direction, unpaid cells (log F ≤ (1 − 1/C) log μ) give KL(F‖μ) ≤ H(F)/(C − 1) (`kl_le_entropy`).
  So f(μ) in the brief is a constant (log 2), not a function that vanishes as μ becomes uniform.
* **Unpaid perturbations are large.** Any relative perturbation F = μ(1 + b) with |b| ≤ β ≤ √2 − 1 ≈ 0.414 on an arc
  and its complement leaves the arc unpaid (`le_sqrt_of_perturb`). So "no paid arc" allows 41% relative
  fluctuations.
* **(2) Deficit as a divergence: the bound is too weak to be useful.** Pointwise F ≥ cμ gives Λ(F) ≥ c³Λ(μ) on ℤ/n
  (`trilinear_ge`). So "no paid cell or co-cell at the finest level" caps the phase-circle deficit
  1 − Λ(F)/Λ(μ) at 1 − (1 − 1/C)³ = 7/8 for C = 2. Equivalently g(σH) > f only for deficits σH > 7/8. In the circle
  model (μ a wrapped Gaussian with |Ŵ| = w on 256 bins, `n3.py`) unpaid perturbations already reach deficits
  **+0.059, +0.168, +0.191 at w = 0.5, 0.7, 0.9** (local optimum, β = √2 − 1; +0.041, +0.094, +0.105 at β = 0.2), and
  about 0 for w ≤ 0.3 (the optimiser stalls near uniform μ; the exact bound there is β³ ≈ 0.071). So no divergence
  inequality on one phase line can force a paid arc from deficits below about 0.06–0.19 at intermediate w. Observed
  intermediate deficits are H_int = 0.06–0.26.
* **(2′) The selected phase laws carry no deficit at all (new negative finding).** In every non-degenerate run the
  phase-circle deficit of the selected γ is Def_γ ≤ +0.019, and usually negative (−0.004 to −0.825). The phase law of
  A is *more* 3AP-rich on the circle than μ, because it is more concentrated. The frame's intermediate deficit
  (H_int up to 0.26) therefore lives in the joint law of several phases, not in any one γ-line. A divergence argument
  for (Cell-share) must be multi-frequency.
* **(3) Multiscale dyadic arcs.** The finest-level contrapositive of `lower_of_unpaid_compl` is clean: a dyadic cell
  with F < μ/2 makes its complement paid. Numerically "F ≥ μ/2 at all levels" fails in every run, so some co-cell is
  always paid. But the best dyadic margin is small (+0.003 to +0.121 bits), and below the best arc margin in every run.
  A paid co-cell of a small cell is a trimming payment, worth only about μ(cell) bits. No martingale or
  entropy-increment gain 2^c with c bounded below was found. KL(F‖μ)/H(F) at levels 1–4 is 0.00–0.27, far below the
  1/(C − 1) = 1 cap of `kl_le_entropy`.
* **(4) Dense 3AP-poor test sets (N = 100 003, 300 007), with matched random controls.** Def(A) = 1 − Λ(A)/α³ from
  `n0.py`:

  | set | α | Def(A) |
  |---|---|---|
  | torus shell k = 3 | 0.10 | +0.179 |
  | torus shell k = 4 | 0.10 | +0.149 |
  | torus shell k = 4 | 0.05 | +0.234 |
  | torus shell k = 5 | 0.20 | +0.077 |
  | torus shell k = 6 | 0.10 | +0.090 |
  | annealed, 60 rounds | 0.05 / 0.10 / 0.20 | +0.396 / +0.485 / +0.487 |
  | annealed, 120 rounds | 0.10 / 0.05 | +0.674 / +0.714 |
  | annealed, 100 rounds, N = 3·10⁵ | 0.10 | +0.690 |
  | random (0 rounds) | 0.05 / 0.10 / 0.20 | −0.004 / −0.001 / −0.000 |

  Here |A|·α = 242 to 4002, far outside the sparse regime of round 50.
  * *Standard selection (`n1.py`).* This picks degenerate frames (S = 1–2, M* ≈ 1/α) on the shells and on the
    random controls alike. Arc margins are +0.001 to +0.02 for the random sets and +0.005 to +0.024 for the shells, so
    the test does not discriminate.
  * *Non-degenerate selection (`n2.py`).* At absorption step k = 2 the frames are genuine (S = 1017–62 485,
    S·dens² = 98–1290, H_int = +0.06 to +0.26). Every best arc margin is positive (+0.004 to +0.132). Class margins
    are positive except on the k = 4, α = 0.1 shell (−0.046). For k = 0, 1 there is no intermediate frequency.
  * *Random controls.* At matched density there is no intermediate frequency at any k, so the Cell-share test is
    vacuous on them and there is nothing to compare.
  * *But the paid arcs are trimming-type.* μ = 0.62–0.99 and F = 0.83–0.999: the arc is most of the frame, and the
    payment comes from a thin complement that is nearly empty of A. That is the mechanism of `trim_paid`, not a
    phase concentration on a small arc. Moreover β_arc (the largest relative deviation needed) is 0.67–1.0, well above
    the 0.414 unpaid range.

**Erratum X34 (qualifies round 50).** Round 50 stated the remaining gap as one inequality, (Cell-share), relating a
frame's intermediate deficit to the A-share of one phase arc, and suggested testing it on dense 3AP-poor sets. On
those sets (this round) the selected phase laws carry no 3AP deficit (Def_γ ≤ +0.02). The arc payments that do occur
are trimming payments (μ ≥ 0.62). So, on these examples, a divergence argument on a single phase line cannot yield (Cell-share). This is a numerical and model-based obstruction, not a theorem.
Positive arc margins on dense sets are not evidence for the intermediate-frequency mechanism.

**Ten angles (status).**
1. *D_∞ form of "no paid arc".* Proved (`lt_two_mul_of_unpaid_compl`, `lower_of_unpaid_compl`). f = log(C/(C − 1)),
   a constant.
2. *KL/entropy form.* Proved (`kl_le_entropy`). Numerically far from tight (0.00–0.27 against 1).
3. *Perturbation range.* Proved (`le_sqrt_of_perturb`). 41% relative fluctuations stay unpaid.
4. *Trilinear lower bound.* Proved (`trilinear_ge`). Caps the circle deficit at 7/8; too weak.
5. *Circle model g against f.* Unpaid deficits reach 0.06–0.19 for w ≥ 0.5, above typical H_int. No single-line g
   beats f.
6. *Hellinger / χ² form.* χ²(F‖μ) ≤ K − 1 trivially, and Hellinger is bounded by the D_∞ constant. Neither depends on
   the deficit; dropped.
7. *Multiscale dyadic martingale.* Co-cells are always paid somewhere, but with margins of O(μ(cell)). No uniform 2^c.
8. *Phase pushforward deficit.* Def_γ ≤ 0.02 in every run. The deficit is not on one γ-line (new negative).
9. *Dense shells and annealed sets.* Non-degenerate frames give positive margins, but by trimming.
10. *Random controls at matched density.* No intermediate frequencies, so the test is vacuous on them.
11. *Selection variant.* The non-degenerate selection (S·(Mα)² ≥ 16) is needed on dense sets. The standard selection
    collapses to S = 1–2 on random and structured sets alike.

**Precise remaining gap.** (Cell-share, joint form) For a non-degenerate frame (S·dens² ≫ 1) whose deficit lies in
the intermediate band (H_int ≥ σH), there must be a cell of the **joint** phase partition by the band frequencies
γ₁, …, γ_m with F_c ≥ λ₀^{1/C₀} μ_c^{1−1/C₀} and margin bounded below independently of N. That cell must not be a
trimming cell (μ_c ≤ 1 − η for fixed η > 0). On the examples and in the circle model, single-line arcs do not do this (angles 5 and 8). Bounded-ratio
divergences cannot do it below deficit 7/8 (angle 4). A joint-phase cell of this kind is a Bohr-set density increment
in the Kelley–Meka sense, so any route must retain KM-strength almost-periodicity in the band. No improvement over
Raghavan's exponent-1/6 bound is claimed.

*Prior art.* The divergence facts used here (Rényi D_∞, Hellinger, KL against entropy, Bernoulli's inequality,
trilinear monotonicity) are standard. Density increments on Bohr sets and almost-periodicity are the Kelley–Meka and
Bloom–Sisask framework. No novelty is claimed.

## §112. Round 52: the joint phase law captures the deficit, but paid non-trimming joint sets are small, resolution-sensitive and not uniform in N; single cells never pay because the rank cost is exponential in the ratio

*Lean.* `KelleyMeka/JointCell.lean` (8 theorems, floor 1469 → 1477): `exists_ratio_ge_energy`,
`energy_refine`, `paid_iff_ratio`, `paid_needs_of_le`, `nontrim_paid_needs`, `rank_log_cost`, `box_mass_ge`,
`paid_of_depleted_compl`. Numerics (uncommitted): `scratch/r52/lib3.py` (non-degenerate frames, top-d band
frequencies, joint cells, products of arcs, conditional expectations), `n1.py` (d ≤ 4, 6 bins per coordinate,
N = 10⁵, 3·10⁵, 10⁶), `n2.py` (d ≤ 6, 4 bins per coordinate, η sweep, level-set unions, L^p norms). Every run has a
frame-matched random control: a random set of the same density, read through the same frame μ and the same
frequencies.

**Setting.** Frames are chosen by the round-51 non-degenerate selection (S·(Mα)² ≥ 16), at absorption step k = 2.
The band frequencies γ₁, γ₂, … are ranked by the frame deviation κ_r = |F̂(r) − μ̂(r)| among the frequencies with
0.1 < Ŵ < 0.9, deduplicated up to sign. Joint cells are products of B phase bins. A *box* is a product of arcs,
i.e. a translate of a rank-d Bohr set. A *union* is a level set {r ≥ t} of the cell ratio r = F/μ, the
sifting/DRC analogue. These are not Bohr sets. A set is non-trimming at level η if μ ≤ 1 − η. Margins are in bits
at C₀ = 2, λ₀ = 1: log₂F − ½log₂μ.

**Headline (progress first).**
* **The joint law captures the deficit (positive, numerical).** Write A_d for the conditional expectation of A on
  the joint cells of γ₁…γ_d (8 bins each, global). The fraction Def(A_d)/Def(A) is:

  | set | d = 1 | d = 2 | d = 3 | d = 4 |
  |---|---|---|---|---|
  | shells (only 2 band frequencies carry κ) | 0.14–0.17 | 0.29–0.34 | saturates | — |
  | annealed | 0.00 | 0.00–0.37 | 0.08–0.90 | 0.17–0.90 |

  The random controls give 0.000 throughout. So one frequency captures nothing on the annealed sets (consistent
  with round 51's Def_γ ≤ 0), while 3–4 frequencies jointly capture up to 90% (anneal60, α = 0.2, N = 10⁵).
* **Energy grows with d, ratios stay bounded.** χ²(F‖μ) over the joint cells is 0.03–0.48 (random 0.00–0.18; the
  random value grows with d through overfitting at small n_eff). The largest cell ratio is r_max ≤ 1.98 on
  structured sets, except anneal100 at α = 0.05 for d ≥ 3–4, where small n_eff gives up to 3.81 (comparable to the
  controls). The L⁸(μ) norm of r is ≤ 1.50.
* **Single joint cells never pay.** Best cell margins are −0.63 to −2.59 bits and fall roughly linearly in d.
  This is forced: a paid cell of mass ≤ ρ^d needs d·log(1/ρ) ≤ 2 log r (`rank_log_cost`, from `paid_iff_ratio`).
  The rank cost is additive in d in bits, but the energy increment only supplies a cell with r ≥ 1 + χ²
  (`exists_ratio_ge_energy`), a gain that does not grow with d. Refinement can only raise χ²
  (`energy_refine`), and that is not enough.
* **Non-trimming boxes and unions sometimes pay, and beat the controls.** Best margins over d:

  | set, N | box η = 0.2 (B = 6) | union η = 0.3 (B = 4) | union η = 0.5 (B = 4) | random (union η = 0.3) |
  |---|---|---|---|---|
  | shell k = 4, α = 0.05: 10⁵ / 3·10⁵ / 10⁶ | +0.166 / +0.156 / +0.153 | +0.023 / −0.001 / — | −0.023 / −0.063 / — | about −0.2 |
  | shell k = 4, α = 0.1: 10⁵ / 3·10⁵ / 10⁶ | +0.091 / +0.092 / +0.094 | — / — / −0.038 | — / — / −0.137 | −0.28 |
  | anneal100, α = 0.1: 10⁵ / 3·10⁵ / 10⁶ | +0.085 / −0.031 / +0.209 | +0.135 / −0.063 / +0.214 | +0.046 / −0.25 / +0.135 | −0.11 to −0.19 |
  | anneal100, α = 0.05: 10⁵ / 3·10⁵ / 10⁶ | −0.004 / −0.028 / +0.032 | +0.062 / −0.043 / — | −0.041 / −0.246 / — | −0.05 to +0.02 |
  | anneal60, α = 0.2: 10⁵ / 3·10⁵ / 10⁶ | +0.084 / −0.077 / +0.058 | +0.056 / −0.048 / — | −0.24 / −0.22 / — | −0.12 to −0.19 |

* **Paid boxes deplete their complement.** A box is paid as soon as its complement (mass t, the union of slabs)
  holds at most t/2 of the points (`paid_of_depleted_compl`). Conversely an unpaid box forces the complement to
  hold more than t/2 (`lower_of_unpaid_compl`). The shell boxes have μ = 0.68, F = 0.92–0.93, so the slabs hold
  0.07–0.08 of the points on 0.32 of the mass, a depletion ratio of about 0.23.
* **N-dependence.** On the shells (a fixed torus structure, self-similar in N) the box margin at η = 0.2 is stable,
  falling slightly from +0.166 to +0.153 over a tenfold increase in N. On the annealed sets the sign changes with N
  (positive at 10⁵ and 10⁶, negative at 3·10⁵). Each N is a different annealed instance, with frames of different
  size (S = 1017–72 388). No margin is positive at η = 0.5 on every set. **So the data do not show a margin bounded
  below independently of N for non-trimming sets.** They show one at η = 0.2 on one self-similar family only.
* **Dependence on d.** Box and union margins are non-decreasing in d by construction (coarser families are
  included). Gains saturate at d = 2–4; the controls catch up at d = 5–6 and small n_eff (anneal100, α = 0.05,
  N = 3·10⁵: control +0.059 against structured −0.002 at η = 0.2).
* **Resolution caveat.** Box margins depend on the bin count. Shell k = 4, α = 0.1 at η = 0.2 gives +0.09 with
  6 bins but −0.04 with 4 bins. Margins are lower bounds over a finite family, not optima.

**Proof routes (2).**
1. *Spectral boosting / dependent random choice restricted to the band (KM sifting).* It yields a set where
   r ≥ 1 + ε with μ-mass ≥ α^{O(p)}. Paid needs r ≥ μ^{−1/2} (`paid_iff_ratio`), i.e. μ ≥ (1 + ε)^{−2}: the sifted set
   would have to be almost everything. Not paid at fixed C₀ (as in round 49). The numerical analogue (level-set
   unions) pays only at μ ≥ 0.5–0.9.
2. *Chang-type dimension bound.* The band spectrum at level δ has dimension O(δ^{−2} log(1/α)) (Chang 2002). This
   bounds d but, by itself, puts log(1/α) into the rank. Not formalised (a full Chang lemma is outside the current
   library).
3. *Hilbert-space energy increment over joint partitions.* Proved: refinement raises the energy (`energy_refine`),
   and some cell has ratio ≥ 1 + χ² (`exists_ratio_ge_energy`). But the cells of a rank-d partition need ratio
   ρ^{−d/2} (`rank_log_cost`). The energy increment does not pay on cells.
4. *χ²/L^p increment on rank-d Bohr cells with Bloom–Sisask bookkeeping.* Measured L^p norms of r (p = 2, 4, 8) are
   1.01–1.50, so the L^p increment is real but bounded. Almost-periodicity gives a Bohr set of rank
   O(ε^{−2}p log(1/α))-type, and its cost in this ledger is additive: d·log(1/ρ)/C₀ bits. That is paid only if
   ρ → 1 with d, i.e. in the box/slab regime.
5. *Additivity of the rank cost.* In bits the cost of a box is −½log₂μ(box). With slabs of mass η_i,
   μ(box) ≥ 1 − Ση_i (union bound; `box_mass_ge` in the product model). So the rank enters only through Ση_i,
   additively. A cell of a uniform rank-d grid costs (d/2)log₂B bits instead. Additivity holds for boxes and fails
   for cells, which is why only boxes can avoid an extra log log.
6. *Depletion form.* A box is paid iff, up to second order, its slab union is depleted to at most half its mass
   (`paid_of_depleted_compl`, `lower_of_unpaid_compl`). This is a clean restatement of the joint target.

**Ten angles (status).** 1 joint captured deficit (positive, numerical); 2 energy χ² against d (grows, bounded);
3 single joint cells (never pay; Lean: `rank_log_cost`); 4 boxes (pay on shells at η = 0.2, stable in N; mixed on
annealed sets); 5 level-set unions (larger margins, not Bohr sets, overfit at large d); 6 η sweep (no set pays at
η = 0.5 on all instances); 7 N-scaling (not uniform); 8 random controls (negative except at d ≥ 5 with small
n_eff); 9 DRC/sifting (not paid at fixed C₀); 10 Chang (bounds d, not formalised); 11 energy increment (Lean:
`exists_ratio_ge_energy`, `energy_refine`); 12 Bloom–Sisask L^p bookkeeping (cost additive in d, paid only in the
slab regime); 13 depletion form (Lean: `paid_of_depleted_compl`, `box_mass_ge`).

**Corrections.** None to earlier statements. For the record, round 51's Def_γ (the frame-relative circle deficit
of one phase law) and this round's Def(A_1)/Def(A) (the global deficit of the one-frequency conditional
expectation) are different quantities. The shells give Def(A_1)/Def(A) = 0.14–0.17 against Def_γ ≤ +0.02, and
this is not a contradiction.

**Precise remaining gap (joint depletion).** For a non-degenerate frame (S·dens² ≫ 1) whose deficit lies in the
intermediate band (H_int ≥ σH), there should exist d = O_σ(1) band frequencies γ_i and arcs I_i with the following
properties. The slabs S_i = {x : γ_i x ∉ I_i} have total frame mass t = μ(∪S_i) ∈ [η₀, η], and hold A-share at
most (½ − c)·t. Then the box ∩{γ_i x ∈ I_i} is paid, with margin bounded below by a function of (σ, H, η₀, c) only.
The numerics support this on the shell family at t ≈ 0.32 and not uniformly on the annealed sets. No proof route
above delivers it. No improvement over Raghavan's exponent-1/6 bound is claimed.

*Prior art.* Energy increments, Sedrakyan/Cauchy–Schwarz, Weierstrass' product inequality, Chang's lemma (M.-C.
Chang, Duke Math. J. 2002), dependent random choice and sifting (Kelley–Meka 2023), and almost-periodicity
(Croot–Sisask 2010; Bloom–Sisask 2023) are standard. No novelty is claimed.
