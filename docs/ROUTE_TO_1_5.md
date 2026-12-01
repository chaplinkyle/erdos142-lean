# Toward exponent 1/5 for r₃(N): status and the open step

**Status (2026-11-30).** For the integers this repository proves exponent `1/6` up to
`log log` (`kelley_meka_explicit_6`, the shape of R. Raghavan, *Improved Bounds for
3-Progressions*, arXiv:2603.27045, Theorem 1.4). Exponent `1/5` for the integers would go past
the published literature and is **not** proved here. Two related results are proved:

* `kelley_meka_zmod3_5`: exponent `1/5` in `ZMod 3`-vector spaces (Raghavan's Theorem 1.5
  shape; the polynomial method gives far stronger cap-set bounds). It shows that the only
  extra loss over the integers is the Bohr-radius shrinkage.
* `KelleyMeka.km_card_lt_exp_5_of_supply` (**conditional**): any density-increment step
  (`KmStepSupply`) adding `M ≤ 10¹⁶(ℓ+1)³` frequencies with polynomial radius loss would give
  `|G| < exp(T⁵ log T)`, `T = 131072(ℓ+1)`, i.e. exponent `1/5` up to `log log`.
  `kmStepSupply_six` shows the current step is an instance with `M ≲ (ℓ+1)⁴`.

## Where the powers come from (u = ℓ + 1 ≈ log₂(1/α))

| quantity | size | origin |
|---|---|---|
| K, number of increments | 2000u | gain `1 + 1/2000` per step |
| Q = log(1/density) of the sifted sets A₁, A₂ | ~u² | first sifting at moment p ~ u (cost α^{O(p)}), then ≤ u rounds of iterated sifting (α^{O(1)} each) |
| almost-periodicity cost | ~L(α₁)·L(α₂) = Q² ~ u⁴ | sampling A₁ (Croot–Sisask) × Hölder against A₂ (L^q, q ~ L(α₂)) |
| M, Chang rank per step | ~u⁴ | Chang's lemma on the almost-period set |
| D = (K+1)M | ~u⁵ | |
| radius loss per step | λ ≥ poly(u)⁻¹ | Raghavan's radius control |
| log \|G\| | ≲ D·K·log(1/λ) ~ u⁶ log u | final Bohr set of rank D, radius λ^K |

## Route B: one-sided sifting (shown NOT to work in this form, see below)

If one of A₁, A₂ had density α^{O(1)} (logarithm ~u) while keeping Raghavan's conditions
`⟨1_S, μ_{A₁}∘μ_{A₂}⟩ ≥ 1 − 2⁻⁷` and `⟨μ_A∘μ_A, μ_{Aᵢ}∘μ_{Aᵢ}⟩ ≤ 2σ`, the almost-periodicity cost
would be L(α₁)·L(α₂) ~ u²·u = u³, so M ~ u³, D ~ u⁴, log|G| ~ u⁵ log u.

**Missing lemma (one-sided sifting).** Let A ⊆ B have relative density α, `g = μ_A∘μ_A` with
`‖g‖_p ≥ 1 + 2⁻³` for some p = O(L(α)). Then there are σ ≥ 1 + 2⁻³ and sets A₁, A₂ with
`L(μ(A₁)) = O(L(α)²)`, `L(μ(A₂)) = O(L(α))`, such that for `S = {g ≥ (1 − 2⁻⁷)σ}`:
`⟨1_S, μ_{A₁}∘μ_{A₂}⟩ ≥ 1 − 2⁻⁷` and `⟨g, μ_{Aᵢ}∘μ_{Aᵢ}⟩ ≤ 2σ` (i = 1, 2) — or a step whose
density gain `σ` pays for its cost (`cost/log σ ≲ u³`).

**Why it does not follow from known sifting** (checked in detail):
1. In Kelley–Meka sifting `A₁ = A₂ = ⋂ᵢ(A − sᵢ)`; the pair (b, c) gets weight `g(c − b)^p`
   only through shifts sᵢ that constrain **both** b and c. Constraining A₂ by only O(1)
   shifts weights differences by `g^{O(1)}`, and `‖g‖_{O(1)}` can be ≈ 1. So A₂ inherits
   density α^{p}.
2. Sampling the dense side instead (Croot–Sisask on `μ_A ∗ ·`) fails: the summand
   `(|A|/|A₁|)1_{A₁}` is spiky, needing ~1/μ(A₁) samples. The sampled set must be the
   sparse one, so L(α₁) ~ Q is forced; only the Hölder side can be made cheaper.
3. Lowering the L^q exponent below L(α₂) trades `α₂^{-1/q}` against `ε⁻²`: no gain beyond
   constants.
4. A₂ dense forces `μ(S) ≳ μ(A₂)`. This is consistent: when `‖g‖_p` is not driven by spikes,
   `μ(S) ≥ α^{O(1)}`; when it is (S sparse), Raghavan's iteration raises σ and the step's gain
   `log σ` pays for its cost. So there is no density obstruction, but the existence of a
   (1 − δ)-dense S-pair with one side of density α^{O(1)} must come from the structure of A:
   for a random-like Cayley graph of density α^{O(1)} such pairs have one side of size
   O(log N).
5. Cost/gain accounting: steps where Raghavan's iteration runs J ~ u rounds cost ~u⁴ but gain
   ~u in log-density, i.e. ~u³ per unit gain, already enough for 1/5. The bottleneck is
   solely the **first** sifting (moment p ~ u, gain O(1)), so the missing lemma is needed only
   in the "no-spike" regime where `g ≤ Cσ` on most of `supp μ_{A₁}∘μ_{A₁}`.

Further angles tried without success: per-frequency radii, smaller moments in
almost-periodicity, spectral (Chang) replacement of Croot–Sisask (dimension ~1/α), sampling S
instead of A₁ (spiky), product-Hölder over the p constraints (same 1/μ(D_s) loss), Freiman/GAP
models, rank resets, bigger increments, energy across scales (see the history in the repo).

## Route B fails in 𝔽₃ⁿ: an obstruction (2026-11-30)

The one-sided sifting lemma above is **false** as stated, already in `𝔽₃ⁿ` and in the
no-spike regime. For every pair (A₁, A₂) it allows, the product L(α₁)·L(α₂) must be about u⁴,
so the almost-periodicity cost cannot fall below the symmetric u⁴. Making one side dense only
makes the other side sparser.

**The example (threshold sets).** Fix `C₀ > 0`, `k = C₀u³`, and in `𝔽₃ᵏ` (or lifted to `𝔽₃ⁿ`)
let `A = {z : #{j : z_j = 0} ≤ θ}` with θ chosen so that `μ(A) ≈ α = 2⁻ᵘ`. The upper-tail
version `{#zeros ≥ θ}` behaves the same way.
* `g = μ_A∘μ_A` depends only on the agreement statistic `f(x) = Re Σⱼ ω^{xⱼ} = (3·#zeros(x) − k)/2`.
  The counts `N_z`, `N_{z+x}` have correlation `ρ = f(x)/k`, so in the Gaussian approximation
  `g(x) ≈ exp(t² f(x)/k)` with `t² ≈ 2 ln(1/α)`. Every level set is therefore
  `S = {f ≥ T'}` with `T' ≈ 0.079·C₀u²` at level `σ = 1 + 2⁻³`.
* The hypotheses hold. `‖g‖_p ≥ 1 + 2⁻³` first happens at `p₀ ≈ 0.4·C₀u = O(u)` (computed
  exactly: p₀ = 14, 16, 18 for u = 8, 10, 12 with C₀ = 4). The regime is no-spike: in the Gaussian
  heuristic, the p₀-th moment is carried by values `g ≈ σ²`. `μ(S) = 2^{-2.3…-2.6}`, so S is dense. The lower-tail
  set is 3AP-deficient by a constant factor: the 3AP density is `≈ 0.65 α³` for C₀ = 4 and
  `≈ 0.8 α³` for C₀ = 16 (importance-sampled; the upper-tail set has `≈ 1.48 α³`).
* Yet the set has cheap increments. Fixing `d ≈ 1.7u` coordinates to a nonzero value doubles
  the density on an affine subspace of codimension `O(u)`. So this is an obstruction to the
  method, not to exponent `1/5`.

**Rigorous core (bilinear bound).** For any `X, Y ⊆ 𝔽₃ᵏ` with `L_X = ln(1/μ(X))` and
`L_Y = ln(1/μ(Y))`:
`E_{x∈X, y∈Y} f(x − y) ≤ 2√(L_X L_Y)`.
*Proof.* `f(x − y) = Re⟨ω^x, ω^y⟩`, so the left side is `Re⟨m_X, m_Y⟩ ≤ ‖m_X‖‖m_Y‖`, where
`m_X = E_{x∈X} ω^x`. For a unit vector `e`, `φ_e(x) = Re⟨ω^x, e⟩` is a sum of independent,
mean-zero terms in `[−|eⱼ|, |eⱼ|]` under uniform x. Hoeffding gives `E e^{λφ_e} ≤ e^{λ²/2}`,
hence `E_X φ_e ≤ (L_X + λ²/2)/λ`, so `‖m_X‖ = sup_e E_X φ_e ≤ √(2L_X)`. ∎

**Consequences.**
* *Mean version.* If `E_{A₁×A₂} f ≥ τ`, then `L₁L₂ ≥ τ²/4`. With `τ ≍ T' ≍ C₀u²` this gives
  `L₁L₂ ≳ C₀²u⁴`.
* *Level-set version* (`⟨1_S, μ_{A₁}∘μ_{A₂}⟩ ≥ 1 − δ`). Restrict to the x that are good for
  `≥ 1 − 2δ` of `A₂`, and bound the negative tail with Hoeffding (proxy `9k/16`). This gives
  `(1 − 2δ)T' − 2δ√((9k/8)(L₂ + ln(1/2δ))) ≤ 2√((L₁ + ln 2)L₂)`.
  For δ = 2⁻⁷ the tail term is at most `T'/2` whenever `L₂ ≤ 5C₀u` (nats). Then
  `L₁ ≥ c·C₀²u⁴/L₂`, which is `Ω(u³)` when `L₂ = O(u)`. This is rigorous up to the Gaussian
  approximation of `g`, which sets `T'`.
* *Numerics* (exact `g`; halfspace pairs `{#zeros ≥ t}`, which are optimal in the Gaussian
  model; Monte Carlo pair statistics). The minimal L₁ (bits) with
  `⟨1_S, μ_{A₁}∘μ_{A₂}⟩ ≥ 1 − 2⁻⁷`, for C₀ = 4:

  | u | symmetric L₁ = L₂ | L₂ = u | L₂ = 2u | L₂ = 4u |
  |---|---|---|---|---|
  | 8 | 144 = 2.2u² | 1778 = 3.5u³ | 1075 = 2.1u³ | 597 = 1.2u³ |
  | 10 | 205 = 2.1u² | 3091 = 3.1u³ | 1809 = 1.8u³ | 976 = 1.0u³ |
  | 12 | 276 = 1.9u² | 4884 = 2.8u³ | 2780 = 1.6u³ | 1506 = 0.9u³ |

  `L₁L₂/u⁴` stays between 2.8 and 4.7. For C₀ = 16 it is about 20–28 (L₁ ≈ 20u³ at L₂ = u).
  Scripts: `docs/experiments/`.

**Angles checked in this test** (all fail, for the reason given):
1. Subtuple sifting: weights need shared shifts.
2. Halfspace pairs: product law above.
3. Any pairs, mean version: the bilinear bound.
4. A higher level σ: T' grows, which is worse.
5. Lower- vs upper-tail sets: identical.
6. Larger C₀: the constant in `L₁L₂ ≳ u⁴` grows.
7. Cluster or union pairs: the bilinear bound; their self-pairings also break condition (1).
8. A₂ a subspace (coordinate fixing): `‖m_Y‖ = √d ≤ √(2L₂)`, no gain.
9. Sampling S or the dense side: spiky summands.
10. Replacing the S-pairing by the g-pairing: Jensen goes the wrong way and the bilinear bound
    still applies on the bulk.
11. Smaller δ or a different Hölder split: constants only.
12. Brute force for small n: uninformative, because the u-asymptotics need k ≍ u³.

**What this leaves.** Within the Kelley–Meka/Raghavan pipeline (sift → Croot–Sisask on
`μ_{A₁}∘μ_{A₂}∗1_S` → Chang), u⁴ per step looks forced. A route to `1/5` needs a different
step, for example a **dichotomy**: either A has a cheap increment detected spectrally (as the
threshold sets do: Chang/Meshulam-type, codimension O(u) for a constant-factor gain), or g is
far from the "Gaussian" profile above and a cheaper sifted pair exists. Neither half is proved.

## Route A: telescoping radii (investigated 2026-11-30, no proof found)

**Goal.** Keep old frequencies at radius ≥ ρ₀/2 over all steps and give only new frequencies
radius c/M. Then log|G| ~ D log M ~ u⁵ log u. Raghavan (arXiv:2603.27045, remark after
Thm 1.5) already brings the per-step loss down to `(c/2dL)^{O(log σ)}` and expects the
remaining logarithm to be hard to remove with Bohr-set increments. Our accounting agrees:
constant `λ` per step still gives `d_final · log(1/ρ_final) ~ u⁵ · u = u⁶`. So to reach `u⁵`,
old radii have to telescope, e.g. by the factor `(1 − 1/2K)` per step.

**Missing lemma (A).** Let `B = B(Γ, ρ)` be regular of rank `d`, and let `A ⊆ B` have density α and
fewer than `α³/2` of the expected 3APs. Then there is a translate `x`, a set `Λ` of
`M ≲ u⁴` new frequencies, and `B⁺ = B(Γ, ρ(1 − 1/2K)) ∩ Bohr(Λ, c/M)` such that `A` has density
`≥ (1 + c)α` on `x + B⁺`.

**Proved (Lean, `Erdos142Lean/Bohr/Weighted.lean`).** Route A needs Bohr sets with a radius per
frequency. Their size bound holds, with no loss:
* `bohrW Γ ρ = {x | ∀ γ ∈ Γ, ‖γ x − 1‖ ≤ ρ γ}` (and `bohrW_const : bohrW Γ (fun _ => r) = bohr Γ r`);
* `card_univ_le_bohrW : (hρ : ∀ γ ∈ Γ, 0 < ρ γ) →
   card G ≤ (∏ γ ∈ Γ, (2⌈4/ρ γ⌉ + 1)²) · |bohrW Γ ρ|`;
* `card_bohrW_ge : (∀ γ ∈ Γ, 0 < ρ γ ≤ 1) → (∏ γ ∈ Γ, (ρ γ/11)²) · card G ≤ |bohrW Γ ρ|`.
So the counting side of Route A is fine. Old frequencies at radius ≥ ρ₀/2 contribute
`O(d)` to `log(1/μ)`, and new ones contribute `O(M log M)` each step.

**Where the transfer breaks.** The KM step finds the increment on `x + B''`, where `B''` is
narrowed in the old frequencies to `κρ/d`. Ten ways to widen it, and why each fails or remains
open:
1. *Wide Croot–Sisask period set.* We need `A₁ + S ≈ A₁`. A wide `S = B_{ρ₁}` has doubling up to
   `81^d`, so `log(1/μ(T)) ~ n·d` and the Chang rank becomes `~Q·d`. Hopeless.
2. *Medium width `ρ/2K`.* Regularity at relative width `1/2K` gives doubling `e^{d/2K} = e^{M/2}`.
   That makes the Chang rank `~Q·M ~ u⁶` per step, which is worse.
3. *Bourgain dilate/slice averaging.* Write `B(Γ, ρ₁) ∩ Bohr(Λ)` as a union of narrow slices and
   average the increment over them. This works only when the increment is *Λ-captured*. Local
   Chang covers the spectrum by `span(Λ)` **plus the fine dual of `B''`**, i.e. fine multiples
   `mγ` with `m ≲ d/κ`, and the fine part is absorbed only by narrowing `γ`.
   Example: `A = B ∩ {‖mγ₁x‖ ≤ 1/4}` has its whole increment on `mγ₁`. That increment is invisible
   to Λ-slices of wide sets.
4. *Add the relevant fine multiples to Λ.* This is cheap per frequency, since `mγ₁` at radius `c`
   costs `O(1)`. But to *find* them we must locate the `|F̂|`-mass among fine multiples.
5. *Chang directly on `F = μ_A ∘ μ_A`.* The level `η ~ √α` gives rank `~α^{-1}`, which is exponential.
6. *Global Chang for the narrow period set.* `X ⊆ B''` has relative size `(κ/d)^d` inside the wide
   set. Its global Chang rank is `≈ d log(d/κ) = d log(1/λ)`, which is exactly the radius-loss term
   we wanted to remove. This is circular.
7. *Sanders multi-scale / product Bohr sets* with per-frequency widths. The size bound is fine
   (above), but the period set still has to sit at scale `κ/d` in *every* old direction. The
   same fine-dual problem appears coordinatewise.
8. *Bloom-type spectral boosting / Schoen–Sisask.* These improve the rank (`M`) side but leave
   the scale of the period set unchanged. The issue is the same as in 3.
9. *Averaging translates of the narrow increment.* Bootstrapping gives `E_{y∼ν'} ψ(y) ≥ σ'`, with
   `ψ = μ_{B''} ∗ μ_A` and `ν' = δ_{z₀} ∗ μ_A ∗ μ_{A₁} ∗ μ_{−A₂} ∗ μ_X^{(k)}`. `ν'` is spread at the
   wide scale but weighted by `A` itself. So this is an energy-type (`L²`) statement at the narrow
   scale. It does not give an `L^∞` increment on a wide set, because `ν' ≤ α^{-1} u_B` is all we
   know. A clumpy `A` (narrow clumps at random centres) has this energy with no wide increment.
   Such an `A` is, however, not 3AP-deficient (cross-clump 3APs are ≈ random), which leads to 10.
10. *Dichotomy (open, most promising variant).* Either the deficiency comes from wide-scale
    structure (then lemma A should hold with Λ-captured increments), or the increment is
    narrow-only and then the gain `σ` is large. If narrowing is paid only on steps with
    `log σ ≥ u^θ`, the cost is `D · u^{1−θ} · log u = u^{6−θ} log u`, i.e. exponent `1/(6−θ)`.
    Even `θ = 1/2` would improve 1/6. The fine-direction Gaussian threshold set
    (`k ~ u³` fine multiples `mγ_i`) shows that "narrow-only, small gain" does occur. Its increment
    is cheap (≈ u fine multiples fixed), but the present pipeline cannot find it without
    narrowing (see 4–6). So the dichotomy needs a step that reports fine multiples explicitly.
    No such step is known.

**Verdict.** No paper proof of lemma A was found. The obstruction is precise: the period set
must be narrow (1–2), and the narrow scale's fine dual can be identified only at the radius-loss
cost (3–6). Formalized: the per-frequency Bohr size bound `card_bohrW_ge`. The
`KmStepSupply`/`km_card_lt_exp_5_of_supply` reduction would consume lemma A unchanged once it
is proved with `M ≲ u³`, or with `M ≲ u⁴` and the radius kept.

## Idea 10 (dichotomy): investigated 2026-11-30, a local-step barrier

**Correction to the earlier estimate.** In Raghavan's iteration (arXiv:2603.27045, Prop 4.2,
Lemma 4.5) the radius loss of a step is already `(c/2dL)^{O(log σ)}`. Large-gain steps pay in
proportion to their gain, and `Σ log σ_i ≤ u`. So certifying a large gain (option (b)) helps
only if the narrowing it pays for is **sublinear in `log σ`**. Write `R = Σ_i log(1/λ_i)` for
the total old-radius loss. Then `log|G| ≳ d_final · R`, and beating `u⁶` needs `R ≤ u^{1−θ}`
while `d_final ~ u⁵`.

**Sphere states (the barrier).** Take a box `B = [−h, h]^d` (a rank-`d` Bohr set, coordinates
as old frequencies) and `A = {x ∈ B : Σ x_i² = r}`, with `r` at the mode.
* `A` is 3AP-free: Lean `Erdos142Lean.Barrier.int_sphere_threeAP`.
* Its relative density is `α ≈ (√(2π) sd_Q)^{-1}` with `sd_Q² = d·Var(x²) ≈ d h⁴·4/45`, so
  `u = log(1/α) ≈ 2 log h + ½ log d`.
* Increments come only from making `Q = Σ x_i²` more concentrated. The heuristics below are
  checked exactly (by convolution) in `docs/experiments/sphere_barrier.py`:

  | modification of `B` | predicted gain | exact gain (d=40,h=10 / d=80,h=6 / d=160,h=4) | cost in `log(1/μ)` |
  |---|---|---|---|
  | shrink all sides by `t` | `t^{-2}` | t=.8: 1.53 / t=.67: 2.12 / t=.5: 3.50 (pred 1.56, 2.25, 4) | `d log(1/t)` |
  | pin `M` coordinates | `(1−M/d)^{-1/2}` | M=d/4: 1.153 / 1.154 / 1.154 (pred 1.155) | `M log h` |
  | shift off-centre | `< 1` | 0.26 / 0.27 / 0.27 | — |

  The arithmetic constraints behave the same way. `Q ≡ Σ x_i (mod 2)` gives a one-time
  factor 2 from a single character. Mod an odd `p`, `Q` is a nondegenerate quadratic form, so
  it becomes constant only on isotropic subspaces of codimension `~d/2`. That costs
  `(d/2) log p` for gain `p`: the same ratio `d/2`.
* So in a sphere state, **every increment found so far costs about `d/2` in `log(1/μ)` per unit
  of `log σ`**. Fine multiples (option (a)) and `M ≪ d` new frequencies give gain only
  `1 + O(M/d)`. Fine multiples `mγ_i` restrict `x_i` to `m` windows, and `Q` stays
  equidistributed across them (Riemann sums).

**Consequence for iterated local steps.** Each `(1+c)`-step adds rank `M`. After gaining `t`
(in `log`-density) the rank is `d(t) ≈ M t/c`. A state with rank `d(t)` and `u − t` still to
gain can be a sphere state: it is a valid input to the step lemma, being 3AP-free relative to a
rank-`d(t)` Bohr set. A worst-case analysis must then budget `≈ d(t)(u − t)/2`. Maximising over
`t` gives `≈ M u²/(8c)`. With `M ~ u⁴` this is `u⁶`. **So any argument that iterates a step lemma
seeing only `(B, A ∩ (x + B))` and is analysed state by state cannot beat
`log|G| ~ M u²`, i.e. exponent `1/(2 + log_u M)`.** At `M ~ u⁴` that is `1/6`, Raghavan's exponent
up to his `log log`. This matches Raghavan's remark that a loss of one logarithm between
`𝔽_qⁿ` and `ℤ/Nℤ` seems forced for Bohr-set density increments. The barrier is heuristic in one
place: it assumes no Bohr-set increment of a sphere state beats ratio `≈ d/2`. The variance
heuristics and the numerics support this; it is not proved.

**Angles tried (all hit the barrier or are not yet proved):**
1. *Regularity over dilates to detect fine multiples.* Regularity is a property of `B`, not of
   `A`, so it cannot locate the multiples relevant to `A`. Sphere states have none.
2. *Chang on the narrow period set restricted to multiples `mγ`, `m ≤ d/κ`.* There are
   `≤ d²/κ` candidates, but `X` has relative size `(κ/d)^d` in the wide set, so the restricted
   Chang rank is still `d log(d/κ)`. For spheres the relevant spectrum is spread evenly over all
   `d` coordinates.
3. *Multiples-closure `B(Γ ∪ mΓ, ρ)`.* Formalized:
   `bohr_div_subset_bohrW_pow : bohr Γ (ρ/m) ⊆ bohrW (Γ.image (·^m)) (fun _ => ρ)`. The closure
   costs `O(1)` per frequency instead of `log m`, but it is a union of `~m^d` narrow translates.
   An increment on one translate does not transfer, and on spheres the closure gives no gain.
4. *Bourgain slicing along fine multiples.* On sphere states every slice has the same density
   (equidistribution of `Q`), so slicing yields nothing.
5. *Spectral boosting on `F` restricted to the period set.* This improves the rank side (`M`)
   and leaves the radius side unchanged.
6. *Potential/energy accounting across steps.* The energy budget is `u`, and sphere states
   charge `d/2` per unit, so the total is again `∫ d(t)/2 dt`.
7. *Iterating only on "fine" steps / batching narrowing.* Batching changes nothing because
   the cost is proportional to gain (shrink by `t`: cost `d log(1/t)`, gain `2 log(1/t)`).
8. *Option (b), large gain with σ-independent narrowing.* Sphere states have large gains
   (shrink by `t` gives `t^{-2}`), but only at proportional cost (see the table).
9. *Narrow early while `d` is small.* This helps only if the adversary cooperates; worst-case
   inputs place the sphere structure late.
10. *Widen by dropping old frequencies / averaging over a larger set.* The density on a larger
    set is an average over translates, so the increment is lost.
11. *Arithmetic increments (`Q` mod `q`).* Mod 2 gives a one-time factor 2. Mod odd `p` needs
    isotropic subspaces of codimension `~d/2`: same ratio `d/2`.
12. *Reduce `M`.* With rank `M ~ u^{4−θ}` per step the barrier is `u^{6−θ}`, i.e. exponent
    `1/(6−θ)`. This is the remaining lever. It is the same improvement that would move `𝔽_qⁿ`
    beyond `1/5`, since there the cost is `M u`.

**Smaller open target.** The barrier is `u⁶` *without* the `log u`. Raghavan's `log log` comes
from the regularity scale `c/(2dL)`: a constant per-step radius loss would give
`r₃(N) ≤ N exp(−c (log N)^{1/6})`. That is blocked by the same doubling issue as Route A
ideas 1–2 (narrowing by a constant factor doubles by `e^{Θ(d)}`), but it is not ruled out by
the sphere barrier.

**Verdict.** Neither (a) nor (b) holds in the form needed. Sphere states defeat (a): increments
need narrowing in all `d` directions. They also defeat σ-independent (b): narrowing cost is
proportional to gain. A local, state-by-state iteration is capped at exponent
`1/(2 + log_u M)`. Beating `1/6` for the integers needs either a smaller rank increment `M`
(which would also improve `𝔽_qⁿ`) or a global argument that rules out sphere states at large
rank. No integer bound was improved. Formalized here:
`norm_pow_sub_one_le`, `norm_pow_char_sub_one_le`, `bohr_div_subset_bohrW_pow`,
`int_sphere_threeAP`.

## Reducing the rank growth `M` (investigated 2026-11-30, no reduction found)

**Target.** If each step adds `M ≲ u^{4−θ}` frequencies (or codimension in `𝔽_qⁿ`), the iteration
gives exponent `1/(6−θ)` over the integers and `1/(5−θ)` in `𝔽_qⁿ`. This is now a Lean
statement for integer powers `a`: `km_card_lt_exp_pow_of_supply` (a `KmStepSupply` with
`M ≤ 10¹⁶ u^a` gives `|G| < exp(T^{a+2} log T)`, `T = 10³⁰ u`). The `1/6` step has `a = 4`.

Context for `𝔽_qⁿ`: the polynomial method (Ellenberg–Gijswijt after Croot–Lev–Pach) already
gives `|A| ≤ q^{(1−c)n}`, far beyond any density-increment exponent. So `𝔽_qⁿ` past `1/5` would
only be a statement about the Kelley–Meka method, not a new cap-set bound. Raghavan
(arXiv:2603.27045) and Bloom–Sisask (arXiv:2309.02353) say the same.

**Where `M ~ u⁴` comes from.** These are Raghavan's Prop 3.1 (`𝔽_qⁿ`) and Prop 4.2 (Bohr). Our
parameters are in `Params.lean` / `Params7.lean`.

| source | size | in our Lean |
|---|---|---|
| Hölder lifting / unbalancing moment `p` | `O(L)` | `kmP ~ 200·kmK`, `kmK = 2ℓ+5` |
| sifting: `L(αᵢ)` for `A₁, A₂ ⊆` (intersections of `p` translates) | `O(pL) = O(L²)` | `kmQ7 = (ℓ+1)·kmP + …` |
| Croot–Sisask samples: `ε⁻² k² L(α₂)` (`k`, `ε` constant after Bloom–Sisask bootstrapping) | `O(L²)` | `kmN7 = (1600·12)²·kmQ7` |
| each sample costs density `α₁`: `log(1/μ(X)) ≈ n·L(α₁)` | `O(L⁴)` | |
| Chang at level `1/2` (lossless): rank `O(log(1/μ(X)))` | `O(L⁴)` | `kmM7 = 8(3 + kmN7·kmQ7)` |

So `M ≈ ε⁻²k² · L(α₁) · L(α₂)`, with both factors `≈ pL`.

**Experiment: `p = Θ(L)` is needed.** `docs/experiments/threshold_moment_p.py` computes the
following exactly for the threshold sets `A = {#zeros ≤ θ} ⊆ 𝔽₃^k`, `k = C₀u³` (constant 3AP
deficiency): the least `p` with `‖μ_A∘μ_A‖_p ≥ 1 + 2⁻³` and with `‖μ_A∘μ_A − 1‖_p ≥ 1/2`.

| C₀ | u = 3 | 4 | 5 | 6 |
|---|---|---|---|---|
| 4: `p_min/L` (unbalanced, centred) | 2.9, 4.6 | 3.5, 5.2 | 3.0, 4.4 | 2.8, 4.2 |
| 16: `p_min/L` | | 11.8, 19.5 | 11.8, 19.0 | |

The ratio is stable in `u`, so the lifting exponent cannot be `o(L)` on these sets. The
symmetric sifting identity (Raghavan Lemma 4.6) then forces `L(αᵢ) ≈ pL ≈ L²`.

**Angles (≥10):**
1. *Smaller moment `p`.* Blocked: the experiment above.
2. *Kelley–Meka "spread" dichotomy instead of lifting.* This uses the same moment `p ~ L` (spreadness
   at level `p`), so it is not cheaper.
3. *Shallower sifting.* `A₁(s) = C₁ ∩ ⋂(A + sᵢ)` has density `≈ α^{p}‖f‖_p^p` by the identity.
   Fewer translates mean a smaller `p`, which is item 1.
4. *Asymmetric sifting (`L(α₂) ~ L`) to get `M ~ L³`.* This is Route B, obstructed above: on threshold
   sets every pair with `⟨μ_{A₁}∘μ_{A₂}, 1_S⟩ ≥ 1−δ` has `L₁L₂ ≳ u⁴`.
5. *Any pair-plus-Croot–Sisask step.* Croot–Sisask costs `≥ L(α₁)L(α₂)` (samples × density), and by 4
   that is `≳ u⁴` on threshold sets. So **no step of the form "sifted pair → CS → Chang" can have
   `M = o(u⁴)`**. This is a barrier for the pipeline, not for the problem.
6. *Bloom–Sisask bootstrapping / "Chang with dropping".* These already make `k` and `ε` constant.
   The product `L(α₁)L(α₂)` is untouched.
7. *Sanders' local Chang via Bohr-set almost periodicity.* Chang at level `1/2` is already
   `O(log 1/μ(X))`, so there is nothing to gain in that step.
8. *Croot–Sisask with smaller `L^q`.* The exponent `q ~ L(α₂)` is what lets the
   `L^q` estimate be tested against `μ_{A₂}` (Hölder). The Bloom–Sisask trick (replacing
   `1_S` by `μ_A∘μ_A`) already exploits the structure of `S`. A smaller `q` would need `μ_{A₂}`
   to be flat relative to a larger set, which a sifted set is not.
9. *Croot–Sisask with relative doubling instead of density.* The cost is `n · log K` with
   `K = |A₁ + Y|/|A₁|` for a source `Y`. Using `K ≤ 1/α₁` is wasteful when `A₁` has structure:
   for threshold sets (juntas on `k` coordinates) `Y = V₀` (codim `k ~ u³`) has `K = 1`. But the
   overcomplete variant `A = {x : #{i ≤ k : ⟨rᵢ, x⟩ = 0} ≤ θ}` with `k ≫ n` random forms is not a
   junta, and its sifted sets have no small-doubling source known. **Open; the most promising
   lever.**
10. *Energy-increment formulation.* Find `V` with `⟨μ_A∘μ_A, μ_V⟩ ≥ 1 + c` directly. On
    threshold sets a heuristic Gaussian computation gives `codim V ~ u²` (fix `~u²` coordinates),
    and an `L^∞` increment needs only `~u`. But no method finds such `V` without going through 5.
11. *Schoen–Sisask higher-energy methods.* The deviation sits at moment `p ~ L`, i.e. energies of
    order `L`. The available bounds then cost at least as much as 5.
12. *Dependent random choice to cut the sample count.* DRC is the sifting itself, and the sample
    count comes from `q ~ L(α₂)` in 8.
13. *Literature (searched 2026-11-30).* Nothing after Raghavan (2026) lowers the per-step rank `L⁴`:
    * Bloom–Sisask's Theorem 3 (`(A+A) ∩ V`, codim `O(L⁵L(γ)²)`) and Sanders (`O(L⁴γ⁻²)`) are for
      `A+A`.
    * Kelley–Meka for binary systems (arXiv:2311.12248) has codim `O(p² log⁴(1/α))`.
    * The quasipolynomial corners theorem (arXiv:2504.07006) has larger powers.

**Verdict.** No reduction of `M` was found. Two of the factors are forced on threshold sets:
`p = Θ(L)` by the new experiment, and `L(α₁)L(α₂) ≳ u⁴` for any valid pair by the Route B bounds.
So the sifted-pair → Croot–Sisask → Chang pipeline cannot give `M = o(u⁴)`. The same sets have
cheap increments (heuristically codim `~u` in `L^∞`, `~u²` in energy). The gap is therefore in the method, and a
better step would need a structure-sensitive almost-periodicity (angle 9) or a direct energy
step (angle 10). Proved in Lean: `km_card_lt_exp_pow_of_supply` (conditional on such a step).

## The two open leads for smaller `M` (investigated 2026-11-30)

### Lead 1: Croot–Sisask relative to a structured reference

Croot–Sisask with source `Y` costs `n · log K` with `K = |A₁ + Y|/|A₁|`, plus `codim Y`.
`K ≤ 1/α₁` gives today's `M ≈ L(α₁)L(α₂)`.
* *Juntas* (thresholds of `k ~ u³` independent forms): `Y = V₀ = ⋂ ker rᵢ` gives `K = 1` and
  `M ≤ k ~ u³`.
* *Overcomplete thresholds* (`k > n` random forms in `𝔽₃ⁿ`): `V₀ = 0`, but then
  `n < k ~ u³`, so the whole group has dimension `< u³` and any method is cheap.
  `docs/experiments/overcomplete_threshold.py` (`n ≤ 12`) finds `W = span Spec_{1/2L}` equal to
  all of `𝔽₃ⁿ` and `log K_V = 0`. That is **uninformative at this size**.
* *Generic `A₁`.* A small `K` relative to a large `Y` means `A₁` is close to a union of
  `Y`-cosets. That is the structure we are looking for, so the lemma is circular.
  Polynomial Freiman–Ruzsa (Gowers–Green–Manners–Tao) gives `Y` with `|Y| ≤ |A₁|` and
  `K = (doubling of A₁)^{O(1)} = e^{O(L²)}`, which again gives `M ~ L(α₂) · L² ~ u⁴`.

**Status: no gain without new structural input.** Threshold-type examples are cheap for
trivial reasons (they are juntas or low-dimensional), so they cannot test the lead.

### Lead 2: a direct spectral/energy step

*Update (later on 2026-11-30): E″ below is false. See "E″ stress test" further down: Lev's cap
sets, formalized as `NormGraph.no_hyperplane_step`.*

In `𝔽₃ⁿ` we have `−2 = 1`, so the normalized 3AP count is `Σ_γ μ̂(γ)³` (`μ̂(0) = 1`). The
deficiency is `D = −Σ_{γ≠0} μ̂(γ)³`. A step "few 3APs ⇒ a coefficient `|μ̂(γ)| ≥ cD/L`"
(**E″**) gives gain `1 + c/L` on codimension 1, i.e. `M ~ u` per constant gain (`a = 1`).
Chang at level `1/L` gives the energy version (**E′**: `span Spec_{c/L}` has dimension `≲ L³`
and captures energy `≥ c`), with `M ~ u³`.

Experiments (exact FFT, `𝔽₃^{7..12}`):
* `small_coeff_deficiency.py`, overcomplete thresholds `n = 12`, `k = 12…768`:

  | k | 48 | 96 | 192 | 384 | 768 |
  |---|---|---|---|---|---|
  | D | 0.80 | 0.60 | 0.49 | 0.37 | 0.27 |
  | L·max\|μ̂\| | 0.97 | 0.60 | 0.47 | 0.50 | 0.38 |
  | share of D from \|μ̂\| < 1/(2L) | −0.61 | −0.26 | 1.00 | 0.98 | 1.00 |

  For `k ≥ 16n`, **all** of the deficiency comes from coefficients below `1/(2L)`, and the
  spectrum at level `1/(2L)` is empty or nearly so. So E′ at level `1/(2L)` fails on these
  sets. Still, `D ≈ L·max|μ̂|`, consistent with E″.
* `hillclimb_deficient.py` (greedy 3AP-reducing swaps, `n = 7, 8`): at `D = 0.5–0.84`,
  `D/(L·max|μ̂|) = 0.77–0.98`, and the spectrum at level `1/(2L)` carries energy `≈ 1.2–1.3`.
  Consistent with E′ and E″.
* **Caveat:** `L ≤ 5` here. Random sets of the same density already have `L·max|μ̂| ≈ 0.35–0.39`
  (noise), so these sizes cannot separate `1/L` from `α^{c}` scaling. This is evidence about
  the shape of the problem, not about the asymptotics.

On paper:
* **E″ in `𝔽₃ⁿ` is a strong open Fourier statement.** For 3AP-free sets it says every cap set
  has a nontrivial coefficient `≳ 1/L ≈ 1/n`. Meshulam gives only `≥ α/2`. Bateman–Katz needed
  substantial work for a slightly better bound near density `1/n`. If E″ held, the
  density-increment iteration would give total codimension `~L²`, i.e. exponent `1/2` in `𝔽₃ⁿ`.
  That is still weaker than the polynomial method (`n ≲ L`), so there is no contradiction, but
  it would be a large step beyond the Kelley–Meka method.
* **The Bohr/integer analogue of E″ fails.** In sphere states (section "Idea 10"), relative
  coefficients are `O(1/√d)` while `D = 1`. With `d ≫ L²` that is far below `1/L`. Their
  increments come from narrowing, not new frequencies. So an integer version must be
  "coefficient `≥ c/L`, or a narrowing increment". The second branch is exactly where the radius
  accounting (sphere barrier) applies. With rank only `~L²` after `L²` codimension-1 steps, that
  accounting would give `~L⁴ log L`, i.e. exponent `1/4`. That is far past the literature, so the
  dichotomy should be expected to be very hard or false. No proof was found.
* **Energy/higher moments of `1_A` without sifting.** `E_V(μ_A∘μ_A) − 1 = Σ_{γ∈V^⊥∖0}|μ̂|²`
  needs the energy concentrated on `V^⊥`. The off-`W` cubic sum is bounded only by
  `η · Σ|μ̂|² ≤ η/α`: the logarithmic barrier of energy-increment methods. Higher moments of
  `1_A` (grid/`U(k,k)` norms) bring back the sifting of Kelley–Meka.

### Angles (both leads)
1. Relative doubling w.r.t. junta subspace `V₀`: works, trivially (juntas).
2. Overcomplete thresholds: low-dimensional, so cheap for any method. Not a test case.
3. PFR to produce the reference `Y`: doubling `e^{L²}` keeps `M ~ u⁴`.
4. Reference `Y = (Spec_η A)^⊥`: at `n ≤ 12` it equals `{0}` (`log K_V = 0`). Uninformative.
5. Bohr-set reference in `ℤ`: sphere states have no frequency structure, so `Y` must be a
   narrowing (radius cost).
6. E′ (Chang energy at level `c/L`, `M ~ u³`): fails at level `1/(2L)` for overcomplete
   thresholds (deficiency entirely below that level).
7. E″ (one coefficient `≥ cD/L`, `M ~ u`): consistent with all small experiments. Open, and
   equivalent in strength to a strong cap-set Fourier statement.
8. Integer E″: false (sphere states). Only the dichotomy with narrowing remains.
9. Off-spectrum cubic-sum control by `L²`: blocked (`η/α`, the log barrier).
10. Higher moments of `1_A` instead of `μ_A∘μ_A`: this reduces to sifting (Kelley–Meka).
11. Aggregating `L` codimension-1 steps into one `KmStepSupply` step with `M ~ u`
    (`a = 1` in `km_card_lt_exp_pow_of_supply`): formally fine, but it rests on E″.

**Verdict.** No step with `a < 4` was proved. Lead 1 is circular on generic sets. Lead 2
narrows to E″ in `𝔽₃ⁿ`. E″ is consistent with experiments at small `L`, but it is a strong open
Fourier statement, and its integer analogue fails on sphere states. No Lean theorem was added
this round: nothing new holds rigorously beyond the experiments.

## E″ stress test: E″ is false (Lev's cap sets), and what survives (2026-11-30)

**Result.** E″ ("a set with 3AP deficiency `D` has a nontrivial Fourier coefficient
`≥ c·D/L`, `L = log₂(1/α)`") is **false** in `𝔽₃ⁿ`, and this is now proved in Lean. The
counterexample is a classical construction due to V. Lev (described by T. Gowers, *More on the
cap-set problem*, blog post, 18 January 2011, who points out that its Fourier coefficients are no
larger than Meshulam's argument forces). Nothing new is claimed about the construction; the
Lean formalization and the consequences for this project are the new part here.

**The construction.** `K = GF(q²)`, `q = 3ᵏ`, `Y = GF(q)`, `N(x) = x^{q+1}` (the norm),
`A = {(x, N x)} ⊂ K × Y ≅ 𝔽₃^{3k}`. Then `|A| = q²`, `|V| = q³`, `α = 1/q`, and
* `A` is a cap set: `N(x) + N(x+2d) − 2N(x+d) = 2N(d) ≠ 0` for `d ≠ 0`;
* the spectrum is flat: every nontrivial coefficient has `|μ̂| ∈ {0, α}`. The proof is the
  usual squaring trick, done with integer fibre counts: for `h ≠ 0`, `x ↦ β(N(x+h) − N(x))`
  is a non-zero affine functional, because the relative trace `z ↦ z + z^q` maps onto `Y`.

So `L·max|μ̂|/D = k·log₂3/(q−1) → 0`.

**Lean** (no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only):
* `Meshulam.exists_increment_of_count` (`CapSet/Deficiency.lean`): for **any** finite `A`, some
  hyperplane has relative density `≥ α(1 + α𝒟/(1−α))`, where `𝒟 = 1 − |V|T/|A|³` and `T` counts
  the solutions of `x+y+z = 0` in `A`. This is the deficiency version of Meshulam's step.
* `NormGraph.graph_threeAPFree`, `NormGraph.graph_fiber_sq` (`CapSet/NormGraph.lean`): for any
  anisotropic quadratic map `N : W → Y` with "non-degenerate differences", the graph is a cap set
  and every non-zero functional has `(3a_j − |A|)² ≤ 6|A|`.
* `NormGraph.exists_flat_cap` (`CapSet/NormGraphGF.lean`): for every `k ≥ 1` there is a cap set
  of size `9ᵏ` in a space of size `27ᵏ` with `(3a_j − |A|)² ≤ 6|A|` for every hyperplane.
  Its relative hyperplane increment is at most `√6·α`.
* `NormGraph.no_hyperplane_step`: for every `c > 0` there is such a cap set of density `3^{-k}`
  in which every hyperplane has relative increment `≤ c/k`. This is the formal negation of E″
  (codimension 1, rate `1/L`).

Together, the first and third results pin the codimension-one step down to the Meshulam rate:
it is always at least `α𝒟/(1−α)` and can be at most `√6·α`.

**Experiments** (`docs/experiments/e2_stress.py`, `e2_paraboloid.py`, `e2_lev_subspaces.py`;
`c = L·max|μ̂|/D`, `L = log₂(1/α)`, `D` = full deficiency including trivial solutions):

| family | n | \|A\| | L | max\|μ̂\| | c |
|---|---|---|---|---|---|
| Lev k=1…5 | 3, 6, 9, 12, 15 | 9 … 59049 | 1.6 … 7.9 | exactly α | 0.79, 0.40, 0.18, 0.079, **0.033** |
| random greedy caps | 9 … 16 | 478 … 29703 | 5.4 … 10.5 | ≈ random-noise level | 1.02, 0.79, 0.67, 0.59–0.66, 0.47, 0.40, 0.34, 0.29 |
| hill-climbed (swap) | 9, 10 | 310 … 3745 | 3 … 6 | | 1.0 … 2.9 |
| random → 3AP-killed | 9, 10 | 452 … 1020 | 4.9 … 6.4 | | 1.0 … 3.5 |
| quadric levels → killed | 9 | 378 … 742 | 4.7 … 5.7 | | 1.6 … 2.9 |
| unions of cosets → killed | 9 | 188 … 292 | 6.1 … 6.7 | | 2.1 … 5.4 |
| random sections of product caps | 10 | 432 … 880 | 6.1 … 7.1 | | 2.4 … 5.2 |
| product `B³` (`B` = 20-cap in `𝔽₃⁴`) | 12 | 8000 | 6.05 | 0.35 (same as `B`) | 2.14 (base 0.89) |

Pure quadric level sets and vector "shells" have `D ≈ 0` (they are 3AP-random), so they do not
test E″. Products cannot be counterexamples: the coefficients of `B^k` are those of `B`, while
`L` scales by `k` and `D` grows at most `k`-fold. Lifting `A ↦ A × 𝔽₃^m` preserves `α`, `D` and
the coefficients, so a hypothesis like "`n ≥ L^K`" cannot rescue E″. The random greedy caps
behave like Lev's sets: their largest coefficient sits at the noise level `≈ √(n/|A|)`, while
`|A| ≈ 3^{n/2}·poly(n)`, so `c` decays as `n` grows.

**What survives: rate per codimension (E‴).** Lev's sets do have increments, but only on
subspaces of codimension comparable to `L`. The exhaustive search for `k = 2` (`α = 1/9`) gives:

| codim r | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| best density / α | 1.11 | 1.44 | 2.33 | 4.00 |

On paper, a maximal isotropic subspace of `ℓ∘N` gives a factor-3 increment at codimension `≈ k+2 ≈ 0.63L`.
The candidate replacement step is

> **E‴.** If `A` has deficiency `D`, then some affine subspace of codimension `r ≤ C·L^b` has
> `log(α_W/α) ≥ c·r·D/L`.

E‴ holds on every family above: Lev's sets, products (fix a factor's coordinates), and greedy
caps (there `n ≈ 1.3L`, so a point already qualifies). In `𝔽₃ⁿ`, E‴ would give `n ≲ L²`. That
is weaker than the polynomial method (`n ≲ L`), so it contradicts nothing, but it is far beyond
any Fourier/density-increment result we know of: Bateman–Katz's "strong increments" have rate
`d/n` per codimension `d`, not `d/L`. **E‴ is open**, and so is the honest integer analogue.

**Integer side.** Lev's cap sets and the integer sphere states of "Idea 10" are the same kind of
object: 3AP-free sets cut out by a quadric, whose spectrum is spread thin. In both, a
one-frequency step only gains at the Meshulam/Roth rate, and real increments need a structure of
size `~L`: an isotropic subspace in `𝔽₃ⁿ`, a narrowing in `ℤ`. So an integer step with `a < 4`
must be "quadric-aware", i.e. it must find and exploit such isotropic or narrowed structure
rather than single large coefficients.

### Angles tried this round
1. E″ at large `L` on structured families: **refuted** (Lev; Lean `no_hyperplane_step`).
2. Dimension hypothesis `n ≥ L^K`: useless, because lifting preserves every statistic.
3. Weaker codimension-1 rates `α^θ`, `θ < 1`: refuted by the same sets (bias `≤ √6·α`).
4. Codimension-1 at rate `α`: true for every `A` (Lean `exists_increment_of_count`). This is
   sharp up to the constant.
5. E′ (Chang energy at level `c/L`): for Lev with `k ≥ 2`, every coefficient is `α < 1/(2L)`,
   so the spectrum at that level is empty. This is a rigorous version of last round's numerical
   E′ failure.
6. Products and tensor powers: provably no worse than the factor (ratio non-decreasing).
7. Random sections of product caps: single-block coefficients survive (`max ≈ 0.37–0.5`), so
   these are far from counterexamples.
8. Adversarial hill-climbing and 3AP-killing from random, quadric or subspace-union starts:
   `c ≥ 0.93` at `n ≤ 10`. These are weaker than greedy caps, which are weaker than Lev's sets.
9. E‴ (aggregate rate `r/L`, codimension `≤ L^b`): consistent with every family. This is the
   new target.
10. Integer analogue: sphere states are the `ℤ`-version of Lev's sets, so any integer step must
    handle "quadric" sets via narrowing or isotropic structure.
11. `KmStepSupply` bookkeeping: an E‴-type step with `b < 3` (relative to the rank count used
    in `km_card_lt_exp_pow_of_supply`) would plug in directly. No such step is proved.

## E‴: rate per codimension (2026-11-30, second round)

**Target.** E‴: a set with 3AP deficiency `D` has an affine subspace of codimension
`r ≤ C·L^b` with `log(α_W/α) ≥ c·r·D/L`, where `L = log₂(1/α)`.

### Search for the best codimension-r increments
`docs/experiments/e3_codim_search.py` runs a beam search over affine subspaces. Each step adds
the (functional, level) pair that keeps the most points; all functionals are scored at once by
one FFT, and functionals in the span of the earlier ones are masked out. The results are lower
bounds on the true optimum. On Lev `k = 2` the search matches the exhaustive search for every
`r ≤ 4`. The table gives best density / α.

| set | L | r=1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| Lev k=3 (n=9) | 4.75 | 1.04 | 1.15 | 1.48 | 2.33 | 4.00 | 7.0 | 12 | 18 |
| Lev k=4 (n=12) | 6.34 | 1.01 | 1.05 | 1.16 | 1.49 | 2.22 | 3.78 | 6.33 | 11 |
| Lev k=5 (n=15) | 7.92 | 1.004 | 1.016 | 1.05 | 1.17 | 1.40 | 1.85 | 2.74 | 4.33 |
| greedy cap n=10 | 6.05 | 1.18 | 1.49 | 2.12 | 3.28 | 5.73 | 10.6 | 19.7 | 29.5 |
| greedy cap n=12 | 7.52 | 1.12 | 1.33 | 1.70 | 2.36 | 3.70 | 6.57 | 12.1 | 22.7 |
| greedy cap n=14 | 9.01 | 1.07 | 1.20 | 1.43 | 1.88 | 2.69 | 4.23 | 7.29 | 14.1 |
| greedy cap n=16 | 10.5 | 1.04 | 1.12 | 1.25 | 1.49 | 1.93 | 2.77 | 4.71 | — (time limit) |

**Shape of the r-dependence.** The gain is not linear in `r` at first. For `r` below about
`log₃(1/α)`, the gain minus 1 grows like `3^r·α` (exponential in `r`), up to the flat-spectrum
ceiling below. After that, the log-gain grows linearly: each extra codimension multiplies the
density by about 1.6–1.9. A power-law fit `log gain ~ r^e` over `r = 1..8` gives `e ≈ 2.2, 2.7,
3.0` for Lev `k = 3, 4, 5` and `e ≈ 1.5, 1.6, 1.8` for greedy caps `n = 10, 12, 14`. That growth
of `e` with size is the signature of the exponential regime, not a true power law.

**The E‴ statistic.** Let `r_e` be the codimension needed to gain a factor `e` (by
interpolation). Then `r_e / L ≈ 0.9` for Lev `k = 3, 4, 5` and `≈ 0.6` for greedy caps
`n = 10…16`, and this ratio stays flat as `L` grows. So E‴ holds on these sets with `b = 1` and
`c ≈ 1.1–1.7` (natural-log gains).

**E‴ cannot be improved (rigorous, paper).** If every non-trivial coefficient has `|μ̂| ≤ α`,
as in Lev's sets, then every coset of codimension `r` has density at most `α(1 + (3^r − 1)α)`
(standard: expand the coset indicator in the `3^r` characters vanishing on it). So a gain of a
constant factor needs `r ≥ log₃(1/α) − O(1) ≈ 0.63·L`. The rate `1/L` per codimension in E‴ is
best possible, and `b ≥ 1` is forced. (Lean has the `r = 1` case, `NormGraph.exists_flat_cap`.)

### E‴ for graphs of anisotropic quadratic maps (proved)
* `Isotropic.ternary_zero` (Lean, by `decide`): every ternary quadratic form over `𝔽₃` has a
  non-trivial zero (Chevalley–Warning in its smallest case).
* `Isotropic.exists_totallySingular` (Lean): a quadratic form on `𝔽₃^m` vanishes on a subspace
  of dimension `(m − 1)/2`. This is the classical Witt-index lower bound, proved by greedy
  extension.
* `NormGraph.graph_increment` (Lean): if `β ∘ N` is a quadratic form for some `β ≠ 0`, the graph
  of `N` has **3× its density** on a subspace of codimension `m − (m−1)/2 + 1`.
* `NormGraph.lev_increment` (Lean): Lev's cap sets have both properties at once. No hyperplane
  carries bias above `√6·α`, yet some subspace of codimension `k + 2` carries density `3α`. So
  the log-gain per codimension is `log 3/(k+2) ≍ 1/L`. That is E‴ with `b = 1`, and by the
  ceiling above the rate cannot be beaten.
* For a general anisotropic quadratic map `𝔽₃^m → 𝔽₃^k`, Chevalley–Warning gives `m ≤ 2k`
  (`k` quadrics in more than `2k` variables have a common non-trivial zero). So the same
  theorem gives E‴ with `b = 1` for every such graph. (Round 3: now in Lean, see below.)

### Angles (proof attempts for quadratic graphs, and beyond)
1. One form, Witt index: done (Lean). Factor 3 at codimension `≤ k + 2`.
2. Iterating: the restriction of an anisotropic quadratic graph to `U × ker β` is again an
   anisotropic quadratic graph (`N|_U : U → ker β`), so the step repeats at every scale.
3. Several forms at once (paper sketch, not checked in Lean): `t` forms have a common totally singular subspace of
   dimension `≈ (m − 2t)/(t + 1)` (greedy plus Chevalley–Warning for `t` quadrics). That gives
   factor `3^t` at codimension `≈ m·t/(t+1) + t`. Small codimensions gain more than with one
   form, matching the super-linear start in the table.
4. The flat-spectrum ceiling `α(1 + (3^r−1)α)`: shows `b ≥ 1` and that the rate `1/L` is
   optimal.
5. Fourier view of the increment: on an `r`-dimensional annihilator `Γ`, the gain is the
   coherent sum `Σ_{γ∈Γ} μ̂(γ) ω^{γ·x}`. Lev's isotropic subspaces are exactly the `Γ` on which
   `3^r` coefficients of size `α` line up in phase. For general sets E‴ asks for such a
   phase-aligned subspace of the large spectrum. That is a "structured large spectrum"
   statement in the spirit of Bateman–Katz, and is open.
6. Energy increment over subspaces (`Σ_{γ∈Γ}|μ̂|²` large): this gives `L²` gains only up to
   the logarithmic barrier recorded in "Lead 2" above, so it does not reach `r/L`.
7. Greedy caps: E‴ holds empirically with `r_e/L ≈ 0.6`, and their large spectrum is
   noise-level. So E‴, if true, cannot be proved from a few large coefficients; it has to use
   phase alignment.
8. Products, lifts and sections: E‴ is preserved by products (fix one factor's coordinates) and
   by lifts.
9. Polynomial method (slice rank): in `𝔽₃ⁿ` it gives `n ≲ L` directly, which is stronger than
   anything E‴ would give there. It does not produce subspace increments, so it is not a route
   to E‴.
10. Integer analogue: see below. Sphere states are anisotropic over `ℝ` (positive definite), so
    there are no isotropic subspaces; narrowing (restricting to a small cap of the sphere) plays
    their role.

### What E‴ would give (if it held for all sets)
* **In `𝔽₃ⁿ`:** each step gains a factor `e` in density on about `L/c` new codimensions, and
  about `L` steps reach density 1. So `n ≲ L²/c`, i.e. density `≤ exp(−c·(log|V|)^{1/2})`.
  That is weaker than the polynomial method, so there is no contradiction.
* **Integers, via `km_card_lt_exp_pow_of_supply`:** the rank spent per constant-factor gain
  would be `M ≍ u` (`u = ℓ + 1 ≈ log₂(1/α)`), i.e. `a = 1`. The theorem then gives
  `|G| < exp(C·u³ log u)`, which is **exponent 1/3** (with a `log log` factor). For comparison:
  Raghavan's 1/6 is the best known exponent; Behrend's construction shows nothing beyond 1/2 is
  possible; and the sphere barrier ("Idea 10") caps local steps at `1/(2 + log_u M) = 1/3` for
  `M ~ u`. So E‴ is exactly as strong as that barrier allows.

### Sketch of the Bohr-set analogue (E‴_ℤ)
Let `B = Bohr(Γ, ρ)` be regular of rank `d`, and let `A ⊂ B` have relative density `α` and
relative 3AP deficiency `D`. One **unit** of structure is either a new frequency added to `Γ`,
or an `e`-fold narrowing of the radius in one direction. E‴_ℤ: there is a Bohr set `B'`
obtained from `B` by `r ≤ C·L^b` units, with radius loss at most `(c/(dL))^{O(1)}` per unit,
and a translate of `B'` on which `A` has relative density `≥ α·exp(c·r·D/L)`.
* Sphere states: no new frequencies help (the spectrum is spread), but narrowing to a cap of
  angular radius `θ` makes the sphere look like a slab and gains about `log(1/θ)` units. The
  barrier accounting then applies unit by unit.
* Plugged into `KmStepSupply` with rank-or-narrowing units counted in `M`, E‴_ℤ is a step with
  `a = 1`.
* The open core: a Croot–Sisask / almost-periodicity statement that finds a *phase-aligned*
  structure of `~L` units instead of `~L⁴` (today's `M ≈ u⁴`).

## E‴, third round: the whole quadratic family and the ceiling in Lean; phase alignment (2026-11-30)

### (A) Chevalley–Warning connected; E‴ for every anisotropic quadratic graph (Lean)

* `Isotropic.exists_common_zero` (`CapSet/ChevalleyQuad.lean`): `t` quadratic forms on a
  `𝔽₃`-space of dimension `> 2t` have a common non-zero zero. Proof: write each form in a basis
  as the degree-2 polynomial `∑ᵢⱼ 2·polar(bᵢ,bⱼ) XᵢXⱼ` (over `𝔽₃`, `Q(v) = 2·polar(v,v)`) and
  apply Mathlib's Chevalley–Warning (`char_dvd_card_solutions_of_fintype_sum_lt`): `3` divides
  the number of common zeros, and `0` is one of them.
* `NormGraph.finrank_le_two_mul`: if every `β ∘ N` is a quadratic form and `N` has no non-trivial
  zero, then `dim W ≤ 2·dim Y`.
* `NormGraph.quadGraph_increment`: for every such `N` with `Y ≠ 0`, the graph (a cap set of
  density `α = 3^{-dim Y}` by `graph_threeAPFree`) has density exactly `3α` on a subspace of
  codimension `≤ dim Y + 2 = log₃(1/α) + 2`. That is E‴ with `b = 1` for the whole family, not
  just Lev's sets.
* Several forms (`CapSet/MultiForm.lean`): `Isotropic.exists_common_totallySingular` (greedy
  extension inside the joint orthogonal of `t` polar forms, each step by `exists_common_zero`):
  `t` forms on `𝔽₃^m` share a totally singular subspace of every dimension `d` with
  `2t + (t+1)(d−1) < m`. `NormGraph.quadGraph_increment_multi`: for `t ≤ dim Y`, density exactly
  `3^t·α` on a subspace of codimension `m − d + t`. For `m = 2k` this is log-gain `t·log 3` at
  codimension about `2t(k+1)/(t+1) + t`, i.e. a rate per codimension up to `(t+1)/2` times the
  `t = 1` rate `log 3/(k+2)` (same order `1/L`, better constant).

### (B) The multi-direction ceiling (Lean)

* `Meshulam.coset_sq_bound` (`CapSet/CosetBound.lean`): if `F : V → T` is linear and every
  non-zero functional `g` on `T` has `∑ⱼ (3a_j(g∘F) − |A|)² ≤ 6E` (i.e. `|Â(g∘F)|² ≤ E`), then
  every fibre satisfies `(|T|·|A ∩ F⁻¹c| − |A|)² ≤ |T|(|T|−1)·E`. This is Parseval on `V/ker F`
  written with integer fibre counts; no characters needed.
* `NormGraph.graph_sum_sq`: the flat graphs satisfy the summed bound with `E = |A|`
  (`graph_fiber_sq` is now a corollary).
* `NormGraph.lev_coset_bound`: for Lev's sets (`|V| = 27^k`, `|A| = 9^k`) and every surjective
  `F` onto `T`, `|T| = 3^r`: `(3^r|A∩C| − |A|)² ≤ 3^r(3^r − 1)|A|` on every coset `C`. In density
  terms, `α_C ≤ α(1 + 3^r·α)`. (The paper bound from the triangle inequality was
  `α(1 + (3^r − 1)α)`; the Lean version is the `L²` form `α(1 + √(3^r(3^r−1))·α)`, which is
  slightly weaker.) Consequence: a factor-3 increment needs `3^r ≥ 2·3^k`, i.e.
  `r ≥ k + 1`; `lev_increment` achieves `r = k + 2`. So for Lev's sets the optimal codimension for
  a factor 3 is `k + 1` or `k + 2`, both now pinned in Lean. (Search, `k = 3`: best found at
  `r = 4` is `2.33×`, at `r = 5` it is `4×`.)

### (C) General E‴: experiments

`docs/experiments/e4_phase_u3.py`. Each row decomposes the gain of a greedily built best coset
of codimension `r` into its `3^r − 1` character contributions `Re(μ̂(γ)·ω^{level})` (they add
up to `gain − 1` exactly).

| set | r | gain−1 | aligned (`Re>0`) | coherence `Σ contrib / Σ|μ̂|` | share from `|μ̂| < max/2` |
|---|---|---|---|---|---|
| Lev k=3 | 1 / 3 / 5 / 6 | 0.04 / 0.48 / 3.0 / 6.0 | 1.00 / 1.00 / 0.87 / 0.79 | 0.50 / 0.50 / 0.35 / 0.23 | 0 (flat) |
| greedy n=10 | 1 / 3 / 5 / 6 | 0.16 / 1.09 / 4.5 / 9.0 | 1.00 / 1.00 / 0.79 / 0.73 | 0.96 / 0.91 / 0.52 / 0.38 | 0 / 0.85 / 0.78 / 0.82 |
| greedy n=12 | 1 / 3 / 5 / 6 | 0.12 / 0.67 / 2.7 / 5.9 | 1.00 / 1.00 / 0.83 / 0.74 | 0.95 / 0.89 / 0.59 / 0.46 | 0 / 0.49 / 0.70 / 0.82 |

Findings.
1. **Phase alignment is real and is where the gain comes from.** In greedy caps, from `r = 3` on,
   50–85% of the gain comes from coefficients below half the maximum. They add coherently: all
   contributions are positive up to `r = 3`, and coherence stays at 0.4–0.6 at `r = 6`. A random
   choice of phases would give coherence `≈ 0`. So the increment at codimension `r` is
   collective, not driven by one large coefficient. This is the mechanism E‴ needs, and why E″
   (one large coefficient) fails.
2. In Lev's sets every contribution has `|μ̂| = α`. Coherence is exactly `1/2` up to `r = 3`,
   then decays. This
   is the algebraic version of the same phenomenon.
3. **Noise and subsampling** (Lev `k = 2, 3`, `r_e` = codimension for an `e`-fold gain):

   | set | L | r_e/L |
   |---|---|---|
   | Lev k=2 / k=3 | 3.17 / 4.75 | 1.04 / 0.90 |
   | Lev ∪ random (2×, not a cap set) | 2.27 / 3.77 | 1.27 / 1.03 |
   | Lev, 50% subsample | 3.78 / 5.72 | 0.64 / 0.55 |
   | Lev, 25% subsample | 4.75 / 6.80 | 0.35 / 0.34 |

   Subsampling makes E‴ easier, not harder: the rate improves because random sparsification adds
   large random coefficients. Lev's sets remain the hardest examples we have found.
4. **U³ test (inconclusive at these sizes).** `‖1_A/α − 1‖_{U³}` for Lev `k = 2, 3` and greedy
   caps (`n = 7, 8`) is within 1–2% of a random set of the same size (e.g. 1.717 vs 1.706 for
   Lev `k = 3`). At these sizes the norm of a sparse set is dominated by its diagonal terms. So
   these sizes cannot detect the quadratic structure that Lev's sets certainly have (their
   indicator is an average of `|Y|` quadratic phases).

### (C) General E‴: angles (status)

1. *Phase alignment / coherent `Γ`* (above): measured; it is the mechanism. Open: a lemma
   producing an `r`-dimensional `Γ` with `Σ_{γ∈Γ} Re(μ̂(γ)ω^{ℓ(γ)}) ≥ c·r·D/L` from the
   deficiency alone.
2. *Flat-spectrum ceiling* (now in Lean): any proof must use about `3^r` coefficients coherently
   at codimension `r`. No single-coefficient argument can work (E″ is false).
3. *U³ inverse / quadratic phases.* Inverse `U³` theorems in `𝔽_pⁿ` (Green–Tao; Samorodnitsky
   for `p = 2`) give correlation with a quadratic phase. But turning a quadratic phase of rank
   `ρ` into a subspace costs codimension `≈ ρ/2` (Witt index: `exists_totallySingular`). For Lev,
   `ρ ≈ 2L`, so this is affordable. For a general quadratic phase on `𝔽₃ⁿ`, `ρ ≈ n` is not. The
   missing ingredient is **rank control**: the correlating quadratic phase has rank `≲ L`. Our
   Lean results cover exactly the case where the rank is controlled by construction.
4. *Energy increment over quadratic factors* (arithmetic regularity, Green–Tao): energy grows by
   `poly(α)` per step, but the factor complexity grows too fast to keep the total codimension
   `≲ L`. Same rank-control obstruction.
5. *Bogolyubov–Ruzsa in 2A−2A (Sanders: codim `O(L⁴)`):* produces a subspace inside `2A − 2A`,
   not a dense coset of `A`. Via Kelley–Meka-style almost-periodicity this gives a constant
   log-gain at codimension `poly(L)`. E‴ asks for `b = 1`: codimension `≍ L` for constant
   log-gain. The current best `b` in the Kelley–Meka/Bloom–Sisask line is a fixed power `> 1`.
6. *Spectral-sum dichotomy:* either `Σ_{Spec}|μ̂|` over a low-dimensional piece of the large
   spectrum is large (then the ceiling becomes a floor if the phases align), or the spectrum is
   spread out (then the deficiency should force a quadric-like structure as in Lev). Chang's
   lemma bounds the dimension of the large spectrum, but not its coherence. Open.
7. *Sifting with codimension counting* (Route B above): blocked by the threshold-set obstruction.
   That obstruction concerns one-sided sifting, not E‴.
8. *Polynomial method (Ellenberg–Gijswijt, after Croot–Lev–Pach).* For 3AP-free `A ⊂ 𝔽₃ⁿ` it
   gives `n ≤ 8.2·L` (L in bits). **Caveat for the `𝔽₃ⁿ` model:** for cap sets, any codimension
   `r ≤ n` is already `O(L)`, and a single point is a coset with log-gain `L`. So "E‴ with
   `b = 1`" is automatic for genuine cap sets in `𝔽₃ⁿ`. The content of our `𝔽₃ⁿ` experiments is
   the constant (measured `r_e/L ≈ 0.6–1.0` against the trivial `n/L ≈ 1.3–1.9`) and the
   mechanism. The meaningful `𝔽₃ⁿ` test of E‴ is for sets with deficiency `D` but **not**
   3AP-free (so `n` is unconstrained), or with `r ≤ εL`. The integer analogue is unaffected:
   there the rank budget is `log N`, which can be `≫ L` (Behrend).
9. *Bateman–Katz strong increments:* rate `d/n` per codimension `d`. That matches E‴ only when
   `n ≍ L`, which is the trivial regime of item 8.
10. *Multi-form greedy* (proved above for quadratic graphs): `t` directions at once give a better
    constant, `(t+1)/2`. For general sets this suggests looking for `t` "quadric-like" directions
    simultaneously rather than one at a time.
11. *Product and lifting:* `A × 𝔽₃^m` keeps `α` and `D` and lifts every increment with the same
    codimension. So deficient non-cap test sets with large `n` can be built from Lev-type pieces.
    This is the planned next experiment (item 8).

**Status.** E‴ is proved (in Lean) for the whole family of anisotropic quadratic graphs, with the
optimal order of codimension, also pinned in Lean by the ceiling. General E‴ remains **open**.
The integer exponent remains **1/6** (Raghavan); nothing here improves it.

## E‴, fourth round: tests with `n ≫ L`, and a rank-controlled inverse step for quadratic graphs (2026-11-30)

### (1) Experiments where codimension is not free

For cap sets the polynomial method gives `n ≤ 8.2·L`, so codimension is free (third round, angle
8). Here the sets are 3AP-*deficient* but not 3AP-free, and `n` grows while `L` stays fixed.
Scripts: `docs/experiments/e5_deficient.py` and `e6_deficient_graphs.py`. `r_e` is the
codimension for an `e`-fold gain. It comes from a beam search, so it is an upper bound. The
E‴ rate predicts `r_e ≲ L/D`.

| family | n | L | D | r_e | r_e·D/L | n/L |
|---|---|---|---|---|---|---|
| Lev k=2 × 𝔽₃^pad, random linear twist (pad 0/4/8) | 6/10/14 | 3.17 | 0.889 | 3.28 | 0.92 | 1.9/3.2/4.4 |
| Lev k=2 × random(1/3) in 𝔽₃^pad (pad 4/8) | 10/14 | 5.19/4.77 | 0.88 | 2.02/3.28 | 0.34/0.61 | 1.9/2.9 |
| graph of `N(x) + q(z)·e`, `β₀(e)=0` (m = 4/6/8) | 10/12/14 | 3.17 | 0.30/0.25/0.21 | **3.76** (all m) | 0.35/0.29/0.25 | 3.2–4.4 |
| same + 25% random noise | 10/12/14 | 2.88 | 0.15/0.13/0.11 | 4.08/4.65/5.68 | ≈0.2 | 3.5–4.9 |
| union of two twisted Lev lifts | 10/12 | 2.25 | 0.18 | 4.3 | 0.35 | 4.4/5.3 |
| graph of `N(x) + q(z)` (q random into all of Y) | 10/12/14 | 3.17 | 0.05/0.02/≈0 | 4.95/5.83/6.95 | ≈0 | 3.2–4.4 |

Findings.
* In every deficient family, `r_e·D/L` stays between 0.2 and 0.92 as `n/L` grows to 5.3. In the
  deficient quadratic graphs, the 3× increment is at codimension exactly 4 for every `m`, as the
  theorem below predicts: `β₀ ∘ M` has rank 4 whatever `m` is (ranks printed by the script). With
  noise, `r_e` grows slowly while `D` drops, so `r_e·D/L` stays about constant (≈0.2).
* The control family `N(x) + q(z)` is **not** deficient (`D → 0`), because the norm map hits every
  non-zero value. Its `r_e` grows with `n`. This is consistent with E‴, which promises nothing
  when `D ≈ 0`, and it shows that deficiency is what keeps the codimension bounded.

### (2) Rank-controlled quadratic inverse step: what is now proved (Lean)

* `Isotropic.exists_totallySingular_of_bias` (`CapSet/BiasIsotropic.lean`). For every quadratic
  form `Q` on a finite `𝔽₃`-space there is a totally singular `U` with
  `|3·#{Q = 0} − |W|| ≤ 18·|U|`. So a zero count biased by `ε|W|` forces a subspace of codimension
  `≤ log₃(18/ε)` on which `Q` vanishes. This is rank control from bias, the content of the classical
  Gauss-sum bound `|3z − |W|| ≤ 2|W|·3^{−rank/2}` (e.g. Lidl–Niederreiter, Ch. 6). Our proof is
  elementary and uses no characters: split off an isotropic vector `v`; on `S ∖ ker polar(v,·)`
  each line `x + 𝔽₃v` has exactly one zero; on the rest `Q` is constant along `v`. So the bias
  triples while the totally singular subspace gains a dimension (`bias_step`).
* `NormGraph.deficientGraph_increment` (`CapSet/DeficientGraph.lean`): **E‴ for every 3AP-deficient
  quadratic graph, in any dimension.**
  - Setting: `N : W → Y` is quadratic and `Z = #{N = 0}`. The graph has `|W|·Z` 3APs, so its
    deficiency is `D = 1 − |Y|Z/|W|`.
  - Statement: if `|Y|Z < |W|`, there is a subspace `S` with density exactly `3α` and
    `D·|V| ≤ 27(|Y|−1)·|S|`, i.e. codimension `≤ log₃(1/α) + log₃(1/D) + 3`.
  - Proof: by orthogonality, `Σ_{β≠0}(3z_β − |W|) = 2(|Y|Z − |W|)` (`sum_three_mul_zeros`), so
    some `β∘N` is biased. The bias lemma gives a large totally singular `U`, and
    `graph_increment_multi` turns `U × ker β` into the increment.
  - Codimension versus `n`: it does **not** depend on `dim W`. That is exactly the `n ≫ L` regime
    where the polynomial method gives nothing. The log-gain `log 3` at codimension
    `≈ L + log(1/D)` meets the E‴ rate `c·r·D/L` (because `D·log(1/D) ≤ 1`).
  - Scope: this covers quadratic graphs only, not general sets.
* `Isotropic.levelSet_increment` and `biasedQuadric_increment` (`CapSet/LevelSetIncrement.lean`):
  the "combine" half for **general sets**. If `A` has relative density `δ` on a level set
  `{Q = t}`, then `A` has density `≥ δ` on an affine subspace inside `{Q = t}` of codimension
  `≤ codim U + 1`, where `U` is any totally singular subspace. With the bias lemma, the
  codimension is `≤ log₃(54/ε)` when `Q`'s zero count is biased by `ε|W|`. Proof: on each coset
  `x₀ + U`, `Q` is affine, so `{Q = t}` splits into affine pieces; then a mediant argument.

So the general inverse step reduces to: **a 3AP-deficient set has relative density `≥ (1+η)α`
on a level set of a quadratic form whose zero count is biased by `ε ≥ exp(−O(L))`, with
`η ≳ D/L`.** That statement is open.

### (2) Angles on the open half (status)

1. *Quadratic graphs* (proved above): there the inverse step is automatic, because the set lies
   inside a level set of every `β(y) − Q_β(x)`, and orthogonality forces one of them to be biased.
2. *Dual quadratic phases:* deficiency is a Fourier (`U²`) statement:
   `Σ_{ξ≠0} Re μ̂(ξ)³ = −D`. In Lev's sets, and in the third-round phase data, the gain comes from
   coefficients whose **phases** are aligned along a subspace `Γ`. Conjecture: `ξ ↦ arg μ̂(ξ)` is
   close to a quadratic function on some `Γ` of dimension `≲ L`. The Fourier transform of a
   quadratic phase is a quadratic phase (Gauss sums), so that would give correlation with a quadric
   level set of rank `≲ L`. This is an inverse theorem on the **dual** side, not for `1_A`. Open.
3. *U³ of `1_A`*: wrong object. 3AP counts are controlled by `U²`, and at our sizes `U³` of `1_A`
   is indistinguishable from random even for Lev (third round). Inverse `U³` theorems
   (Green–Tao; Samorodnitsky for `p = 2`) also give no rank bound in terms of `L`.
4. *Bias lemma as the rank-control tool* (proved): whatever produces the quadric only has to
   produce a **biased** one. Bias `ε` costs codimension `log₃(1/ε)`, so `ε = exp(−O(L))` is
   affordable. This is much weaker than asking for rank `≲ L` directly.
5. *Energy increment:* the best coset of `Γ^⊥` has relative density `≥ 1 + Σ_{γ∈Γ∖0}|μ̂(γ)|²`
   (Parseval plus `max ≥ mean of squares / mean`). For Lev this needs `dim Γ ≈ 2k`, so it is
   `O(L)` but twice the optimum. In general it needs an `O(L)`-dimensional `Γ` capturing `L²`-mass
   `≥ 1`. That is additive structure of the spectrum, and Chang's lemma only gives `dim ≲ L/δ²`.
   On paper only, not formalized this round.
6. *Chang / Bloom–Sisask spectral bounds:* useless for flat spectra (`δ = α`). Rank control has to
   use the phases, not just the magnitudes (angle 2).
7. *Kelley–Meka / Bloom–Sisask almost-periodicity:* this is the known general step. It gives a
   constant gain at codimension `poly(L)` (`b > 1`). It is the benchmark any inverse step must beat.
8. *Arithmetic regularity over quadratic factors* (Green–Tao): complexity grows too fast; no
   `poly(L)` rank.
9. *Several biased directions at once:* if `t` of the `β_i ∘ N` are biased, then
   `graph_increment_multi` with a common totally singular subspace gives gain `3^t`. Extending
   the bias lemma to a joint version (`t` forms, common `U`) is the natural next Lean step.
10. *Weaker target, `a < 4` in `km_card_lt_exp_pow_of_supply`:* that needs an integer step with rank
    increment `M ≲ u^{a}` and `a < 4`. Nothing here is an integer statement, so **no improvement**
    to the integer exponent (still 1/6) follows. The `𝔽₃ⁿ` results only show what shape such a
    step could take.
11. *Random restriction / noise robustness:* the noisy deficient graphs keep `r_e·D/L ≈ 0.2`. A
    robust version of `deficientGraph_increment` (`A` = graph plus noise, or a dense subset of a
    graph) follows from `levelSet_increment` whenever `A` keeps relative density `≳ α` on the
    graph's level set. Only the exact graph case is formalized.

### (3) Integer / Bohr analogue of the quadratic-graph increment (sketch only, not started in Lean)

* Behrend-type sphere states `{x : Σ dᵢ² = R}` (digits `dᵢ`) are cut out by a **definite**
  quadratic form. Over `ℝ` a definite form has Witt index 0. So the `𝔽₃` mechanism (a large
  subspace on which the form vanishes) has **no direct analogue**, and fixing digits is the only
  cheap restriction. That is the sphere-state barrier already recorded above.
* The analogue that does transfer is the level-set mechanism. A quadratic phase `θx²` is nearly
  linear on a progression `x₀ + d·[ℓ]` once `‖θd²‖ ≲ 1/ℓ²` (Weyl / van der Corput). Such `d` exist
  with `d ≤ N^{o(1)}` only at a polynomial loss in `ℓ`. Quadratic Bohr sets (Green–Tao) are the
  standard framework. The bias lemma would become: a biased quadratic phase on a Bohr set has a
  large "isotropic" sub-Bohr set. The rank-versus-radius bookkeeping is exactly where the
  integer losses appear, and we have no estimate yet.
* Status: no integer statement is proved here, and the integer exponent stays **1/6** (Raghavan).

## E‴, fifth round: Fourier-phase tests, the open half against baselines, joint bias in Lean (2026-11-30)

Script: `docs/experiments/e7_phase_quadric.py` (modes `phase`, `quadric`, `coset`). Families:
greedy caps (`n = 8, 9, 10`), Lev's `k = 2` cap lifted to `n = 6, 8, 10` with a random linear
twist, a deficient quadratic-map graph (`m = 4`, `n = 10`), the same graph with 25% of its points
replaced by random points, and random sets of the same sizes as baselines.

### (1a) Are the large Fourier phases quadratic on a subspace? Not detectably, except for planted structure

* **Linear subspaces spanned by top coefficients (`phase` mode, `r = 3, 4`).** The best
  quadratic fit is never above the shuffled-phase baseline (e.g. Lev `r = 4`: 0.35 vs 0.42;
  greedy `n = 8`: 0.44 vs 0.47; deficient graph: 0.42 vs 0.48). The conjecture in its naive
  "phases quadratic on a linear subspace" form is **not supported**. This is expected for Lev:
  its coefficients are Gauss sums, quadratic in `ξ` only on an affine slice `{(ξ, β)}` with `β`
  fixed, and a linear span of top coefficients mixes slices.
* **Affine cosets `γ₀ + span(γᵢ - γ₀)` through top coefficients (`coset` mode, dim 3, 2000
  trials, score = best `|Σ μ̂ ω^{-q}| / Σ |μ̂|` over all quadratic `q`).**

  | family | D | best fit | shuffled phases |
  |---|---|---|---|
  | greedy cap n=8 / 9 / 10 | 0.90 / 0.91 / 0.92 | 0.88 / 0.84 / 0.90 | 0.89 / 0.93 / 0.88 |
  | Lev lift n=6 / 8 / 10 | 0.89 | 1.00 / 1.00 / 1.00 | 0.90 / 0.94 / 0.82 |
  | deficient graph / + 25% noise | 0.22 / 0.11 | 1.00 / 1.00 | 0.95 / 0.96 |
  | random sets (same sizes) | ≈ 0 | 0.92 – 0.98 | 0.86 – 0.97 |

  With 27 points and `3⁹` candidate polynomials the score overfits (random sets reach 0.92–0.98),
  so only an exact 1.00 is a signal. Planted quadratic structure (Lev, graphs, and the noisy
  graph) is found exactly. **Greedy caps, the only unplanted deficient sets here, show nothing
  beyond the random baseline.**

### (1b) The open half: does deficiency force `(1+η)α` on a level set of a biased quadric?

`quadric` mode: local search over `Q + λ` with bias `ε(Q) ≥ 3^{-(L+2)}` (rounded) and level set
of size `≥ 3ⁿ/27`; reports the best relative gain `η` on a level set, against `D/L`.

| family | D/L | best η | random set, same size: best η |
|---|---|---|---|
| greedy cap n=8 | 0.193 | 0.430 | 0.372 |
| greedy cap n=9 | 0.171 | 0.265 | 0.234 |
| greedy cap n=10 | 0.152 | 0.185 | 0.202 |
| Lev lift n=6 / 8 / 10 | 0.280 | 0.640 / 0.215 / 0.058 | 0.625 / 0.238 / 0.050 |
| deficient graph n=10 | 0.070 | 0.070 | 0.067 |
| graph + 25% noise | 0.039 | 0.050 | 0.054 |

Reading, plainly:

* The greedy caps beat `D/L`, but random sets with no deficiency reach the same `η` (0.372 vs
  0.430; 0.234 vs 0.265; at `n = 10` the random set is higher, 0.202 vs 0.185). Every family is
  within the search's overfitting floor, so **this is not evidence for the open half**.
* The search is too weak to be evidence against it either: on Lev's lifts the true answer is
  `η = 2` (a factor-3 increment on a quadric level set, `lev_increment`), but the local search
  finds only 0.215 at `n = 8` and 0.058 at `n = 10`.
* Verdict: **the open half survives the numerics, but untested**: nothing contradicts it and
  nothing beyond baseline supports it for unplanted sets. A useful test needs larger `n` with a
  search that can recover planted structure (e.g. seeded by the affine slices that the coset test
  detects), which we did not build this round.

### (2) Lean: joint bias and the `3^t` increment (`Erdos142Lean/CapSet/JointBias.lean`)

* `Isotropic.radical_totallySingular`, `Isotropic.two_mul_finrank_le_radical`: if `U` is
  totally singular for `Q` then `2 dim U ≤ dim W + dim rad(Q)`, and `rad(Q)` is totally singular.
  So rank`(Q) ≤ 2 codim U`: a biased form has low rank.
* `Isotropic.finrank_common_radical`: the common radical of `t` forms with totally singular
  `U_i` of codimension `c_i` has codimension at most `Σ 2c_i` (Finset induction).
* `Isotropic.exists_common_totallySingular_of_bias`: for any `t` forms there are `c_i` with
  `|3 z_i - |W|| · 3^{c_i} ≤ 18 |W|` and **one** subspace `U`, totally singular for every form,
  of codimension at most `Σ 2c_i`.
* `NormGraph.jointBias_increment`: for a graph of a quadratic map `N` and `t` functionals
  `β_i`, there is an affine piece of codimension at most `Σ 2c_i + t` on which the graph has
  density `3^t` times its global density. With bias `ε_i` for `β_i ∘ N`, this is a `3^t` gain
  at codimension `t + 2 Σ log₃(18/ε_i)`. The factor 2 (radical instead of a maximal common
  totally singular subspace) is the price of a clean joint statement.
* Also new (`LevelSetIncrement.lean`): `levelSet_increment_poly` and `biasedPoly_increment`
  (level sets of `Q + λ`, `λ` linear), and `noisyGraph_increment`: for **any** `A ⊆ W × Y` and
  `U` totally singular for `Q_β`, there is an affine `p + S ⊆ {β(y) = Q_β(x)}` with
  `|U| · |Y| ≤ 3|S|` on which `A` is at least as dense as on that set. This is the robust
  (noisy or partial graph) version that round 4 left on paper.

All clean: `lake build --wfail` passes; `scripts/AxiomCheck.lean` (313 theorems) shows only
`propext`, `Classical.choice`, `Quot.sound`.

### (3) Angles on the open half

1. *Affine-slice phase structure.* Numerics above: structure is visible on affine cosets for
   planted examples, invisible for greedy caps. A proof would have to produce the slice, not
   just a linear span of the spectrum.
2. *Bias ⇔ low rank* (Lean, one direction). Totally singular `U` of codim `c` forces rank `≤ 2c`
   (`two_mul_finrank_le_radical`); conversely a rank-`R` form has bias `≈ 3^{-R/2}` (Gauss sums;
   standard, not formalized). So the open half can be stated with "rank `≲ L`" in place of
   "bias `≳ 3^{-L}`".
3. *Joint bias* (Lean). Several biased directions combine with additive codimension and
   multiplicative gain, so the open half needs only one quadric per step.
4. *Inhomogeneous quadrics and noise* (Lean). `noisyGraph_increment` reduces the combine half for
   noisy or partial graphs to relative density on `{β(y) = Q_β(x)}`. The open half for general
   `A` is therefore exactly: deficiency forces density `(1+η)α` on a level set of a low-rank
   quadratic polynomial.
5. *Overfitting baselines.* The same search on random sets gives `η` close to the caps' `η`; any
   future numerical claim must report this baseline.
6. *Search power.* The local search does not recover Lev's planted `η = 2` at `n ≥ 8`; numerics at
   these sizes cannot decide the open half.
7. *Energy / Chang.* Deficiency puts mass `≳ D` on the large spectrum, and Chang bounds its
   dimension by `O(ρ^{-2} L)`. Turning that into a quadric needs relations among the phases; the
   coset test finds none in greedy caps.
8. *Kelley–Meka / Bloom–Sisask.* Gives a constant gain at codimension `poly(L)`, the benchmark;
   the quadric route would beat it only if the open half holds with `η ≳ D/L`.
9. *Quadratic regularity* (Green–Tao). Produces quadratic structure, but with tower-type
   complexity; no `poly(L)` rank.
10. *Iterating graph steps.* Restricting a quadratic graph to `x₀ + U` gives again a quadratic
    graph (with an affine-quadratic map), so `deficientGraph_increment` iterates; the deficiency
    of the piece is not controlled, so no rate follows.
11. *Integer side.* Nothing here is an integer statement. The integer exponent stays **1/6**
    (Raghavan), and general E‴ stays **open**.

## E‴, sixth round: a search that recovers planted quadrics; Gauss-sum identity in Lean (2026-11-30)

### (1) Quadric level-set search with guaranteed recovery (`docs/experiments/e8_quadric_search.py`)

For `A ⊆ 𝔽₃ⁿ` and `P = Q + λ + c`, `η(P)` is the best relative gain `dens(A | {P = t})/α - 1` over
levels of size `≥ 3ⁿ/27`, with the bias constraint of round 5 on `Q`. Three searches:

* **Exact null space.** The coefficient vectors of all `P` vanishing on `A` are the null space of
  the `|A| × M` monomial matrix (`M = n(n+1)/2 + n + 1`). If `A` lies in a level set of some
  quadratic polynomial, every such `P` is found. This is plain linear algebra, so recovery of an
  exactly planted level set is guaranteed, not heuristic.
* **RANSAC.** Null spaces of random `(M-3)`-subsets of `A`; all kernel elements are scored. It
  finds `P` when the sample avoids the outliers (or hits fewer of them than the dimension of the
  planted kernel). The success rate per trial falls like `(1 - outliers)^{M}`.
* **Rank-constrained annealing.** `Q = Σ_{i<R} c_i ℓ_i²`, simulated annealing from random starts.

**Validation** (true answer `η = 2` for Lev lifts and graphs):

| planted set | exact null space | RANSAC | annealing |
|---|---|---|---|
| Lev lift, `n = 8, 9, 10, 11, 12` | 2.000 (kernel dim 2, rank 4) | 2.000 | 0.26, 0.22, 0.11, 0.11, 0.07 |
| Lev lift + 10% flips, `n = 8..12` | — | 1.84, 1.82, 1.82, 1.81, 1.81 | ≤ 0.34 |
| Lev lift `n = 10` + 5 / 10 / 15 / 20 / 30% added points | — | 1.90 / 1.80 / 1.70 / **0.05** / **0.05** | 0.12 / 0.15 / 0.19 / 0.26 / 0.08 |
| deficient graph `m = 4`, `n = 10` | 2.000 | 2.000 | 0.10 |
| same + 25% noise (≈ 18% outliers; true `η ≈ 1.6`) | — | **0.05** | 0.09 |

So recovery is certain for exact planted level sets and reliable up to 15% outliers, at every
`n` tried up to 12. It **fails from about 20% outliers**, where the planted gain is still
`η ≈ 1.6`. Annealing never recovers planted structure.

**Open-half test** (best quadric `η`; two independent search runs where available):

| set | D/L | linear `η` | best quadric `η` | random set, same size |
|---|---|---|---|---|
| greedy cap `n = 10` | 0.152 | 0.164 | 0.346 / 0.285 | 0.289 / 0.299 |
| greedy cap `n = 11` | 0.137 | 0.136 | 0.205 / 0.191 | 0.190 / 0.235 |
| greedy cap `n = 12` | 0.124 | 0.102 | 0.140 / 0.147 | 0.156 / 0.141 |
| greedy cap `n = 13` | 0.114 | 0.085 | 0.093 | 0.105 |
| random 4% set, 3APs killed, `n = 9` (two sets) | 0.10 | 0.23 / 0.24 | 0.403 / 0.378 | 0.408 / 0.420 |
| random 4% set, 3APs killed, `n = 10` (two sets) | 0.10 | 0.17 / 0.15 | 0.265 / 0.244 | 0.275 / 0.266 |
| product of three 20-caps, `n = 12` | 0.164 | 0.350 | **2.857** (exact, kernel dim 3, rank 4) | 0.073 |

Reading, plainly:

* Greedy caps and 3AP-killed random sets: **nothing above the random baseline** at any `n`. The
  exact null space is trivial for all of them, so none lies in a quadric level set.
* The baseline (overfitting floor) falls with `n`: about `1.9 · D/L` at `n = 10`, `0.9 · D/L` at
  `n = 13`. At `n = 13` the floor is below `D/L`, and the best quadric found for the greedy cap
  (0.093) is below both `D/L` (0.114) and the random baseline (0.105).
* That is **not** evidence against the open half: the search provably misses planted structure
  with `η ≈ 1.6` once outliers pass about 20%, so it has no power for weak correlations of size
  `D/L ≈ 0.1`.
* The product of three 20-caps is a real (unplanted) cap with exact quadric structure: each
  20-cap in `𝔽₃⁴` that our greedy search produced (2 of 4000 runs; both checked) lies in a level
  set of a rank-4 quadratic polynomial (20 points, 15 monomials, one-dimensional null space).
  So `η = 2.857 ≫ D/L`, consistent with the open half.
* Verdict: **the open half survives again; in the regime it is about (`η ~ D/L`) it is still
  untested.** What we can say is narrower: greedy caps and 3AP-killed random sets with
  `D ≈ 0.93` / `0.56` are not within ~15% outliers of any quadric level set (RANSAC, not
  exhaustive), and are not inside one at all (exact null space).

### (2) OpenAI's release (family 159): what it claims for `k = 3`

See README, Prior art. In short: the preprint claims
`r_k(N) ≤ C_k N exp(-c_k (log N)^{ε_k})` for every fixed `k ≥ 3`, explicitly claims no
improvement of the three-term exponent, and its Lean library proves (in its own definitions) a
weaker `exp(-c (log log N)^{1+η})` bound for all `k ≥ 3` plus the reciprocal-sum theorem. We did
not finish building it. Nothing changes for `k = 3` here.

### (3) Lean: Gauss-sum identity, equidistribution, level-bias increment (`CapSet/GaussCount.lean`)

* `sum_sq_levels`: `∑_t (3 #{Q = t} - |W|)² = 6 |W| |rad Q|`, proved by counting pairs
  `(x, x + h)` with `Q(x + h) = Q(x)`, without characters. So for rank `r`, the level bias is
  exactly `6 |W|² 3^{-r}`: **low rank ⇔ biased levels**.
* `sq_card_le_sum_sq_levels`, `exists_level_bias`: if `Q` vanishes on `U`, some level has
  `|3 z_t - |W|| ≥ √2 |U|`. This is the converse of the bias lemma for level sets. For the
  zero level alone the converse is false (`Q = x₁²`).
* `three_mul_sum_sq_levels_poly`, `three_mul_card_level_poly`: for `P = Q + λ`, if `λ` is non-zero
  on `rad Q`, all three level sets of `P` have exactly `|W|/3` points. (This covers
  `{β(y) = Q_β(x)}`, the set containing a quadratic graph.)
* `levelBias_increment`: density on any level set of `Q + λ` passes to an affine subspace inside
  it of codimension `≤ rank Q + 1`, i.e. `≤ log₃(18/ε²)` when some level of `Q` is biased by
  `ε |W|`.

### (3') Angles on the open half, this round

1. *Exact recovery is linear algebra.* Containment in a quadric level set is decided exactly by
   a null space. It is the robust version (a fraction of outliers) that is hard; it resembles
   learning a quadratic with noise.
2. *Noise threshold.* RANSAC needs an outlier-free sample of size about `n²/2`. Its cost grows
   like `(1-p)^{-n²/2}`, so at fixed outlier rate `p` it fails for large `n`. Our 20% failure at
   `n = 10` matches this.
3. *Low rank ⇔ bias, exactly* (Lean). The constraint "bias `≥ 3^{-(L+2)}`" is the same as
   "rank `≤ 2L + O(1)`". So the open half can be stated with rank in place of bias, with no loss.
4. *Dichotomy by the radical* (Lean in part). If `λ` vanishes on `R = rad Q`, then `P` is constant
   on cosets of `R`. A level-set increment is then a coset increment of codimension `rank Q`:
   linear, Meshulam-type. If `λ` is non-zero on `R`, the level sets are exactly equidistributed
   (Lean), and `{P = t}` meets each coset `x + R` in a hyperplane of it. Choosing coordinates
   `V = V/R ⊕ R`, it is `{β(y) = q(x) + c}` with `dim x = rank Q`: a quadratic-graph level set.
   So **every genuinely quadratic case of the open half is correlation with a quadratic-graph
   level set over a quotient of dimension `≤ 2L + O(1)`**, the situation of
   `noisyGraph_increment`.
5. *Codimension bookkeeping.* Via the radical (`levelBias_increment`) the codimension is
   `rank + 1 ≤ 2c + 1`; via a maximal totally singular subspace it is `c + 1`. These agree up to
   the factor 2, so the quadric step costs `O(L)` codimension either way.
6. *Overfitting floor versus `D/L`.* The random-set floor falls roughly like `M/|A|`. For greedy
   caps it crosses `D/L` near `n = 13`. Tests at `n ≥ 14` (running when this was written, not
   reported) are the first where a gain of size `D/L` could stand out, given a search with power.
7. *Unplanted caps with exact quadric structure exist* (product of 20-caps). Deficient sets are
   not all quadric-free, but the greedy ones show no detectable quadric structure.
8. *Linear vs quadratic.* For greedy caps the best linear gain `η_lin` (exact, from the Fourier
   transform) is comparable to the best quadric gain found (e.g. 0.085 vs 0.093 at `n = 13`). The
   search finds no quadratic advantage over linear structure at these sizes.
9. *Seeding from Fourier slices.* The round-5 coset test detects affine-slice phase structure
   even with 25% noise (fit 1.00), where RANSAC fails. A slice gives `β` and a dual quadratic form
   `q*`, i.e. a candidate `P`. This is the natural next detector, not built yet.
10. *Integer side.* Unchanged: exponent **1/6** (Raghavan), and general E‴ remains **open**.

## E‴, seventh round: a Fourier-slice quadric detector; captured deficiency in Lean (2026-11-30)

### (1) Slice-seeded quadric detector (`docs/experiments/e9_slice_detector.py`)

If `A` is dense on a level set of `P = Q + λ` (rank `r`), the Fourier transform of that level set
lives on `{0} ∪ (±λ + Im Q)`, whose span has dimension `≤ r + 1`, and `P` depends only on the
linear forms in that span. The detector takes `e` of the 40 largest Fourier lines, compresses `A`
to exact counts on `𝔽₃^e` (every fibre has `3^{n-e}` points), and fits a quadratic polynomial on
`𝔽₃^e` (null spaces of the heaviest fibres, then coefficient ascent). Scores are exact for the `P`
found; the search over `P` is not exhaustive, and it only reaches rank `≤ 6` (`e ≤ 7`).

**Validation** (planted `η` = exact gain of the planted level set; for Lev it is a lower bound):

| planted set | n | 25% outliers: found / planted | 40% outliers: found / planted |
|---|---|---|---|
| random rank-4 quadric level set | 8 / 10 / 12 | 1.473 / 1.473, 1.466 / 1.466, 1.474 / 1.474 | 1.181 / 1.181, 1.150 / 1.150, 1.160 / 1.160 |
| random rank-6 quadric level set | 8 / 10 / 12 | **0.698** / 1.456, 1.461 / 1.461, 1.467 / 1.467 | **0.648** / 1.170, 1.159 / 1.159, — |
| Lev lift | 8 / 10 | 1.469 / ≥1.251, 1.442 / ≥1.250 | 1.144 / ≥0.802, 1.107 / ≥0.800 |
| random set, same size as Lev lift | 8 / 10 | 0.543, 0.177 | |

So it recovers planted quadrics exactly with 25% and 40% outliers (round 6's RANSAC failed from
20%), except rank 6 at `n = 8`, where `e = 7` is almost the whole space. A smoke test at `n = 10`
also failed for rank 6 with 50% outliers (found 0.42 vs planted 0.97). The `n = 14` validation
and a weak-signal power test (planted `η₀ = 0.1–0.5` at cap density) were started but stopped
unfinished to land this commit.

**Open-half test** (best slice `η`, level sets `≥ 3ⁿ/27` unless noted):

| set | D/L | linear η | slice η | random sets, same size |
|---|---|---|---|---|
| greedy cap n=14 | 0.105 | 0.068 | 0.164 | 0.195 / 0.182 |
| greedy cap n=15 | 0.097 | 0.056 | 0.116 | 0.157 / 0.168 |
| greedy cap n=16 | 0.091 | 0.042 | 0.094 | 0.122 / 0.124 |
| 3AP-killed 2% set n=14 | 0.071 | 0.054 | 0.143 | 0.179 / 0.166 |
| 3AP-killed 2% set n=15 | 0.066 | 0.042 | 0.110 | 0.124 / 0.135 |
| greedy cap n=14, levels `≥ 0.3·3ⁿ` | 0.105 | | 0.137 | 0.119 / 0.119 |

Plainly: for greedy caps and 3AP-killed sets the detector finds **nothing above random sets** at
`n = 14..16` (slightly above with the large-level restriction: 0.137 vs 0.119, one set). With the
detector now able to find planted structure, this is mild evidence that these sets have no
quadric of rank `≤ 6` with gain far above `D/L`. It says nothing about rank 7 to `2L ≈ 20`, which
the open half allows. The `n = 16` 3AP-killed run did not finish.

### (2) Captured deficiency (Lean: `Erdos142Lean/CapSet/CapturedDeficiency.lean`)

* `le_tripleSum`: for `0 ≤ g ≤ c` on a finite abelian group, `c S (2S − cN) ≤ ∑_{x,y} g(x) g(y) g(−x−y)`.
  An elementary expansion (`g = c − h`).
* `tripleSum_cosetCount`: for coset counts `g(x) = #(A ∩ (x+K))`, the triple sum is
  `|K|² · #{(a,b,c) ∈ A³ : a+b+c ∈ K}`.
* `exists_coset_increment_of_captured`: if `|W| · #{a+b+c ∈ K} < (1 − δ²) |A|³ |K|`, some coset of
  `K` has more than `(1+δ) α |K|` points of `A`.

With `D_K := 1 − |W| #{a+b+c ∈ K}/(|K||A|³)` (by Fourier, `−∑_{ξ ∈ K^⊥, ξ≠0} μ̂(ξ)³`, the part of
the deficiency seen by `K^⊥`; this identity is not formalized), **some coset of `K` has density
`≥ α(1 + √D_K)`**. So an E‴ step would follow from a subspace of codimension `r` with
`D_K ≳ (rD/L)²`. This is a linear restatement of the target. It needs no quadrics. Proofs are
Fourier-free. Audit: 326 theorems, only `propext`, `Classical.choice`, `Quot.sound`.

### (3) Numerics for captured deficiency (`docs/experiments/e10_captured_deficiency.py`)

Greedy growth of `K^⊥` from the top Fourier lines, maximizing `D_K`. In every row the actual
best coset gain of the chosen `K` is `≥ √D_K`, as the theorem says.

| set | D | D_K at codim 8 / 10 / 12 / 13 | random set, same size |
|---|---|---|---|
| Lev lift (any n) | 0.889 | D_K = 0.003, 0.011, 0.033, 0.099, 0.296, 0.889 at codim 1..6 (×3 per codim) | ≤ 0.012 |
| greedy cap n=12 | 0.936 | 0.021 / 0.123 / — / — | 0.007 / 0.007 |
| greedy cap n=13 | 0.941 | 0.008 / 0.044 | 0.003 / 0.005 |
| greedy cap n=14 | 0.945 | 0.003 / 0.015 / 0.113 / 0.326 | 0.001 / 0.003 / 0.002 |
| greedy cap n=15 | 0.948 | 0.001 / 0.006 / 0.039 / 0.111 | 0.001 / 0.001 / 0.002 |
| 3AP-killed n=12 / 13 / 14 | 0.61 | 0.014 / 0.005 / 0.002 at codim 8; 0.081 / 0.028 / 0.010 at codim 10 | ≤ 0.006 |

(Round 9 correction: these values match the random-subspace average `D(3^r−1)/(3ⁿ−1)`; see ninth round, section 3.) Greedy caps and 3AP-killed sets capture deficiency well above random *sets* from codimension about 8 on,
growing about ×2.5–3 per extra codimension, but substantial capture (`D_K ≳ 0.1`) appears only
within 2–3 of `n` (and `n ≈ 1.3–1.5 L` for these sets). That is consistent with E‴, but at sizes
where `n` and `L` are too close to separate "codim `O(L)`" from "codim `n`".

### (4) Threshold sets: the E‴ rate is met, not beaten

`A = {x : #zeros(x) ≤ T}` in `𝔽₃ⁿ` (`n = 10..15`) is 3AP-deficient (the zero indicator has positive
third cumulant on 3APs). Fixing `d` coordinates to non-zero values gives
`log(α_d/α) / (d·D/L) ≈ 0.9–1.4` for `d = 1..6` whenever `α ≥ 0.05` (larger only for the
degenerate `T = 0, 1`). A heuristic Edgeworth computation gives `D ≈ 0.7 t³/√n` and log-gain
`≈ 0.7 t d/√n`, so the ratio is about `d D / t²`. The rate `D/L` in E‴ is therefore the natural
one, consistent with the sphere-state barrier.

### (5) Angles on the open half, this round

1. *Slice detector* (above): recovers planted rank-≤6 quadrics with 40% outliers; null on caps.
2. *The open half implies E‴ directly* (`levelBias_increment`: a gain on a level set of a rank-`r`
   quadric passes to a coset of codimension `≤ r+1`). So the quadric form is not weaker than E‴.
   It is only a proof strategy.
3. *Captured deficiency* (Lean): E‴ ⇐ a codim-`r` subspace with `D_K ≳ (rD/L)²`.
4. *Parseval/Chang for `D_K`* (paper): with `ρ = αD/4`, `K^⊥ = span(Spec_ρ)` has `D_K ≥ D/2`
   (tail `≤ ρ/α`), at codimension `≤ |Spec_ρ| ≤ 16/(α³D²)`, or `O(L/(αD)²)` by Chang's lemma.
   That gives a constant gain `√(D/2)` at codimension polynomial in `1/α`, the classical regime.
   The gap to E‴ is `α^{-2}` versus `L`.
5. *`D_K` growth* (numerics): ×2.5–3 per codim for caps, ×3 exactly for Lev.
6. *Lossiness*: the actual gain on the chosen `K` far exceeds `√D_K` (Lev, codim 4: 2.0 vs 0.31).
   The loss is the bound `∑ hhh ≤ c (∑ h)²`.
7. *Threshold sets* meet the E‴ rate with constant ≈ 1, so no step can beat rate `D/L` there.
8. *Rank reach*: the open half allows rank up to `2L + O(1)` (≈ 20 here), but the slice detector
   reaches 6. A U³-style detector (for each `h`, the top frequency of `f(·+h)f(·)` is `2Mh`; RANSAC
   on the linear map `h ↦ 2Mh` needs about `n/2` samples, not `n²/2`) would reach full rank.
9. *Large levels only*: restricting to level sets `≥ 0.3·3ⁿ` (the equidistributed case) lowers
   the random floor (0.12). There the greedy cap at `n = 14` is slightly above it (0.137), on a
   single set.
10. *Persistence*: iterating the `√D_K` step needs the deficiency of `A` on the new coset, which
    is not controlled (same issue as round 5, angle 10).
11. *Integer side*: unchanged, exponent **1/6** (Raghavan). General E‴ and the open half stay
    **open**.

## E‴, eighth round: a derivative detector that reaches high rank; persistence lemma in Lean (2026-11-30)

### (1) Derivative (U³-style) detector (`docs/experiments/e11_derivative_detector.py`)

For a shift `h`, `g_h(x) = 1_A(x) 1_A(x+h)` carries the linear phase `ω^{±b(x,h)}` of the polar form
of any quadric that `A` correlates with, so its top Fourier frequency is `±Gh` (`G` the Gram
matrix). We read `ξ(h)` for a basis `h_1..h_n` and for `h_1 + h_i` (to fix signs), solve for `G`,
set `Q(x) = 2xᵀGx`, take `λ` from the top frequency of `1_A ω^{Q}`, and score `η(Q + λ)` exactly
on all of `𝔽₃ⁿ`. Cost: about `2n` FFTs of size `3ⁿ`, whatever the rank, so rank up to `n − 1` is
reachable (at `n ≤ 16` that means rank ≤ 15, not 20).

**Validation** (25% inside the level set, outliers replacing 25% / 40% of the points; found / planted):

| n | rank 4 | rank 8 | rank n−1 | random set |
|---|---|---|---|---|
| 11 | 1.492/1.492, **0.016**/1.169 | 1.487/1.487, 1.189/1.189 | (10) 1.494/1.494, 1.176/1.176 | 0.008 |
| 12 | 1.499/1.499, 1.182/1.182 | 1.489/1.489, 1.185/1.185 | (11) 1.488/1.488, 1.182/1.182 | 0.012 |
| 14 | 1.491/1.491, 1.183/1.183 | 1.495/1.495, 1.186/1.186 | (13) 1.491/1.491, 1.185/1.185 | — |

The one failure (n = 11, rank 4, 40%) was a bad anchor shift; the script now retries with new
shifts (up to 3 times). **Sparser sets** (n = 14, planted rank 12, 25% outliers): exact recovery
with 10% and 3% density inside the level set (median peak/rms 41 and 12).

**Power limit.** The peak of `g_h` is about `α²3ⁿ` times a constant, against noise about
`(α²3ⁿ)^{1/2}`, so the detector needs `α²3ⁿ` large. For greedy caps at `n = 14..16`, `α²3ⁿ ≈ 18–20`.
For the 3AP-killed 2% sets it is `≈ 40`. Single shifts there carry little signal, so a null result
on caps from this detector is weak evidence. (Runs on caps are in section (3).)

### (2) Persistence of deficiency in a coset triple (Lean, `CapSet/CapturedDeficiency.lean`)

* `sum_cosetTriple`: summing, over all `x, y`, the number of solutions of `a + b + c = 0` with
  `a ∈ x + K`, `b ∈ y + K`, `c ∈ −(x+y) + K` gives `|K|² · #{(a,b,c) ∈ A³ : a + b + c = 0}`.
* `cosetTriple_le`: that count is at most the product of the three coset counts.
* `exists_cosetTriple_deficient`: if `T_K = #{a+b+c ∈ K} > 0`, some coset triple with all three
  cosets meeting `A` has `T_K · t ≤ S₀ · g(x) g(y) g(−x−y)`, i.e. relative 3AP density
  `≤ (1 − D)/(1 − D_K)`.

Combined with round 7's `exists_coset_increment_of_captured`, this is a **dichotomy for every
subspace `K`**: either a coset has density `≥ α(1 + √D_K)`, or some coset triple at codimension
`codim K` carries relative deficiency `≥ (D − D_K)/(1 − D_K)`. Both halves are elementary
averaging arguments of the kind used in density-increment proofs. Their point here is to make the
iteration for the linear form of E‴ precise. The catch: the second branch gives three possibly
different sets (an asymmetric triple), so an iteration has to track three densities. Audit: 331
theorems (with section 5), only the three standard axioms.

**More validation (n = 14, same planted model):** ranks 4 / 8 / 12 / 13 with 25% outliers give
1.491 / 1.495 / 1.493 / 1.491, and with 40% outliers 1.183 / 1.186 / 1.184 / 1.185. Every one
equals the planted gain (median peak/rms 100 and 63). **Density threshold** (n = 14, rank 12,
25% outliers): recovered at `α²3ⁿ = 5248` and `477`. Failed at `53` (found 0.060 vs 1.485) and
`5` (0.034 vs 1.501). So the detector needs `α²3ⁿ` in the hundreds.

### (3) Open-half test with the derivative detector

| set (n = 14) | α²3ⁿ | derivative η | random set, same size |
|---|---|---|---|
| greedy cap | 18 | 0.018 | 0.021 |
| 3AP-killed 2% set | 40 | 0.014 | — |

As predicted by the threshold, these are noise (no shift resolves). This is **no evidence either
way**: caps are far below the detector's density threshold. The `n = 15, 16` runs (where
`α²3ⁿ ≈ 19–20`) were stopped for the same reason.

### (4) Weak-signal power of the slice detector (n = 14, cap density, planted rank 4 / 6)

Planted: density `α(1+η₀)` on a level set, `α(1−η₀/2)` elsewhere, `α` = greedy-cap density.

| planted η₀ (true gain) | slice η, levels ≥ 3ⁿ/27 | slice η, levels ≥ 0.3·3ⁿ | recovered? |
|---|---|---|---|
| 0.1 (0.092), rank 4 | 0.205 (rank 2) | 0.115 (rank 2) | no |
| 0.2 (0.183), rank 4 | 0.205 (rank 2) | 0.114 (rank 2) | no |
| 0.3 (0.289), rank 4 | 0.211 (rank 2) | 0.124 (rank 2) | no |
| 0.5 (0.524), rank 4 | **0.524** (rank 4) | **0.524** (rank 4) | yes |
| 0.1 (0.101), rank 6 | 0.198 (rank 2) | 0.122 (rank 4) | no |

So at cap density and `n = 14` the slice detector's power threshold lies **between gains 0.3 and
0.5**, while the open half predicts gains near `D/L ≈ 0.1`. The round-7 and round-8 null results
on greedy caps and 3AP-killed sets therefore rule out only quadrics of rank `≤ 6` with gain
`≳ 0.5`. Below that they are **uninformative**. Neither detector can test the open half at the
scale it is about for `n ≤ 16`. That would need far larger `n` (more points per level set) or a
detector that averages over many shifts (a U³-norm estimate), not single shifts.

### (5) Lean: asymmetric versions (`le_tripleSum₃`, `exists_large_of_tripleSum₃_lt`)

For three functions `0 ≤ gᵢ` with means `mᵢ`: if `∑ g₁(x) g₂(y) g₃(−x−y) < (1−δ²) N² m₁m₂m₃`, some `gᵢ`
exceeds `(1+δ) mᵢ` somewhere. Applied to coset counts of three sets, this is the captured-deficiency
increment for **triples**. That is what the second branch of the dichotomy produces, so the class
"triples of sets with relative deficiency" is closed under both branches.

### (6) Angles toward the linear form of E‴ (subspace capturing `≳ (rD/L)²`)

1. *Dichotomy* (Lean, both halves): for each `K`, either an increment `√D_K` (now also for
   triples), or a coset triple at codimension `codim K` with relative deficiency
   `≥ (D − D_K)/(1 − D_K)`.
2. *Iteration bookkeeping*: branch 2 keeps deficiency `≥ D − D_K` but does not increase density,
   so each "captured-little" step costs codimension with no gain. A rate statement needs the
   number of such steps bounded, e.g. by showing that `D_K` must become large after
   `O(L)` codimensions on average.
3. *Energy increment*: in branch 2 the three restricted densities may differ. The usual fix is an
   energy increment `∑ g(x)²` (it never decreases under refinement and is at most `α`). The number
   of refinements with energy gain `≥ ε α²` is at most `1/(εα)`, which is too many (polynomial in `1/α`).
4. *Parseval/Chang* (paper, round 7): codim `O(L/(αD)²)` already captures `D/2`. The gap to
   E‴ is the factor `α^{-2}`; any improvement of Chang's lemma for *cubic* mass would narrow it.
5. *Cubic vs quadratic mass*: `D_K` counts signed cubic mass `−Re μ̂³`. Positive terms cancel, so
   greedy spans can lose. The numerics (round 7) show caps gaining ×2.5–3 per codimension, so
   cancellation is not dominant there.
6. *Lev / threshold sets*: both meet the target (Lev: `D_K = D·3^{e−6}`, full at codim 6 ≈ 2L;
   threshold sets: rate `≈ D/L` from coordinate fixing).
7. *Detector power* (sections 3–4): single-shift and slice detectors cannot see gains `≈ D/L` at
   `n ≤ 16`, so numerics cannot currently decide the open half.
8. *Averaged detector*: estimating `∑_h |ĝ_h(Gh)|²` (a U³-type statistic) over many shifts gains a
   factor about √(number of shifts) in signal-to-noise. This is the natural next detector.
9. *Integer side*: unchanged, exponent **1/6**. The linear form of E‴ is **open**.

## E‴, ninth round: a shift-averaged detector; bookkeeping lemmas for iterating the dichotomy (2026-11-30)

### (1) Shift-averaged (U³-type) detector (`docs/experiments/e12_shift_averaged.py`)

For each shift `h`, the power spectrum `P_h` of `g_h = f(x) f(x+h)` (`f = 1_A − α`) has a peak at
`±Gh`. The column `Ge` is the displacement between `P_h` and `P_{h+e}` for **every** `h`, so we
average the cross-correlations `C_e(δ) = ∑_h ∑_ξ P_h(ξ) P_{h+e}(ξ+δ)` over `m` random shifts. The test
statistic is the z-score of the true column `±Ge` among all `3ⁿ` values of `δ`, and its rank
(1 = top). Model: density `α(1+η₀)` on a level set of a rank-8 quadric, `α(1−η₀/2)` elsewhere.

**Positive control** (`n = 10`, `α = 0.1`, `α²3ⁿ = 590`; z-score median over 3 directions):

| η₀ | m = 4 | 16 | 64 | 256 |
|---|---|---|---|---|
| 0 (null) | 0.9 | 0.3 | 0.0 | 1.3 |
| 1.5 | 125 (rank 1) | 153 (1) | 164 (1) | 167 (1) |
| 1.0 | 20 (rank 1) | 41 (1) | 72 (1) | 112 (1) |
| 0.5 | −1.1 | 1.2 | 1.3 | 1.0 |

**Greedy-cap density** (`n = 10`, `α²3ⁿ = 13`, `m ≤ 64`): z between −2 and 2 for every
`η₀ ∈ {0.05, 0.1, 0.2, 0.3, 0.5}`, and the same for the null; the true column never ranks
near the top (best rank 1191 of 59049). `n = 12`: below.

Reading:
* The averaging works when the per-shift signal is moderate: for `η₀ = 1`, z grows from 20 to
  112, roughly like `√m` at first.
* It **saturates**. At `η₀ = 1.5` z stops near 165, and at `η₀ = 0.5` it stays at noise level
  even with `m = 256`. The noise in `C_e` is not independent across shifts. A likely source: the
  planted set's own large Fourier coefficients (on the slices `±λ + Im Q`) give every `P_h` the
  same background, and averaging does not remove it. A whitening step (dividing out
  `|f̂|² ⋆ |f̂|²`) would be needed. It is not built.
* The signal scales like `η₀⁴` (a 4th-order statistic: from `η₀ = 1` to `0.5`, z at `m = 4`
  drops from 20 to noise, about 16×).
* **Sensitivity does not reach `D/L ≈ 0.1`**, so the open-half rerun was not done (as planned).

**Power / compute estimate.** Even ignoring the saturation, the control fits
`z ≈ 0.017 · α²3ⁿ · η₀⁴ · √m`. For greedy caps, `α²3ⁿ ≈ 15–20` at every `n` (cap size grows
about ×1.79 per dimension, `3ⁿ` ×3, so `α²3ⁿ` is nearly flat). For `η₀ = 0.1` and `z = 5` this needs
`m ≈ 3·10¹⁰` shifts, more than `3ⁿ` for every `n ≤ 21`, each shift costing three FFTs of size `3ⁿ`. At
`n = 22` that is about `10²¹` floating-point operations and `3²² · 8` bytes `≈ 250 GB` per array.
An RTX 3090 (about 35 TFLOP/s, 24 GB) would need over a year and cannot hold one array. For
`η₀ = 0.3` (about 3× `D/L`), `m ≈ 4·10⁶` at `n = 14` is about `4·10¹⁵` operations: minutes to hours
on a 3090, days on this box. But that only helps once the saturation is fixed. **Conclusion: a GPU
does not make the open half testable at gains `≈ D/L` with these detectors. The bottleneck is
statistical (cap density gives about 15–20 points per shifted overlap), not compute.**

### (2) Bookkeeping lemmas (Lean, `CapSet/Bookkeeping.lean`)

* `card_low_mul_le`: if `g ≤ c` on `s` (mean `m`), then
  `#{g < m − β} · (c − m + β) ≤ |s| (c − m)`. Under "no coset has density above `(1+δ)α`" the cosets
  with density below `(1−β′)α` are a fraction at most `δ/(δ+β′)`.
* `exists_le_of_weighted_mean`: if `∑ wᵢρᵢ ≤ R ∑ wᵢ` (`w, ρ ≥ 0`) and a set `G` carries weight
  `≥ θ ∑ w > 0`, some `i ∈ G` with `wᵢ > 0` has `ρᵢ ≤ R/θ`.

On paper these compose with `exists_cosetTriple_deficient`. If branch 1 fails (all cosets
`≤ (1+δ)α`), the triples where some coset is below `(1−β)α` have weight at most
`3(1+δ)³ δ/((δ+β)(1−D_K))` (weights are products of densities, at most `(1+δ)³` relative, and the
total weight is `(1−D_K)` relative). So a coset triple
can be chosen with **all three densities in `[(1−β)α, (1+δ)α]`** and relative 3AP density
`≤ ((1−D)/(1−D_K))/θ`, where `θ = 1 − 3(1+δ)³δ/((δ+β)(1−D_K))`. This answers the "three different densities"
concern for the branch-2 step, up to the loss `θ`. The composed statement is not yet in Lean.

**Greedy-cap density, `n = 12`** (`α²3ⁿ = 16`, `m` up to 256): null z = 0.1 at `m = 256`; planted
`η₀ = 0.5 / 0.3`: z = 0.5 / 0.2 at `m = 256`; `η₀ = 0.2`: z = −0.6 at `m = 64`. The true column's
best rank is 68,301 of 531,441. No sensitivity at all at cap density, for gains up to 0.5. (The
`η₀ = 0.1, 0.05` runs were stopped; they cannot do better.)

### (3) Correction to round 7: captured deficiency in caps is what a random subspace gives

A random subspace `K` of codimension `r` contains each non-zero frequency of `K^⊥` with probability
`(3^r − 1)/(3ⁿ − 1)`, so **on average `D_K = D · (3^r − 1)/(3ⁿ − 1)`** (by the Fourier formula for `D_K`;
standard, not formalized). The round-7 maxima for greedy caps sit right on this average:

| greedy cap | codim 8: average / found | codim 10 | codim 12 | codim 13 |
|---|---|---|---|---|
| n = 12 | 0.012 / 0.021 | 0.104 / 0.123 | | |
| n = 13 | 0.004 / 0.008 | 0.035 / 0.044 | | |
| n = 14 | 0.0013 / 0.003 | 0.012 / 0.015 | 0.105 / 0.113 | 0.315 / 0.326 |
| n = 15 | 0.0004 / 0.001 | 0.004 / 0.006 | 0.035 / 0.039 | 0.105 / 0.111 |

So the "×2.5–3 per codimension" growth reported in round 7 is just the ×3 of the random average.
The comparison with random *sets* was misleading, because those have `D ≈ 0`. Greedy search beats a
random subspace by at most about 2× at codim 8 and by under 10% near `n`. **Greedy caps show no
concentration of deficiency on low-codimension subspaces beyond the trivial average.** Lev's sets
are the same (`D_K = D·3^{e−6}` in `𝔽₃⁶` is exactly the average). This does not refute the linear
form of E‴, since at these `n` the codimension `n − O(log L)` that the average needs is still
`≈ 1.3L`. But it removes the round-7 "consistent with E‴" signal: there is no signal.

### (4) Angles on bounding repeats of the "no denser slice" (localization) branch

1. *Codimension only.* Each localization costs `codim K` and gives no density gain. By itself
   this is bounded only by `n / codim K`, which is useless.
2. *Deficiency monotonicity.* Branch 2 gives `D′ ≥ (D − D_K)/(1 − D_K)`. When `D_K < 0`, the
   deficiency goes **up**: `1 − D′ ≤ (1 − D)/(1 + |D_K|)`. When `D_K > 0` it drops by at most `D_K`. So
   `1 − D` is a potential that falls geometrically on negative-capture steps. But it can go to 0
   (asymmetric triples with no solutions exist), so it does not bound the number of steps.
3. *Random-subspace average* (section 3). Some `K` always has `D_K ≥ D(3^r − 1)/(3ⁿ − 1)`, so the
   increment branch is available at codim `r = n − O(log(L/D))`. That beats nothing unless
   `n = O(L)`, i.e. it is the trivial regime.
4. *Energy increment.* The coset energy `∑ (density)²` never decreases under refinement and is at
   most `α`. In branch 2 the densities stay in `[(1−β)α, (1+δ)α]` (bookkeeping lemmas), so the
   energy changes by `O(δ α²)` per step. That gives no bound better than `1/δ` steps, and `δ = √D_K`
   can be tiny.
5. *Relative-density bookkeeping* (Lean pieces, round 9). Densities stay in a band at a cost
   `θ = 1 − O(δ/β)` per step. Over `s` steps the product of the `θ`s must stay bounded below,
   so `∑ δᵢ/βᵢ = O(1)`. This is compatible with many steps only if the captures `D_K` are summable.
6. *Spectral counting (Chang/Bohr).* With `K^⊥` = span of the `ρ`-large spectrum, `ρ = αD/4`,
   `D_K ≥ D/2` (Parseval tail bound). Chang bounds that span by `O(ρ^{-2} L)`, so one step at
   codim `O(L/(αD)²)` always takes branch 1. The issue is the `α^{-2}`; in the Bohr-set literature
   it is reduced only via Kelley–Meka-type almost-periodicity, which yields codim `poly(L)` with a
   constant gain (the known benchmark), not `O(L)`.
7. *Lev/threshold extremes.* Lev's sets capture at exactly the average rate, yet have a factor-3
   coset increment at codim `≈ 0.63L` (via quadrics, not via `D_K`). So `D_K` can be tiny while
   large increments exist: the √D_K branch is a lossy certificate (round 7, angle 6).
   **A proof of the linear form of E‴ cannot come from `D_K` alone on such sets.** Any bound on
   repeats must use more than captured deficiency.
8. *Cubic vs quadratic certificate.* Since `D_K` is the signed cubic mass on `K^⊥`, a quadratic
   certificate (energy `∑_{K^⊥} |μ̂|²`) is always larger. Combining `D_K` with energy (e.g.
   `max(√D_K, energy-based gain)`) avoids the Lev failure, but the energy branch is the classical
   Meshulam/Chang route, with its `α^{-2}`.
9. *Asymmetric iteration closes* (Lean, rounds 8–9). The class "triples of sets with densities in
   a band and relative deficiency `D`" is mapped to itself by both branches. So the iteration is
   well defined; only the step count is missing.
10. *Detector evidence.* None of the three detectors can test gains `≈ D/L` at `n ≤ 16`; the
    bottleneck is statistical (15–20 points per shifted overlap at cap density), so more compute
    (including a GPU) does not help.
11. *Integer side.* Unchanged, exponent **1/6**. The linear form of E‴ is **open**. Angle 7 shows
    that `D_K` by itself is the wrong potential for Lev-type sets.

## Concrete next steps

1. Route B as stated is ruled out (threshold-set obstruction). The `KmStepSupply` reduction
   still applies to any step with `M ≲ u³`, whatever its proof.
2. Most promising: the spectral dichotomy above. First check in `𝔽₃ⁿ` whether "no cheap
   spectral increment" forces a non-Gaussian `g` with a cheaper sifted pair.
3. Route A and idea 10 are blocked by the sphere-state barrier (section above): local
   iterations are capped at exponent `1/(2 + log_u M)`. Remaining levers: a smaller rank
   increment `M` per step, a global argument, or removing Raghavan's `log log` (constant
   per-step radius loss).
4. Rank growth `M`: the sifted-pair → Croot–Sisask pipeline is capped at `M ~ u⁴` on threshold
   sets (section above). Candidates: Croot–Sisask with relative doubling, or a direct energy
   step. Any such step plugs into `km_card_lt_exp_pow_of_supply`.
5. E″ is refuted (Lev's cap sets, formalized). E‴ is proved in Lean for every anisotropic
   quadratic graph, and (fourth round) for every 3AP-**deficient** quadratic graph in any
   dimension (`deficientGraph_increment`, codim `≤ L + log(1/D) + O(1)` independent of `n`). The
   codimension ceiling is in Lean. For general sets, the "combine" half (`levelSet_increment` +
   bias lemma) is in Lean. The open half is: deficiency ⇒ density `(1+η)α` on a biased quadric
   level set (angle 2: quadratic structure of Fourier phases). General E‴ is open, and the integer
   exponent stays 1/6. Next: (i) the joint bias lemma (`t` forms, common totally singular
   subspace); (ii) test the dual-phase conjecture numerically on greedy caps and noisy graphs.
   Round 7: slice detector (rank ≤ 6) finds nothing above baseline on caps at n = 14..16; captured
   deficiency (`exists_coset_increment_of_captured`) restates E‴ linearly. Next: a U³-style
   detector for rank up to 2L, and the weak-signal power test.
