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

## Route A (alternative): telescoping radii

Keep old frequencies at radius ≥ ρ₀/2 over all steps and give only new frequencies radius
c/M; then log|G| ~ D log M ~ u⁵ log u. Missing: transferring the increment found at the narrow
scale `κ/d` (needed for `B + B' ≈ B`) to a Bohr set that is not narrowed in the old
frequencies.

## Concrete next steps

1. Route B as stated is ruled out (threshold-set obstruction). The `KmStepSupply` reduction
   still applies to any step with `M ≲ u³`, whatever its proof.
2. Most promising: the spectral dichotomy above. First check in `𝔽₃ⁿ` whether "no cheap
   spectral increment" forces a non-Gaussian `g` with a cheaper sifted pair.
3. Route A (telescoping radii) is independent of this obstruction. It attacks the radius loss,
   not M, and on its own would give `1/5` up to `log log` for the integers, since the `𝔽₃ⁿ`
   analogue already has `1/5` (`kelley_meka_zmod3_5`).
