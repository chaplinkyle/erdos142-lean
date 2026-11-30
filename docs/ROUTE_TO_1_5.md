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

## Route B: one-sided sifting (the open step)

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

## Route A (alternative): telescoping radii

Keep old frequencies at radius ≥ ρ₀/2 over all steps and give only new frequencies radius
c/M; then log|G| ~ D log M ~ u⁵ log u. Missing: transferring the increment found at the narrow
scale `κ/d` (needed for `B + B' ≈ B`) to a Bohr set that is not narrowed in the old
frequencies.

## Concrete next steps

1. Prove the missing lemma in the no-spike regime (start in `𝔽₃ⁿ`, where it would give
   exponent `1/4` for the Kelley–Meka method — a good test of whether it can be true).
2. If proved, plug it in: a step with `M ≲ u³` instantiates `KmStepSupply`, and
   `km_card_lt_exp_5_of_supply` gives the group bound; the integer transfer is a copy of
   `Roth6`.
