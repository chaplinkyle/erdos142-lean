

## §125. Round 65: paying for the level-1 slab; the sign-adapted box; the sifting return measured

Lean: `Erdos142Lean/KelleyMeka/LevelLedger.lean`, 8 theorems, floor 1595 → 1603.

**(1) Three ways to pay for the 1/d loss of `level1_slab` (target a).**
- *Concentration on a batch* (`level1_slab_batch`): take a batch E ⊆ D. If the directions outside E carry
  ≤ t/2 of the level-1 deficit, some direction in E has a slab deficit ≥ t/(4|E|). For |E| ≍ u⁴ (one Chang
  batch) this is exactly the missing power.
- *Saturation* (`abs_sum_mul_le_coeffs`, `level1_slab_saturated`): if h_j = Σ_m c_m φ_m, then
  |Σ f h_j| ≤ Σ_m |c_m|·|Σ f φ_m|. A direction is saturated when the coefficients along its dilates are ≤ η.
  Saturated outside directions drop out once |D∖E|·η ≤ t/2. The periodic tent has c_m = 8/(π²m²) for odd m,
  so Σ|c_m| = h(0) = 1.
  - The open point is that an η of order t/|D∖E| is still a 1/d condition. Saturation helps only if an
    earlier batch's dilates are actually paid down to that level, which is not yet shown.
- *Weighted ledger* (`half_le_log_one_add`, `exp_log_le_of_gain`): consider a same-rank step with gain 1 + κ
  whose width costs a volume factor C. It satisfies the `card_lt_of_mixed` same-rank clause with
  Cs = 2 log C/κ. For κ ≍ Δ/d this gives Cs ≍ d, so the total same-rank cost is exp(Cs·U) ≍ exp(dU/Δ).
  - That is the same order as R ≍ U/ε KM narrowings, each costing d·log(1/θ). So the weighted ledger does
    not lose more than KM's own narrowing, provided log C = O(1) and κ ≳ Δ/d. The rank side is untouched,
    because the slab is along an old direction.
  - What remains is whether Cs·log(1/α) ≍ dU/Δ fits the floor. With d ≍ Ru⁴, this is the same size as the
    KM width term D·k·log 81·R. Wiring the two into one hypothesis set of `card_lt_of_mixed` is not done.

**(2) The sign-adapted product box (partner R65 item 1).**
- Lean (`box_expand`, `powerset_sum_split`, `box_gain_of_levels`): Σ f∏(1 + g_j) = Σ_{T⊆I} Σ f∏_T g_j,
  split into ∅, singletons and |T| ≥ 2. If the level-1 terms add to ≥ t and the levels ≥ 2 lose ≤ t/2, the
  gain is ≥ t/2, independent of |I|. The partner's identity is checked algebraically. Its use as a density
  needs Σ u∏(1 + g_j) = 1, i.e. product (independent) coordinates; Bohr frames are only approximately
  product.
- Cost (the partner's check): the box has mass ∏ m_j = 4^(−|O|)·2^(−|C|). This was measured at 0.250, 0.063,
  0.016, 0.004 for r = 1–4, all outer. In the ledger it is a costly-clause step of `card_lt_of_mixed` with
  Λ = ∅ and θ = ¼, since widthsW narrows every old width at once, at volume cost 81^(3|Γ|)
  (`card_le_of_widthStep`, k = 3).
  - So hitting all d directions at once costs exactly one KM narrowing and counts toward R. One caveat:
    widthsW uses a uniform θ, while the box mixes widths ½ (centre) and ¼ (outer). Using θ = ¼ throughout
    needs the gain to survive on the centred ¼ sub-box, which is not automatic.
- Numerics (free toys, N = 300007; box gain against a density-matched null run through the same selection,
  and against the best single direction):

| r | box | gain | mass | n | null gain | best one direction |
|---|---|---|---|---|---|---|
| 1 | O | 1.33 | 0.250 | 36001 | 1.01 | 2.53 |
| 2 | OO | 1.56 | 0.063 | 4325 | 1.00 | 2.35 |
| 3 | OOO | 2.10 | 0.016 | 525 | 1.08 | 1.87 |
| 4 | OOOO | 0.87 | 0.004 | 61 | 1.06 | 1.67 |
| 5 | OOOOO | 0.00 | 0.000 | 3 | 1.04 | 1.39 |
| 6 | OOOOOO | 0.00 | 0.000 | 1 | 0.00 | 1.39 |
| 7 | OOOOOOO | nan | 0.000 | 0 | 0.00 | 1.18 |

  - At r = 1–3 the box gains (1.33, 1.56, 2.10) against a null of 1.00–1.08. From r = 4 the box holds
    61, 3, 1 and 0 points: the large-deviation risk is real at this N, since the mass is 4^(−r).
  - At every r the best single direction is larger at this size.
- Per-direction level-1 shares (b65_free): the L_j are spread evenly, with d_eff = (ΣL_j)²/ΣL_j² = 3.00, 3.98,
  4.97, 5.69, 4.19 at r = 3–7. On toys every direction is in one batch, so concentration on a sub-batch is
  not testable here. Even spreading is the case where the box (adding the terms) beats `level1_slab`
  (averaging them).
- ss (r = 5, N = 9565939): the box is empty (n = 0). The digit structure makes the t_j quantiles degenerate.
  The null box has gain 0.99.
- beh (m = 5, d = 6, N = 2000003, own top frequencies; the r = 6 row is partial): beh is centre-rich, so the
  box is all centre (C…C).
  - Box gain 3.35, 2.25, 2.25 at r = 4, 5, 6, with mass 0.137, 0.209, 0.209. The density-matched null gives
    nan (empty box), 1.35, 1.07; the best single direction gives 3.29, 2.20, 2.12.
  - The box mass is far above 2^(−r): A's frame is not product-like here.
  - The box matches or slightly exceeds the best single direction, and is well above the null.

**(3) The sifting return (target b; partner items 2 and 3).**
- drc on beh (N = 20000003, Z_N frame). The first drc run this round used the wrong sign for the slab phase; only the corrected run is used. For each of the top 4 differences s (400 representations each, α_S/α² = 1546):
  - S's keep slab gives G_S = 2.00 (half) and 4.00 (quarter);
  - A's gain on the same slab is 1.42–1.44 (half) and 1.54–1.70 (quarter), the same on P + s;
  - 2-fold sifting gives G_S₂ = 2.00 and G_A = 1.43.
  So on beh S's increment does come back to A at constant ratio, with A keeping 43–70% of S's log-gain.
  However A's own top coefficient already gives G_A = 2.00 (half) and 4.00 (quarter). This is not a dry
  step: A has its own paid slab, confirming the partner's point that the R64 beh numbers did not show the
  gap.
- ss drc (N = 9565939, corrected sign, s = 81 and 531441, 8192 representations each): S is half of A, with
  α_S/α² = 292.
  - On S's half slab, G_S = 2.00 and G_A = 1.00, so the return is α_S·G_S/α = 1.00.
  - On S's quarter slab, G_S = 4.00 and G_A = 2.00, the same on P + s, so the return is 2.00.
  - On ss, S's increment therefore passes fully to A at constant ratio. ss is not dry either (κ_A = 0.85 on
    Z_N).
- KM return on frames (boxkm, B′ = Bohr(G ∪ {ξ_S}, cρ)):
  - free toys r = 1–3 (not dry; κ_A = 0.45, 0.41, 0.32 against null 0.08–0.09): max_x⟨A∘A, 1_(x+B′)⟩/α²
    is 4.0–11.2 against a null of 1.0–1.6; the best translate of A is 6.7–15.1 against a null of 3.9–9.9.
  - Dry toy frames r = 6, 7 (κ_A = 0.124/0.148 against null 0.124/0.157): |B′| = 3–11 points, so this is
    finite size. AA_max is 3.6–4.6 against a null of 3.4–5.1, i.e. not separated.
  - ss r = 5 (κ_A = 0.51, not dry): AA_max is 3.07 against a null of 1.25 at c = ½ and 4.50 against 1.31 at
    c = ¼. The best translate is 3.56 against a null of 4.43.
- Almost-periodicity error E_c (partner item 3): **not measured**. The implementation evaluated f = S∘S on the
  points of S, where f is mostly 0, so the ratio is undefined (beh gave 0.00–10¹¹). The numbers are
  discarded. The correct test, the L^p(μ_(A₁)) error of μ_(A₂)∗(1_S∘…) in KM's normalisation, is the next
  item, together with a genuine dry step.
- beh frames (d = 6; κ_A = 0.67–0.68 against null 0.16–0.18, not dry): AA_max is 1.9–4.1 against a null of
  1.2–2.3 at c = ½ and ¼. The best-translate maximum of A (3.6–10.2) is below the null maximum (3.2–35):
  at α ≈ 0.003, windows of ≥ 20 frame points make the null's maximum noise.

**(4) Density-matched control (target c).** Re-centring the ss frame at random points of A within 400 tries
never reached half the true frame's count: the best was 1280 against 10752. The true frame is a density
extremum of A, so a re-centred control at matched density does not exist for ss at these ranks. The
density-matched null therefore remains a random subset of K at density α, run through the same selection
(boxes, translates).

**(5) Partner checks.**
- The beh r = 5 tent density 1.46α (t₁ = −0.464) and level-≤2 share 0.76 match R64 ✓.
- n24's beh steps had κ₁ = 0.68–0.70 against null999 = 0.17–0.23 (not dry) ✓.
- The box identity holds (Lean, algebraic) ✓.
- The box costs θ = ¼ on all directions at once, the same as one KM narrowing ✓, with the uniform-θ caveat.
- Dead ends are kept as listed: averaging over s on beh, constant-ratio Croot–Sisask as a proof route, U_k
  giving a single slab, per-spell amortisation.

**(6) Not attempted:** FullStep7 (target d); longer beh/ss chains to reach a genuine dry step.

**Precise remaining gap.** On all but O(K/log u) hard-phase steps, one of the following must hold:
1. The box route: on product-like frames the levels ≥ 2 of (r − 1) against the sign-adapted box lose
   ≤ t/2, and the gain survives on a uniform θ = ¼ sub-box. Then `box_gain_of_levels` gives a d-independent
   gain at the cost of one KM narrowing.
2. The slab route: the level-1 deficit concentrates on the current batch (`level1_slab_batch`), or earlier
   batches are saturated to η ≲ t/|D∖E| (`level1_slab_saturated`).
3. On a genuine dry step, the sifting increment of S returns to A at constant ratio. It does on beh, but beh
   is not dry.
4. The step is a big gain.

Prior art: the product expansion ∏(1 + g) = Σ_T ∏_T g, Fourier coefficient bounds, and KM's sifting with
almost periodicity (Kelley–Meka 2023; Bloom–Sisask) are standard. No new result is claimed.
