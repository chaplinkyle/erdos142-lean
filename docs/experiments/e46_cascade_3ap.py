"""e46: is a faint dyadic energy cascade compatible with 3AP-freeness?
(docs/BIGJUMP_GENERAL.md §39)

On Z/N, a J-level cascade of ripples at frequencies 2^j f0 (f0 ≈ N/λ, λ = 16w) is one of:
  riesz      Bernoulli(clip(α * Π_j (1 + ε cos(2π 2^j f0 x / N))))
  randphase  Bernoulli(clip(α * (1 + (ε/√J) Σ_j cos(2π 2^j f0 x / N + φ_j))))
  density    the Riesz product itself, as a [0,1]-valued function (no sampling)
  greedy-on-riesz  a greedy 3AP-free subset of the Riesz superlevel, in [0, 2^17)
  random / greedy 3AP-free  as baselines

Report, for each ε in {0.10, 0.25, 0.40}:
  3AP = Λ/(α³ N²) from the FFT identity (random baseline ≈ 1; 0 for 3AP-free sets);
  pk  = mean of |Â(2^j f0)|/Â(0) over the J designed frequencies (the cascade height);
  share = that J-band's share of the nonzero 4-energy Σ_{ξ≠0} |Â|⁴.
For set-valued A the hat is that of 1_A; for 'density' it is that of the Riesz function.
"""
import numpy as np

rng = np.random.default_rng(46)
J = 8


def greedy_3ap_free(n):
    inA = np.zeros(3 * n, dtype=bool)
    elems = []
    for x in rng.permutation(n):
        if elems:
            a = np.array(elems)
            if inA[2 * a - x + n].any() or inA[2 * x - a + n].any():
                continue
            s = a + x
            if inA[s[s % 2 == 0] // 2 + n].any():
                continue
        elems.append(x)
        inA[x + n] = True
    return np.array(elems)


def stats(weight, freqs):
    n = weight.size
    alpha = weight.mean()
    fa = np.fft.fft(weight)
    k = np.arange(n)
    lam = np.real(np.vdot(fa * fa, fa[(-2 * k) % n]) / n)
    ratio = lam / (alpha ** 3 * n * n) if alpha > 0 else np.nan
    c = np.abs(fa) / (alpha * n)
    e4 = c ** 4
    e4[0] = 0
    tot = e4.sum()
    peaks = c[freqs]
    share = e4[freqs].sum() / tot if tot > 0 else 0
    return alpha, ratio, peaks.mean(), share, peaks


def riesz_density(n, f0, eps):
    x = np.arange(n)
    p = np.ones(n)
    for j in range(J):
        p *= 1 + eps * np.cos(2 * np.pi * ((2 ** j * f0) % n) * x / n)
    p = np.clip(p, 0, None)
    return p / p.mean()


def randphase_density(n, f0, eps):
    x = np.arange(n)
    p = 1 + (eps / np.sqrt(J)) * sum(
        np.cos(2 * np.pi * ((2 ** j * f0) % n) * x / n + rng.uniform(0, 2 * np.pi))
        for j in range(J))
    p = np.clip(p, 0, None)
    return p / p.mean()


def main():
    n = 1 << 20
    w = n / 1024
    lam = 16 * w
    f0 = int(n / lam)
    freqs = np.array([(2 ** j * f0) % n for j in range(J)])
    alpha0 = 0.02
    print(f"e46. N = {n}, lam = {lam:.0f}, J = {J}, f0 = {f0}")
    print("3AP = Λ/(α³ N²); pk = mean |hat| at the J cascade frequencies; share = their 4-energy share")
    g = np.zeros(n, dtype=float)
    g[greedy_3ap_free(1 << 17)] = 1
    for eps in (0.10, 0.25, 0.40):
        print(f"-- ε = {eps:.2f} --")
        rz, rp = riesz_density(n, f0, eps), randphase_density(n, f0, eps)
        rows = [
            ("density (Riesz fn)", rz),
            ("riesz Bernoulli", (rng.random(n) < np.clip(alpha0 * rz, 0, 1)).astype(float)),
            ("randphase Bernoulli", (rng.random(n) < np.clip(alpha0 * rp, 0, 1)).astype(float)),
        ]
        U = rz >= np.median(rz)
        gr = np.zeros(n)
        gr[g.astype(bool) & U] = 1
        rows.append(("greedy-on-riesz", gr))
        if eps == 0.25:
            rows.append(("random", (rng.random(n) < alpha0).astype(float)))
            rows.append(("greedy 3AP-free", g))
        for name, wt in rows:
            a, ratio, pk, share, peaks = stats(wt, freqs)
            pklist = " ".join(f"{v:.3f}" for v in peaks)
            print(f"  {name:22s} α={a:.4f} 3AP={ratio:6.3f}  pk={pk:.4f} share={share:.3f}  "
                  f"pks {pklist}")


if __name__ == "__main__":
    main()
