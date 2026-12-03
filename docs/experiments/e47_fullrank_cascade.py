"""e47: can a 3AP-free set carry a coherent full-rank faint cascade?
(docs/BIGJUMP_GENERAL.md §40)

On Z/N, a rank-R cascade is a Riesz product over R incommensurate rays, each with J
lacunary tones 2^j f_r. Compare:
  density            the multi-ray Riesz function itself
  bernoulli          Bernoulli(clip(α * density))
  randphase          Bernoulli of a random-phase sum of the same tones
  greedy-on-riesz    a greedy 3AP-free subset of the Riesz superlevel, in [0, 2^17)
  greedy 3AP-free    baseline
  random             baseline

Report: 3AP = Λ/(α³ N²); pk = mean |hat| at the R*J designed tones; share = their
4-energy share; rays = number of the R rays that have mean |hat| at least half of pk
(an effective-rank count: Chang's span dimension is this, once, not once per level).
"""
import numpy as np

rng = np.random.default_rng(47)
J = 6
R = 8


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


def tones(n, bases):
    out = []
    for f in bases:
        for j in range(J):
            out.append((2 ** j * f) % n)
    return np.array(out)


def riesz(n, bases, eps):
    x = np.arange(n)
    p = np.ones(n)
    for f in bases:
        for j in range(J):
            p *= 1 + eps * np.cos(2 * np.pi * ((2 ** j * f) % n) * x / n)
    p = np.clip(p, 0, None)
    return p / p.mean()


def randphase_dens(n, bases, eps):
    x = np.arange(n)
    ntones = J * len(bases)
    p = 1 + (eps / np.sqrt(ntones)) * sum(
        np.cos(2 * np.pi * ((2 ** j * f) % n) * x / n + rng.uniform(0, 2 * np.pi))
        for f in bases for j in range(J))
    p = np.clip(p, 0, None)
    return p / p.mean()


def stats(weight, freqs, bases, n):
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
    pk = peaks.mean()
    share = e4[freqs].sum() / tot if tot > 0 else 0
    ray_means = []
    for i, _f in enumerate(bases):
        ray_means.append(peaks[i * J:(i + 1) * J].mean())
    rays = int(sum(m >= 0.5 * pk for m in ray_means)) if pk > 0 else 0
    return alpha, ratio, pk, share, rays, np.array(ray_means)


def main():
    n = 1 << 20
    lam = 16 * (n / 1024)
    f0 = int(n / lam)
    # R incommensurate bases, all near the coarse scale 1/lam
    primes = [0, 3, 5, 7, 11, 13, 17, 19]
    bases = [f0 + p for p in primes[:R]]
    freqs = tones(n, bases)
    alpha0 = 0.02
    print(f"e47. N = {n}, R = {R}, J = {J}, bases = {bases}")
    print("3AP = Λ/(α³ N²); pk = mean |hat| on the R·J tones; rays = #rays with mean |hat| ≥ pk/2")
    g = np.zeros(n)
    g[greedy_3ap_free(1 << 17)] = 1
    for eps in (0.10, 0.25):
        print(f"-- ε = {eps:.2f} --")
        rz, rp = riesz(n, bases, eps), randphase_dens(n, bases, eps)
        U = rz >= np.median(rz)
        gr = np.zeros(n)
        gr[g.astype(bool) & U] = 1
        rows = [
            ("density (Riesz fn)", rz),
            ("riesz Bernoulli", (rng.random(n) < np.clip(alpha0 * rz, 0, 1)).astype(float)),
            ("randphase Bernoulli", (rng.random(n) < np.clip(alpha0 * rp, 0, 1)).astype(float)),
            ("greedy-on-riesz", gr),
        ]
        if eps == 0.25:
            rows.append(("random", (rng.random(n) < alpha0).astype(float)))
            rows.append(("greedy 3AP-free", g))
        for name, wt in rows:
            a, ratio, pk, share, rays, rm = stats(wt, freqs, bases, n)
            rml = " ".join(f"{v:.3f}" for v in rm)
            print(f"  {name:22s} α={a:.4f} 3AP={ratio:6.3f}  pk={pk:.4f} share={share:.3f} "
                  f"rays={rays}/{R}  ray-means {rml}")


if __name__ == "__main__":
    main()
