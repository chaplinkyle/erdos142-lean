"""e39: is the Kelley-Meka (Chang) spectrum of sifted sets inside the coherent spectrum Gamma?
(docs/BIGJUMP_GENERAL.md §29)

On Z/N (N prime). For 1_A let r(h) = #{a in A : a + h in A} and g = r^p. By the dependent random
choice identity (Lean `sum_normSq_siftSet`), the average over shifts s of |FFT(1_{A_s})|^2 is
N * FFT(g): Gamma_theta = {gamma : ghat(gamma) >= theta ghat(0)} is the *average* sifted spectrum.
Kelley-Meka apply Chang to the 1/2-spectrum of one sifted set (A_s, or a Croot-Sisask set,
which is again a sift). We sample sifts with shifts s_i = x0 - a_i (x0, a_i uniform in A; this is
the |A_s|-weighted law) and measure what share of Spec_{1/2}(A_s) \\ {0} lies in Gamma_theta, and
in Gamma_theta + Gamma_theta ("span", two steps).
"""
import numpy as np

rng = np.random.default_rng(38)


def next_prime(n):
    def isp(m):
        if m % 2 == 0:
            return False
        return all(m % q for q in range(3, int(m ** 0.5) + 1, 2))
    while not isp(n):
        n += 1
    return n


def analyse(name, ind, p=2, n_sifts=24):
    n = len(ind)
    A = np.flatnonzero(ind)
    alpha = len(A) / n
    fa = np.fft.fft(ind.astype(float))
    r = np.real(np.fft.ifft(np.abs(fa) ** 2))            # r(h) = #{a : a + h in A}
    r = np.maximum(r, 0)
    ghat = np.real(np.fft.fft(r ** p))
    g0 = ghat[0]
    gam = {th: np.flatnonzero(ghat >= th * g0) for th in (0.5, 0.1, 0.02, 0.005)}
    for th in gam:
        gam[th] = gam[th][gam[th] != 0]
    g1 = gam[0.1]
    if len(g1) <= 1500:
        two = np.unique(np.concatenate([g1, ((g1[:, None] + g1[None, :]) % n).ravel()]))
    else:
        two = None
    sizes, nspec, share = [], [], {th: [] for th in gam}
    share2 = []
    for _ in range(n_sifts):
        x0 = rng.choice(A)
        s = x0 - rng.choice(A, size=p)
        sift = np.ones(n, dtype=bool)
        for si in s:
            sift &= np.roll(ind, si).astype(bool)
        m = int(sift.sum())
        sizes.append(m)
        F = np.abs(np.fft.fft(sift.astype(float)))
        spec = np.flatnonzero(F >= 0.5 * m)
        spec = spec[spec != 0]
        nspec.append(len(spec))
        if len(spec) == 0:
            continue
        for th, G in gam.items():
            share[th].append(np.isin(spec, G).mean())
        if two is not None:
            share2.append(np.isin(spec, two).mean())

    def mean(v):
        return f"{np.mean(v):5.2f}" if v else "  -  "
    hit = sum(1 for v in nspec if v > 0)
    print(f"   {name:24s} {p:2d} {alpha:6.3f} {np.median(sizes):7.0f} {hit:3d}/{n_sifts:<3d}"
          f" {np.max(nspec):6d} {len(gam[0.1]):6d} {len(gam[0.005]):7d}  "
          + " ".join(mean(share[th]) for th in (0.5, 0.1, 0.02, 0.005)) + f"   {mean(share2)}")


def main():
    n = next_prime(1 << 20)
    x = np.arange(n)
    print(f"e39. N = {n}; sifts of order p (24 per family, 400 for unions)")
    print("   family                    p  alpha |A_s|md  spec>0 maxSpec  |G.1| |G.005|  "
          "share in G.5   G.1   G.02  G.005  in G.1+G.1")
    analyse("random 0.05", rng.random(n) < 0.05)
    analyse("interval 0.05", x < 0.05 * n)
    gs = rng.integers(1, n, size=3)
    bohr = np.all(np.abs(((x[:, None] * gs[None, :]) % n) / n - 0.5) > 0.5 - 0.18, axis=1)
    analyse("Bohr set rank 3", bohr)
    d3 = np.stack([(x // 3 ** j) % 3 for j in range(6)], axis=1)
    analyse("partial Salem-Spencer (6)", np.all(d3 <= 1, axis=1) & (x < n // 2))
    d5 = np.stack([(x // 5 ** j) % 5 for j in range(8)], axis=1)
    cosv = np.cos(2 * np.pi * d5 / 5).sum(axis=1)
    analyse("cosine potential (diffuse)", cosv > np.quantile(cosv, 0.95))
    ind = np.ones(n, dtype=bool)
    freqs = np.fft.fftfreq(n)
    for j in range(6):
        band = 0.3 * (0.25 ** j)
        mask = np.exp(-((np.abs(freqs) - band) ** 2) / (2 * (band / 4) ** 2))
        h = np.real(np.fft.ifft(np.fft.fft(rng.standard_normal(n)) * mask))
        ind &= h > np.quantile(h, 0.4)
    analyse("multiscale diffuse (6 lv)", ind)
    for m in (4, 16):
        comp = np.zeros(n, dtype=bool)
        w = 0.05 / m * 2.5
        for gfreq in rng.integers(1, n, size=m):
            comp |= ((x * gfreq) % n) / n < w
        analyse(f"union of {m} rank-1 Bohr", comp, p=3, n_sifts=400)


if __name__ == "__main__":
    main()
