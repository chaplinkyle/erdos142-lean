"""e44: Bogolyubov in a Gaussian sampling measure (docs/BIGJUMP_GENERAL.md §36)

On Z/N, gamma = Gaussian of width lam centred at a random point, mu = 1_X gamma / sum, and
F = mu * mu * mu~ * mu~ (supported on 2X - 2X), F^ = |mu^|^4. Ambient ball: |xi| <= K/(2 pi lam),
K = 3. E_lo / E_hi = 4-energy of mu inside / outside the ball; E_hi' = E_hi after removing the
n_new outside frequencies with |mu^| >= eta |mu^(0)|, eta = 0.1 ("new directions").
cov(c) = F(c lam) / F_amb(c lam), with F_amb the same for mu = gamma (normalised by F(0)): the
constant-shrink Bogolyubov ratio. X = A, a sift A cap (A + s) (|s| <= w), and a random set of
the same density as A under gamma, and a level set L = {x : |A cap [x, x + w)| >= alpha w} (a
proxy for KM's level sets of 1_A o 1_A). r = sigma^2 M (sigma = density of A under gamma,
M = sum gamma) sets the sampling-noise share ~1/r of E_hi.
"""
import numpy as np

rng = np.random.default_rng(44)
K, ETA = 3.0, 0.1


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


def stats(ind, gam, lam):
    n = ind.size
    mu = ind * gam
    mu = mu / mu.sum()
    fr = np.fft.fftfreq(n)
    m4 = np.abs(np.fft.fft(mu)) ** 4
    ball = np.abs(fr) <= K / (2 * np.pi * lam)
    elo, ehi = m4[ball].sum(), m4[~ball].sum()
    big = (~ball) & (m4 >= ETA ** 4 * m4[0])
    ehi2 = m4[(~ball) & ~big].sum()
    F = np.real(np.fft.ifft(m4))
    return elo, ehi, big.sum(), ehi2, F


def analyse(name, ind, w, lam, span):
    n = ind.size
    x = np.arange(n)
    c0 = rng.integers(span // 4, 3 * span // 4)
    dd = (x - c0 + n // 2) % n - n // 2
    gam = np.exp(-dd ** 2 / (2 * lam ** 2))
    _, _, _, _, Fa = stats(np.ones(n), gam, lam)
    alpha = ind[:span].mean()
    cnt = np.convolve(np.concatenate([ind, ind[:int(w)]]).astype(float), np.ones(int(w)),
                      "valid")[:n]
    sig = (ind * gam).sum() / gam.sum()
    sets = [("A", ind), ("random", rng.random(n) < sig), ("L", cnt >= alpha * w)]
    out = []
    for lab, X in sets:
        elo, ehi, nb, ehi2, F = stats(X, gam, lam)
        cov = [(F[int(c * lam)] / F[0]) / (Fa[int(c * lam)] / Fa[0]) for c in (0.25, 0.5)]
        out.append(f"{lab}: {ehi / elo:6.3f} {nb:3d} {ehi2 / elo:6.3f} {cov[0]:.2f} {cov[1]:.2f}")
    r = sig ** 2 * gam.sum()
    print(f"{name:20s} lam={lam:6.0f} r={r:7.1f} " + " | ".join(out))


def main():
    n = 1 << 20
    x = np.arange(n)
    w = n / 1024
    print(f"e44. N = {n}, w = {w:.0f}, K = {K}, eta = {ETA}")
    print("per X: E_hi/E_lo  n_new  E_hi'/E_lo  cov(1/4) cov(1/2)")
    fams = []
    fams.append(("random 0.02", rng.random(n) < 0.02, w, n))
    k = 512
    fld = np.zeros(n)
    for ctr in rng.uniform(0, n, size=k):
        dd = (x - ctr + n / 2) % n - n / 2
        fld += np.exp(-(dd / (n / k / 4)) ** 2)
    hi = fld >= np.median(fld)
    fams.append(("blob contrast 2", (rng.random(n) < 0.02) & (hi | (rng.random(n) < .5)), w, n))
    ind = np.ones(n, dtype=bool)
    for j in range(6):
        band = 0.3 * (0.25 ** j)
        mask = np.exp(-((np.abs(np.fft.fftfreq(n)) - band) ** 2) / (2 * (band / 4) ** 2))
        h = np.real(np.fft.ifft(np.fft.fft(rng.standard_normal(n)) * mask))
        ind &= h > np.quantile(h, 0.4)
    fams.append(("multiscale diffuse", ind, w, n))
    g = np.zeros(n, dtype=bool)
    g[greedy_3ap_free(1 << 17)] = True
    fams.append(("greedy 3AP-free", g, w / 8, 1 << 17))
    for name, ind, ww, span in fams:
        for lam in (4 * ww, 16 * ww):
            analyse(name, ind, ww, lam, span)


if __name__ == "__main__":
    main()
