"""e42: where the scale-w non-flat mass of nu sits, and what sifting does to it
(docs/BIGJUMP_GENERAL.md §33)

On Z/N, nu = (1_A * beta_w)/mean (Gaussian beta_w), V = E_A nu - 1 = sum_{xi != 0} weight(xi)
with weight(xi) proportional to |1_A^(xi)|^2 beta_w^(xi). Coefficient size |nu^(xi)| splits V into
bands (u = log(1/alpha)): large |nu^| >= u^{-3/2}; mid alpha^3 <= |nu^| < u^{-3/2}; small < alpha^3.
Sifting: for 16 shifts s with |s| <= w, A_s = A cap (A + s). Over 0 < |xi| < 1/w we report the
noise-normalised peak z(A) = max |mu_A^| sqrt|A|, the median z(A_s) = max |mu_{A_s}^| sqrt|A_s|,
and the median max |mu_{A_s}^| (KM apply Chang at 1/2).
"""
import numpy as np

rng = np.random.default_rng(42)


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


def analyse(name, ind, w):
    n = ind.size
    a = ind.astype(float)
    na = a.sum()
    alpha = na / n
    u = np.log(1 / alpha)
    fr = np.fft.fftfreq(n)
    bh = np.exp(-2 * (np.pi * w * fr) ** 2)
    fa = np.fft.fft(a)
    coef = np.abs(fa) * bh / na
    wt = np.abs(fa) ** 2 * bh
    wt[0] = 0
    nu = np.real(np.fft.ifft(fa * bh)) / alpha
    v = nu[ind].mean() - 1
    wt = wt / wt.sum() * v
    big = coef >= u ** -1.5
    small = coef < alpha ** 3
    mid = ~big & ~small
    band = (np.abs(fr) > 0) & (np.abs(fr) < 1 / w)
    m0 = (np.abs(fa) / na)[band].max()
    ratios, tops = [], []
    for s in rng.integers(1, int(w) + 1, size=16):
        sft = ind & np.roll(ind, s)
        if sft.sum() == 0:
            continue
        fs = np.abs(np.fft.fft(sft.astype(float)))[band] / sft.sum()
        ratios.append(fs.max() * np.sqrt(sft.sum()))
        tops.append(fs.max())
    print(f"{name:28s} {alpha:.4f} {v:6.3f} {wt[big].sum():6.3f} {wt[mid].sum():6.3f} "
          f"{wt[small].sum():6.3f} {1 / np.sqrt(na):.4f} {m0 * np.sqrt(na):6.1f} {np.median(ratios):6.1f} "
          f"{np.median(tops):.3f}")


def main():
    n = 1 << 20
    x = np.arange(n)
    w = n / 1024
    print(f"e42. N = {n}, w = {w:.0f}")
    print("   family                     alpha     V   V_large  V_mid V_small  noise  "
          "z(A)  z(A_s)  sift max")
    analyse("random 0.02", rng.random(n) < 0.02, w)
    k = 512
    fld = np.zeros(n)
    for ctr in rng.uniform(0, n, size=k):
        dd = (x - ctr + n / 2) % n - n / 2
        fld += np.exp(-(dd / (n / k / 4)) ** 2)
    u = fld >= np.median(fld)
    analyse("random, blob contrast 2", (rng.random(n) < 0.02) & (u | (rng.random(n) < .5)), w)
    d5 = np.stack([(x // 5 ** j) % 5 for j in range(8)], axis=1)
    cosv = np.cos(2 * np.pi * d5 / 5).sum(axis=1)
    analyse("cosine potential (diffuse)", cosv > np.quantile(cosv, 0.95), w)
    ind = np.ones(n, dtype=bool)
    for j in range(6):
        band = 0.3 * (0.25 ** j)
        mask = np.exp(-((np.abs(np.fft.fftfreq(n)) - band) ** 2) / (2 * (band / 4) ** 2))
        h = np.real(np.fft.ifft(np.fft.fft(rng.standard_normal(n)) * mask))
        ind &= h > np.quantile(h, 0.4)
    analyse("multiscale diffuse (6 lv)", ind, w)
    g = np.zeros(n, dtype=bool)
    g[greedy_3ap_free(1 << 17)] = True
    analyse("greedy 3AP-free (2^17 in 2^20)", g, w / 8)


if __name__ == "__main__":
    main()
