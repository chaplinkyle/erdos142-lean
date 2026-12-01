"""e43: is the u^{-O(1)} linear-forms condition met in the middle window, and how wide are the
almost periods of f * f for f = 1_A nu <= nu?  (docs/BIGJUMP_GENERAL.md §35)

On Z/N with nu = (1_A * beta_w)/mean (Gaussian beta_w), psi = nu - 1, u = log(1/alpha):
  eta    = max_{xi != 0} |nu^(xi)|, against the §33 moment threshold 1/(u sqrt V);
  E4     = sum_{xi != 0} |nu^(xi)|^4 (= ||nu||_{U^2}^4 - 1), and E4/(eta^2 V) <= 1 (Lean
           sum_pow_four_le_sq_mul);
  mom    = (1/p) log E_h (nu o nu)(h)^p with p = ceil(u), the KM unbalancing moment of nu;
  err(F) = ||F(.+t) - F||_2 / ||F||_2 at t = 1, w/4, w, for F = nu*nu and F = f*f with
           f = 1_A nu <= nu (t = 1 is the sampling-noise floor).
"""
import numpy as np

rng = np.random.default_rng(43)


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


def errs(F, w):
    nrm = np.linalg.norm(F)
    return [np.linalg.norm(np.roll(F, t) - F) / nrm for t in (1, int(w // 4), int(w))]


def analyse(name, ind, w):
    n = ind.size
    a = ind.astype(float)
    alpha = a.mean()
    u = np.log(1 / alpha)
    fr = np.fft.fftfreq(n)
    bh = np.exp(-2 * (np.pi * w * fr) ** 2)
    fa = np.fft.fft(a)
    nuh = fa * bh / fa[0].real
    nu = np.real(np.fft.ifft(nuh))
    nu = nu / nu.mean()
    v = nu[ind].mean() - 1
    c = np.abs(nuh[1:])
    eta = c.max()
    e4 = (c ** 4).sum()
    p = int(np.ceil(u))
    auto = np.real(np.fft.ifft(np.abs(np.fft.fft(nu)) ** 2)) / n
    mom = np.log(np.mean(auto ** p)) / p
    f = a * nu
    conv = lambda g: np.real(np.fft.ifft(np.fft.fft(g) ** 2))
    en, ef = errs(conv(nu), w), errs(conv(f), w)
    print(f"{name:28s} {alpha:.4f} {v:6.3f} {eta:.4f} {1 / (u * np.sqrt(v)):.4f} "
          f"{e4:.2e} {e4 / (eta ** 2 * v):.3f} {mom:6.3f}  "
          + " ".join(f"{e:.3f}" for e in en) + "  " + " ".join(f"{e:.3f}" for e in ef))


def main():
    n = 1 << 20
    x = np.arange(n)
    w = n / 1024
    print(f"e43. N = {n}, w = {w:.0f}")
    print("   family                     alpha     V    eta   thresh     E4  E4/eta2V   mom "
          " nu*nu: t=1  w/4   w   f*f: t=1  w/4   w")
    analyse("random 0.02", rng.random(n) < 0.02, w)
    k = 512
    fld = np.zeros(n)
    for ctr in rng.uniform(0, n, size=k):
        dd = (x - ctr + n / 2) % n - n / 2
        fld += np.exp(-(dd / (n / k / 4)) ** 2)
    hi = fld >= np.median(fld)
    analyse("random, blob contrast 2", (rng.random(n) < 0.02) & (hi | (rng.random(n) < .5)), w)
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
