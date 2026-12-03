"""e45: sub-eta 4-energy of mu = 1_X gamma across dyadic levels (docs/BIGJUMP_GENERAL.md §38)

On Z/N, gamma = Gaussian of width lam = 16 w. Ball: |xi| <= K/(2 pi lam), K = 3; level j >= 0 is
the annulus 2^j K/(2 pi lam) < |xi| <= 2^{j+1} K/(2 pi lam). For mu = 1_X gamma / sum (mu^(0) = 1):
  E_P     = 4-energy on the ball plus the outside frequencies with |mu^| >= eta;
  sub(eta)= 4-energy outside the ball on |mu^| < eta, divided by E_P, minus the same for a
            random set of equal gamma-density (the excess that (C'') must bound);
  raw     = sub-eta 4-energy outside the ball / E_P for X itself at eta = 0.1 ((C'') needs <= 1/4);
  lev     = per-level excess at eta = 0.03 for j = 0..7;
  chk     = sub-eta 4-energy / (eta^2 * sub-eta 2-energy) at eta = 0.03 (<= 1, Lean
            sum_filter_pow_four_le).
X = A, the level set L = {x : |A cap [x, x+w)| >= alpha w}, and the KM-type autocorrelation
super-level set T = {t : sum_{x in W} 1_A(x) 1_A(x+t) >= 1.2 alpha |A cap W|} (|W| = 64 w),
centred at t = 0.
"""
import numpy as np

rng = np.random.default_rng(45)
K = 3.0
ETAS = (0.1, 0.03, 0.01)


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


def spec(X, gam):
    mu = X * gam
    mu = mu / mu.sum()
    return np.abs(np.fft.fft(mu))


def profile(c, fr, lam, eta):
    r0 = K / (2 * np.pi * lam)
    out = np.abs(fr) > r0
    sub = out & (c < eta)
    ep = (c[~sub] ** 4).sum()
    tot = (c[sub] ** 4).sum() / ep
    lev = []
    for j in range(8):
        ann = sub & (np.abs(fr) > r0 * 2 ** j) & (np.abs(fr) <= r0 * 2 ** (j + 1))
        lev.append((c[ann] ** 4).sum() / ep)
    chk = (c[sub] ** 4).sum() / (eta ** 2 * (c[sub] ** 2).sum())
    return tot, np.array(lev), chk


def analyse(name, X, gam, lam):
    n = X.size
    fr = np.fft.fftfreq(n)
    sig = (X * gam).sum() / gam.sum()
    R = rng.random(n) < sig
    cx, cr = spec(X, gam), spec(R, gam)
    subs = []
    raw, _, _ = profile(cx, fr, lam, ETAS[0])
    for eta in ETAS:
        tx, _, _ = profile(cx, fr, lam, eta)
        tr, _, _ = profile(cr, fr, lam, eta)
        subs.append(tx - tr)
    _, lx, chk = profile(cx, fr, lam, 0.03)
    _, lr, _ = profile(cr, fr, lam, 0.03)
    lev = " ".join(f"{v:+.3f}" for v in (lx - lr))
    print(f"{name:26s} sig={sig:.3f} raw={raw:.3f} sub: " + " ".join(f"{v:+.3f}" for v in subs)
          + f"  lev: {lev}  chk={chk:.3f}")


def main():
    n = 1 << 20
    x = np.arange(n)
    w = n / 1024
    print(f"e45. N = {n}, w = {w:.0f}, lam = 16w, K = {K}, eta = {ETAS}")
    fams = [("random 0.02", rng.random(n) < 0.02, w, n)]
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
    for name, A, ww, span in fams:
        lam = 16 * ww
        c0 = int(rng.integers(span // 4, 3 * span // 4))
        dd = (x - c0 + n // 2) % n - n // 2
        gam = np.exp(-dd ** 2 / (2 * lam ** 2))
        alpha = A[:span].mean()
        cnt = np.convolve(np.concatenate([A, A[:int(ww)]]).astype(float), np.ones(int(ww)),
                          "valid")[:n]
        L = cnt >= alpha * ww
        W = np.abs(dd) < 32 * ww
        Aw = (A & W).astype(float)
        C = np.real(np.fft.ifft(np.conj(np.fft.fft(Aw)) * np.fft.fft(A.astype(float))))
        T = C >= 1.2 * alpha * Aw.sum()
        d0 = (x + n // 2) % n - n // 2
        gam0 = np.exp(-d0 ** 2 / (2 * lam ** 2))
        analyse(name + " A", A, gam, lam)
        analyse(name + " L", L, gam, lam)
        analyse(name + " T", T, gam0, lam)


if __name__ == "__main__":
    main()
