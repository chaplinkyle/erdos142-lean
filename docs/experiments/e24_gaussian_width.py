"""Round 20 (BIGJUMP_GENERAL §14): width-preserving vs width-shrinking steps on shell/sphere sets.

(A) Thin Gaussian shell S = {x in R^d : ||x| - rho*sqrt(d)| <= eta*rho}, ambient N(0, rho^2 I).
    Density alpha under the ambient, and the best density on a translate x0 + N(0, (c*rho)^2 I)
    (|x0| optimised), computed exactly with the noncentral chi-square law. Also the density on the
    centred narrower Gaussian (fixed centre).
(B) Exact sphere A = {x in {0..M-1}^d : |x|^2 = R^2} (3AP-free as a digit set).
    Relative energy gain of A over the box for (i) one linear form mod q (a 'new frequency' with
    old widths unchanged): P_A(w.(x-y) = 0 mod q) * q, and (ii) a Gaussian old-width kernel of
    relative width c: E_A[exp(-|x-y|^2/(2 c^2 M^2))] / E_box[same].
Run: python3 e24_gaussian_width.py   (about a minute; numpy + scipy)
"""
import numpy as np
from scipy.stats import ncx2, chi2

def shell(d, eta=0.05):
    lo, hi = (np.sqrt(d) - eta) ** 2, (np.sqrt(d) + eta) ** 2   # in units of rho^2
    alpha = chi2.cdf(hi, d) - chi2.cdf(lo, d)
    out = []
    for c in (0.7, 0.5, 0.3, 0.1):
        best = 0.0
        for r0 in np.linspace(0, np.sqrt(d), 400):
            lam = (r0 / c) ** 2
            p = ncx2.cdf(hi / c**2, d, lam) - ncx2.cdf(lo / c**2, d, lam) if lam > 0 else \
                chi2.cdf(hi / c**2, d) - chi2.cdf(lo / c**2, d)
            best = max(best, p)
        fixed = chi2.cdf(hi / c**2, d) - chi2.cdf(lo / c**2, d)
        out.append((c, best / alpha, fixed / alpha))
    return alpha, out

def sphere(d=20, M=8, n=4000, seed=1):
    rng = np.random.default_rng(seed)
    R2 = int(round(d * (M - 1) * (2 * M - 1) / 6))
    pts = []
    while len(pts) < n:
        x = rng.integers(0, M, size=(200000, d))
        pts.extend(x[(x * x).sum(1) == R2][: n - len(pts)])
    A = np.array(pts[:n]); B = rng.integers(0, M, size=(n, d))
    res = {}
    best = (1.0, None)
    trials = [(np.ones(d, int), 2), (np.ones(d, int), 3), (np.ones(d, int), 4)]
    trials += [(rng.integers(0, q, d), q) for q in (2, 3, 5) for _ in range(30)]
    trials += [(np.eye(d, dtype=int)[0], q) for q in (2, 3, 4)]
    for w, q in trials:
        s = (A @ w) % q
        gain = q * sum(np.mean(s == r) ** 2 for r in range(q))
        if gain > best[0]:
            best = (gain, (q, int(w.sum()), int((w != 0).sum())))
    res["best_linear_form_gain"] = best
    def kern(X, c):
        tot, cnt = 0.0, 0
        for i in range(0, n, 500):
            D = ((X[i:i + 500, None, :] - X[None, :, :]) ** 2).sum(-1)
            tot += np.exp(-D / (2 * (c * M) ** 2)).sum(); cnt += D.size
        return tot / cnt
    res["kernel_gain"] = [(c, kern(A, c) / kern(B, c)) for c in (1.0, 0.5, 0.35, 0.25)]
    return res

if __name__ == "__main__":
    for d in (100, 1000, 10000):
        alpha, out = shell(d)
        print(f"shell d={d} alpha={alpha:.3f}",
              " ".join(f"c={c}:best/a={g:.2f},fixed/a={f:.2e}" for c, g, f in out))
    r = sphere()
    print("sphere best linear-form gain:", r["best_linear_form_gain"])
    print("sphere old-width kernel gain:", " ".join(f"c={c}:{g:.2f}" for c, g in r["kernel_gain"]))
