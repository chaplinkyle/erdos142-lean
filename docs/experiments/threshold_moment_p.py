"""How large must the Hoelder-lifting moment p be for threshold sets in F_3^k?

A = {x in F_3^k : #zeros(x) <= th}, with alpha = 2^-u and k = C0 u^3 (the 'lo' threshold sets,
whose 3AP count is a constant factor below alpha^3; see threshold_3ap_density.py).
f = mu_A o mu_A depends only on the weight w of x, so ||f||_p and ||f - 1||_p are exact sums.
We report the least p with ||f||_p >= 1 + 2^-3 and with ||f - 1||_p >= 1/2, against
L = ln(1/alpha). The Kelley-Meka step uses p = O(L).
"""
import numpy as np
from scipy.stats import binom
from scipy.special import logsumexp

def run(u, C0):
    k = int(C0 * u ** 3)
    cdf = binom.cdf(np.arange(k + 1), k, 1 / 3)
    th = int(np.argmax(cdf >= 2.0 ** -u)) - 1
    alpha = cdf[th]
    f = np.zeros(k + 1)
    for w in range(k + 1):
        x = np.arange(w + 1)
        bx = binom.pmf(x, w, 1 / 3)
        s = np.arange(w + 1)
        Fm = binom.cdf(s[None, :], (w - x)[:, None], 0.5) * (x[:, None] <= s[None, :])
        G = bx @ Fm                       # G[s] = P(X <= s, Y <= s)
        j = np.arange(k - w + 1)
        bj = binom.pmf(j, k - w, 1 / 3)
        sidx = th - j
        ok = sidx >= 0
        Gs = np.where(sidx > w, 1.0, G[np.clip(sidx, 0, w)])
        f[w] = (bj[ok] * Gs[ok]).sum() / alpha ** 2
    lw = binom.logpmf(np.arange(k + 1), k, 2 / 3)
    L = np.log(1 / alpha)
    def norm(g, p):
        with np.errstate(divide="ignore"):
            return np.exp(logsumexp(lw + p * np.log(np.abs(g) + 1e-300)) / p)
    ps = np.arange(1, 40 * int(L) + 2)
    p1 = next((p for p in ps if norm(f, p) >= 1.125), None)
    p2 = next((p for p in ps if norm(f - 1, p) >= 0.5), None)
    print(f"u={u} C0={C0} k={k} L=ln(1/a)={L:.2f} min p(||f||>=1.125)={p1} "
          f"min p(||f-1||>=1/2)={p2} ratios {p1 / L if p1 else None:.2f} {p2 / L if p2 else None:.2f}")

if __name__ == "__main__":
    for u, C0 in ((3, 4), (4, 4), (5, 4), (6, 4), (4, 16), (5, 16)):
        run(u, C0)
