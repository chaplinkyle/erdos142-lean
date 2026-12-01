"""Round 21 (BIGJUMP_GENERAL §16): translates vs covariant (Mehler) moves relative to a Gaussian ambient.

Units: rho = 1, ambient nu = N(0, I_d), w = nu * nu = N(0, 2 I_d).
(A) Ambient-relative invariance for a thin shell. f = law of a + a' (a, a' uniform on the sphere
    |a| = sqrt d), h = f / w (a radial function). D = E_{z ~ w} |h(move(z)) - h(z)|, with
    move = translate z + t, t ~ N(0, x^2 I) (relative width x), or the Mehler move
    sqrt(1 - x^2) z + x * sqrt2 * g, g ~ N(0, I), which preserves w.
(B) Counting barrier. A = window {| |z| - sqrt d | <= 2/sqrt2} (radial +-2 sd of nu). Fraction of
    3APs (x, x + e, x + 2e), x ~ nu|A, e ~ N(0, s^2 I), with x + e and x + 2e also in A. Compared
    with a radially flat ambient: |x|^2 uniform on [d/2, 3d/2], A = that annulus.
Run: python3 e26_ambient_periods.py   (under a minute; numpy + scipy)
"""
import numpy as np
from scipy.special import gammaln
from scipy.stats import chi2

rng = np.random.default_rng(0)
n = 200000

def logh(r, d):
    u = r**2 / (2 * d) - 1
    ok = np.abs(u) < 1
    lc = gammaln(d / 2) - 0.5 * np.log(np.pi) - gammaln((d - 1) / 2)
    lf = lc + (d - 3) / 2 * np.log1p(-np.minimum(u**2, 1 - 1e-300)) - np.log(d)   # density of r, / r
    lw = chi2.logpdf(r**2 / 2, d)                                                 # density of r, / r
    return np.where(ok, lf - lw, -np.inf)

def part_a():
    print("(A) E_w|h(move z) - h(z)|  [translate | Mehler]")
    xs = (0.02, 0.05, 0.1, 0.2, 0.4)
    print("      d  " + "  ".join(f"x={x:<5}" for x in xs))
    for d in (100, 1000, 10000):
        r2 = 2 * rng.chisquare(d, n)
        r = np.sqrt(r2)
        h0 = np.exp(logh(r, d))
        row_t, row_m = [], []
        for x in xs:
            N, c2 = rng.standard_normal(n), rng.chisquare(d, n)
            rt = np.sqrt(r2 + 2 * r * x * N + x**2 * c2)
            row_t.append(np.mean(np.abs(np.exp(logh(rt, d)) - h0)))
            rm = np.sqrt((1 - x**2) * r2 + 2 * x**2 * c2 + 2 * np.sqrt(1 - x**2) * x * np.sqrt(2) * r * N)
            row_m.append(np.mean(np.abs(np.exp(logh(rm, d)) - h0)))
        print(f"  {d:6d}  " + "  ".join(f"{a:.2f}|{b:.2f}" for a, b in zip(row_t, row_m)))

def part_b():
    print("(B) fraction of 3APs from A staying in A  [Gaussian window | radially flat annulus]")
    ss = (0.05, 0.1, 0.2, 0.3, 0.5)
    print("      d  " + "  ".join(f"s={s:<5}" for s in ss))
    for d in (100, 1000, 10000):
        r2 = rng.chisquare(d, 4 * n)
        r = np.sqrt(r2)
        inw = np.abs(r - np.sqrt(d)) <= np.sqrt(2)
        r, r2 = r[inw][:n], r2[inw][:n]
        q2 = rng.uniform(d / 2, 3 * d / 2, n)
        q = np.sqrt(q2)
        rowg, rowf = [], []
        for s in ss:
            N, c2 = rng.standard_normal(n), rng.chisquare(d, n)
            y = np.sqrt(r2 + 2 * r * s * N + s**2 * c2)
            z = np.sqrt(r2 + 4 * r * s * N + 4 * s**2 * c2)
            win = lambda v: np.abs(v - np.sqrt(d)) <= np.sqrt(2)
            rowg.append(np.mean(win(y) & win(z)))
            y2 = q2 + 2 * q * s * N + s**2 * c2
            z2 = q2 + 4 * q * s * N + 4 * s**2 * c2
            ann = lambda v: (v >= d / 2) & (v <= 3 * d / 2)
            rowf.append(np.mean(ann(y2) & ann(z2)))
        print(f"  {d:6d}  " + "  ".join(f"{a:.2f}|{b:.2f}" for a, b in zip(rowg, rowf)))

if __name__ == "__main__":
    part_a()
    part_b()
