"""e30: route (b) of §16 -- when is a d^{-1/4} translate-type step paid?  (BIGJUMP_GENERAL §20)

A. Gaussian regularity law: TV(N(0,I_d), N(0,(1+s^2)I_d)) and the exact Hellinger bound, as a
   function of s and d.  Invariance holds iff d s^4 = O(1)  (the l^4 budget sum_i s_i^4).
B. Radial (shell) paid step: A = radial window {| |z|^2 - d | <= w/2} of ambient density alpha in
   N(0,I_d).  Best moved-centre Gaussian z0 + N(0, x^2 I): gain g(x) = max_{z0} P(A)/alpha.
   Paid with C0 = 1 iff g(x) * x >= lambda0.  Checked for d = 1e2 .. 1e4 at fixed alpha.
D. Gaussian scale mixtures nu = int N(0, t^2 I) dpi(t), log t ~ N(0, 0.3^2): TV(nu * N(0,s^2 I), nu)
   is the TV of the radial laws t^2 chi2_d vs (t^2 + s^2) chi2_d; d-free (data processing).
C. Anisotropic budget: allocations with sum s_i^4 <= 1 minimise sum log(1/s_i) at s_i = d^{-1/4}.
Run: python3 e30_route_b.py   (numpy + scipy, seconds).
"""
import numpy as np
from scipy import stats

def part_A():
    print("A  TV(N(0,I), N(0,(1+s^2)I)) [1 - Hellinger affinity lower bound]")
    for d in (100, 1000, 10000):
        row = []
        for s in (0.05, 0.1, 0.2, 0.3, 0.5):
            lam = s * s
            # TV for isotropic Gaussians: via the chi^2 statistic |z|^2 (sufficient)
            t = d * (1 + lam) * np.log(1 + lam) / lam  # density-ratio crossing point
            tv = stats.chi2.cdf(t, d) - stats.chi2.cdf(t / (1 + lam), d)
            bc = np.exp(d * (0.25 * np.log(1 + lam) - 0.5 * np.log(1 + lam / 2)))
            row.append(f"{tv:.2f}[{1 - bc:.2f}]")
        print(f"   d={d:6d}  s=0.05..0.5: " + "  ".join(row))
    print("   d^(1/4) s at TV=1/2:", end="")
    for d in (100, 1000, 10000, 100000):
        lo, hi = 1e-4, 2.0
        for _ in range(60):
            s = (lo + hi) / 2
            lam = s * s
            t = d * (1 + lam) * np.log(1 + lam) / lam
            tv = stats.chi2.cdf(t, d) - stats.chi2.cdf(t / (1 + lam), d)
            lo, hi = (s, hi) if tv < 0.5 else (lo, s)
        print(f"  d={d}: {s * d ** 0.25:.3f}", end="")
    print()

def part_B():
    print("B  radial window, best moved-centre Gaussian: g(x) and g(x)*x")
    for alpha in (0.05, 0.01):
        for d in (100, 1000, 10000):
            # window centred at |z|^2 = d with ambient mass alpha
            lo_, hi_ = 0.0, 10.0 * np.sqrt(d)
            for _ in range(80):
                w = (lo_ + hi_) / 2
                m = stats.chi2.cdf(d + w / 2, d) - stats.chi2.cdf(d - w / 2, d)
                lo_, hi_ = (w, hi_) if m < alpha else (lo_, w)
            a, b = d - w / 2, d + w / 2
            row = []
            for x in (0.02, 0.05, 0.1, 0.2, 0.4):
                # |z0 + x g|^2 = x^2 * ncx2(d, |z0|^2/x^2); scan |z0|^2
                best = 0.0
                for R0 in np.linspace(max(a - x * x * d - 6 * x * np.sqrt(d) * 2, 1e-9),
                                      b, 400):
                    nc = R0 / (x * x)
                    p = stats.ncx2.cdf(b / (x * x), d, nc) - stats.ncx2.cdf(a / (x * x), d, nc)
                    best = max(best, p)
                g = best / alpha
                row.append(f"{g:6.1f}|{g * x:5.2f}")
            print(f"   alpha={alpha:4.2f} d={d:6d}  x=0.02..0.4: " + "  ".join(row))

def part_C():
    print("C  min sum log(1/s_i) s.t. sum s_i^4 <= 1 (isotropic optimum) = (d/4) log d:")
    for d in (100, 1000, 10000):
        print(f"   d={d}: {d / 4 * np.log(d):.0f}  (vs d*log(1/lambda0) for a paid step)")

def part_D():
    print("D  scale mixture: TV(nu * N(0,s^2), nu) (radial laws, Monte Carlo 4e5)")
    rng = np.random.default_rng(3)
    for d in (100, 1000, 10000):
        row = []
        for s_ in (0.05, 0.1, 0.2, 0.3, 0.5):
            n = 400000
            t = np.exp(0.3 * rng.standard_normal(n))
            q = rng.chisquare(d, n)
            # log-radius statistic: log|z|^2 = 2 log t + log chi2_d
            a = 2 * np.log(t) + np.log(q)
            t2 = np.exp(0.3 * rng.standard_normal(n))
            b = np.log(t2 ** 2 + s_ ** 2) + np.log(rng.chisquare(d, n))
            bins = np.linspace(min(a.min(), b.min()), max(a.max(), b.max()), 200)
            ha, _ = np.histogram(a, bins); hb, _ = np.histogram(b, bins)
            row.append(f"{0.5 * np.abs(ha - hb).sum() / n:.3f}")
        print(f"   d={d:6d}  s=0.05..0.5: " + "  ".join(row))


if __name__ == "__main__":
    part_A()
    part_B()
    part_D()
    part_C()
