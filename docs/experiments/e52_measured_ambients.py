"""e52 (BJ §59): superlevel sets as ambients, and the cost of their almost-periods.

Part 1 (Z/N, N odd). For a set A with h = N 1_A∘1_A / |A|^2 (mean 1) let E = {h >= 1 + eps/2}.
Reported per A:
* nu(E) and the measurement cost c_E = log(1/nu(E)), against L = log(1/alpha);
* the increment on translates of E: max_x |A ∩ (x+E)| / (alpha |E|) and the average over a in A;
* the relative 3AP density of E: N^2 #3AP(E) / |E|^3 (trivial ones removed), ~1 for a random set;
* closure <1_E*1_E, 1_E>/|E|^2 (an approximate group has this of order 1);
* the almost-period set T (and its cost at eta = 0.5) = {t : |E Δ (E+t)| <= eta |E|} and its cost c_T = log(N/|T|);
* CV = coefficient of variation over y in E of (1_E*1_E)(2y): the "linear term" of a one-scale
  3AP count in the ambient E (it is not small even for an interval, which is why two-scale counts,
  x in E and d in T, are used).
Part 2 (product Gaussian ambient on R^d, width 1). AP_eta = {t : TV(nu, nu + t) <= eta} is the
ball |t| <= 2 z, z = Phi^{-1}((1+eta)/2). Cost = entropy log-volume of nu minus log-volume of the
ball, per dimension. It grows like (1/2) log d, while the Rudin/Chang lower bound of §59.5 is
linear in d (constant per dimension).
"""
import numpy as np, itertools
from math import lgamma, log, pi, e
from statistics import NormalDist
rng = np.random.default_rng(52)

def behrend(N, M, d):
    pts = np.array(list(itertools.product(range(M), repeat=d)), dtype=np.int64)
    r = (pts ** 2).sum(1); vals, cnt = np.unique(r, return_counts=True)
    sel = pts[r == vals[np.argmax(cnt)]]
    x = (sel * (2 * M) ** np.arange(d)).sum(1); assert 2 * x.max() < N
    return np.unique(x)

def greedy(N):
    inv2 = pow(2, -1, N); inA = np.zeros(N, bool); A = []
    for x in rng.permutation(N):
        if all(not (inA[(2*a - x) % N] or inA[(2*x - a) % N] or inA[((a + x)*inv2) % N]) for a in A):
            inA[x] = True; A.append(x)
    return np.array(A)

def bohr2(N, rho, frac):
    a1, a2 = 1, int(rng.integers(2, N))
    x = np.arange(N)
    def nrm(y): f = (y % N) / N; return np.minimum(f, 1 - f)
    B = x[(nrm(a1 * x) <= rho) & (nrm(a2 * x) <= rho)]
    return np.sort(rng.choice(B, max(1, int(frac * len(B))), replace=False))

def conv(f, g):
    return np.rint(np.fft.ifft(np.fft.fft(f) * np.fft.fft(g)).real)

def corr(f):  # (1_A ∘ 1_A)(t) = #{a : a + t in A}
    F = np.fft.fft(f); return np.rint(np.fft.ifft(np.abs(F) ** 2).real)

def report(name, A, N, eps=0.5, eta=0.2):
    ind = np.zeros(N); ind[A] = 1; a = len(A); alpha = a / N; L = log(1 / alpha)
    h = corr(ind) * N / a ** 2
    E = np.nonzero(h >= 1 + eps / 2)[0]; e1 = np.zeros(N); e1[E] = 1; m = len(E)
    cE = log(N / m)
    dens = conv(ind, e1[(-np.arange(N)) % N])   # dens[x] = |A ∩ (x + E)|
    inc_max = dens.max() / (alpha * m); inc_avg = dens[A].mean() / (alpha * m)
    E2 = conv(e1, e1)
    dil = np.zeros(N); dil[(2 * E) % N] = 1
    n3 = (E2 * dil).sum() - m                   # #{(x,y,z) in E^3 : x+z = 2y}, minus trivial
    rel3 = n3 * N / m ** 3 if m > 1 else float('nan')
    clos = (E2 * e1).sum() / m ** 2
    ce = corr(e1)                                   # |E Δ (E+t)| = 2(|E| - |E∩(E+t)|)
    T = np.nonzero(m - ce <= eta * m / 2)[0]; cT = log(N / len(T))
    cT5 = log(N / len(np.nonzero(m - ce <= 0.5 * m / 2)[0]))
    mid = E2[(2 * E) % N]; cv = mid.std() / mid.mean()
    print(f"{name:10s} N={N:6d} |A|={a:5d} L={L:5.2f} |E|={m:6d} c_E={cE:5.2f} "
          f"inc_max={inc_max:5.2f} inc_avgA={inc_avg:5.2f} rel3AP(E)={rel3:6.2f} "
          f"closure={clos:5.3f} |T|={len(T):5d} c_T={cT:5.2f} c_T(.5)={cT5:5.2f} CV={cv:4.2f}")

if __name__ == "__main__":
    print("Part 1: E = {h >= 1 + eps/2}, eps = 0.5; T = almost-periods of E at eta = 0.2")
    N = 20011
    report("interval", np.arange(int(0.05 * N)), N)
    report("bohr2", bohr2(N, 0.12, 0.5), N)
    report("bohr2-thin", bohr2(N, 0.12, 0.1), N)
    report("behrend", behrend(N, 4, 4), N)
    report("behrend3", behrend(N, 6, 3), N)
    report("random", np.sort(rng.choice(N, int(0.05 * N), replace=False)), N)
    for N2 in (2003, 4001):
        report("greedy", greedy(N2), N2)
    print("\nPart 2: product Gaussian ambient on R^d; per-dimension cost of AP_eta")
    for eta in (0.1, 0.2, 0.5):
        z = NormalDist().inv_cdf((1 + eta) / 2); row = []
        for d in (1, 4, 16, 64, 256, 1024, 4096):
            logvol_ball = d / 2 * log(pi) + d * log(2 * z) - lgamma(d / 2 + 1)
            cost = d / 2 * log(2 * pi * e) - logvol_ball
            row.append(f"d={d}: {cost / d:5.2f}")
        print(f"eta={eta}: " + "  ".join(row) + "   [(1/2)log d at d=4096: "
              f"{0.5 * log(4096):.2f}]")
