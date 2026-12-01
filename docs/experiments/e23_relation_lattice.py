"""Round 12 / BIGJUMP_GENERAL s.12: relation lattices of Chang-type frequency sets in Z/N.

For a set A in Z/N (N prime) we take the large spectrum Spec_eta(A), extract a greedy dissociated
subset D (the Chang basis, |D| <= Dmax), and study the relation lattice
R(D) = {k in Z^D : sum k_i d_i = 0 mod N}, which has determinant N.  With all widths rho
(Gaussian Bohr measure prod_i theta_rho(d_i x / N), Fourier weight exp(-pi rho^2 |k|^2)):
  * lam1      : shortest LLL vector of R(D) (Euclidean), versus Minkowski sqrt(M) N^(1/M);
  * S0_lower  : sum_m exp(-pi rho^2 m^2 lam1^2) >= 1, a lower bound for the theta series S'(0),
                i.e. the loss of the plain refinement inequality of s.10 angle 3;
  * r         : number of dimensions removed by quotient smoothing (Gram-Schmidt norms of the LLL
                basis, times rho, below T = sqrt((M ln 5 + ln(4/eps))/pi), scanned in LLL order);
  * logcov    : log covol_W of the removed part (= sum of log(rho |b_i*|) over removed i); the size
                changes by exp(-logcov) (a gain when negative) -- s.12 Theorem Q;
  * logsize   : log of the quotient measure's size N rho^M / covol_W (0 = a point mass);
  * theta_q   : the theta series of the quotient is <= 1 + eps by construction.
Families: bohr1 = {x : ||xi x/N|| <= delta} (spectrum {j xi}, many short relations), bohrm = rank-m
Bohr set with random frequencies, random = random set of the same density.
Usage: e23_relation_lattice.py [log2N] [seed]"""
import sys, numpy as np
from math import log, sqrt, pi, exp

def lll(B, delta=0.75):
    B = [list(map(int, b)) for b in B]; n = len(B)
    def gs(B):
        Bs = []; mu = np.zeros((n, n))
        for i in range(n):
            v = np.array(B[i], dtype=float)
            for j in range(i):
                mu[i, j] = np.dot(B[i], Bs[j]) / np.dot(Bs[j], Bs[j]); v = v - mu[i, j] * Bs[j]
            Bs.append(v)
        return Bs, mu
    Bs, mu = gs(B); k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k, j])
            if q:
                B[k] = [a - q * b for a, b in zip(B[k], B[j])]; Bs, mu = gs(B)
        if np.dot(Bs[k], Bs[k]) >= (delta - mu[k, k - 1] ** 2) * np.dot(Bs[k - 1], Bs[k - 1]):
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]; Bs, mu = gs(B); k = max(k - 1, 1)
    return B, [np.linalg.norm(v) for v in Bs]

def dissociated(spec, N, Dmax):
    D = []; sums = {0}
    for xi in spec:
        if xi in sums or len(D) >= Dmax:
            continue
        D.append(xi); sums = {(s + e * xi) % N for s in sums for e in (-1, 0, 1)}
    return D

def relation_basis(D, N):
    inv = pow(D[0], -1, N); M = len(D)
    B = [[N] + [0] * (M - 1)]
    for i in range(1, M):
        row = [(-D[i] * inv) % N] + [0] * (M - 1); row[i] = 1; B.append(row)
    return B

def analyse(name, A, N, rho, eps=0.1, eta=0.25, Dmax=10):
    a = A.mean(); F = np.fft.fft(A) / A.sum()
    spec = [int(x) for x in np.argsort(-np.abs(F)) if x and abs(F[x]) >= eta][:400]
    D = dissociated(spec, N, Dmax); M = len(D)
    if M < 2:
        print(f"{name:7s} a={a:.4f} |Spec|={len(spec)} M={M} (too small)"); return
    B, gsn = lll(relation_basis(D, N))
    lam1 = min(np.linalg.norm(b) for b in B)
    S0 = sum(exp(-pi * rho ** 2 * (m * lam1) ** 2) for m in range(-2000, 2001))
    T = sqrt((M * log(5) + log(4 / eps)) / pi)
    rem = [g for g in gsn if rho * g < T]; r = len(rem)
    logcov = sum(log(rho * g) for g in rem)
    print(f"{name:7s} a={a:.4f} |Spec|={len(spec):3d} M={M:2d} lam1={lam1:9.1f} "
          f"Mink={sqrt(M) * N ** (1 / M):7.1f} rho={rho:.0e} S0>={S0:9.2f} r={r:2d} logcov={logcov:7.2f} "
          f"(bound r*logT={r * log(T):5.2f}) logsize={log(N) + M * log(rho) - logcov:6.2f}", flush=True)

if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    N = next(p for p in range(2 ** n - 1, 0, -1) if all(p % q for q in range(2, int(p ** 0.5) + 1)))
    x = np.arange(N)
    nd = lambda t: np.abs(t - np.round(t))
    print(f"N={N}: Gaussian width rho per frequency; logcov<0 means the quotient is larger")
    xi = int(rng.integers(1, N))
    A1 = (nd(xi * x / N) <= 0.02).astype(float)
    m = 3; Xi = rng.integers(1, N, m)
    Am = np.ones(N)
    for f in Xi:
        Am *= (nd(f * x / N) <= 0.25)
    Ar = (rng.random(N) < A1.mean()).astype(float)
    for rho in (2e-2, 2e-3, 2e-4):
        for name, A in (("bohr1", A1), ("bohrm", Am), ("random", Ar)):
            analyse(name, A, N, rho)
