"""Round 12: symmetric (permutation-invariant) sets in F_p^n.  Exact check of Theorem S of LOGLOG.md s.7.

Theorem S: for symmetric A, |r3(A) - r3_diag(A)| <= C_p L^{3/2} / sqrt(n) (n >= C L^2), where
r3_diag = p * P_{s1,s2,s3 ~ nu}(s1 + s3 = 2 s2) and nu = law of sum(x) mod p for x uniform in A.
Family: A = {x : #zeros(x) <= th, sum(x) mod p in B}.  B = F_p gives threshold sets (r3_diag ~ 1);
B 3AP-free in F_p (p = 7: {0,1,3}) gives the diagonal family with r3_diag ~ p/|B|^2.
Exact DP over coordinates, state = (clamped zero counts of x, x+d, x+2d; sum x; sum d).
Prints n, th, u, r3, r3_diag, |r3 - r3_diag| * sqrt(n) / L^1.5, and j2 = number of coordinates
fixed (to a nonzero value) needed to double the density of the threshold part.
Usage: e22_symmetric.py [p] [B as comma list or 'all'] [target log2(1/alpha)]"""
import sys, itertools, numpy as np
from math import comb, log

def single(p, n, th):
    """law of (#zeros clamped at th+1, sum mod p) for x uniform."""
    P = np.zeros((th + 2, p)); P[0, 0] = 1
    for _ in range(n):
        Q = np.zeros_like(P)
        for v in range(p):
            S = np.roll(P, v, axis=1)
            if v == 0:
                S = np.concatenate([np.zeros((1, p)), S[:-1]], 0); S[-1] += np.roll(P, 0, 1)[-1]
            Q += S / p
        P = Q
    return P

def triple(p, n, th):
    P = np.zeros((th + 2,) * 3 + (p, p)); P[0, 0, 0, 0, 0] = 1
    for _ in range(n):
        Q = np.zeros_like(P)
        for x, d in itertools.product(range(p), repeat=2):
            S = np.roll(np.roll(P, x, axis=3), d, axis=4)
            for ax, val in enumerate((x, x + d, x + 2 * d)):
                if val % p == 0:
                    T = np.zeros_like(S); sl = [slice(None)] * 5; s2 = [slice(None)] * 5
                    sl[ax] = slice(1, None); s2[ax] = slice(0, -1); T[tuple(sl)] = S[tuple(s2)]
                    sl[ax] = slice(-1, None); s2[ax] = slice(-1, None); T[tuple(sl)] += S[tuple(s2)]
                    S = T
            Q += S / p ** 2
        P = Q
    return P

def run(p, n, th, B):
    Ps = single(p, n, th)[: th + 1]
    inB = np.isin(np.arange(p), B)
    a = Ps[:, inB].sum(); nu = Ps[:, inB].sum(0); nu = nu / nu.sum()
    full = np.zeros(p); full[inB] = nu
    rdiag = p * sum(full[s] * full[(s + e) % p] * full[(s + 2 * e) % p] for s in range(p) for e in range(p))
    Pt = triple(p, n, th)[: th + 1, : th + 1, : th + 1].sum((0, 1, 2))
    T = sum(Pt[sx, sd] for sx in range(p) for sd in range(p)
            if inB[sx] and inB[(sx + sd) % p] and inB[(sx + 2 * sd) % p])
    r3 = T / a ** 3; L = log(2 / a)
    at = sum(comb(n, i) * (1 / p) ** i * (1 - 1 / p) ** (n - i) for i in range(th + 1))
    j2 = next(j for j in range(n + 1) if
              sum(comb(n - j, i) * (1 / p) ** i * (1 - 1 / p) ** (n - j - i) for i in range(th + 1)) >= 2 * at)
    return a, r3, rdiag, abs(r3 - rdiag) * n ** 0.5 / L ** 1.5, j2

if __name__ == "__main__":
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    B = list(range(p)) if len(sys.argv) < 3 or sys.argv[2] == "all" else [int(b) for b in sys.argv[2].split(",")]
    print(f"p={p} B={B}:  n  th  u  r3  r3_diag  |r3-r3d|sqrt(n)/L^1.5  j2")
    tgt = float(sys.argv[3]) if len(sys.argv) > 3 else 4.0   # target log2(1/alpha_threshold)
    for n in (10, 20, 40, 80, 160, 320):
        cdf = np.cumsum([comb(n, i) * (1 / p) ** i * (1 - 1 / p) ** (n - i) for i in range(n + 1)])
        th = int(np.argmin(abs(np.log2(cdf) + tgt)))
        if th > 24:
            continue
        a, r3, rd, sc, j2 = run(p, n, th, B)
        print(f"  {n:4d} {th:3d} {np.log2(1/a):5.2f} {r3:6.3f} {rd:6.3f} {sc:7.3f} {j2:4d}", flush=True)
