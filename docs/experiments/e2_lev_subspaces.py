"""Best density of Lev's norm-graph cap set (k=2: |A| = 81 in F_3^6, alpha = 1/9) on affine
subspaces of codimension r, by exhaustive enumeration of all r-dim subspaces of the dual
(reduced row echelon forms). Shows the increment rate per codimension."""
import itertools, numpy as np, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from e2_paraboloid import gf

def lev_points(k):
    m = 2 * k; q = 3 ** k; E = np.array(gf(m)); n = m + k
    Yel = E[[(e * (q + 1)) % (3 ** m - 1) for e in range(3 ** m - 1)]]
    # coordinates of Y: choose k independent columns (pivot positions) from rref of span(Yel)
    basis = []
    for r in Yel:
        v = r.copy() % 3
        for b, p in basis:
            if v[p]: v = (v - v[p] * b) % 3
        nz = np.flatnonzero(v)
        if len(nz):
            p = nz[0]; v = (v * (1 if v[p] == 1 else 2)) % 3
            basis = [((b - b[p] * v) % 3, pp) for b, pp in basis] + [(v, p)]
    piv = [p for _, p in basis]
    P = [np.zeros(n, int)] + [np.concatenate([E[e], Yel[e][piv]]) for e in range(3 ** m - 1)]
    return np.array(P) % 3, n

def rrefs(r, n):
    for piv in itertools.combinations(range(n), r):
        free = [(i, j) for i in range(r) for j in range(n) if j > piv[i] and j not in piv]
        for vals in itertools.product(range(3), repeat=len(free)):
            M = np.zeros((r, n), int)
            for i in range(r): M[i, piv[i]] = 1
            for (i, j), v in zip(free, vals): M[i, j] = v
            yield M

if __name__ == "__main__":
    P, n = lev_points(2); s = len(P); alpha = s / 3 ** n
    w = 3 ** np.arange(r_max := 4)
    for r in range(1, r_max + 1):
        best = 0
        for M in rrefs(r, n):
            vals = (P @ M.T) % 3 @ w[:r]
            best = max(best, np.bincount(vals, minlength=3 ** r).max())
        dens = best / 3 ** (n - r)
        print(f"lev k=2 codim={r}: best coset density={dens:.4f} = {dens/alpha:.3f} x alpha"
              f" (log-gain per codim {np.log(dens/alpha)/r:.3f})", flush=True)
