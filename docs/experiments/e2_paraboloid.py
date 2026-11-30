"""Norm-graph ("paraboloid") cap sets in F_3^{3k}: explicit E'' counterexamples.
K = GF(3^{2k}) (dim 2k over F_3), Y = GF(3^k) = {y : y^q = y}, q = 3^k, N(x) = x^{q+1} in Y.
A = {(x, N(x)) : x in K} in V = K x Y, |A| = q^2, |V| = q^3, alpha = 1/q.
* cap: N(x) + N(x+2d) - 2 N(x+d) = 2 N(d) != 0 for d != 0;
* flat spectrum: |mu^(g)| = 1/q = alpha for every g with nonzero Y-part, 0 otherwise.
So L * max|mu^| / D = k log2(3) / (q - 1) -> 0: E'' fails. Checked here by exact FFT.
Lifting A x F_3^m changes nothing (same alpha, D, nonzero coefficients)."""
import sys, numpy as np

def gf(m):
    """GF(3^m) as integer-coded vectors; returns (mul table via log/exp, elements as digit rows)."""
    # find a primitive polynomial by brute force
    import itertools
    for coeffs in itertools.product(range(3), repeat=m):
        poly = list(coeffs) + [1]            # x^m + c_{m-1}x^{m-1} + ... (low->high: coeffs then 1)
        if coeffs[0] == 0: continue
        # generate powers of x
        cur = [0] * m; cur[0] = 1; seen = set(); exps = []
        for e in range(3 ** m - 1):
            t = tuple(cur)
            if t in seen: break
            seen.add(t); exps.append(t)
            # multiply by x
            top = cur[-1]; cur = [0] + cur[:-1]
            cur = [(cur[i] - top * poly[i]) % 3 for i in range(m)]
        if len(seen) == 3 ** m - 1: return exps
    raise ValueError

def run(k):
    m = 2 * k; q = 3 ** k; exps = gf(m)              # exps[e] = digits of g^e (low->high)
    E = np.array(exps, dtype=np.int64)
    # N(g^e) = g^{e(q+1)}; it lies in the subfield Y = <g^{q+1}>. Coordinates on Y: pick an
    # F_3-basis of Y from its elements and solve (Y is a k-dim subspace of F_3^m).
    Yel = E[[(e * (q + 1)) % (3 ** m - 1) for e in range(0, 3 ** m - 1)]]
    # basis of span(Yel) by Gaussian elimination mod 3
    def rref_basis(rows):
        basis = []
        for r in rows:
            v = r.copy() % 3
            for b, p in basis:
                if v[p]: v = (v - v[p] * b) % 3
            nz = np.flatnonzero(v)
            if len(nz):
                p = nz[0]; v = (v * (1 if v[p] == 1 else 2)) % 3
                basis = [((b - b[p] * v) % 3, pp) for b, pp in basis] + [(v, p)]
            if len(basis) == k: break
        return basis
    B = rref_basis(Yel); assert len(B) == k
    piv = [p for _, p in B]
    coordY = lambda y: np.array([y[p] for p in piv])  # rref => coordinates are pivot entries
    n = m + k; N = 3 ** n; A = np.zeros(N, bool)
    w = 3 ** np.arange(n - 1, -1, -1)
    pts = [np.concatenate([np.zeros(m, int), np.zeros(k, int)])]       # x = 0, N = 0
    for e in range(3 ** m - 1):
        pts.append(np.concatenate([E[e], coordY(Yel[e])]))
    P = np.array(pts); A[(P % 3) @ w] = True
    s = A.sum(); F = np.fft.fftn(A.reshape((3,) * n).astype(complex)).ravel() / s
    T = (F ** 3).real.sum(); mx = np.abs(F); mx[0] = 0
    L = np.log2(N / s); D = 1 - T
    print(f"paraboloid k={k} n={n} |A|={s} alpha=1/{N//s} L={L:.2f} Dfull={D:.4f} "
          f"max={mx.max():.5f} min_nonzero={mx[mx>1e-9].min():.5f} alpha={s/N:.5f} "
          f"c_full={L*mx.max()/D:.4f} distinct|mu|={np.unique(np.round(mx,6)).tolist()}", flush=True)

if __name__ == "__main__":
    for k in map(int, sys.argv[1].split(',')): run(k)
