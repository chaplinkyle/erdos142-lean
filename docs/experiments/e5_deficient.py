"""E''' round 4: tests with n >> L, where the polynomial method does not make codimension free.
Families (all in F_3^n): Lev k=2 lifted by a random linear twist; graphs y = N(x) + q(z) with N
Lev's norm map and q a random quadratic map (3AP-deficient, not 3AP-free); the same plus random
noise; Lev x random. Reports alpha, L = log2(1/alpha), D = 1 - Re sum mu^3, the codimension r_e
for an e-fold gain (beam search lower bound on the gain, so r_e is an upper bound), r_e*D/L
and n/L.  Usage: e5_deficient.py [beam]"""
import sys, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from e2_lev_subspaces import lev_points
from e4_phase_u3 import r_e
rng = np.random.default_rng(7)

def idx(P, n):
    return (np.asarray(P) % 3) @ (3 ** np.arange(n - 1, -1, -1))

def lev_map(k=2):
    P, n = lev_points(k); m = 2 * k
    return {tuple(p[:m]): p[m:] for p in P}, m, k

def to_set(P, n):
    A = np.zeros(3 ** n, bool); A[idx(P, n)] = True; return A

def twist(P, n):
    while True:
        M = rng.integers(0, 3, (n, n))
        if round(np.linalg.det(M)) % 3: return (P @ M.T) % 3

def quad_graph(m):
    """y = N(x) + q(z), x in F3^4, z in F3^m, y in F3^2."""
    N, mx, k = lev_map(2)
    C = rng.integers(0, 3, (k, m, m))
    X = np.array(list(N.keys())); Ny = np.array([N[tuple(x)] for x in X])
    Z = np.array(np.unravel_index(np.arange(3 ** m), (3,) * m)).T
    qz = np.einsum('ja b,za,zb->zj'.replace(' ', ''), C, Z, Z) % 3
    rows = [np.concatenate([x, z, (y + qv) % 3]) for x, y in zip(X, Ny) for z, qv in zip(Z, qz)]
    return np.array(rows), mx + m + k

def stats(A, n, beam, R):
    s = A.sum(); F = np.fft.fftn(A.reshape((3,) * n).astype(complex)).ravel() / s
    D = 1 - (F ** 3).real.sum(); L = np.log2(3 ** n / s)
    re, g = r_e(A, n, R, beam)
    return s, L, D, re, g

if __name__ == "__main__":
    beam = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    fams = []
    P, n0 = lev_points(2)
    for pad in (0, 4, 8):
        n = n0 + pad
        Q = np.array([np.concatenate([p, z]) for p in P
                      for z in np.array(np.unravel_index(np.arange(3 ** pad), (3,) * pad)).T]) \
            if pad else P
        fams.append((f"Lev k=2 x F3^{pad}, twisted", to_set(twist(Q, n), n), n))
    for m in (4, 6, 8):
        Q, n = quad_graph(m); A = to_set(twist(Q, n), n)
        fams.append((f"N(x)+q(z), m={m}", A, n))
        B = A | (rng.random(3 ** n) < A.mean())
        fams.append((f"N(x)+q(z)+noise, m={m}", B, n))
    for pad in (4, 8):
        n = n0 + pad
        R = rng.random(3 ** pad) < 1 / 3
        Zs = np.array(np.unravel_index(np.flatnonzero(R), (3,) * pad)).T
        Q = np.array([np.concatenate([p, z]) for p in P for z in Zs])
        fams.append((f"Lev k=2 x random(1/3) in F3^{pad}", to_set(twist(Q, n), n), n))
    for name, A, n in fams:
        s, L, D, re, g = stats(A, n, beam, min(10, n))
        print(f"{name}: n={n} |A|={s} L={L:.2f} D={D:.3f} r_e={re:.2f} r_e*D/L={re*D/L:.2f} "
              f"n/L={n/L:.1f} gains={[round(x, 2) for x in g[:8]]}", flush=True)
