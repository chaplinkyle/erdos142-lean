"""E''' round 4b: 3AP-deficient (not 3AP-free) quadratic graphs with n >> L.
M(x, z) = N(x) + q(z) e  (N: Lev's norm map F3^4 -> F3^2, q a random quadratic form on F3^m,
e a fixed vector with beta0(e) = 0). Then beta0 o M has rank 4 whatever m is, so the graph is
3AP-deficient (D ~ 2/9) while n = 6 + m grows. Prediction (Gauss sums, see ROUTE doc): a 3x
increment at codimension <= rho - (rho-1)//2 + 1 = 4, independent of m. Also: the same + noise,
and a union of two independently twisted lifted Lev sets. Prints rank of beta o M for all beta.
Usage: e6_deficient_graphs.py [beam]"""
import sys, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from e5_deficient import lev_map, to_set, twist, stats, rng
from e2_lev_subspaces import lev_points

def rank3(M):
    M = M.copy() % 3; r = 0; rows, cols = M.shape
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i, c]), None)
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]; M[r] = (M[r] * M[r, c]) % 3      # 1->1, 2->1 (2*2=4=1)
        for i in range(rows):
            if i != r and M[i, c]: M[i] = (M[i] - M[i, c] * M[r]) % 3
        r += 1
    return r

def gram(f, dim):
    """polar Gram matrix of a quadratic function f on F3^dim."""
    E = np.eye(dim, dtype=int); f0 = f(np.zeros(dim, int))
    return np.array([[(f(E[i] + E[j]) - f(E[i]) - f(E[j]) + f0) % 3 for j in range(dim)]
                     for i in range(dim)])

def deficient_graph(m):
    N, mx, k = lev_map(2)
    X = np.array(list(N.keys())); Ny = np.array([N[tuple(x)] for x in X])
    Cq = rng.integers(0, 3, (m, m))
    Z = np.array(np.unravel_index(np.arange(3 ** m), (3,) * m)).T
    qz = np.einsum('ab,za,zb->z', Cq, Z, Z) % 3
    # beta0 = first coordinate functional on Y; e = (0, 1) has beta0(e) = 0
    e = np.array([0, 1])
    rows = [np.concatenate([x, z, (y + qv * e) % 3]) for x, y in zip(X, Ny) for z, qv in zip(Z, qz)]
    Nf = lambda x: N[tuple(np.asarray(x) % 3)]
    def Mf(w, beta):
        x, z = w[:mx], w[mx:]
        return (beta @ (Nf(x) + (z @ Cq @ z) * e)) % 3
    ranks = {}
    for b in [(1, 0), (2, 0), (0, 1), (1, 1), (1, 2)]:
        beta = np.array(b); ranks[b] = rank3(gram(lambda w: Mf(w, beta), mx + m))
    return np.array(rows), mx + m + k, ranks

if __name__ == "__main__":
    beam = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    for m in (2, 4, 6, 8):
        Q, n, ranks = deficient_graph(m); A = to_set(twist(Q, n), n)
        for tag, B in [("", A), ("+noise(x1.25)", A | (rng.random(3 ** n) < 0.25 * A.mean()))]:
            s, L, D, re, g = stats(B, n, beam, min(10, n))
            print(f"defgraph m={m}{tag}: n={n} L={L:.2f} D={D:.3f} ranks={list(ranks.values())} "
                  f"r_e={re:.2f} r_e*D/L={re*D/L:.2f} n/L={n/L:.1f} gains={[round(x,2) for x in g[:8]]}",
                  flush=True)
    P, n0 = lev_points(2)
    for pad in (4, 6):
        n = n0 + pad
        Zs = np.array(np.unravel_index(np.arange(3 ** pad), (3,) * pad)).T
        Q = np.array([np.concatenate([p, z]) for p in P for z in Zs])
        B = to_set(twist(Q, n), n) | to_set(twist(Q, n), n)
        s, L, D, re, g = stats(B, n, beam, min(10, n))
        print(f"two twisted Lev lifts, n={n}: L={L:.2f} D={D:.3f} r_e={re:.2f} r_e*D/L={re*D/L:.2f} "
              f"n/L={n/L:.1f} gains={[round(x,2) for x in g[:8]]}", flush=True)
