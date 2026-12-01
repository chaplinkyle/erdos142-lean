"""Round 12 (e18_ilp): exact small cases by integer programming (scipy.optimize.milp / HiGHS).

Question: among 3AP-free sets A in F_p^n of size s, how small can the largest codim-1 (and codim-2) coset
gain be?  gain_r(A) = max over affine flats Fl of codim r of |A cap Fl| / (alpha |Fl|).
Linear model: x in {0,1}^N, sum x = s; x_a + x_b + x_c <= 2 for every nontrivial 3AP {a, b, c};
|A cap H| <= c for every affine hyperplane H (and codim-2 flat, if asked); minimise c.
Reference: for 3AP-free A, Meshulam's identity gives max_{xi != 0} |1_A^(xi)|/alpha >= alpha/(1-alpha) (up to
1/(alpha^2 N)), so some hyperplane gain exceeds 1 by order alpha.  Usage: e18_ilp.py p n s [codim] [timelimit]"""
import sys, itertools, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix

def run(p, n, s, codim=1, tl=600):
    N = p ** n; D = np.array(list(itertools.product(range(p), repeat=n))); W = p ** np.arange(n - 1, -1, -1)
    idx = lambda X: (X % p) @ W
    rows, cols, b_hi = [], [], []; r = 0
    seen = set()
    for a in range(N):                       # 3APs a, a+d, a+2d (unordered, d != 0)
        for d in range(1, N):
            tri = tuple(sorted((a, idx(D[a] + D[d]), idx(D[a] + 2 * D[d]))))
            if tri in seen or len(set(tri)) < 3:
                continue
            seen.add(tri); rows += [r] * 3; cols += list(tri); b_hi.append(2); r += 1
    n3 = r
    # flats of codim `codim`: kernels of full-rank codim x n matrices in RREF, all translates
    flats = set()
    for M in itertools.product(range(p), repeat=codim * n):
        M = np.array(M).reshape(codim, n)
        if codim > 1 and np.linalg.matrix_rank(M) < codim:   # rank over R; filtered again below
            pass
        lab = (D @ M.T) % p @ (p ** np.arange(codim))
        if len(np.unique(lab)) != p ** codim:
            continue
        for v in range(p ** codim):
            flats.add(tuple(np.nonzero(lab == v)[0]))
    for fl in flats:
        rows += [r] * len(fl) + [r]; cols += list(fl) + [N]; b_hi.append(0); r += 1
    vals = np.ones(len(rows)); vals[[i for i in range(len(rows)) if cols[i] == N]] = -1
    A = coo_matrix((vals, (rows, cols)), shape=(r, N + 1))
    cons = [LinearConstraint(A, -np.inf, np.array(b_hi, float)),
            LinearConstraint(np.r_[np.ones(N), 0][None], s, s)]
    c = np.zeros(N + 1); c[N] = 1
    res = milp(c, constraints=cons, integrality=np.ones(N + 1), bounds=Bounds(0, np.r_[np.ones(N), N]),
               options={"time_limit": tl, "disp": False})
    flat = N // p ** codim; alpha = s / N
    if res.x is None:
        return dict(p=p, n=n, s=s, codim=codim, status=res.message[:40], n3=n3, nflats=len(flats))
    cmax = round(res.x[N]); lb = getattr(res, "mip_dual_bound", np.nan)
    return dict(p=p, n=n, s=s, codim=codim, cmax=cmax, gain=cmax / (alpha * flat), lb_gain=lb / (alpha * flat),
                status=res.message[:40], n3=n3, nflats=len(flats))

if __name__ == "__main__":
    a = sys.argv[1:]
    print(run(int(a[0]), int(a[1]), int(a[2]), int(a[3]) if len(a) > 3 else 1, float(a[4]) if len(a) > 4 else 600))
