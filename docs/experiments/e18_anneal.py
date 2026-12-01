"""Round 12 (e18_anneal): simulated annealing in F_p^n for sets with few 3APs AND a flat spectrum.

Fixed size |A| (swap moves).  Objective J = lam * S_k + 20 * max(0, r3 - tau) (minimise the spectral
peak mass subject to a 3AP budget r3 <= tau; lam = 0, tau = 0 is plain 3AP minimisation), where r3 = nontrivial-3AP density / random
and S_k = sum of the k largest P(xi) = |1_A^(xi)|^2/|A|^2 over xi != 0, k = p^r - 1.  For every codim-r
subgroup V, E_V h - 1 <= S_k (the dual of V has p^r - 1 nonzero points), so small S_k certifies that NO
codim-r subgroup has a large self-overlap (no big one-round jump at that codim).
Floors: Meshulam  max P >= ((1-r3) alpha/(1-alpha))^2;  spreading (Holder)  S_k >= k (1-r3)^2 alpha^2 is
the least possible if the cubic mass (1-r3) alpha^3 sits on equal coefficients.
Exact incremental updates (numba): Fourier transform O(N n) per move, 3AP count O(|A|) per move.
Usage: e18_anneal.py [quick|free]  (runs a grid in parallel, writes e18_anneal_ratio.tsv; `free` mode writes e18_anneal_free.tsv)"""
import sys, os, numpy as np, multiprocessing as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from numba import njit
import e18_common as C

def tables(p, n):
    N = p ** n; lo = n // 2 + n % 2; hi = n - lo
    def sub_tab(m):
        M = p ** m; dg = np.stack([(np.arange(M) // p ** i) % p for i in range(m)], 1)
        w = p ** np.arange(m)
        return ((dg[:, None, :] - dg[None, :, :]) % p) @ w, ((2 * dg) % p) @ w
    sl, tl = sub_tab(lo); sh, th = sub_tab(hi)
    Dg = np.stack([(np.arange(N) // p ** i) % p for i in range(n)], 1).astype(np.int8)  # little-endian digits
    return Dg, sl.astype(np.int64), tl.astype(np.int64), sh.astype(np.int64), th.astype(np.int64), p ** lo

@njit(cache=True)
def sub(u, v, sl, sh, M):          # index of u - v
    return sl[u % M, v % M] + M * sh[u // M, v // M]

@njit(cache=True)
def dbl(u, tl, th, M):             # index of 2u
    return tl[u % M] + M * th[u // M]

@njit(cache=True)
def count_through(x, members, na, ind, sl, sh, tl, th, M):
    m1 = 0; m2 = 0; x2 = dbl(x, tl, th, M)
    for j in range(na):
        b = members[j]
        m1 += ind[sub(dbl(b, tl, th, M), x, sl, sh, M)]
        m2 += ind[sub(x2, b, sl, sh, M)]
    return 2 * m1 + m2 - 2

@njit(cache=True)
def topk(F, A, k, buf):
    N = F.shape[0]
    for i in range(N):
        buf[i] = (F[i].real ** 2 + F[i].imag ** 2) / (A * A)
    buf[0] = 0.0
    q = np.partition(buf, N - k)
    return q[N - k:].sum()

@njit(cache=True)
def anneal(ind0, p, Dg, sl, tl, sh, th, M, k, lam, tau, steps, seed):
    np.random.seed(seed)
    N, n = Dg.shape; ind = ind0.copy(); A = ind.sum()
    members = np.empty(N, np.int64); pos = -np.ones(N, np.int64); na = 0
    for i in range(N):
        if ind[i]:
            members[na] = i; pos[i] = na; na += 1
    w = np.exp(-2j * np.pi * np.arange(p) / p)
    F = np.zeros(N, np.complex128)
    for xi in range(N):
        s = 0j
        for j in range(na):
            d = 0
            for t in range(n):
                d += Dg[members[j], t] * Dg[xi, t]
            s += w[d % p]
        F[xi] = s
    T = 0
    for j in range(na):            # T = sum over b of #{a: a, 2b-a in A}
        b2 = dbl(members[j], tl, th, M)
        for l in range(na):
            T += ind[sub(b2, members[l], sl, sh, M)]
    alpha = A / N; norm = A * alpha * alpha * (N - 1)
    buf = np.empty(N); F2 = np.empty(N, np.complex128)
    Sk = topk(F, A, k, buf); r3 = (T - A) / norm; J = lam * Sk + 20.0 * max(0.0, r3 - tau) + 1e-3 * r3
    best = (J, r3, Sk); bestind = ind.copy()
    T0 = -1.0; T1 = 0.0; acc = 0.0; nacc = 0
    for it in range(steps):
        if it == 300:      # temperature scale from the typical |dJ| of the first 300 proposals
            T0 = acc / nacc; T1 = T0 / 300.0
        temp = T0 * (T1 / T0) ** ((it - 300) / (steps - 300)) if it >= 300 else 1e300
        x = members[np.random.randint(na)]
        y = np.random.randint(N)
        while ind[y]:
            y = np.random.randint(N)
        # remove x
        dT = -count_through(x, members, na, ind, sl, sh, tl, th, M)
        ind[x] = 0; px = pos[x]; members[px] = members[na - 1]; pos[members[px]] = px; na -= 1
        ind[y] = 1; members[na] = y; pos[y] = na; na += 1
        dT += count_through(y, members, na, ind, sl, sh, tl, th, M)
        for xi in range(N):
            dx = 0; dy = 0
            for t in range(n):
                dx += Dg[x, t] * Dg[xi, t]; dy += Dg[y, t] * Dg[xi, t]
            F2[xi] = F[xi] - w[dx % p] + w[dy % p]
        Sk2 = topk(F2, A, k, buf); r32 = (T + dT - A) / norm; J2 = lam * Sk2 + 20.0 * max(0.0, r32 - tau) + 1e-3 * r32
        if it < 300:
            acc += abs(J2 - J); nacc += 1
        if it >= 300 and (J2 <= J or np.random.random() < np.exp((J - J2) / temp)):
            T += dT; J = J2; r3 = r32; Sk = Sk2
            for xi in range(N):
                F[xi] = F2[xi]
            if J < best[0]:
                best = (J, r3, Sk); bestind[:] = ind
        else:            # undo
            ind[y] = 0; na -= 1; pos[y] = -1
            ind[x] = 1; members[na] = x; pos[x] = na; na += 1
    return bestind, best

def run(spec):
    p, n, alpha, r, lam, tau, init, steps, seed = spec
    rng = np.random.default_rng(seed); G = C.Grp(p, n); N = G.N
    Dg, sl, tl, sh, th, M = tables(p, n)
    A = int(round(alpha * N)); k = p ** r - 1
    if init == "rand":
        ind = np.zeros(N, np.int64); ind[rng.choice(N, A, replace=False)] = 1
    else:   # lowest-#zeros points under a random basis, ties random: a threshold-like start
        X = (G.D @ G.rand_inv(rng).T) % p; key = (X == 0).sum(1) + rng.random(N)
        ind = np.zeros(N, np.int64); ind[np.argsort(key)[:A]] = 1
    bestind, (J, r3, Sk) = anneal(ind, p, Dg, sl, tl, sh, th, M, k, lam, tau, steps, seed)
    # re-index Dg (little-endian) set into e18 big-endian indexing for the greedy check
    flat_le = np.nonzero(bestind)[0]
    digs = np.stack([(flat_le // p ** i) % p for i in range(n)], 1)
    f = np.zeros(N); f[G.idx(digs)] = 1
    s = C.summary(G, f, max(r, 4), rng)
    return spec, r3, Sk, s

if __name__ == "__main__":
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "e18_anneal_free.tsv" if len(sys.argv) > 1 and sys.argv[1] == "free" else "e18_anneal_ratio.tsv")
    mode = sys.argv[1] if len(sys.argv) > 1 else "ratio"
    quick = mode == "quick"
    grid = []; seed = 7
    if mode == "free":     # corrected target: 3AP-free (tau = 0) or r3 <= alpha^(1/2), spectrum flattened
        seed = 90000
        for p, n, steps, alphas in [(3, 8, 800000, (0.02, 0.03, 0.04, 0.05)), (3, 7, 400000, (0.04, 0.06, 0.08)),
                                    (5, 5, 400000, (0.03, 0.05, 0.08)), (7, 4, 300000, (0.03, 0.05, 0.08))]:
            for alpha in alphas:
                for r in (1, 2):
                    for tau in (0.0, round(alpha ** 0.5, 3)):
                        for init in ("rand", "thr"):
                            seed += 1; grid.append((p, n, alpha, r, 1.0, tau, init, steps, seed))
    for p, n, steps in ([] if mode == "free" else [(3, 6, 30000)] if quick else [(3, 8, 800000), (5, 5, 400000), (7, 4, 300000), (3, 7, 300000)]):
        for alpha in ((0.25, 0.1, 0.04) if quick else (0.25, 0.1, 0.04, 0.015)):
            for r in (1, 2):
                for lam, tau in ((0.0, 0.0), (1.0, 0.3), (1.0, 0.5), (1.0, 0.7)):
                    for init in ("rand", "thr"):
                        if r == 2 and lam == 0.0:
                            continue
                        seed += 1; grid.append((p, n, alpha, r, lam, tau, init, steps, seed))
    fm = lambda L: ",".join(f"{x:.3f}" for x in L)
    with open(out, "a") as fh, mp.Pool(os.cpu_count()) as pool:
        for spec, r3, Sk, s in pool.imap_unordered(run, grid):
            p, n, alpha, r, lam, tau, init, steps, seed = spec
            k = p ** r - 1; a = s['alpha']
            fh.write(f"{p}\t{n}\t{a:.4f}\t{r}\t{lam}\t{tau}\t{init}\t{steps}\t{r3:.3f}\t{Sk:.4f}\t"
                     f"{k * max(0, 1 - r3) ** 2 * a * a:.4f}\t{s['r3']:.3f}\t{fm(s['E'])}\t{fm(s['Erand'])}\t{fm(s['gain'])}\n")
            fh.flush()
