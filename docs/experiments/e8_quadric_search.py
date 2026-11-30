"""Round 6: a quadric-level-set search that provably recovers planted structure, and the open-half
test with it.

For A in F3^n and a quadratic polynomial P = Q + lam + c, let eta(P) = max_t dens(A | {P = t})/alpha - 1
over levels with |{P = t}| >= 3^n/27, subject to the bias of the homogeneous part
eps(Q) = |3 #{Q = 0} - 3^n| / 3^n >= 3^-(L3 + 2), L3 = log3(1/alpha).

Three searches, best taken:
 * exact kernel: the coefficient vectors of all P vanishing on A form the null space of the
   |A| x M monomial matrix (M = n(n+1)/2 + n + 1). If A lies in some level set of a quadratic
   polynomial, every such P is found (plain linear algebra), so a planted level set is recovered
   with certainty.
 * RANSAC kernel: null spaces of random (M - r0)-subsets of A, all kernel elements scored. Finds P
   vanishing on most of A when A is a planted level set plus noise (a sample avoids the noise with
   probability (1 - noise)^(M - r0)).
 * rank-constrained annealing: Q = sum_{i<R} c_i l_i^2 (rank <= R), lam linear, simulated
   annealing on eta from random starts.
Also: eta_lin, the best linear (hyperplane) gain, exactly from the Fourier transform.
Usage: e8_quadric_search.py validate | test | large | noise  [seed]   (one line per set)"""
import sys, time, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from e2_stress import greedy_cap, kill_3aps
from e5_deficient import to_set, twist
from e6_deficient_graphs import deficient_graph
from e2_lev_subspaces import lev_points
import e3_codim_search as cs
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 6)
W3 = np.exp(2j * np.pi / 3)

def lev_lift(pad):
    P, n0 = lev_points(2); n = n0 + pad
    if pad:
        Zs = np.array(np.unravel_index(np.arange(3 ** pad), (3,) * pad)).T
        P = np.concatenate([np.repeat(P, len(Zs), 0), np.tile(Zs, (len(P), 1))], 1)
    return to_set(twist(P, n), n), n

def feats(X):
    """monomials x_i x_j (i <= j), x_i, 1 on the rows of X (int8, values 0..2) -> int8 (len, M)."""
    n = X.shape[1]; Xi = X.astype(np.int16)
    cols = [(Xi[:, i] * Xi[:, j]) % 3 for i in range(n) for j in range(i, n)]
    cols += [Xi[:, i] for i in range(n)] + [np.ones(len(X), np.int16)]
    return np.stack(cols, 1).astype(np.int8)

def nullspace3(Mat):
    M = Mat.astype(np.int64) % 3; rows, cols = M.shape; piv = []; r = 0
    for c in range(cols):
        if r == rows: break
        nz = np.flatnonzero(M[r:, c])
        if not nz.size: continue
        p = r + nz[0]; M[[r, p]] = M[[p, r]]
        M[r] = (M[r] * (1 if M[r, c] == 1 else 2)) % 3
        f = M[:, c].copy(); f[r] = 0
        M = (M - np.outer(f, M[r])) % 3; piv.append(c); r += 1
    free = [c for c in range(cols) if c not in piv]; basis = []
    for fc in free:
        v = np.zeros(cols, np.int64); v[fc] = 1
        for i, pc in enumerate(piv): v[pc] = (-M[i, fc]) % 3
        basis.append(v)
    return np.array(basis).reshape(-1, cols)

def combos(B, cap=243):
    d = len(B)
    if d == 0: return np.zeros((0, B.shape[1] if B.ndim == 2 else 0), np.int64)
    if 3 ** d - 1 <= cap:
        C = np.array(np.unravel_index(np.arange(1, 3 ** d), (3,) * d)).T
    else:
        C = rng.integers(0, 3, (cap, d))
    return (C @ B) % 3

class Ctx:
    def __init__(s, A, n):
        s.A, s.n, s.N = A, n, 3 ** n; s.Ai = np.flatnonzero(A); s.alpha = len(s.Ai) / s.N
        s.L3 = np.log(1 / s.alpha) / np.log(3); s.eps0 = 3.0 ** (-(s.L3 + 2))
        s.X = cs.digits(n); s.F = feats(s.X); s.FA = s.F[s.Ai]
        s.nq = n * (n + 1) // 2
        Fh = np.fft.fftn(A.reshape((3,) * n).astype(complex)).ravel() / len(s.Ai)
        s.D = 1 - (Fh ** 3).real.sum(); s.L = np.log2(1 / s.alpha)
        rot = np.stack([(Fh[1:] * W3 ** t).real for t in range(3)])
        s.eta_lin = 2 * rot.max()
    def evalP(s, coef, rows=None):
        F = s.F if rows is None else rows
        P = np.zeros(len(F), np.int16)
        for k in np.flatnonzero(coef): P += int(coef[k]) * F[:, k]
        return P % 3
    def score_vals(s, Qv, Pv):
        eps = abs(3 * np.count_nonzero(Qv == 0) - s.N) / s.N
        if eps < s.eps0 - 1e-12: return -9, eps
        cV = np.bincount(Pv, minlength=3); cA = np.bincount(Pv[s.Ai], minlength=3)
        ok = cV >= s.N / 27
        if not ok.any(): return -9, eps
        return (np.where(ok, cA / np.maximum(cV, 1), -9).max() / s.alpha - 1), eps
    def score(s, coef):
        Qc = coef.copy(); Qc[s.nq:] = 0
        return s.score_vals(s.evalP(Qc), s.evalP(coef))

def rank_Q(coef, n):
    G = np.zeros((n, n), np.int64); k = 0
    for i in range(n):
        for j in range(i, n):
            if i == j: G[i, i] = (2 * coef[k]) % 3
            else: G[i, j] = G[j, i] = coef[k] % 3
            k += 1
    return n - len(nullspace3(G))

def best_of(ctx, cands, keep=6):
    """score candidates on A first (fraction of A on its most popular level), then fully."""
    if not len(cands): return (-9, None, 0)
    V = (cands.astype(np.float32) @ ctx.FA.T.astype(np.float32)).astype(np.int64) % 3
    frac = np.stack([(V == t).mean(1) for t in range(3)]).max(0)
    out = (-9, None, 0)
    for i in np.argsort(-frac)[:keep]:
        sc, eps = ctx.score(cands[i])
        if sc > out[0]: out = (sc, cands[i], eps)
    return out

def exact_kernel(ctx):
    B = nullspace3(ctx.FA); return len(B), best_of(ctx, combos(B))

def ransac(ctx, T, r0=3):
    M = ctx.F.shape[1]; s = min(M - r0, len(ctx.Ai) - 1); best = (-9, None, 0)
    for _ in range(T):
        S = rng.choice(len(ctx.Ai), s, replace=False)
        r = best_of(ctx, combos(nullspace3(ctx.FA[S])))
        if r[0] > best[0]: best = r
    return best

def anneal(ctx, R, iters, restarts, T0=0.05, T1=0.002):
    X16 = ctx.X.astype(np.int16); n = ctx.n; best = (-9, 0)
    for _ in range(restarts):
        l = rng.integers(0, 3, (R, n)); c = rng.integers(0, 3, R); lam = rng.integers(0, 3, n)
        Lv = (X16 @ l.T.astype(np.int16)) % 3; Lam = (X16 @ lam.astype(np.int16)) % 3
        def full(Lv, c, Lam):
            Qv = ((Lv * Lv) @ c.astype(np.int16)) % 3
            return Qv, (Qv + Lam) % 3
        cur, ceps = ctx.score_vals(*full(Lv, c, Lam))
        for it in range(iters):
            T = T0 * (T1 / T0) ** (it / iters); u = rng.random()
            Lv2, c2, Lam2 = Lv, c, Lam
            if u < 0.7:
                i, j, d = rng.integers(R), rng.integers(n), rng.integers(1, 3)
                Lv2 = Lv.copy(); Lv2[:, i] = (Lv[:, i] + d * X16[:, j]) % 3
            elif u < 0.85:
                c2 = c.copy(); c2[rng.integers(R)] = rng.integers(0, 3)
            else:
                j, d = rng.integers(n), rng.integers(1, 3); Lam2 = (Lam + d * X16[:, j]) % 3
            sc, e2 = ctx.score_vals(*full(Lv2, c2, Lam2))
            if sc >= cur or rng.random() < np.exp((sc - cur) / T):
                Lv, c, Lam, cur, ceps = Lv2, c2, Lam2, sc, e2
                if cur > best[0]: best = (cur, ceps)
    return best

def run(name, A, n, T, R, iters, restarts):
    t0 = time.time(); ctx = Ctx(A, n)
    kd, ek = exact_kernel(ctx); rs = ransac(ctx, T); an = anneal(ctx, R, iters, restarts)
    eta = max(ek[0], rs[0], an[0])
    rk = [rank_Q(x[1], n) if x[1] is not None else -1 for x in (ek, rs)]
    print(f"{name}: n={n} |A|={len(ctx.Ai)} L={ctx.L:.2f} D={ctx.D:.3f} D/L={ctx.D/ctx.L:.3f} "
          f"eta_lin={ctx.eta_lin:.3f} | kernel dim={kd} eta={ek[0]:.3f} (rank {rk[0]}) | "
          f"RANSAC eta={rs[0]:.3f} (rank {rk[1]}) | anneal(R={R}) eta={an[0]:.3f} | best={eta:.3f} "
          f"[{time.time()-t0:.0f}s]", flush=True)

def refine(ctx, coef, iters):
    """greedy hill-climb from a RANSAC optimum: add +-1 times one monomial, keep if eta does not drop."""
    Qc = coef.copy(); Qc[ctx.nq:] = 0
    Qv = ctx.evalP(Qc).astype(np.int16); Pv = ctx.evalP(coef).astype(np.int16)
    cur, _ = ctx.score_vals(Qv, Pv); M = ctx.F.shape[1]
    for _ in range(iters):
        k, d = rng.integers(M), rng.integers(1, 3)
        P2 = (Pv + d * ctx.F[:, k]) % 3
        Q2 = (Qv + d * ctx.F[:, k]) % 3 if k < ctx.nq else Qv
        sc, _ = ctx.score_vals(Q2, P2)
        if sc >= cur: Pv, Qv, cur = P2, Q2, sc
    return cur

def run_large(name, A, n, T, iters):
    t0 = time.time(); ctx = Ctx(A, n); rs = ransac(ctx, T)
    rf = refine(ctx, rs[1], iters) if rs[1] is not None else -9
    print(f"{name}: n={n} |A|={len(ctx.Ai)} L={ctx.L:.2f} D={ctx.D:.3f} D/L={ctx.D/ctx.L:.3f} "
          f"eta_lin={ctx.eta_lin:.3f} | RANSAC eta={rs[0]:.3f} (rank {rank_Q(rs[1], n)}) | "
          f"refined eta={rf:.3f} [{time.time()-t0:.0f}s]", flush=True)

def random_like(A, n):
    R = np.zeros(3 ** n, bool); R[rng.choice(3 ** n, A.sum(), replace=False)] = True; return R

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "validate":
        for pad in (2, 3, 4, 5, 6):
            A, n = lev_lift(pad); run(f"Lev lift n={n}", A, n, 60, 4, 1500, 2)
            Bn = A.copy(); fl = rng.random(3 ** n) < 0.10 * A.mean(); Bn ^= fl
            run(f"Lev lift n={n} + 10% flips", Bn, n, 200, 4, 1500, 2)
        for _ in range(20):
            Q, n, _ = deficient_graph(4); A = to_set(twist(Q, n), n)
            if Ctx(A, n).D > 0.15: break
        run("deficient graph m=4", A, n, 100, 6, 1500, 2)
        run("deficient graph m=4 + 25% noise", A | (rng.random(3 ** n) < 0.25 * A.mean()), n, 300, 6, 1500, 2)
    elif mode == "noise":
        A0, n = lev_lift(4)
        for f in (0.05, 0.10, 0.15, 0.20, 0.30):
            add = np.flatnonzero(~A0); add = rng.choice(add, int(f * A0.sum()), replace=False)
            B = A0.copy(); B[add] = True
            run(f"Lev lift n={n} + {int(100*f)}% added points", B, n, 300, 4, 1500, 2)
    elif mode == "large":
        for n in (13, 14):
            A = greedy_cap(n); run_large(f"greedy cap n={n}", A, n, 100, 1500)
            for i in range(2):
                run_large(f"random #{i+1}, same size as [greedy cap n={n}]", random_like(A, n), n, 100, 1500)
    else:
        fams = []
        for n in (10, 11, 12): fams.append((f"greedy cap n={n}", greedy_cap(n), n))
        while True:
            C = greedy_cap(4)
            if C.sum() == 20: break
        C3 = np.einsum('a,b,c->abc', C, C, C).ravel()
        fams.append(("product of three 20-caps n=12", C3, 12))
        for n in (9, 10):
            B = rng.random(3 ** n) < 0.04
            fams.append((f"random 4% set, 3APs killed, n={n}", kill_3aps(B, n, target_D=0.6), n))
        for name, A, n in fams:
            for tag, B in [(name, A), (f"random, same size as [{name}]", random_like(A, n))]:
                run(tag, B, n, 150, 6, 2000, 2)
