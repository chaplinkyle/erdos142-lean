"""Round 7: a quadric detector seeded by the large Fourier spectrum (angle 9 of round 6).

Why it should work. If A is dense on a level set of P = Q + lam (Q of rank r), the Fourier
transform of 1_{P=t} is supported on {0} U (lam + Im Q) U (-lam + Im Q) (Gauss sums), so the large
coefficients of 1_A that come from P lie on those two affine slices, and their span is
span(lam, Im Q), of dimension <= r + 1. Conversely P depends only on the linear forms in that span.

Detector. Take the K largest non-trivial coefficients (one per line +-xi). For a seed, a random
e-subset of them (e = 1..emax), let B be a basis of their span. Every x maps to v = Bx in F3^e and
each fibre has exactly 3^(n-e) points, so A compresses to counts a(v) on F3^e and any quadratic
polynomial P on F3^e, pulled back to F3^n, has its level-set densities computed exactly from a(v).
We maximise eta(P) = max_t dens(A | {P = t})/alpha - 1 over quadratic P on F3^e by greedy
coefficient ascent with restarts, under the round-5/6 constraints (level size >= 3^n/27, zero-level
bias of the homogeneous part >= 3^-(L3+2)). Rank of the found Q is <= e. The slice gives beta (lam)
and the dual form; the exact fit on the compressed counts replaces fitting phases.

Everything reported is exact for the P found (no sampling in the score). The search over P is not
exhaustive, so a low eta is not a proof that no quadric does better.

Usage: e9_slice_detector.py validate | open N1 N2 | kill N1 N2 [seed]  (one line per set)"""
import sys, time, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
def _seed():
    a = sys.argv
    if __name__ != "__main__": return 7
    if len(a) > 2 and a[1] == 'validate' and a[-1].isdigit(): return int(a[-1])
    return int(a[4]) if len(a) > 4 and a[4].isdigit() else 7
rng = np.random.default_rng(_seed())
W3 = np.exp(2j * np.pi / 3)
MINLEV = 1 / 27     # smallest level set allowed, as a fraction of 3^n (rounds 5-6 used 1/27)

def pw(n): return (3 ** np.arange(n - 1, -1, -1)).astype(np.int64)
def coords(flat, n): return np.array(np.unravel_index(flat, (3,) * n), dtype=np.int8).T

def rref3(R):
    M = np.array(R, np.int64) % 3; r = 0
    for c in range(M.shape[1]):
        if r == len(M): break
        nz = np.flatnonzero(M[r:, c])
        if not nz.size: continue
        p = r + nz[0]; M[[r, p]] = M[[p, r]]; M[r] = (M[r] * M[r, c]) % 3
        f = M[:, c].copy(); f[r] = 0; M = (M - np.outer(f, M[r])) % 3; r += 1
    return M[:r]

def monomials(e):
    V = coords(np.arange(3 ** e), e).astype(np.int64)
    quad = [(V[:, i] * V[:, j]) % 3 for i in range(e) for j in range(i, e)]
    return np.stack(quad + [V[:, i] for i in range(e)], 1), e * (e + 1) // 2

class Spec:
    def __init__(s, A, n, K=40):
        s.n, s.N = n, 3 ** n; s.Ai = np.flatnonzero(A); s.s = len(s.Ai); s.alpha = s.s / s.N
        s.L = np.log2(1 / s.alpha); s.L3 = np.log(1 / s.alpha) / np.log(3); s.eps0 = 3.0 ** (-(s.L3 + 2))
        F = np.fft.fftn(A.reshape((3,) * n).astype(np.complex128 if n <= 14 else np.complex64)).ravel()
        F /= s.s
        s.D = 1 - float((F.astype(np.complex128) ** 3).real.sum())
        m = np.abs(F); m[0] = 0
        s.eta_lin = 2 * max(float((F[1:] * W3 ** t).real.max()) for t in range(3))
        top = np.argpartition(-m, 4 * K)[:4 * K]; top = top[np.argsort(-m[top])]
        X = coords(top, n); keep = []
        for i, x in enumerate(X):          # one representative per line {xi, -xi}
            nz = np.flatnonzero(x)
            if x[nz[0]] == 1: keep.append(i)
        s.top = X[keep][:K].astype(np.int64); s.topmag = m[top[keep][:K]]
        del F, m
        s.XA = coords(s.Ai, n).astype(np.int64); s.mons = {}

    def compress(s, B):
        e = len(B); v = (s.XA @ B.T) % 3
        return np.bincount(v @ pw(e), minlength=3 ** e).astype(np.float64)

    def ascend(s, a, e, restarts=6, start=None):
        if e not in s.mons: s.mons[e] = monomials(e)
        Mon, nq = s.mons[e]; m = Mon.shape[1]; per = float(3 ** (s.n - e)); Ne = 3 ** e
        ok_min = s.N * MINLEV
        def evalP(P, Qz):  # P: (Ne, k) values, Qz: (k,) zero-count of Q
            best = np.full(P.shape[1:], -9.0)
            eps = np.abs(3 * Qz - Ne) / Ne
            for t in range(3):
                I = (P == t); cV = I.sum(0) * per; cA = np.tensordot(a, I, (0, 0))
                val = np.where(cV >= ok_min, cA / np.maximum(cV, 1) / s.alpha - 1, -9.0)
                best = np.maximum(best, val)
            return np.where(eps >= s.eps0 - 1e-12, best, -9.0)
        out = (-9.0, None)
        for c0 in s.fit(a, e, Mon, nq, evalP):          # slice-compressed kernel fits first
            r_ = s._polish(c0, Mon, nq, evalP)
            if r_[0] > out[0]: out = r_
        for r in range(restarts):
            if r == 0 and start is not None: c = start.copy()
            elif r == 0: c = np.zeros(m, np.int64); c[nq + e - 1] = 1 if e else 0
            else: c = rng.integers(0, 3, m) * (rng.random(m) < 0.3)
            P = (Mon @ c) % 3; Q = (Mon[:, :nq] @ c[:nq]) % 3
            cur = float(evalP(P[:, None], np.array([np.count_nonzero(Q == 0)]))[0])
            for _ in range(60):
                Pn = (P[:, None, None] + Mon[:, :, None] * np.array([1, 2])[None, None, :]) % 3
                Qn = (Q[:, None, None] + Mon[:, :nq, None] * np.array([1, 2])[None, None, :]) % 3
                Qz = np.empty((m, 2)); Qz[:nq] = (Qn == 0).sum(0); Qz[nq:] = np.count_nonzero(Q == 0)
                val = evalP(Pn, Qz); k, d = np.unravel_index(np.argmax(val), val.shape)
                if val[k, d] <= cur + 1e-12: break
                cur = float(val[k, d]); c[k] = (c[k] + d + 1) % 3; P = Pn[:, k, d]
                if k < nq: Q = Qn[:, k, d]
            if cur > out[0]: out = (cur, c.copy())
        return out

    def _polish(s, c, Mon, nq, evalP):
        c = c.copy(); m = Mon.shape[1]
        P = (Mon @ c) % 3; Q = (Mon[:, :nq] @ c[:nq]) % 3
        cur = float(evalP(P[:, None], np.array([np.count_nonzero(Q == 0)]))[0])
        for _ in range(60):
            Pn = (P[:, None, None] + Mon[:, :, None] * np.array([1, 2])[None, None, :]) % 3
            Qn = (Q[:, None, None] + Mon[:, :nq, None] * np.array([1, 2])[None, None, :]) % 3
            Qz = np.empty((m, 2)); Qz[:nq] = (Qn == 0).sum(0); Qz[nq:] = np.count_nonzero(Q == 0)
            val = evalP(Pn, Qz); k, d = np.unravel_index(np.argmax(val), val.shape)
            if val[k, d] <= cur + 1e-12: break
            cur = float(val[k, d]); c[k] = (c[k] + d + 1) % 3; P = Pn[:, k, d]
            if k < nq: Q = Qn[:, k, d]
        return cur, c

    def fit(s, a, e, Mon, nq, evalP, T=150, keep=3):
        """candidate P from the heavy fibres: P vanishing on the top-weighted points of F3^e
        (exact null space, then RANSAC on subsets), scored exactly; returns the best few."""
        Ne = 3 ** e; m = Mon.shape[1]; M1 = np.concatenate([Mon, np.ones((Ne, 1), np.int64)], 1)
        order = np.argsort(-a); cands = []
        def add_kernel(rows):
            K = nullspace3(M1[rows])
            if len(K) == 0: return
            d = len(K)
            C = np.array(np.unravel_index(np.arange(1, 3 ** d), (3,) * d)).T if 3 ** d <= 244 else rng.integers(0, 3, (243, d))
            cands.append(((C @ K) % 3)[:, :m])
        for f in (1 / 9, 2 / 9, 1 / 3, 4 / 9):
            H = order[:max(1, int(round(f * Ne)))]
            add_kernel(H)
            if len(H) > m - 2:
                for _ in range(T // 4): add_kernel(rng.choice(H, m - 2, replace=False))
        if not cands: return []
        C = np.unique(np.concatenate(cands), axis=0); C = C[C.any(1)]
        if not len(C): return []
        P = (Mon @ C.T) % 3; Qz = ((Mon[:, :nq] @ C[:, :nq].T) % 3 == 0).sum(0)
        val = evalP(P, Qz); idx = np.argsort(-val)[:keep]
        return [C[i] for i in idx if val[i] > -9]

    def detect(s, emax=6, seeds=120, restarts=6):
        best = (-9.0, None, 0); K = len(s.top)
        # greedy seeds: grow the span by the top frequency that captures the most spectral energy
        # (sum of a(v)^2 of the compressed counts = alpha-weighted energy of f^ on the span)
        for g0 in range(min(8, K)):
            T = [g0]
            for e in range(2, emax + 1):
                bestg, bestE = None, -1.0
                for g in range(K):
                    if g in T: continue
                    B = rref3(s.top[T + [g]])
                    if len(B) < e: continue
                    En = float((s.compress(B) ** 2).sum())
                    if En > bestE: bestg, bestE = g, En
                if bestg is None: break
                T = T + [bestg]; B = rref3(s.top[T])
                val, c = s.ascend(s.compress(B), len(B), restarts)
                if val > best[0]: best = (val, (B, c), len(B))
        for e in range(1, emax + 1):
            trials = [np.arange(e)] + [rng.choice(K, e, replace=False) for _ in range(seeds if e > 1 else min(K, seeds))]
            if e == 1: trials = [np.array([i]) for i in range(K)]
            for T in trials:
                B = rref3(s.top[T]); ee = len(B)
                if ee == 0: continue
                val, c = s.ascend(s.compress(B), ee, restarts)
                if val > best[0]: best = (val, (B, c), ee)
        return best

def nullspace3(Mat):
    M = np.array(Mat, np.int64) % 3; rows, cols = M.shape; piv = []; r = 0
    for c in range(cols):
        if r == rows: break
        nz = np.flatnonzero(M[r:, c])
        if not nz.size: continue
        p = r + nz[0]; M[[r, p]] = M[[p, r]]; M[r] = (M[r] * M[r, c]) % 3
        f = M[:, c].copy(); f[r] = 0; M = (M - np.outer(f, M[r])) % 3; piv.append(c); r += 1
    free = [c for c in range(cols) if c not in piv]; basis = []
    for fc in free:
        v = np.zeros(cols, np.int64); v[fc] = 1
        for i, pc in enumerate(piv): v[pc] = (-M[i, fc]) % 3
        basis.append(v)
    return np.array(basis).reshape(-1, cols)

def rank_of(c, e):
    nq = e * (e + 1) // 2; G = np.zeros((e, e), np.int64); k = 0
    for i in range(e):
        for j in range(i, e):
            if i == j: G[i, i] = (2 * c[k]) % 3
            else: G[i, j] = G[j, i] = c[k] % 3
            k += 1
    return len(rref3(G))

def report(name, A, n, emax=6, seeds=120, truth=None):
    t0 = time.time(); S = Spec(A, n); val, sol, e = S.detect(emax, seeds)
    rk = rank_of(sol[1], e) if sol else -1
    tr = f" planted eta>={truth:.3f}" if truth is not None else ""
    print(f"{name}: n={n} |A|={S.s} L={S.L:.2f} D={S.D:.3f} D/L={S.D/S.L:.3f} eta_lin={S.eta_lin:.3f} "
          f"| slice eta={val:.3f} (span dim {e}, rank Q {rk}){tr} [{time.time()-t0:.0f}s]", flush=True)
    return val

def random_like(A, n):
    R = np.zeros(3 ** n, bool); R[rng.choice(3 ** n, int(A.sum()), replace=False)] = True; return R

def planted(n, r, dens_in, outl):
    """random P = Q + lam with Q of rank r (random basis), A = random dens_in-subset of {P = 0}, then a
    fraction outl of A replaced by uniform random points. Returns A, exact eta of the planted P."""
    while True:
        Bm = rng.integers(0, 3, (n, n))
        if len(rref3(Bm)) == n: break
    X = coords(np.arange(3 ** n), n).astype(np.int64); Y = (X @ Bm.T) % 3   # new coordinates
    diag = rng.integers(1, 3, r)
    P = ((Y[:, :r] ** 2) @ diag + Y[:, r]) % 3     # Q = sum d_i y_i^2, lam = y_r (not on rad? no: on rad)
    lvl = np.flatnonzero(P == 0); k = int(dens_in * len(lvl))
    inside = rng.choice(lvl, k, replace=False); no = int(outl * k)
    keep = inside[no:]; rest = np.setdiff1d(np.arange(3 ** n), keep)
    A = np.zeros(3 ** n, bool); A[keep] = True; A[rng.choice(rest, no, replace=False)] = True
    eta = max((A & (P == t)).sum() / (P == t).sum() for t in range(3)) / A.mean() - 1
    return A, eta

def planted_weak(n, r, alpha, eta0):
    """density alpha overall, alpha (1 + eta0) on the level set {P = 0} of a random rank-r
    P = Q + lam (lam non-zero on rad Q, so the level set has exactly 3^(n-1) points)."""
    while True:
        Bm = rng.integers(0, 3, (n, n))
        if len(rref3(Bm)) == n: break
    Y = (coords(np.arange(3 ** n), n).astype(np.int64) @ Bm.T) % 3
    P = ((Y[:, :r] ** 2) @ rng.integers(1, 3, r) + Y[:, r]) % 3; del Y
    p = np.where(P == 0, alpha * (1 + eta0), alpha * (1 - eta0 / 2))
    A = rng.random(3 ** n) < p
    eta = max((A & (P == t)).sum() / (P == t).sum() for t in range(3)) / A.mean() - 1
    return A, eta

def lev_lift(pad):
    from e2_lev_subspaces import lev_points
    from e5_deficient import to_set, twist
    P, n0 = lev_points(2); n = n0 + pad
    if pad:
        Zs = np.array(np.unravel_index(np.arange(3 ** pad), (3,) * pad)).T
        P = np.concatenate([np.repeat(P, len(Zs), 0), np.tile(Zs, (len(P), 1))], 1)
    return to_set(twist(P, n), n), n

def outliers(A0, frac):
    """replace a fraction frac of A0 by random non-members (same size)."""
    mem = np.flatnonzero(A0); non = np.flatnonzero(~A0); k = int(frac * len(mem))
    A = A0.copy(); A[rng.choice(mem, k, replace=False)] = False; A[rng.choice(non, k, replace=False)] = True
    return A

def batch_kill(n, dens, target_D, frac=0.02):
    """random set of density dens; repeatedly remove the frac of members on most 3APs (x+y+z=0)."""
    A = rng.random(3 ** n) < dens; fl = np.arange(3 ** n, dtype=np.int64); neg = np.zeros_like(fl)
    for w in pw(n): neg += ((-(fl // w)) % 3) * w
    while True:
        S = A.reshape((3,) * n).astype(np.float64); F = np.fft.fftn(S); del S
        c = np.fft.ifftn(F * F).real.ravel()[neg]; s = A.sum()
        D = 1 - float((F ** 3).real.sum()) / s ** 3; del F
        if D >= target_D: return A, D
        mem = np.flatnonzero(A); k = max(1, int(frac * len(mem)))
        A[mem[np.argpartition(-c[mem], k)[:k]]] = False

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "validate":
        for n in (8, 10, 12, 14):
            for r in (4, 6):
                for outl in (0.25, 0.4):
                    A, eta = planted(n, r, 0.25, outl)
                    report(f"planted rank-{r} level set, 25% dense inside, {int(outl*100)}% outliers, n={n}", A, n, 7, 150, eta)
            A0, nn = lev_lift(n - 6)
            for outl in (0.25, 0.4):
                A = outliers(A0, outl); tr = (A0 & A).sum() / A.sum() * 3 - 1
                report(f"Lev lift n={nn}, {int(outl*100)}% outliers", A, nn, 6, 120, tr)
            report(f"random set, same size as [Lev lift n={nn}]", random_like(A0, nn), nn, 6, 120)
    elif mode == "weak":      # power at small eta, and caps / killed sets, with MINLEV = argv[2]
        from e2_stress import greedy_cap
        MINLEV = float(sys.argv[2]); n = int(sys.argv[3]); tag = f" [min level {MINLEV:.3f}]"
        A = greedy_cap(n); report(f"greedy cap n={n}{tag}", A, n)
        al = A.mean()
        for i in range(2): report(f"random #{i+1}, same size as [greedy cap n={n}]{tag}", random_like(A, n), n)
        B, _ = batch_kill(n, 0.02, 0.6); report(f"random 2% set, 3APs killed to D>=0.6, n={n}{tag}", B, n)
        report(f"random, same size as [3AP-killed n={n}]{tag}", random_like(B, n), n)
        for r in (4, 6):
            for eta0 in (0.1, 0.2, 0.3, 0.5):
                W_, eta = planted_weak(n, r, al, eta0)
                report(f"weak planted rank-{r}, eta0={eta0}, cap density, n={n}{tag}", W_, n, 7, 120, eta)
    elif mode == "open":
        from e2_stress import greedy_cap
        for n in range(int(sys.argv[2]), int(sys.argv[3]) + 1):
            A = greedy_cap(n); report(f"greedy cap n={n}", A, n)
            for i in range(2): report(f"random #{i+1}, same size as [greedy cap n={n}]", random_like(A, n), n)
    elif mode == "kill":
        for n in range(int(sys.argv[2]), int(sys.argv[3]) + 1):
            A, _ = batch_kill(n, 0.02, 0.6); report(f"random 2% set, 3APs killed to D>=0.6, n={n}", A, n)
            for i in range(2): report(f"random #{i+1}, same size as [3AP-killed n={n}]", random_like(A, n), n)
