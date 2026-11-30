"""Round 5. (a) Fourier-phase test: on a subspace Gamma of the dual spanned by the r largest
coefficients, how much better does a quadratic phase fit arg mu^ than a linear one, versus the
same magnitudes with random phases?  (b) Open half: local search over quadratic polynomials
P = Q + lin on F3^n for the largest relative density eta of A on a level set {P = t}, subject to
the bias of the homogeneous part, eps(Q) = |3 #{Q=0} - 3^n| / 3^n >= 3^-(L3+2), and the level set
having size >= 3^n/27. Compares eta with D/L and with a random set of the same size.
(c) coset mode: the same quadratic-phase fit on random affine cosets gamma0 + Gamma of the dual
(dim 3, gamma0 among the 50 largest coefficients), best over T trials, versus the same search on
a copy with globally shuffled phases.
Usage: e7_phase_quadric.py phase | quadric | coset"""
import sys, itertools, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from e2_stress import greedy_cap
from e5_deficient import lev_map, to_set, twist
from e6_deficient_graphs import deficient_graph
from e2_lev_subspaces import lev_points
import e3_codim_search as cs
rng = np.random.default_rng(11)
W3 = np.exp(2j * np.pi / 3)

def lev_lift(pad):
    P, n0 = lev_points(2); n = n0 + pad
    if pad:
        Zs = np.array(np.unravel_index(np.arange(3 ** pad), (3,) * pad)).T
        P = np.array([np.concatenate([p, z]) for p in P for z in Zs])
    return to_set(twist(P, n), n), n

def families(nmax):
    out = []
    for n in (8, 9, 10):
        if n <= nmax: out.append((f"greedy cap n={n}", greedy_cap(n), n))
    for pad in (0, 2, 4):
        A, n = lev_lift(pad)
        if n <= nmax: out.append((f"Lev k=2 lift n={n}", A, n))
    for _ in range(20):                         # pick q so that the graph is genuinely deficient
        Q, n, _ = deficient_graph(4); A = to_set(twist(Q, n), n)
        if stats(A, n)[1] > 0.15: break
    if n <= nmax:
        out.append(("deficient graph m=4 n=10", A, n))
        out.append(("deficient graph m=4 + 25% noise", A | (rng.random(3 ** n) < 0.25 * A.mean()), n))
    rnd = []
    for name, A, n in out:
        R = np.zeros(3 ** n, bool); R[rng.choice(3 ** n, A.sum(), replace=False)] = True
        rnd.append((f"random, same size as [{name}]", R, n))
    return out + rnd

def mu_hat(A, n):
    return np.fft.fftn(A.reshape((3,) * n).astype(complex)).ravel() / A.sum()

def stats(A, n):
    F = mu_hat(A, n); D = 1 - (F ** 3).real.sum()
    return F, D, np.log2(3 ** n / A.sum())

def top_gamma(F, n, r):
    Dg = cs.digits(n).astype(np.int64); order = np.argsort(-np.abs(F)); basis = []; B = []
    for f in order[1:]:
        v = Dg[f]
        if cs.reduce(v, basis).any():
            basis = cs.add_basis(basis, cs.reduce(v, basis)); B.append(v)
            if len(B) == r: break
    return np.array(B)

def quad_polys(r):
    """all (quadratic form + linear) polynomials on F3^r, evaluated on F3^r: array (#polys, 3^r)."""
    X = np.array(list(itertools.product(range(3), repeat=r)))
    mons = [X[:, i] * X[:, j] for i in range(r) for j in range(i, r)]
    lin = [X[:, i] for i in range(r)]
    Mq = np.array(mons) % 3; Ml = np.array(lin) % 3
    Cq = np.array(list(itertools.product(range(3), repeat=len(mons))))
    Cl = np.array(list(itertools.product(range(3), repeat=r)))
    return X, (Cq @ Mq) % 3, (Cl @ Ml) % 3

def fit_scores(vals, Pq, Pl):
    """max_q Re sum vals * w^q over linear-only and quadratic+linear phase functions."""
    E = W3 ** np.arange(3)
    lin = max((vals * E[p]).real.sum() for p in Pl)
    best = -1e9
    for q in Pq:
        s = (vals[None, :] * E[(q[None, :] + Pl) % 3]).real.sum(axis=1).max()
        best = max(best, s)
    return lin, best

def phase_mode():
    for r in (3, 4):
        X, Pq, Pl = quad_polys(r)
        for name, A, n in families(10):
            F, D, L = stats(A, n); G = top_gamma(F, n, r)
            idx = ((X @ G) % 3) @ (3 ** np.arange(n - 1, -1, -1))
            vals = F[idx].copy(); vals[0] = 0
            lin, quad = fit_scores(vals, Pq, Pl)
            mags = np.abs(vals); tot = mags.sum()
            rq = []
            for _ in range(5):
                rv = mags * W3 ** rng.integers(0, 3, mags.size) * np.exp(2j * np.pi * rng.random(mags.size) / 3)
                rq.append(fit_scores(rv, Pq, Pl)[1])
            print(f"r={r} {name}: D={D:.3f} L={L:.2f} sum|mu|={tot:.3f} lin-fit={lin/tot:.2f} "
                  f"quad-fit={quad/tot:.2f} random-phase quad-fit={np.mean(rq)/tot:.2f}", flush=True)

def quadric_mode(iters=20000, restarts=12):
    for name, A, n in families(10):
        F, D, L = stats(A, n); N = 3 ** n; s = A.sum(); alpha = s / N
        L3 = np.log(1 / alpha) / np.log(3); eps0 = 3.0 ** (-(L3 + 2))
        X = cs.digits(n).astype(np.int8)
        pairs = [(i, j) for i in range(n) for j in range(i, n)]
        mon = np.array([(X[:, i].astype(np.int16) * X[:, j]) % 3 for i, j in pairs], np.int8)
        lin = X.T.copy()
        Ai = A.astype(np.int32)
        best = (-1, None)
        for rs in range(restarts):
            cq = rng.integers(0, 3, len(pairs)); cl = rng.integers(0, 3, n)
            Qv = (cq @ mon.astype(np.int32)) % 3; Pv = (Qv + cl @ lin.astype(np.int32)) % 3
            def score(Qv, Pv):
                eps = abs(3 * np.count_nonzero(Qv == 0) - N) / N
                if eps < eps0: return -1, 0
                cntA = np.bincount(Pv[A], minlength=3); cntV = np.bincount(Pv, minlength=3)
                ok = cntV >= N / 27
                if not ok.any(): return -1, 0
                eta = np.where(ok, cntA / np.maximum(cntV, 1) / alpha - 1, -9)
                return eta.max(), eps
            cur, ceps = score(Qv, Pv)
            for it in range(iters):
                if rng.random() < 0.8:
                    k = rng.integers(len(pairs)); d = rng.integers(1, 3)
                    Q2 = (Qv + d * mon[k]) % 3; P2 = (Pv + d * mon[k]) % 3
                else:
                    k = rng.integers(n); d = rng.integers(1, 3); Q2 = Qv; P2 = (Pv + d * lin[k]) % 3
                sc, e2 = score(Q2, P2)
                if sc >= cur:
                    Qv, Pv, cur, ceps = Q2, P2, sc, e2
            if cur > best[0]: best = (cur, ceps)
        eta, eps = best
        print(f"{name}: n={n} L={L:.2f} D={D:.3f} D/L={D/L:.3f} best eta={eta:.3f} eps(Q)={eps:.4f} "
              f"(lemma codim <= {np.log(54/max(eps,1e-12))/np.log(3):.1f})", flush=True)

def coset_mode(r=3, T=2000):
    """cosets gamma0 + span(gamma_i - gamma0), gamma_0..gamma_r drawn from the 50 largest
    coefficients; score = max over quadratic polynomials q of |sum mu^ w^{-q}| / sum |mu^|,
    best over trials whose mass sum|mu^| is at least the median trial's."""
    X, Pq, Pl = quad_polys(r); E = W3 ** np.arange(3)
    P = ((Pq[:, None, :] + Pl[None, :, :]) % 3).reshape(-1, 3 ** r)
    Ph = E[P]
    for name, A, n in families(10):
        F, D, L = stats(A, n); Dg = cs.digits(n).astype(np.int64); w = 3 ** np.arange(n - 1, -1, -1)
        Fs = np.abs(F) * np.exp(1j * rng.permutation(np.angle(F)))   # shuffled phases
        top = np.argsort(-np.abs(F))[1:51]
        res = []
        for G_ in (F, Fs):
            trials = []
            for _ in range(T):
                pick = Dg[rng.choice(top, r + 1, replace=False)]
                B = (pick[1:] - pick[0]) % 3
                if np.linalg.matrix_rank(B) < r: continue
                pts = ((pick[0] + X @ B) % 3) @ w; vals = G_[pts]
                m = np.abs(vals).sum()
                trials.append((m, np.abs(Ph.conj() @ vals).max() / m))
            ms = np.median([t[0] for t in trials])
            res.append(max(f for m, f in trials if m >= ms))
        print(f"{name}: D={D:.3f} best quadratic-phase fit on a dim-{r} coset = {res[0]:.2f} "
              f"(shuffled phases: {res[1]:.2f})", flush=True)

if __name__ == "__main__":
    {"phase": phase_mode, "quadric": quadric_mode, "coset": coset_mode}[sys.argv[1]]()
