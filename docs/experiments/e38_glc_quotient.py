"""e38: the full GLC iteration of BIGJUMP_GENERAL §17 WITH Theorem Q quotient steps (§26).

Datum (gamma, W = diag(w), S, a) on Z/N, measure
  nu(x) ∝ U(x) = sum_{[k] in Z^n/(L∩S)} exp(-pi |pi k|_W^2) e(k·(gamma x/N - a)),
pi = W-orthogonal projection onto S^perp.  Coordinates outside J = supp(S) factor as 1-D thetas;
the block J is enumerated over classes Z^J/(S∩Z^J) (Fincke-Pohst on the projected form).
Step (§17.2(a)): if some theta has |mu'^(theta)| >= eta and |nu^(theta)| < eta/2, birth of theta
at width 1 with the best phase s.  Re-smoothing (Theorem Q, greedy form): while the measured
eps = Z_0/N - 1 exceeds EPS, add the shortest projected relation l (LLL on L) to S; the old
measure is the exact mixture  U_S = sum_m sigma^-1 exp(-pi (m+alpha)^2/sigma^2) U_{S', a_m},
a_m = a - (m+alpha) W u / sigma^2, u = pi l, sigma = |u|, alpha = l·a; keep the component with
the largest nu(X) (mixture lemma).  Checks: the mixture identity, ratio monotonicity, gains vs
kappa0 eta^2, smoothness after re-smoothing, final radius vs 2 log(2 Theta/((1-eps) eta)).
Run: python3 e38_glc_quotient.py   (numpy + sympy, a few minutes).
"""
import sys
import numpy as np
import sympy

ETA = 0.3
EPS = 1 / 3
TH1 = np.exp(-np.pi * np.arange(-30, 31) ** 2).sum()
KAPPA = np.exp(-2 * np.pi) * ETA ** 2 / (4 * TH1 ** 2)
RCUT = 12.0  # enumerate classes with |pi k|_W^2 <= RCUT (dropped terms <= e^{-12 pi})


def theta1d(w, t):
    """sum_m exp(-pi w m^2) e(m t), via the dual sum for small w."""
    t = np.asarray(t, float)
    if w >= 1.0:
        m = np.arange(-8, 9)
        return np.real(np.exp(-np.pi * w * m ** 2) @ np.exp(2j * np.pi * np.outer(m, t)))
    K = int(np.ceil(np.sqrt(30 * w / np.pi))) + 2
    n = np.arange(-K, K + 1)
    d = ((t + 0.5) % 1.0) - 0.5
    return np.exp(-np.pi * (d[None, :] - n[:, None]) ** 2 / w).sum(0) / np.sqrt(w)


def complement_rows(Sb):
    """Rows C with rows(Sb) ⊕ rows(C) = Z^s (Sb saturated); returns (C, saturated?)."""
    M = sympy.Matrix(Sb)
    r, s = M.shape
    A = M.copy()
    V = sympy.eye(s)
    for i in range(r):
        while True:
            nz = [j for j in range(i, s) if A[i, j] != 0]
            if not nz:
                break
            p = min(nz, key=lambda j: abs(A[i, j]))
            A.col_swap(i, p); V.col_swap(i, p)
            done = True
            for j in range(i + 1, s):
                if A[i, j] != 0:
                    q = A[i, j] // A[i, i]
                    A[:, j] = A[:, j] - q * A[:, i]
                    V[:, j] = V[:, j] - q * V[:, i]
                    if A[i, j] != 0:
                        done = False
            if done:
                break
    D = A[:, :r]
    sat = abs(D.det()) == 1
    Vi = V.inv()
    return np.array(Vi[r:, :].tolist(), dtype=np.int64), sat


def fincke_pohst(Q, R):
    """All integer t with t^T Q t <= R (Q positive definite)."""
    d = Q.shape[0]
    Lc = np.linalg.cholesky(Q)          # Q = L L^T
    U = Lc.T                            # t^T Q t = |U t|^2, U upper triangular
    out = []

    def rec(i, t, rem):
        if i < 0:
            out.append(t.copy())
            return
        c = -sum(U[i, j] * t[j] for j in range(i + 1, d)) / U[i, i]
        rad = np.sqrt(max(rem, 0)) / abs(U[i, i])
        for v in range(int(np.ceil(c - rad - 1e-12)), int(np.floor(c + rad + 1e-12)) + 1):
            t[i] = v
            z = U[i, i] * v + sum(U[i, j] * t[j] for j in range(i + 1, d))
            if z * z <= rem + 1e-12:
                rec(i - 1, t, rem - z * z)
                if len(out) > 2_000_000:
                    raise RuntimeError("enumeration too large")
        t[i] = 0
    rec(d - 1, np.zeros(d, dtype=np.int64), R)
    return np.array(out, dtype=np.int64).reshape(-1, d)


class Datum:
    def __init__(self, N, gam, w, S, a):
        self.N, self.gam, self.w = N, np.array(gam, np.int64), np.array(w, float)
        self.S = [np.array(l, np.int64) for l in S]
        self.a = np.array(a, float)

    @property
    def n(self):
        return len(self.gam)

    def J(self):
        if not self.S:
            return np.array([], np.int64)
        return np.where(np.any(np.array(self.S) != 0, axis=0))[0]

    def proj_form(self, scale=1.0):
        """P with |pi k|^2_W = k^T P k (W scaled by `scale`)."""
        W = np.diag(self.w * scale)
        if not self.S:
            return W
        Sb = np.array(self.S, float)
        G = Sb @ W @ Sb.T
        return W - W @ Sb.T @ np.linalg.solve(G, Sb @ W)

    def U(self, phase=True, scale=1.0):
        """Unnormalised measure on Z/N (all x)."""
        N = self.N
        x = np.arange(N)
        a = self.a if phase else np.zeros(self.n)
        J = self.J()
        out = np.ones(N)
        for i in range(self.n):
            if i in set(J.tolist()):
                continue
            out *= theta1d(self.w[i] * scale, (self.gam[i] * x % N) / N - a[i])
        if len(J):
            Sb = np.array(self.S)[:, J]
            C, sat = complement_rows(Sb)
            if not sat:
                raise RuntimeError("S∩Z^J not saturated")
            P = self.proj_form(scale)[np.ix_(J, J)]
            Q = C @ P @ C.T
            T = fincke_pohst(Q, RCUT)
            K = T @ C                                   # class representatives k_J
            q = np.einsum('ij,jk,ik->i', K, P, K)
            res = (K @ self.gam[J]) % N
            ph = K @ a[J]
            c = np.zeros(N, complex)
            np.add.at(c, res, np.exp(-np.pi * q) * np.exp(-2j * np.pi * ph))
            out *= np.real(np.fft.ifft(c) * N)
        return out

    def eps(self, scale=1.0):
        return self.U(phase=False, scale=scale).sum() / self.N - 1


def lll(B, G, delta=0.99):
    B = B.copy()
    n = len(B)

    def ip(u, v):
        return u @ G @ v
    k = 1
    Bs = B.astype(float)

    def gso(B):
        Bf = B.astype(float)
        mu = np.zeros((n, n)); bstar = np.zeros_like(Bf); Bn = np.zeros(n)
        for i in range(n):
            v = Bf[i].copy()
            for j in range(i):
                mu[i, j] = ip(Bf[i], bstar[j]) / Bn[j]
                v -= mu[i, j] * bstar[j]
            bstar[i] = v; Bn[i] = ip(v, v)
        return mu, Bn
    mu, Bn = gso(B)
    it = 0
    while k < n and it < 20000:
        it += 1
        for j in range(k - 1, -1, -1):
            qq = round(mu[k, j])
            if qq:
                B[k] -= qq * B[j]
                mu[k, :j + 1] -= qq * np.append(mu[j, :j], 1.0)
        if Bn[k] >= (delta - mu[k, k - 1] ** 2) * Bn[k - 1]:
            k += 1
        else:
            B[[k, k - 1]] = B[[k - 1, k]]
            mu, Bn = gso(B)
            k = max(k - 1, 1)
    return B


def shortest_relation(d):
    """A short vector of L (k·gamma ≡ 0) in the projected metric, not in S."""
    N, g = d.N, d.gam
    i0 = next(i for i in range(d.n) if np.gcd(int(g[i]), N) == 1)
    inv = pow(int(g[i0]), -1, N)
    B = np.zeros((d.n, d.n), np.int64)
    B[0, i0] = N
    row = 1
    for i in range(d.n):
        if i == i0:
            continue
        B[row, i] = 1
        B[row, i0] = (-int(g[i]) * inv) % N
        row += 1
    P = d.proj_form()
    G = P + 1e-3 * np.diag(d.w)
    R = lll(B, G)
    best, bq = None, np.inf
    for v in R:
        qv = v @ P @ v
        if qv > 1e-6 and qv < bq:
            best, bq = v, qv
    return reduce_mod_S(d, best), bq


def reduce_mod_S(d, l):
    """Subtract integer combinations of S from l (same class mod L∩S), shrinking |l|_W."""
    if not d.S:
        return l
    Sb = np.array(d.S, float)
    W = np.diag(d.w)
    for _ in range(5):
        c = np.round(np.linalg.solve(Sb @ W @ Sb.T, Sb @ W @ l)).astype(np.int64)
        if not c.any():
            break
        l = l - c @ np.array(d.S)
    return l


def ratio(U, one):
    return (U * one).sum() / U.sum()


def requot(d, one, log):
    """Greedy Theorem Q re-smoothing with mixture choice."""
    for _ in range(60):
        e = max(d.eps(), d.eps(scale=0.5))
        if e <= EPS:
            return d, e
        l, ql = shortest_relation(d)
        Uold = d.U()
        rold = ratio(Uold, one)
        P = d.proj_form()
        u_full = l - 0.0
        if d.S:
            Sb = np.array(d.S, float); W = np.diag(d.w)
            u_full = l - Sb.T @ np.linalg.solve(Sb @ W @ Sb.T, Sb @ W @ l)
        sig2 = l @ P @ l
        sig = np.sqrt(sig2)
        beta = np.diag(d.w) @ u_full / sig2
        alpha = l @ d.a
        mix = np.zeros(d.N)
        best = None
        M = int(np.ceil(sig * 4)) + 3
        m0 = -int(np.round(alpha))
        for m in range(m0 - M, m0 + M + 1):
            pm = np.exp(-np.pi * (m + alpha) ** 2 / sig2) / sig
            if pm < 1e-14:
                continue
            dm = Datum(d.N, d.gam, d.w, d.S + [l], d.a - (m + alpha) * beta)
            Um = dm.U()
            mix += pm * Um
            rm = ratio(Um, one)
            if best is None or rm > best[0]:
                best = (rm, dm)
        err = np.abs(mix - Uold).max() / np.abs(Uold).max()
        log.append(dict(q=np.pi * ql, err=err, lmax=int(np.abs(l).max()), supp=int((l != 0).sum()), rold=rold, rnew=best[0], eps_before=e))
        d = best[1]
    return d, max(d.eps(), d.eps(scale=0.5))


def final_maxq(d, spec):
    """max over the eta-spectrum of min over the fibre of q = pi |pi k|^2 (k·gamma ≡ -phi)."""
    if len(spec) == 0:
        return 0.0
    N = d.N
    J = d.J()
    Jset = set(J.tolist())
    INF = 1e18
    dist = np.full(N, INF)
    dist[0] = 0.0
    for i in range(d.n):
        if i in Jset:
            continue
        nd = np.full(N, INF)
        for kk in range(-3, 4):
            nd = np.minimum(nd, np.roll(dist, kk * int(d.gam[i]) % N) + np.pi * d.w[i] * kk * kk)
        dist = nd
    if len(J):
        Sb = np.array(d.S)[:, J]
        C, _ = complement_rows(Sb)
        P = d.proj_form()[np.ix_(J, J)]
        T = fincke_pohst(C @ P @ C.T, 4.0)
        K = T @ C
        q = np.pi * np.einsum('ij,jk,ik->i', K, P, K)
        res = (K @ d.gam[J]) % N
        nd = np.full(N, INF)
        for r0, q0 in zip(res, q):
            nd = np.minimum(nd, np.roll(dist, int(r0)) + q0)
        dist = nd
    return float(max(dist[(-spec) % N]))


def fhat(f):
    return np.fft.ifft(f) * len(f)


def run(name, N, X, base=(), cap=120):
    one = X.astype(float)
    x = np.arange(N)
    d = Datum(N, list(base), [1.0] * len(base), [], [0.0] * len(base))
    U = d.U()
    xi0 = ratio(U, one)
    births, qlog = [], []
    steps = 0
    for steps in range(cap):
        U = d.U()
        nu = U / U.sum()
        xi = (one * nu).sum()
        mh, nh = np.abs(fhat(one * nu / xi)), np.abs(fhat(nu))
        cand = np.where((mh >= ETA) & (nh < ETA / 2))[0]
        if len(cand) == 0:
            break
        t = int(cand[np.argmax(mh[cand])])
        pu = np.bincount(t * x % N, weights=one * nu, minlength=N)
        pz = np.bincount(t * x % N, weights=nu, minlength=N)
        k = theta1d(1.0, np.arange(N) / N)
        Uu = np.real(np.fft.ifft(np.fft.fft(pu) * np.fft.fft(k)))
        Zz = np.real(np.fft.ifft(np.fft.fft(pz) * np.fft.fft(k)))
        s = int(np.argmax(Uu / Zz))
        d = Datum(N, list(d.gam) + [t], list(d.w) + [1.0],
                  [np.append(l, 0) for l in d.S], list(d.a) + [s / N])
        xb = ratio(d.U(), one)
        d, e = requot(d, one, qlog)
        xr = ratio(d.U(), one)
        births.append((xb / xi, xr / xi, e))
    else:
        steps = cap
    U = d.U()
    nu = U / U.sum()
    xi = (one * nu).sum()
    spec = np.where(np.abs(fhat(one * nu / xi)) >= ETA)[0]
    nuh = np.abs(fhat(nu))
    e_fin = d.eps()
    e_half = d.eps(scale=0.5)
    Theta = 1 + e_half
    bound = 2 * np.log(2 * Theta / ((1 - e_fin) * ETA))
    maxq = final_maxq(d, spec)
    contain = all(nuh[p] >= ETA / 2 - 1e-12 for p in spec)
    mg = min(b[0] for b in births) if births else float('nan')
    mg2 = min(b[1] for b in births) if births else float('nan')
    mbound = 2 * np.log(1 / xi0) / KAPPA
    errs = max((r['err'] for r in qlog), default=0.0)
    mono = all(r['rnew'] >= r['rold'] - 1e-12 for r in qlog)
    qq = sorted({round(r['q'], 2) for r in qlog})
    print(f"{name:18s} N={N:5d} xi0={xi0:.3f} m={len(births):3d} xi={xi:.3f} "
          f"ming={mg:.4f}/{mg2:.4f} mbd={mbound:.0f} quot={len(qlog):2d} r={len(d.S):2d} n={d.n:3d} "
          f"eps={e_fin:.3f} eps/2={e_half:.3f} mixerr={errs:.1e} mono={mono} "
          f"|spec|={len(spec):3d} contain={contain} bound={bound:.2f} "
          f"q=[{min(qq) if qq else 0:.2f},{max(qq) if qq else 0:.2f}] maxq={maxq:.2f} "
          f"done={steps < cap}", flush=True)
    return d, births, qlog


def near(t, w):
    return np.abs(((t + 0.5) % 1.0) - 0.5) < w


if __name__ == "__main__":
    Ns = [int(a) for a in sys.argv[1:]] or [2003, 10007]
    print(f"kappa0*eta^2 = {KAPPA:.2e}, EPS = {EPS:.3f}")
    for N in Ns:
        rng = np.random.default_rng(1)
        x = np.arange(N)
        g1, g2, g3 = 1234 % N, 4321 % N, 77 % N
        run("Bohr(2 freq)", N, near(g1 * x / N, 0.05) & near(g2 * x / N, 0.15))
        run("Bohr in Bohr amb.", N, near(g1 * x / N, 0.05) & near(g3 * x / N, 0.2), (g3,))
        run("random 5%", N, rng.random(N) < 0.05)
        run("Bohr & rand half", N, near(999 * x / N, 0.04) & (rng.random(N) < 0.5))
        run("interval", N, x < (150 * N) // 10007)
        run("two-sided tails", N, near(321 * x / N, 0.5) & ~near(321 * x / N, 0.47))
