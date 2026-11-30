"""Round 8: a derivative-based (U^3-style) quadric detector that reaches high rank.

If A correlates with a level set of P = Q + lam, then for a shift h the product
g_h(x) = 1_A(x) 1_A(x + h) contains the linear phase omega^{+-b(x, h)} (b = polar form of Q), so its
Fourier transform peaks at +-G h, G the polar (Gram) matrix. We compute xi(h) = the top non-zero
frequency of g_h for a basis h_1..h_n and for h_1 + h_i (to fix the signs), solve G h_i = s_i xi_i,
symmetrise, set Q(x) = 2 x^T G x (so that its polar matrix is G), and pick lam as the top frequency
of 1_A(x) omega^{Q(x)}. The score eta(P) is then computed exactly on all of F3^n. Cost: about 2n
FFTs of size 3^n, independent of the rank. No compression to the rank, so rank up to n - 1 is
reachable.

Limit (power): the peak of g_h has size ~ |A cap (A+h)| ~ alpha^2 3^n times a constant, against
noise ~ (alpha^2 3^n)^(1/2), so the detector needs alpha^2 3^n large; at cap density
(alpha^2 3^n ~ 20-40 for n = 14..16) single shifts carry no usable signal.

Usage: e11_derivative_detector.py validate N | sparse N | open N  (one line per set)"""
import sys, time, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import e9_slice_detector as E
rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 8)
W3 = np.exp(2j * np.pi / 3)

def digit(fl, n, i):           # i-th coordinate (C order) of flat indices, int8
    return ((fl // 3 ** (n - 1 - i)) % 3).astype(np.int8)

def lin(fl, n, v):             # v . x mod 3 for all flat x
    out = np.zeros(len(fl), np.int8)
    for i in np.flatnonzero(v): out = (out + int(v[i]) * digit(fl, n, i)) % 3
    return out

def quad_vals(fl, n, G):       # Q(x) = 2 x^T G x mod 3, chunked
    out = np.empty(len(fl), np.int8); C = 1 << 20
    for s in range(0, len(fl), C):
        X = np.stack([digit(fl[s:s + C], n, i) for i in range(n)], 1).astype(np.int64)
        out[s:s + C] = (2 * np.einsum('ij,jk,ik->i', X, G, X)) % 3
    return out

def fft(v, n):
    return np.fft.fftn(v.reshape((3,) * n).astype(np.complex64)).ravel()

def peak(A, n, h):
    """top non-zero frequency of g_h = 1_A(x) 1_A(x+h), as a digit vector, and peak/rms."""
    fl = np.arange(3 ** n, dtype=np.int64)
    sh = np.zeros(3 ** n, np.int64)
    for i in range(n): sh += ((digit(fl, n, i).astype(np.int64) + h[i]) % 3) * 3 ** (n - 1 - i)
    g = A & A[sh]; del sh, fl
    F = np.abs(fft(g, n)); F[0] = 0; k = int(np.argmax(F))
    snr = F[k] / (np.sqrt((F ** 2).mean()) + 1e-9)
    return np.array(np.unravel_index(k, (3,) * n)), snr

def fit(A, n):
    while True:
        H = rng.integers(0, 3, (n, n))
        if len(E.rref3(H)) == n: break
    xi = []; snr = []
    for h in H: x, s = peak(A, n, h); xi.append(x); snr.append(s)
    sg = [1]
    for i in range(1, n):
        x, _ = peak(A, n, (H[0] + H[i]) % 3)
        p, m = (xi[0] + xi[i]) % 3, (xi[0] - xi[i]) % 3
        sg.append(1 if (np.array_equal(x, p) or np.array_equal(x, (-p) % 3)) else
                  (-1 if (np.array_equal(x, m) or np.array_equal(x, (-m) % 3)) else 0))
    Xi = np.array([(s * x) % 3 for s, x in zip(sg, xi)]).T      # columns G h_i
    Hinv = inv3(H.T)
    G = (Xi @ Hinv) % 3
    G = (2 * (G + G.T)) % 3                                       # symmetrise ((G+G^T)/2)
    return G, float(np.median(snr)), sg.count(0)

def inv3(M):
    n = len(M); Aug = np.concatenate([M % 3, np.eye(n, dtype=np.int64)], 1)
    R = E.rref3(Aug); return R[:, n:] % 3

def score(A, n, G):
    fl = np.arange(3 ** n, dtype=np.int64); q = quad_vals(fl, n, G); best = (-9.0, None)
    alpha = A.mean()
    for s in (1,):
        F = np.abs(fft(A * (W3 ** (s * q.astype(np.float64))), n)); top = np.argsort(-F)[:3]
        for k in top:
            lam = np.array(np.unravel_index(int(k), (3,) * n)); P = (q + lin(fl, n, (-lam) % 3)) % 3
            for t in range(3):
                Ip = P == t; c = Ip.sum()
                if c >= 3 ** n / 27:
                    eta = (A & Ip).sum() / c / alpha - 1
                    if eta > best[0]: best = (eta, lam)
    return best[0]

def report(name, A, n, truth=None):
    t0 = time.time(); best = None
    for attempt in range(3):          # new random shifts if signs did not resolve
        G, snr, bad = fit(A, n); eta = score(A, n, G)
        if best is None or eta > best[0]: best = (eta, G, snr, bad)
        if bad == 0: break
    eta, G, snr, bad = best
    rk = len(E.rref3(G)); a = A.mean()
    tr = f" planted eta={truth:.3f}" if truth is not None else ""
    print(f"{name}: n={n} |A|={int(A.sum())} alpha^2*3^n={a*a*3**n:.0f} | deriv eta={eta:.3f} (rank G {rk}, "
          f"median peak/rms {snr:.1f}, unresolved signs {bad}){tr} [{time.time()-t0:.0f}s]", flush=True)

def planted_big(n, r, dens_in, outl):
    """memory-light planted rank-r level set: P = sum d_i y_i^2 + y_r, y = Bx (random invertible B)."""
    while True:
        Bm = rng.integers(0, 3, (n, n))
        if len(E.rref3(Bm)) == n: break
    fl = np.arange(3 ** n, dtype=np.int64); P = lin(fl, n, Bm[r])
    for i, d in enumerate(rng.integers(1, 3, r)):
        y = lin(fl, n, Bm[i]).astype(np.int16); P = ((P + d * y * y) % 3).astype(np.int8)
    del fl
    lvl = np.flatnonzero(P == 0); k = int(dens_in * len(lvl))
    A = np.zeros(3 ** n, bool); keep = rng.choice(lvl, k, replace=False); no = int(outl * k)
    A[keep[no:]] = True
    out = rng.choice(3 ** n, no, replace=False); A[out] = True
    eta = max((A & (P == t)).sum() / (P == t).sum() for t in range(3)) / A.mean() - 1
    return A, eta

if __name__ == "__main__":
    mode, n = sys.argv[1], int(sys.argv[2])
    if mode == "validate":
        for r in sorted({4, 8, 12, 16, 20} & set(range(1, n)) | {n - 1}):
            for outl in (0.25, 0.4):
                A, eta = planted_big(n, r, 0.25, outl)
                report(f"planted rank-{r}, 25% dense inside, {int(outl*100)}% outliers", A, n, eta)
        report("random set, same density", rng.random(3 ** n) < A.mean(), n)
    elif mode == "sparse":            # density threshold: planted rank n-2, 25% outliers
        for d in (0.1, 0.03, 0.01, 0.003):
            A, eta = planted_big(n, n - 2, d, 0.25)
            report(f"planted rank-{n-2}, {d} dense inside, 25% outliers", A, n, eta)
    elif mode == "open":
        from e2_stress import greedy_cap
        A = greedy_cap(n); report("greedy cap", A, n)
        report("random, same size as greedy cap", E.random_like(A, n), n)
        B, _ = E.batch_kill(n, 0.02, 0.6); report("3AP-killed 2% set", B, n)
        report("random, same size as 3AP-killed", E.random_like(B, n), n)
