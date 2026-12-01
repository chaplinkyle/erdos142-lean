"""Round 9: shift-averaged (U^3-type) quadric detector and its sensitivity at greedy-cap density.

f = 1_A - alpha. For a shift h, g_h = f(x) f(x+h) has a spectral peak at +-G h for a planted quadric
(G the Gram matrix). One shift is too noisy at cap density (alpha^2 3^n ~ 15-20), so we average:
the column G e is the displacement between the power spectra of g_h and g_{h+e}, for every h, so
    C_e(delta) = sum_{h in H} sum_xi P_h(xi) P_{h+e}(xi + delta),   P_h = |g_h^|^2 - mean,
peaks at delta = +-G e. Each (h, e) costs 3 FFTs of size 3^n; averaging over m = |H| shifts raises
the peak/noise ratio roughly like sqrt(m).

calib mode: plants a weak quadric (density alpha(1+eta0) on a level set of a rank-r P, alpha(1-eta0/2)
elsewhere; alpha = greedy-cap density at that n) and reports, for each m, the z-score of the true
column +-G e among all delta (median over directions e), and the rank of the true column among
all 3^n candidates (1 = found). eta0 = 0 is the null (z of a fixed random delta).
Usage: e12_shift_averaged.py calib N [m_max] | density N m_max alpha   (one line per (eta0, m))"""
import sys, time, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import e9_slice_detector as E
rng = np.random.default_rng(12)
CAP = {10: 872, 11: 1604, 12: 2877, 13: 5190, 14: 9293, 15: 16660, 16: 29707}   # greedy caps (rounds 6-8)

def setup(n):
    fl = np.arange(3 ** n, dtype=np.int64)
    Dg = np.stack([((fl // 3 ** (n - 1 - i)) % 3).astype(np.int8) for i in range(n)], 1)
    return Dg

def shift_index(Dg, h, n):
    w = (3 ** np.arange(n - 1, -1, -1)).astype(np.int64)
    return (((Dg + h[None, :].astype(np.int8)) % 3).astype(np.int64)) @ w

def planted(n, r, alpha, eta0, Dg):
    while True:
        Bm = rng.integers(0, 3, (n, n))
        if len(E.rref3(Bm)) == n: break
    d = rng.integers(1, 3, r)
    Y = (Dg.astype(np.int64) @ Bm[:r + 1].T) % 3
    P = ((Y[:, :r] ** 2) @ d + Y[:, r]) % 3; del Y
    p = np.where(P == 0, alpha * (1 + eta0), alpha * (1 - eta0 / 2))
    A = rng.random(3 ** n) < p
    G = sum(2 * int(d[i]) * np.outer(Bm[i], Bm[i]) for i in range(r)) % 3   # polar matrix
    return A, G

def power(f, idx, n):
    g = f * f[idx]
    P = np.abs(np.fft.fftn(g.reshape((3,) * n))).ravel() ** 2
    P[0] = 0; P -= P.mean(); return P

def calib(n, mmax, alpha=None, etas=(0.0, 0.5, 0.3, 0.2, 0.1, 0.05)):
    Dg = setup(n); w = (3 ** np.arange(n - 1, -1, -1)).astype(np.int64)
    alpha = alpha or CAP[n] / 3 ** n; dirs = [np.eye(n, dtype=np.int64)[i] for i in range(3)]
    for eta0 in etas:
        t0 = time.time()
        A, G = planted(n, min(8, n - 2), alpha, eta0 if eta0 else 0.0, Dg)
        f = (A - A.mean()).astype(np.float32)
        C = [np.zeros(3 ** n) for _ in dirs]; m = 0; checkpoints = [m_ for m_ in (4, 16, 64, 256, 1024) if m_ <= mmax]
        while m < checkpoints[-1]:
            h = rng.integers(0, 3, n)
            Ph = power(f, shift_index(Dg, h, n), n); Fh = np.conj(np.fft.fftn(Ph.reshape((3,) * n)))
            for k, e in enumerate(dirs):
                Pe = power(f, shift_index(Dg, (h + e) % 3, n), n)
                C[k] += np.fft.ifftn(Fh * np.fft.fftn(Pe.reshape((3,) * n))).real.ravel()
            m += 1
            if m in checkpoints:
                zs, rks = [], []
                for k, e in enumerate(dirs):
                    col = (G @ e) % 3 if eta0 else rng.integers(0, 3, n)
                    c = C[k].copy(); c[0] = np.nan; mu, sd = np.nanmean(c), np.nanstd(c)
                    v = max(c[int(col @ w)], c[int(((-col) % 3) @ w)])
                    zs.append((v - mu) / sd); rks.append(int((c > v).sum()) + 1)
                print(f"n={n} alpha^2*3^n={alpha**2*3**n:.0f} eta0={eta0} m={m}: z(true column) median {np.median(zs):.1f} "
                      f"[{', '.join(f'{z:.1f}' for z in zs)}], rank among 3^n {sorted(rks)} [{time.time()-t0:.0f}s]", flush=True)

if __name__ == "__main__":
    if sys.argv[1] == "calib":
        calib(int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 256)
    elif sys.argv[1] == "density":     # positive controls / density scan: eta0 = 1.5, 1, 0.5 at alpha = argv[4]
        calib(int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), (0.0, 1.5, 1.0, 0.5))
