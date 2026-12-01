"""Round 10: big density jumps in F_3^n.  One-shot (global spectrum) vs adaptive (nested) increments.

For a 3AP-free A in F_3^n of density alpha (u = log2(1/alpha)) we compare, at codimension r,
  adaptive  : r nested steps; each step picks the hyperplane coset (any frequency, any level)
              maximising the density of A inside the current affine subspace (Fourier, 2 FFTs/step);
  one-shot  : the r largest Fourier coefficients of the ORIGINAL 1_A (global information only),
              then the best coset of their common annihilator.
In the integers every nested step costs one Bohr narrowing (a factor 1/d in radius), while a one-shot
step costs one narrowing in total.  A paid step (LogLogPaid.lean) needs a gain of (log 1/alpha)^delta
per narrowing, so the question is whether one-shot keeps up with adaptive.
Families: greedy random cap; product cap C x C; fibred cap  U_{c in S} {c} x phi_c(C)  with random
affine phi_c (3AP-free by `threeAPFree_sigma` in Lean, hides the second level from the global spectrum);
spherical cap (greedy cap inside a Hamming sphere).
Prints one line per family: alpha, u, then log2(gain) at r = 1, 2, 4, 8, 12 for adaptive / one-shot.
Usage: e14_power_increment.py [seed]"""
import sys, numpy as np
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 14)

def coords(n):
    fl = np.arange(3 ** n)
    return np.stack([(fl // 3 ** (n - 1 - i)) % 3 for i in range(n)], 1).astype(np.int64)

def index(X, n):
    return (X % 3) @ (3 ** np.arange(n - 1, -1, -1))

def greedy_cap(n, order=None):
    D = coords(n); N = 3 ** n
    order = rng.permutation(N) if order is None else order
    forb = np.zeros(N, bool); A = []
    for x in order:
        if forb[x]:
            continue
        if A:
            forb[index(-(D[A] + D[x]), n)] = True
        A.append(x); forb[x] = True
    return np.array(A)

def best_cap(n, tries):
    return max((greedy_cap(n) for _ in range(tries)), key=len)

def ind(A, n):
    f = np.zeros(3 ** n); f[A] = 1; return f

def adaptive(f, n, R):
    """log2 gains after 1..R nested hyperplane-coset steps."""
    D = coords(n); N = 3 ** n; alpha = f.sum() / N
    W = np.ones(N); out = []
    w3 = np.exp(-2j * np.pi * np.arange(3) / 3)
    for _ in range(R):
        g = f * W
        G = np.fft.fftn(g.reshape((3,) * n)).ravel(); H = np.fft.fftn(W.reshape((3,) * n)).ravel()
        cg = (G[0].real + 2 * (np.conj(G)[:, None] * w3[None, :]).real) / 3
        cw = (H[0].real + 2 * (np.conj(H)[:, None] * w3[None, :]).real) / 3
        ok = (cw > 0.5) & (cw < W.sum() - 0.5)
        ratio = np.where(ok, cg / np.maximum(cw, 1), -1)
        k = np.argmax(ratio); xi, j = divmod(k, 3)
        if ratio.flat[k] <= 0:
            break
        W = W * (((D @ D[xi]) % 3) == j)
        out.append(np.log2((f * W).sum() / W.sum() / alpha))
    return out

def oneshot(f, n, R):
    D = coords(n); N = 3 ** n; alpha = f.sum() / N
    F = np.abs(np.fft.fftn(f.reshape((3,) * n)).ravel()); F[0] = 0
    order = np.argsort(-F); chosen = []; seen = set(); out = []
    for xi in order:
        neg = index(-D[xi], n)
        if xi in seen:
            continue
        seen.update([xi, neg]); chosen.append(xi)
        lab = index(D @ D[chosen].T, len(chosen))
        cA = np.bincount(lab, weights=f, minlength=3 ** len(chosen))
        cW = np.bincount(lab, minlength=3 ** len(chosen))
        out.append(np.log2((cA[cW > 0] / cW[cW > 0]).max() / alpha))
        if len(out) == R:
            break
    return out

def affine_copy(C, m):
    D = coords(m)
    while True:
        Mx = rng.integers(0, 3, (m, m))
        if round(abs(np.linalg.det(Mx))) % 3:
            break
    return index(D[C] @ Mx.T + rng.integers(0, 3, m), m)

def product(C, m):
    return np.array([a * 3 ** m + b for a in C for b in C])

def fibred(C, m):
    return np.array([a * 3 ** m + b for a in C for b in affine_copy(C, m)])

def spherical(n, w):
    D = coords(n); S = np.flatnonzero((D != 0).sum(1) == w)
    order = np.concatenate([rng.permutation(S), np.setdiff1d(np.arange(3 ** n), S)])
    A = greedy_cap(n, order)
    return np.intersect1d(A, S)

def randomset(n, size):
    return rng.choice(3 ** n, size, replace=False)

if __name__ == "__main__":
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    m = n // 2; R = n // 2; rs = sorted(set([1, 2, 3, 4, R]))
    Cm = best_cap(m, 50)
    G = greedy_cap(n)
    fams = [("greedy", G), ("random(=|greedy|)", randomset(n, len(G))),
            ("product", product(Cm, m)), ("fibred", fibred(Cm, m)),
            ("random(=|prod|)", randomset(n, len(Cm) ** 2)),
            ("sphere w=2n/3", spherical(n, 2 * n // 3))]
    print(f"n={n} |C{m}|={len(Cm)}  log2 gain at r={rs}: adaptive | one-shot | r to double (ad/os)")
    for name, A in fams:
        f = ind(A, n); a = f.mean(); u = np.log2(1 / a)
        ad = adaptive(f, n, R); os_ = oneshot(f, n, R)
        pick = lambda L: " ".join(f"{L[r-1]:4.2f}" if r <= len(L) else "  - " for r in rs)
        dbl = lambda L: next((i + 1 for i, g in enumerate(L) if g >= 1), "-")
        print(f"{name:17s} a={a:.4f} u={u:4.2f} | {pick(ad)} | {pick(os_)} | {dbl(ad)}/{dbl(os_)}")
