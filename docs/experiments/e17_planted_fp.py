"""Round 11: planted / perturbed sets with few 3APs in F_p^n (p = 5, 7), one round vs step by step.

Families (u = log2(1/alpha) well below n log2 p):
  threshold : {x : #zeros(Lx) <= th} for a random invertible L (lower-tail threshold, few 3APs);
  thinned   : threshold set intersected with a random set of density 1/2;
  behrend   : L^{-1} of {digits in [0, (p-1)/2], sum of squares = r} (3AP-free; Lean
              `threeAPFree_zmod_sphere`), r the most popular radius;
  random    : uniform random set of the same size as `threshold` (noise baseline).
For each: r3 = 3AP density / alpha^3 and r4 = (x+y+z=3w) density / alpha^4 (exact, by FFT), then log2 gains
at codim 1..R for adaptive (nested best hyperplane coset) and one-round (top-r global spectrum), and the
self-overlap criterion E_V h (Lean `exists_coset_card_mul_ge`: one-round gain >= E_V h) for the
one-round V.  Usage: e17_planted_fp.py [p] [n] [seed]"""
import sys, itertools, numpy as np
p = int(sys.argv[1]) if len(sys.argv) > 1 else 5
n = int(sys.argv[2]) if len(sys.argv) > 2 else 7
rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 17)
N = p ** n
D = np.stack([(np.arange(N) // p ** (n - 1 - i)) % p for i in range(n)], 1)
W = p ** np.arange(n - 1, -1, -1)
idx = lambda X: (X % p) @ W

def rand_inv():
    while True:
        M = rng.integers(0, p, (n, n))
        if round(abs(np.linalg.det(M))) % p:
            return M

def fft(f):
    return np.fft.fftn(f.reshape((p,) * n)).ravel()

def ratios(f):
    a = f.mean(); F = fft(f)
    def at(m):  # F at m*xi for all xi
        return F[idx(m * D)]
    r3 = (F * F * at(-2 + p)).sum().real / N ** 3 / a ** 3 if True else 0
    # x+y+z-3w = 0: sum_xi F(xi)^3 F(-3 xi) / N^4 (density among N^3 solutions)
    r4 = (F ** 3 * at((-3) % p)).sum().real / N ** 4 / a ** 4
    return r3, r4

def adaptive(f, R):
    a = f.mean(); Wm = np.ones(N); out = []
    negt = [idx((-t) * D) for t in range(p)]
    ph = np.exp(-2j * np.pi * np.outer(np.arange(p), np.arange(p)) / p)   # [t, j]
    for _ in range(R):
        G = fft(f * Wm); H = fft(Wm)
        Gt = np.stack([G[negt[t]] for t in range(p)], 1); Ht = np.stack([H[negt[t]] for t in range(p)], 1)
        cg = (Gt @ ph).real / p; cw = (Ht @ ph).real / p
        ok = (cw > 0.5) & (cw < Wm.sum() - 0.5)
        ratio = np.where(ok, cg / np.maximum(cw, 1), -1); k = np.argmax(ratio)
        if ratio.flat[k] <= 0:
            break
        xi, j = divmod(k, p); Wm = Wm * (((D @ D[xi]) % p) == j)
        out.append(np.log2((f * Wm).sum() / Wm.sum() / a))
    return out

def oneround(f, R):
    a = f.mean(); P = np.abs(fft(f)) ** 2; P[0] = 0; Pn = P / f.sum() ** 2
    basis = []; span = {0}; out = []; eh = []
    for xi in np.argsort(-P):
        if xi in span:
            continue
        basis.append(D[xi])
        B = np.array(basis); lab = idx(D @ B.T) if False else ((D @ B.T) % p) @ (p ** np.arange(len(basis)))
        cA = np.bincount(lab, weights=f, minlength=p ** len(basis)); cW = np.bincount(lab, minlength=p ** len(basis))
        out.append(np.log2((cA[cW > 0] / cW[cW > 0]).max() / a))
        span = set(idx(np.array(c) @ B) for c in itertools.product(range(p), repeat=len(basis)))
        eh.append(1 + Pn[list(span - {0})].sum())
        if len(out) == R:
            break
    return out, eh

def families():
    L = rand_inv(); Z = (((D @ L.T) % p) == 0).sum(1)
    th = max(t for t in range(n + 1) if (Z <= t).mean() <= 0.4)
    thr = (Z <= th).astype(float)
    thin = thr * (rng.random(N) < 0.5)
    X = (D @ rand_inv().T) % p
    small = (2 * X < p).all(1); sq = (X ** 2).sum(1)
    r = np.bincount(sq[small]).argmax(); beh = (small & (sq == r)).astype(float)
    rnd = np.zeros(N); rnd[rng.choice(N, int(thr.sum()), replace=False)] = 1
    return [("threshold", thr), ("thinned", thin), ("behrend", beh), ("random", rnd)]

if __name__ == "__main__":
    R = 4
    print(f"p={p} n={n}: name a u r3 r4 | adaptive log2 gain r=1..{R} | one-round | E_V h (one-round V)")
    for name, f in families():
        a = f.mean(); r3, r4 = ratios(f); ad = adaptive(f, R); os_, eh = oneround(f, R)
        fm = lambda L: " ".join(f"{x:4.2f}" for x in L)
        print(f"{name:9s} {a:.4f} {np.log2(1/a):4.1f} {r3:5.2f} {r4:5.2f} | {fm(ad)} | {fm(os_)} | {fm(eh)}",
              flush=True)
