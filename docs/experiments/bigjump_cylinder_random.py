"""bigjump_cylinder_random (BIGJUMP_GENERAL.md): few-3AP sets whose self-overlap energy stays bounded as L grows.

A = ({0,1}^m x F_3^(n-m)) ∩ R, R uniform random of density a1. {0,1}^m is 3AP-free in F_3^m, so the
nontrivial 3AP ratio is r3 ≈ (3/4)^m whenever a1^2 3^n >> 1, while alpha = (2/3)^m a1 and
L = log(1/alpha) grows as a1 -> 0. The greedy one-shot energy (as in bigjump_general_energy.py) should stay near
(3/2)^m (the cylinder's own structure) plus a noise floor 3^r/|A|.
Usage: python3 bigjump_cylinder_random.py n m R
"""
import sys, itertools
import numpy as np

n, m, R = (int(a) for a in sys.argv[1:4]); p = 3; N = p ** n
pts = np.array(list(itertools.product(range(p), repeat=n)), dtype=np.int64)
idx = lambda v: np.ravel_multi_index(tuple((v % p).T), (p,) * n)

def fourier(ind):
    return np.fft.fftn(ind.reshape((p,) * n)).ravel()

def r3(ind):
    F = fourier(ind); a = ind.mean()
    T = (F * F * F[idx(-2 * pts)]).sum().real / N ** 3
    return (T - a / N) / a ** 3

def greedy_energy(ind):
    F2 = np.abs(fourier(ind)) ** 2; A2 = F2[0]
    cand = np.argsort(-F2)[1:150]
    span = np.zeros((1, n), dtype=np.int64); out = []
    for _ in range(R):
        best = None
        for c in cand:
            new = (span[None] + np.arange(p)[:, None, None] * pts[c][None, None]).reshape(-1, n)
            e = F2[np.unique(idx(new))].sum() / A2
            if best is None or e > best[0]:
                best = (e, new)
        span = np.unique(best[1] % p, axis=0); out.append(best[0])
    return out

rng = np.random.default_rng(0)
cyl = (pts[:, :m] <= 1).all(1)
for k in range(0, 7):
    a1 = 3.0 ** (-k)
    ind = (cyl & (rng.random(N) < a1)).astype(float)
    a = ind.mean(); E = greedy_energy(ind)
    print(f"a1=3^-{k} |A|={int(ind.sum()):7d} L={np.log(1/a):.2f} r3={r3(ind):.3f} "
          f"log2E(r=1..{R})=" + " ".join(f"{np.log2(e):.2f}" for e in E) +
          f"  noise3^R/|A|={3**R/ind.sum():.3f}", flush=True)
print(f"(3/2)^m = {1.5**m:.3f}  log2 = {m*np.log2(1.5):.2f};  (3/4)^m = {0.75**m:.3f}")
