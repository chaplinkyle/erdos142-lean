"""bigjump_general_energy (BIGJUMP_GENERAL.md): one-shot self-overlap energy of *generic* few-3AP sets in F_p^n.

E_V = avg_{x in V} mu_A o mu_A (x) = sum_{xi in V^perp} |A^(xi)|^2 / |A|^2, V^perp chosen greedily
(span of up to R frequencies, each step adding the frequency that maximises E). Families:
  greedy  : random-order greedy 3AP-free set
  alter   : random set of density a0, then delete the points in the most 3APs until r3 <= 0.3
  sphere  : random half of a Behrend sphere {x in {0,1}^n-ish : |x|^2 = s} (structured control)
  random  : uniform random set of the same size as the family it is paired with
Prints one line per (family, seed): alpha, r3 = T/alpha^3, log2 E at r = 1..R, log2 best-coset gain.
Usage: python3 bigjump_general_energy.py p n R seeds [alteration_start_density]
"""
import sys, itertools
import numpy as np

p, n, R, seeds = (int(a) for a in sys.argv[1:5])
ALT = float(sys.argv[5]) if len(sys.argv) > 5 else 0.1
N = p ** n
pts = np.array(list(itertools.product(range(p), repeat=n)), dtype=np.int64)
idx = lambda v: np.ravel_multi_index(tuple((v % p).T), (p,) * n)
inv2 = pow(2, -1, p)

def fourier(ind):
    return np.fft.fftn(ind.reshape((p,) * n)).ravel()

def r3(ind):
    F = fourier(ind); a = ind.mean()
    neg2 = idx(-2 * pts)
    T = (F * F * F[neg2]).sum().real / N ** 3   # density of (x,d) 3APs incl. trivial
    return (T - a / N) / a ** 3                 # nontrivial (d != 0) only

def greedy_energy(ind):
    F2 = np.abs(fourier(ind)) ** 2; A2 = F2[0]
    cand = np.argsort(-F2)[1:200]
    span = np.zeros((1, n), dtype=np.int64); out = []
    for _ in range(R):
        best = None
        for c in cand:
            new = (span[None, :, :] + np.arange(p)[:, None, None] * pts[c][None, None, :]).reshape(-1, n)
            e = F2[np.unique(idx(new))].sum() / A2
            if best is None or e > best[0]:
                best = (e, new)
        span = np.unique(best[1] % p, axis=0); out.append(best[0])
    # best-coset gain on V = span^perp: coset of x is (x.xi_j)_j
    basis = span
    keys = (pts @ basis.T) % p
    _, inv = np.unique(keys, axis=0, return_inverse=True)
    cnt = np.bincount(inv.ravel(), weights=ind); tot = np.bincount(inv.ravel())
    gain = (cnt / tot).max() / ind.mean()
    return out, gain

def greedy_free(rng):
    ind = np.zeros(N); forb = np.zeros(N, bool); S = []
    for z in rng.permutation(N):
        if forb[z]: continue
        ind[z] = 1; a = pts[z]
        if S:
            s = pts[np.array(S)]
            forb[idx(2 * a - s)] = True; forb[idx(2 * s - a)] = True
            forb[idx(inv2 * (a + s))] = True
        forb[z] = True; S.append(z)
    return ind

def alteration(rng, a0, target=0.3):
    """Random set of density a0; repeatedly delete the points lying in the most 3APs
    until the nontrivial 3AP ratio r3 drops below target."""
    ind = (rng.random(N) < a0).astype(float)
    while r3(ind) > target:
        A = np.flatnonzero(ind); X = pts[A]; c = np.zeros(len(A))
        for i in range(len(A)):
            z = idx(2 * X - X[i]); ok = ind[z] > 0; ok[i] = False
            c[i] += ok.sum()                           # A[i] as an end
            mid = idx(inv2 * (X + X[i])); okm = ind[mid] > 0; okm[i] = False
            c[i] += okm.sum()                          # A[i] as an end (other side) / middle
        k = max(1, len(A) // 50)
        ind[A[np.argsort(-c - rng.random(len(A)))[:k]]] = 0
    return ind

def sphere(rng):
    sq = (np.minimum(pts, p - pts) ** 2).sum(1)
    vals, cnts = np.unique(sq, return_counts=True)
    s = vals[np.argmax(cnts)]
    ind = ((sq == s) & (pts.max(1) <= (p - 1) // 2)).astype(float)
    keep = rng.random(N) < 0.5
    return ind * keep

def report(name, ind):
    out, gain = greedy_energy(ind)
    print(f"{name:7s} a={ind.mean():.4f} r3={r3(ind):6.3f} log2E=" +
          " ".join(f"{np.log2(e):.2f}" for e in out) + f" gain={np.log2(gain):.2f}", flush=True)

for sd in range(seeds):
    rng = np.random.default_rng(sd)
    for name, ind in (("greedy", greedy_free(rng)), ("alter", alteration(rng, ALT)), ("sphere", sphere(rng))):
        report(name, ind)
        rnd = np.zeros(N); rnd[rng.choice(N, int(ind.sum()), replace=False)] = 1
        report("random", rnd)
