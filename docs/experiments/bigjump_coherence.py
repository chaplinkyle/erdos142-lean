"""bigjump_coherence (BIGJUMP_GENERAL.md §7). Coherence test: does one common V' (codim 1 inside V) capture the per-coset best local gains?
Usage: python3 bigjump_coherence.py n seeds
A in F_3^n greedy 3AP-free vs random same size. V = annihilator of top-2 Fourier frequencies.
R_common = max_eta E_{V∩ker eta}/E_V ; R_cover = sum_c w_c max_eta E_c(eta) (w_c ∝ |A_c|^2)."""
import sys, itertools, numpy as np
n, seeds = int(sys.argv[1]), int(sys.argv[2]); p = 3; N = p ** n
pts = np.array(list(itertools.product(range(p), repeat=n)), dtype=np.int64)
idx = lambda v: np.ravel_multi_index(tuple((v % p).T), (p,) * n)
def greedy(rng):
    ind = np.zeros(N, bool); forb = np.zeros(N, bool); S = []
    for z in rng.permutation(N):
        if forb[z]: continue
        ind[z] = True; a = pts[z]
        if S:
            s = pts[np.array(S)]
            forb[idx(2 * a - s)] = True; forb[idx(2 * s - a)] = True; forb[idx(2 * (a + s))] = True
        forb[z] = True; S.append(z)
    return ind
def test(ind):
    F2 = np.abs(np.fft.fftn(ind.reshape((p,) * n).astype(float)).ravel()) ** 2
    order = np.argsort(-F2)[1:]
    x1 = pts[order[0]]
    x2 = next(pts[o] for o in order if np.any((pts[o] - x1) % p) and np.any((pts[o] + x1) % p))
    A = pts[ind]; lab = (A @ x1 % p) * p + (A @ x2 % p)
    nc = np.bincount(lab, minlength=9).astype(float); w = nc ** 2 / (nc ** 2).sum()
    best_c = np.zeros(9); Rc = 0
    for eta in pts[1:]:
        j = A @ eta % p
        if len(np.unique(np.stack([A @ x1 % p, A @ x2 % p, j]), axis=1).T) <= 9: continue  # eta in span
        nj = np.bincount(lab * 3 + j, minlength=27).reshape(9, 3).astype(float)
        Ec = np.where(nc > 0, 3 * (nj ** 2).sum(1) / np.maximum(nc, 1) ** 2, 0)
        best_c = np.maximum(best_c, Ec); Rc = max(Rc, (w * Ec).sum())
    return Rc, (w * best_c).sum(), 9 * (nc ** 2).sum() / nc.sum() ** 2
for sd in range(seeds):
    rng = np.random.default_rng(sd); g = greedy(rng)
    r = np.zeros(N, bool); r[rng.choice(N, g.sum(), replace=False)] = True
    for name, ind in (("greedy", g), ("random", r)):
        Rc, Rv, EV = test(ind)
        print(f"{name} |A|={ind.sum()} E_V={EV:.3f} common={Rc:.3f} cover={Rv:.3f}", flush=True)
