"""bigjump_spectral_coherence (BIGJUMP_GENERAL.md §8): are the local pieces A_c = A ∩ (c+V) of a
3AP-free set "spectrally coherent" (similar |Â_c|² profiles, as for translates)?
G = F_p^n, V = {x : x_1 = x_2 = 0} (all p^2 cosets lie on many 3APs of G/V = F_p^2).
Families: greedy 3AP-free; random of the same size; quadratic shear {(u,y): y - q(u) e_1 ∈ Q},
q(u) = u_1^2 - s u_2^2 anisotropic, Q ⊆ {y_1 = 0} greedy 3AP-free (A is 3AP-free, pieces are
translates). Statistic: mean Pearson correlation of the profiles |Â_c(ξ)|²/|A_c|², ξ ∉ V^⊥,
over pairs of cosets with |A_c| >= half the mean.  Usage: python3 ... p n seeds"""
import sys, itertools, numpy as np
p, n, seeds = (int(a) for a in sys.argv[1:4]); N = p ** n
pts = np.array(list(itertools.product(range(p), repeat=n)), dtype=np.int64)
idx = lambda v: np.ravel_multi_index(tuple((v % p).T), (p,) * n)
inv2 = pow(2, -1, p)
s_non = next(s for s in range(1, p) if pow(s, (p - 1) // 2, p) == p - 1)
def greedy(rng, allowed):
    ind = np.zeros(N, bool); forb = ~allowed.copy(); S = []
    for z in rng.permutation(N):
        if forb[z]: continue
        ind[z] = True; a = pts[z]
        if S:
            s = pts[np.array(S)]
            forb[idx(2 * a - s)] = True; forb[idx(2 * s - a)] = True; forb[idx(inv2 * (a + s))] = True
        forb[z] = True; S.append(z)
    return ind
def is_free(ind):
    A = pts[ind]; S = set(map(tuple, A))
    for i in range(len(A)):
        for j in range(i + 1, len(A)):
            if tuple((inv2 * (A[i] + A[j])) % p) in S: return False
    return True
lab = pts[:, 0] * p + pts[:, 1]
outV = ~((pts[:, 2:] == 0).all(1))  # ξ ∉ V^⊥ = span(e1,e2)
def coherence(ind):
    prof = []; sizes = np.bincount(lab[ind], minlength=p * p)
    for c in range(p * p):
        if sizes[c] < 0.5 * sizes.mean() or sizes[c] < 2: continue
        f = np.abs(np.fft.fftn((ind & (lab == c)).reshape((p,) * n).astype(float)).ravel()) ** 2
        prof.append(f[outV] / sizes[c] ** 2)
    P = np.array(prof); C = np.corrcoef(P); k = len(P)
    return C[np.triu_indices(k, 1)].mean(), k
for sd in range(seeds):
    rng = np.random.default_rng(sd)
    g = greedy(rng, np.ones(N, bool))
    r = np.zeros(N, bool); r[rng.choice(N, g.sum(), replace=False)] = True
    Qm = greedy(rng, (pts[:, :3] == 0).all(1))          # Q ⊆ {u = 0, y_1 = 0}
    q = (pts[:, 0] ** 2 - s_non * pts[:, 1] ** 2) % p
    sh = Qm[idx(np.c_[np.zeros((N, 2), int), (pts[:, 2] - q) % p, pts[:, 3:]])]
    for name, ind in (("greedy", g), ("random", r), ("qshear", sh)):
        m, k = coherence(ind)
        extra = f" free={is_free(ind)}" if name == "qshear" and sd == 0 else ""
        print(f"p={p} n={n} {name} |A|={ind.sum()} cosets={k} mean_corr={m:.3f}{extra}", flush=True)
