"""bigjump_incoherence_cost (BIGJUMP_GENERAL.md §9): does 3AP-freeness penalise incoherent pieces?
G = F_p^2 x F_p^k, V = 0 x F_p^k, so G/V = F_p^2 (every coset lies on many coset 3APs).
Each coset c gets a codim-r subspace U_c <= V: 'coherent' = one U for all c, 'incoherent' =
independent random U_c. Random greedy 3AP-free fill of the allowed set  U_c (+ c), compared
with an unrestricted greedy fill. Reports mean |A|.  Usage: python3 ... p k r seeds"""
import sys, itertools, numpy as np
p, k, r, seeds = (int(a) for a in sys.argv[1:5]); n = k + 2; N = p ** n
pts = np.array(list(itertools.product(range(p), repeat=n)), dtype=np.int64)
idx = lambda v: np.ravel_multi_index(tuple((v % p).T), (p,) * n)
inv2 = pow(2, -1, p)
lab = pts[:, 0] * p + pts[:, 1]
def greedy(rng, allowed):
    forb = ~allowed.copy(); S = []
    for z in rng.permutation(N):
        if forb[z]: continue
        a = pts[z]
        if S:
            s = pts[np.array(S)]
            forb[idx(2 * a - s)] = True; forb[idx(2 * s - a)] = True; forb[idx(inv2 * (a + s))] = True
        forb[z] = True; S.append(z)
    return len(S)
def rand_rows(rng):
    while True:
        M = rng.integers(0, p, (r, k))
        if np.linalg.matrix_rank(M) == r: return M  # rank over Q; fine as a random proxy
res = {"free": [], "coh": [], "incoh": []}
for sd in range(seeds):
    rng = np.random.default_rng(sd)
    res["free"].append(greedy(rng, np.ones(N, bool)))
    M = rand_rows(rng)
    res["coh"].append(greedy(rng, ((pts[:, 2:] @ M.T) % p == 0).all(1)))
    al = np.zeros(N, bool)
    for c in range(p * p):
        Mc = rand_rows(rng); sel = lab == c
        al[sel] = ((pts[sel, 2:] @ Mc.T) % p == 0).all(1)
    res["incoh"].append(greedy(rng, al))
print(f"p={p} k={k} r={r} allowed/coset={p**(k-r)} " +
      " ".join(f"{a}={np.mean(b):.1f}" for a, b in res.items()))
