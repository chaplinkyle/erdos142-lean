"""Round 12 (e18_families): parallel sweep of structured few-3AP families in F_p^n for sets WITHOUT a big
one-round jump (metrics in e18_common).  Families (all composed with random invertible maps):
  thr   lower-tail coordinate threshold  #{i: x_i = 0} <= th                 (round-11 baseline)
  oc    overcomplete threshold  #{i<=m: <a_i,x> in S} <= th, m = c*n random forms, S = {0} or random
  oq    quadratic overcomplete threshold  #{i<=m: Q_i(x) = 0} <= th, random quadratic forms Q_i
  quad  level set / joint level set of k random quadrics {Q_1 = c_1, ..., Q_k = c_k}
  mix   oc-threshold intersected with a quadric low-tail set
  beh   rotated Behrend sphere set, thinned and with random noise added (perturbed Behrend)
  fib   fibred set {(y,z): y in B, z in M_y C + t_y} with random rotations M_y (Lean threeAPFree_fibred)
  rnd   uniform random set (noise)
Output: one TSV row per set to e18_results.tsv.  Usage: e18_families.py [nworkers]"""
import sys, os, itertools, numpy as np, multiprocessing as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import e18_common as C

def lowtail(Z, target):
    vals = np.unique(Z)
    ok = [t for t in vals if (Z <= t).mean() <= target]
    t = ok[-1] if ok else vals[0]
    return (Z <= t).astype(float)

def rand_quad(G, rng):
    p, n = G.p, G.n
    M = rng.integers(0, p, (n, n)); b = rng.integers(0, p, n)
    X = G.D
    return ((np.einsum('ij,jk,ik->i', X, M, X, optimize=True) + X @ b) % p)

def build(spec):
    p, n, fam, par, target, seed = spec
    rng = np.random.default_rng(seed); G = C.Grp(p, n); X = (G.D @ G.rand_inv(rng).T) % p
    if fam == "thr":
        f = lowtail((X == 0).sum(1), target)
    elif fam == "oc":
        m, S = par
        Sset = [0] if S == 0 else list(rng.choice(p, max(1, p // 2), replace=False))
        Z = np.zeros(G.N, np.int64)
        for _ in range(m):
            Z += np.isin((G.D @ rng.integers(0, p, n)) % p, Sset)
        f = lowtail(Z, target)
    elif fam == "oq":
        Z = sum((rand_quad(G, rng) == 0).astype(int) for _ in range(par))
        f = lowtail(Z, target)
    elif fam == "quad":
        f = np.ones(G.N)
        for _ in range(par):
            f *= (rand_quad(G, rng) == rng.integers(0, p))
    elif fam == "mix":
        m = par
        Z1 = sum(((G.D @ rng.integers(0, p, n)) % p == 0).astype(int) for _ in range(m))
        Z2 = sum((rand_quad(G, rng) == 0).astype(int) for _ in range(m))
        f = lowtail(Z1 + Z2, target)
    elif fam == "beh":
        thin, noise = par
        small = (2 * X < p).all(1); sq = (X ** 2).sum(1)
        r = np.bincount(sq[small]).argmax(); f = (small & (sq == r)).astype(float)
        if f.sum() < 3 or p == 3:
            small = (X < 2).all(1); s1 = X.sum(1); f = (small & (s1 == np.bincount(s1[small]).argmax())).astype(float)
        f = f * (rng.random(G.N) >= thin)
        f = np.maximum(f, (rng.random(G.N) < noise * f.mean()).astype(float))
    elif fam == "fib":
        n1 = par; n2 = n - n1
        Y, Zc = X[:, :n1], X[:, n1:]
        B = (Y == 0).sum(1) <= max(0, n1 // (p + 1))
        Gs = C.Grp(p, n2); pool = [(Gs.rand_inv(rng), rng.integers(0, p, n2)) for _ in range(16)]
        base = (Gs.D == 0).sum(1)
        ok = [t for t in range(n2 + 1) if (base <= t).mean() <= 0.4]; thz = ok[-1] if ok else 0
        yid = (Y @ (p ** np.arange(n1))) % 16; f = np.zeros(G.N)
        for k, (M, t) in enumerate(pool):
            sel = B & (yid == k)
            Zt = (Zc[sel] @ M.T + t) % p
            f[sel] = ((Zt == 0).sum(1) <= thz)
    elif fam == "rnd":
        f = (rng.random(G.N) < target).astype(float)
    if f.sum() < 2 or f.mean() > 0.9:
        return None
    s = C.summary(G, f, spec_R(p), rng)
    return spec, s

def spec_R(p):
    return {3: 7, 5: 5, 7: 4}[p]

def specs():
    out = []; seed = 1000
    sizes = [(3, 9), (3, 10), (3, 12), (5, 6), (5, 7), (5, 8), (7, 5), (7, 6), (7, 7)]
    for p, n in sizes * 2:
        for tg in (0.3, 0.1, 0.03, 0.01):
            for fam, pars in [("thr", [None]), ("oc", [(m, S) for m in (n + 2, 2 * n, 4 * n) for S in (0, 1)]),
                              ("oq", [2, n, 3 * n]), ("mix", [n // 2, n]), ("rnd", [None])]:
                for par in pars:
                    seed += 1; out.append((p, n, fam, par, tg, seed))
        for k in (1, 2, 3):
            seed += 1; out.append((p, n, "quad", k, None, seed))
        for thin in (0.0, 0.5):
            for noise in (0.0, 0.2, 1.0):
                seed += 1; out.append((p, n, "beh", (thin, noise), None, seed))
        for n1 in (2, n // 2):
            seed += 1; out.append((p, n, "fib", n1, None, seed))
    return out

def safe(spec):
    try:
        return build(spec)
    except Exception as e:
        return ("ERR", spec, repr(e))

if __name__ == "__main__":
    nw = int(sys.argv[1]) if len(sys.argv) > 1 else os.cpu_count()
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "e18_results.tsv")
    fm = lambda L: ",".join(f"{x:.3f}" for x in L)
    with open(out, "w") as fh, mp.Pool(nw, maxtasksperchild=4) as pool:
        fh.write("p\tn\tfam\tpar\ttarget\talpha\tu\tr3\tmaxP\tE(r=1..R)\tErand\tgain\tgainrand\n")
        for res in pool.imap_unordered(safe, specs()):
            if res is None:
                continue
            if res[0] == "ERR":
                print("ERR", res[1], res[2], flush=True); continue
            (p, n, fam, par, tg, seed), s = res
            fh.write(f"{p}\t{n}\t{fam}\t{par}\t{tg}\t{s['alpha']:.5f}\t{s['u']:.2f}\t{s['r3']:.3f}\t{s['maxP']:.4f}\t"
                     f"{fm(s['E'])}\t{fm(s['Erand'])}\t{fm(s['gain'])}\t{fm(s['grand'])}\n"); fh.flush()
