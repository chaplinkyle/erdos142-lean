"""e50 (BJ §56): do 3AP-free sets in Z/N organise their spectrum into doubling ladders?

For each set A in Z/N (N odd prime) we compute mu^(g) = (1/|A|) sum_{a in A} e(-ag/N), with
mu^(0) = 1, and the 3AP deficit D = -sum_{g != 0} Re(mu^(g)^2 mu^(-2g)) (D ~ 1 for 3AP-free A).

Reported:
* share of D from pairs (g, 2g) by size class of a(g) = |mu^(g)|^2 and a(2g), at level u;
* ladder ratio R2 = #{g in S : 2g in S}/|S| for the large spectrum S = {a >= u}, against the
  baseline |S|/N, and the same for the dilation 3 (control);
* number of connected components of the graph g -- 2g on S, its largest component, and the
  longest chain g, 2g, 4g, ... inside S.
Sets: Behrend sphere (digits base 2M), base-3 {0,1}-digit set (x3-closed), greedy 3AP-free in
random order, and a random set of the same density (control, not 3AP-free).
"""
import numpy as np, itertools, sys
rng = np.random.default_rng(50)

def behrend(N, M, d):
    best = None
    pts = np.array(list(itertools.product(range(M), repeat=d)), dtype=np.int64)
    r = (pts ** 2).sum(1)
    vals, cnt = np.unique(r, return_counts=True)
    r0 = vals[np.argmax(cnt)]
    sel = pts[r == r0]
    x = (sel * (2 * M) ** np.arange(d)).sum(1)
    assert 2 * x.max() < N
    return np.unique(x)

def base3(N):
    out, k = [], 0
    while True:
        x = int(np.base_repr(k, 2), 3)
        if 2 * x >= N: break
        out.append(x); k += 1
    return np.array(out)

def greedy(N):
    inA = np.zeros(N, bool); A = []
    for x in rng.permutation(N):
        ok = True
        for a in A:
            # x with a as an endpoint or the middle: 2a - x, (a + x)/2, 2x - a
            if inA[(2 * a - x) % N] or inA[(2 * x - a) % N] or inA[((a + x) * inv2) % N]:
                ok = False; break
        if ok:
            inA[x] = True; A.append(x)
    return np.array(A)

def stats(name, A, N, dil=(2, 3)):
    alpha = len(A) / N; L = np.log(1 / alpha)
    ind = np.zeros(N); ind[A] = 1
    mu = np.fft.fft(ind) / len(A)
    g = np.arange(N); g2 = (2 * g) % N
    term = -(mu ** 2 * mu[(-2 * g) % N]).real; term[0] = 0
    D = term.sum(); triv = 1 / (N * alpha ** 2)
    a = np.abs(mu) ** 2; a[0] = 0
    # number of pairs (g, 2g) carrying half of D, largest contributions first
    srt = np.sort(term)[::-1]; half_n = int(np.searchsorted(np.cumsum(srt), D / 2)) + 1
    out = [f"{name:9s} N={N} |A|={len(A)} alpha={alpha:.4f} L={L:.2f} D={D:.3f} "
           f"triv={triv:.3f} max a/alpha={a.max()/alpha:.2f} pairs_for_half_D={half_n}"]
    levels = [(f"{k}/|A|", k / len(A)) for k in (4, 16, 64)] + [("alpha", alpha)]
    for lev, u in levels:
        big = a >= u
        both = big & big[g2]; half = big ^ big[g2]; none = ~big & ~big[g2]
        S = np.nonzero(big)[0]
        if len(S) == 0:
            out.append(f"   u={lev}: S empty"); continue
        inS = np.zeros(N, bool); inS[S] = True
        base = len(S) / N
        Rs = " ".join(f"R{m}={inS[(m * S) % N].mean():.2f}" for m in dil)
        parent = {int(s): int(s) for s in S}
        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]; x = parent[x]
            return x
        for s0 in S:
            t = int((2 * s0) % N)
            if t in parent: parent[find(int(s0))] = find(t)
        roots = {}
        for s0 in S: roots.setdefault(find(int(s0)), []).append(int(s0))
        sizes = sorted((len(v) for v in roots.values()), reverse=True)
        best = 0
        for s0 in S:
            l, x = 0, int(s0)
            while inS[x] and l < 64: l += 1; x = (2 * x) % N
            best = max(best, l)
        out.append(f"   u={lev}: |S|={len(S)} shareD both={term[both].sum()/D:.2f} "
                   f"half={term[half].sum()/D:.2f} none={term[none].sum()/D:.2f} | "
                   f"{Rs} base={base:.4f} comps={len(sizes)} maxcomp={sizes[0]} chain2={best}")
    print("\n".join(out)); sys.stdout.flush()

if __name__ == "__main__":
    for N in (10007, 30011, 100003):
        inv2 = pow(2, -1, N)
        G = greedy(N)
        stats("greedy", G, N)
        stats("random", np.nonzero(rng.random(N) < len(G) / N)[0], N)
    for N, M, d in ((100003, 4, 5), (600011, 3, 7), (2000003, 4, 6)):
        stats("behrend", behrend(N, M, d), N, dil=(2, 3, 2 * M))
    for N in (100003, 600011):
        stats("base3", base3(N), N)
