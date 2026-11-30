"""Stress test of E'' in F_3^n:  for A with density alpha = 2^-L and 3AP deficiency
D = 1 - sum_g mu^(g)^3  (mu = 1_A / alpha, so mu^(0) = 1), is
        max_{g != 0} |mu^(g)|  >=  c * D / L   with c bounded away from 0?
(D counts nontrivial solutions only: the s diagonal triples x=y=z are dropped.)
We report  c_obs = L * max|mu^| / D  (L = log2(1/alpha)), the proved floor
alpha * D / (1 - alpha) (Lean: exists_increment_of_deficiency), the Parseval floor
|A|^{-1/2}, and the same statistic for a uniformly random set of the same size (noise).
Usage: python e2_stress.py <family> [args]; prints one line per set.
"""
import sys, itertools, numpy as np
rng = np.random.default_rng(int(sys.argv[-1]) if sys.argv[-1].isdigit() and len(sys.argv) > 3 else 1)

def digits(n):
    return np.array(np.unravel_index(np.arange(3 ** n), (3,) * n), dtype=np.int8).T

def stats(A, n):
    """A: boolean vector of length 3^n."""
    s = int(A.sum()); a = s / 3 ** n; L = np.log2(1 / a)
    F = np.fft.fftn(A.reshape((3,) * n).astype(np.complex64)).ravel() / s
    T = float((F.astype(np.complex128) ** 3).real.sum())
    m = np.abs(F); m[0] = 0
    # nontrivial deficiency: drop the s diagonal solutions x=y=z (weight 1/(alpha*s))
    return dict(n=n, size=s, L=L, D=1 - T + 1 / (a * s), Dfull=1 - T, mx=float(m.max()))

def noise(n, s, reps=2):
    v = []
    for _ in range(reps):
        R = np.zeros(3 ** n, bool); R[rng.choice(3 ** n, s, replace=False)] = True
        v.append(stats(R, n)['mx'])
    return float(np.mean(v))

def report(tag, A, n, extra=""):
    st = stats(A, n); a = st['size'] / 3 ** n
    c = st['L'] * st['mx'] / st['D'] if st['D'] > 1e-9 else float('nan')
    nz = noise(n, st['size'])
    print(f"{tag} n={n} |A|={st['size']} L={st['L']:.2f} D={st['D']:.3f} max={st['mx']:.4f} "
          f"c_obs={c:.3f} meshfloor={a*st['D']/(1-a):.2e} parseval={st['size']**-0.5:.4f} "
          f"Dfull={st['Dfull']:.3f} c_full={st['L']*st['mx']/st['Dfull'] if st['Dfull']>0 else float('nan'):.3f} noise_max={nz:.4f} c_noise={st['L']*nz/max(st['D'],1e-9):.3f} {extra}", flush=True)
    return st

def idx(X, n):
    """rows of digits -> flat index"""
    w = (3 ** np.arange(n - 1, -1, -1)).astype(np.int64)
    return (X.astype(np.int64) % 3) @ w

def greedy_cap(n, order=None):
    N = 3 ** n; Dg = digits(n)
    forb = np.zeros(N, bool); A = []
    order = rng.permutation(N) if order is None else order
    for p in order:
        if forb[p]: continue
        if A:
            P = Dg[np.array(A)]
            forb[idx(-(P + Dg[p]), n)] = True
        A.append(p); forb[p] = True
    out = np.zeros(N, bool); out[A] = True
    return out

def kill_3aps(A, n, target_D=None, steps=10**9, swap=False):
    """Greedy: remove the member on most 3APs (x+y+z=0, all in A); optionally re-add the
    non-member on fewest (swap keeps density)."""
    A = A.copy(); Dg = digits(n); neg = idx(-Dg, n)
    for t in range(steps):
        Fa = np.fft.fftn(A.reshape((3,) * n).astype(np.float64))
        c = np.fft.ifftn(Fa ** 2).real.ravel()[neg]
        mem = np.flatnonzero(A); 
        if target_D is not None and t % 20 == 0 and stats(A, n)['D'] >= target_D: break
        A[mem[np.argmax(c[mem])]] = False
        if swap:
            non = np.flatnonzero(~A); A[non[np.argmin(c[non])]] = True
    return A

def section(n, N, blk, C0, dilute=1.0):
    """A = {x in F_3^n : T x in C0^(N/blk)} for a random injective T: F_3^n -> F_3^N."""
    while True:
        T = rng.integers(0, 3, (N, n))
        if np.linalg.matrix_rank(T.astype(float)) == n: break
    Dg = digits(n).astype(np.int16); Y = (Dg @ T.T) % 3
    lut = np.zeros(3 ** blk, bool); lut[C0] = True
    A = np.ones(3 ** n, bool)
    for b in range(N // blk):
        A &= lut[idx(Y[:, b * blk:(b + 1) * blk], blk)]
    if dilute < 1: A &= rng.random(3 ** n) < dilute
    return A

def best_cap(blk, tries=300):
    best = None
    for _ in range(tries):
        c = np.flatnonzero(greedy_cap(blk))
        if best is None or len(c) > len(best): best = c
    return best

if __name__ == "__main__":
    fam = sys.argv[1]
    if fam == "greedycap":
        for n in map(int, sys.argv[2].split(',')):
            for rep in range(int(sys.argv[3]) if len(sys.argv) > 3 else 1):
                A = greedy_cap(n); report("greedycap", A, n)
    elif fam == "section":
        n = int(sys.argv[2])
        for blk in (2, 3, 4):
            C0 = best_cap(blk)
            for N in [n + k for k in (2, 4, 6, 8, 10, 12) if (n + k) % blk == 0] or []:
                A = section(n, N, blk, C0)
                if A.sum() >= 20: report(f"section(C0={len(C0)}/3^{blk},N={N})", A, n)
    elif fam == "hill":
        n = int(sys.argv[2])
        for u in map(float, sys.argv[3].split(',')):
            A = rng.random(3 ** n) < 2.0 ** -u
            A = kill_3aps(A, n, steps=int(sys.argv[4]), swap=True)
            report(f"hillswap(u={u})", A, n)
    elif fam == "killcap":
        # random set of density 2^-u, delete the worst points until 3AP-free-ish (D>=0.9)
        n = int(sys.argv[2])
        for u in map(float, sys.argv[3].split(',')):
            A = rng.random(3 ** n) < 2.0 ** -u
            A = kill_3aps(A, n, target_D=0.9); report(f"killrandom(u={u})", A, n)
    elif fam == "quad":
        n = int(sys.argv[2]); Dg = digits(n).astype(np.int32)
        for j in (1, 2, 3):
            A = np.ones(3 ** n, bool)
            for _ in range(j):
                M = rng.integers(0, 3, (n, n)); Q = np.einsum('ij,jk,ik->i', Dg, M, Dg) % 3
                A &= Q == rng.integers(0, 3)
            report(f"quadlevel(j={j})", A, n)
            B = kill_3aps(A, n, target_D=0.9); report(f"quadlevel-killed(j={j})", B, n)
    elif fam == "subunion":
        n = int(sys.argv[2]); Dg = digits(n).astype(np.int32)
        for r, k in ((4, 6), (5, 12), (6, 30), (7, 80)):
            A = np.zeros(3 ** n, bool)
            for _ in range(k):
                M = rng.integers(0, 3, (r, n)); b = rng.integers(0, 3, r)
                A |= np.all((Dg @ M.T) % 3 == b, axis=1)
            report(f"subunion(codim={r},k={k})", A, n)
            B = kill_3aps(A, n, target_D=0.9); report(f"subunion-killed(codim={r},k={k})", B, n)
    elif fam == "shell":
        n = int(sys.argv[2]); Dg = digits(n)
        for d in (2, 4, 8):
            W = rng.standard_normal((3, d, n)); W -= W.mean(0)
            S = sum(W[Dg[:, i], :, i] for i in range(n))       # (3^n, d)
            r = np.linalg.norm(S, axis=1); q = np.quantile(r, [0.97, 0.99])
            A = (r >= q[0]) & (r <= q[1]); report(f"shell(d={d})", A, n)
    elif fam == "product":
        m, k = int(sys.argv[2]), int(sys.argv[3])
        B = np.zeros(3 ** m, bool); B[best_cap(m)] = True
        stB = report("product-base", B, m)
        A = B.reshape((3,) * m)
        P = A
        for _ in range(k - 1): P = np.multiply.outer(P, A)
        report(f"product(B^{k})", P.ravel(), m * k)
