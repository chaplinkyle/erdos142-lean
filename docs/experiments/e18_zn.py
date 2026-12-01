"""Round 12 (e18_zn): the Z/N analogue (N prime), Bohr sets in place of subgroups.

h = 1_A o 1_A / (alpha^2 N).  For a frequency set S and radius rho, B(S, rho) = {x : ||s x / N|| <= rho, s in S}.
E_B = average of h over B (self-overlap; the integer form of the round-11 criterion), and
gain_B = max_t |A cap (t + B)| / (alpha |B|) (density increment on a translate of B).
S is grown greedily (rank 1..R) from the top-K Fourier coefficients to maximise E_B, at rho = 1/4 and 1/10.
Families: behrend (digit spheres, 3AP-free, thinned / noised), bohrthr (low tail of
#{i <= m : ||a_i x/N|| < 1/6}, the analogue of zero-count thresholds), annulus (Bohr-coordinate annulus
sum ||a_i x/N||^2 in [R, R+w], analogue of sphere states), interval (a long AP: trivially structured),
rnd (noise).  Usage: e18_zn.py [N] [nworkers]"""
import sys, os, numpy as np, multiprocessing as mp

def nextprime(m):
    def ip(k):
        return k > 1 and all(k % q for q in range(2, int(k ** 0.5) + 1))
    while not ip(m):
        m += 1
    return m

def metrics(f, R=4, K=60, rhos=(0.25, 0.1)):
    N = len(f); A = f.sum(); a = A / N; x = np.arange(N)
    F = np.fft.fft(f); h = np.fft.ifft(np.abs(F) ** 2).real / (a * a * N)
    T = (F * F * F[(-2 * x) % N]).sum().real / N
    r3 = (T - A) / (A * a * a * (N - 1))
    P = np.abs(F) ** 2 / A ** 2; P[0] = 0
    top = np.argsort(-P[: N // 2 + 1])[:K]
    out = {"alpha": a, "u": float(np.log2(1 / a)), "r3": float(r3)}
    for rho in rhos:
        inB = np.ones(N, bool); S = []; Es = []; gs = []
        dist = {}
        for _ in range(R):
            best = (-1, None)
            for s in top:
                if s in S or s == 0:
                    continue
                if s not in dist:
                    v = (s * x % N) / N; dist[s] = np.minimum(v, 1 - v).astype(np.float32)
                B = inB & (dist[s] <= rho)
                if B.sum() < 8:
                    continue
                e = h[B].mean()
                if e > best[0]:
                    best = (e, s)
            if best[1] is None:
                break
            S.append(best[1]); inB &= dist[best[1]] <= rho; Es.append(best[0])
            cnt = np.fft.ifft(np.fft.fft(f) * np.conj(np.fft.fft(inB.astype(float)))).real
            gs.append(cnt.max() / (a * inB.sum()))
        out[f"E{rho}"] = Es; out[f"g{rho}"] = gs; out[f"B{rho}"] = int(inB.sum())
    return out

def build(spec):
    N, fam, par, seed = spec
    rng = np.random.default_rng(seed); x = np.arange(N)
    if fam == "behrend":
        b, thin, noise = par
        d = int(np.log(N / 2) / np.log(b)); dig = np.stack([(x // b ** i) % b for i in range(d)], 1)
        ok = (x < b ** d) & (dig < (b + 1) // 2).all(1) & (x < N // 2)
        sq = (dig ** 2).sum(1); Rr = np.bincount(sq[ok]).argmax(); f = (ok & (sq == Rr)).astype(float)
        f *= rng.random(N) >= thin; f = np.maximum(f, (rng.random(N) < noise * f.mean()).astype(float))
    elif fam == "bohrthr":
        m, tg = par
        Z = np.zeros(N, int)
        for _ in range(m):
            v = (rng.integers(1, N) * x % N) / N; Z += np.minimum(v, 1 - v) < 1 / 6
        vals = np.unique(Z); ok = [t for t in vals if (Z <= t).mean() <= tg]; f = (Z <= (ok[-1] if ok else vals[0])).astype(float)
    elif fam == "annulus":
        m, tg = par
        Q = np.zeros(N)
        for _ in range(m):
            v = (rng.integers(1, N) * x % N) / N; Q += np.minimum(v, 1 - v) ** 2
        lo = np.quantile(Q, 0.5); hi = np.quantile(Q, min(1, (Q <= lo).mean() + tg)); f = ((Q >= lo) & (Q <= hi)).astype(float)
    elif fam == "interval":
        f = (x < par * N).astype(float)
    else:
        f = (rng.random(N) < par).astype(float)
    if f.sum() < 20:
        return None
    m = metrics(f); g = (rng.random(N) < f.mean()).astype(float); mr = metrics(g)
    return spec, m, mr

def specs(N):
    out = []; s = 0
    for rep in range(2):
        for b in (4, 6, 8, 10):
            for thin, noise in ((0, 0), (0.5, 0), (0, 0.3), (0, 1.0)):
                s += 1; out.append((N, "behrend", (b, thin, noise), s))
        for m in (1, 2, 4, 8, 16, 32):
            for tg in (0.3, 0.1, 0.03, 0.01):
                s += 1; out.append((N, "bohrthr", (m, tg), s)); s += 1; out.append((N, "annulus", (m, tg), s))
        for tg in (0.3, 0.03):
            s += 1; out.append((N, "interval", tg, s)); s += 1; out.append((N, "rnd", tg, s))
    return out

def safe(spec):
    try:
        return build(spec)
    except Exception as e:
        return ("ERR", spec, repr(e))

if __name__ == "__main__":
    N = nextprime(int(sys.argv[1]) if len(sys.argv) > 1 else 131072)
    nw = int(sys.argv[2]) if len(sys.argv) > 2 else os.cpu_count()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "e18_zn.tsv")
    fm = lambda L: ",".join(f"{v:.3f}" for v in L)
    new = not os.path.exists(path)
    with open(path, "a") as fh, mp.Pool(nw, maxtasksperchild=4) as pool:
        if new:
            fh.write("N\tfam\tpar\talpha\tu\tr3\tE(rho=.25)\tErand\tgain(.25)\tE(rho=.1)\tErand(.1)\tgain(.1)\tgainrand(.1)\n")
        for res in pool.imap_unordered(safe, specs(N)):
            if res is None:
                continue
            if res[0] == "ERR":
                print("ERR", res[1:], flush=True); continue
            (N_, fam, par, seed), m, mr = res
            fh.write(f"{N_}\t{fam}\t{par}\t{m['alpha']:.5f}\t{m['u']:.2f}\t{m['r3']:.3f}\t{fm(m['E0.25'])}\t{fm(mr['E0.25'])}\t"
                     f"{fm(m['g0.25'])}\t{fm(m['E0.1'])}\t{fm(mr['E0.1'])}\t{fm(m['g0.1'])}\t{fm(mr['g0.1'])}\n"); fh.flush()
