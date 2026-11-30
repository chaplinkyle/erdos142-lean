"""E''' round 3: (a) quadratic graph + noise, (b) phase alignment of the best codim-r
subspace, (c) U^3 norms. Usage: e4_phase_u3.py noise | phase | u3"""
import sys, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from e2_lev_subspaces import lev_points
from e2_stress import greedy_cap, rng
import e3_codim_search as cs

def lev_set(k):
    P, n = lev_points(k); A = np.zeros(3 ** n, bool)
    A[(P % 3) @ (3 ** np.arange(n - 1, -1, -1))] = True
    return A, n

def r_e(A, n, R, beam):
    """codim needed for a factor-e gain (linear interpolation in log-gain)."""
    import io, contextlib
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf): cs.search(A, n, R, beam)
    g = [float(l.split('gain=')[1].split()[0]) for l in buf.getvalue().splitlines() if 'gain=' in l]
    lg = np.log(g)
    for r in range(len(lg)):
        if lg[r] >= 1:
            lo = lg[r - 1] if r else 0.0
            return r + (1 - lo) / (lg[r] - lo), g
    return float('nan'), g

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "noise":
        for k in (2, 3):
            A, n = lev_set(k); s = A.sum()
            for tag, B in [("lev", A),
                           ("lev+noise(x2)", A | (rng.random(3 ** n) < s / 3 ** n)),
                           ("lev 50% subsample", A & (rng.random(3 ** n) < 0.5)),
                           ("lev 25% subsample", A & (rng.random(3 ** n) < 0.25))]:
                F = np.fft.fftn(B.reshape((3,) * n).astype(complex)).ravel() / B.sum()
                D = 1 - (F ** 3).real.sum(); L = np.log2(3 ** n / B.sum())
                re, g = r_e(B, n, min(8, n), 8)
                print(f"k={k} {tag}: |A|={B.sum()} L={L:.2f} Dfull={D:.3f} r_e={re:.2f} "
                      f"r_e/L={re/L:.2f} gains={[round(x,2) for x in g[:6]]}", flush=True)
    elif mode == "phase":
        # decompose the gain of the best codim-r coset into its character contributions
        for name, (A, n) in [("lev k=3", lev_set(3)), ("greedy n=10", (greedy_cap(10), 10)),
                             ("greedy n=12", (greedy_cap(12), 12))]:
            s = A.sum(); F = np.fft.fftn(A.reshape((3,) * n).astype(complex)).ravel() / s
            mx = np.abs(F[1:]).max(); Dg = cs.digits(n).astype(np.int64)
            # rebuild best coset greedily (beam 1) and record functionals/levels
            S = A.copy(); basis = []; fl = []
            for r in range(1, 7):
                C = cs.fibre_counts(S, n); C[:, 0] = -1
                if basis:
                    Bm = np.array([b for b, _ in basis]); co = cs.digits(len(basis)).astype(np.int64)
                    C[:, ((co @ Bm) % 3) @ (3 ** np.arange(n - 1, -1, -1))] = -1
                j, f = divmod(int(np.argmax(C)), 3 ** n); fv = Dg[f]
                S &= (Dg @ fv) % 3 == j; basis = cs.add_basis(basis, cs.reduce(fv, basis)); fl.append((fv, j))
                # characters of Gamma = span(fl): contributions mu^(g) w^{-level}
                M = np.array([v for v, _ in fl]); lv = np.array([l for _, l in fl])
                co = cs.digits(r).astype(np.int64)[1:]
                gam = (co @ M) % 3; lev = (co @ lv) % 3
                gi = gam @ (3 ** np.arange(n - 1, -1, -1))
                contrib = (F[gi] * np.exp(2j * np.pi * lev / 3)).real    # sum = gain - 1
                mags = np.abs(F[gi])
                big = mags >= mx / 2
                print(f"{name} r={r}: gain-1={contrib.sum():.3f} #chars={len(gi)} "
                      f"aligned(Re>0)={np.mean(contrib > 0):.2f} coherence={contrib.sum()/mags.sum():.2f} "
                      f"share from |mu|<max/2={contrib[~big].sum()/contrib.sum():.2f} "
                      f"max|mu|={mx:.3f}", flush=True)
    elif mode == "u3":
        def u3(A, n):
            a = A.mean(); f = A.astype(float) / a - 1; Fn = f.reshape((3,) * n)
            idx = np.arange(3 ** n); Dg = cs.digits(n).astype(np.int64)
            w = 3 ** np.arange(n - 1, -1, -1); tot = 0.0
            for h in range(3 ** n):
                sh = ((Dg + Dg[h]) % 3) @ w
                d = f * f[sh]                                 # Delta_h f (real)
                G = np.fft.fftn(d.reshape((3,) * n)).ravel() / 3 ** n
                tot += (np.abs(G) ** 4).sum()
            return (tot / 3 ** n) ** (1 / 8)
        sets = [("lev k=2", lev_set(2)), ("greedy n=7", (greedy_cap(7), 7)),
                ("greedy n=8", (greedy_cap(8), 8)), ("lev k=3 (n=9)", lev_set(3))]
        for name, (A, n) in sets:
            R = np.zeros(3 ** n, bool); R[rng.choice(3 ** n, A.sum(), replace=False)] = True
            u, ur = u3(A, n), u3(R, n)
            # U^2 for comparison
            F = np.fft.fftn(A.reshape((3,) * n).astype(complex)).ravel() / A.sum(); F[0] = 0
            print(f"{name}: |A|={A.sum()} U3(f)={u:.3f} U3(random same size)={ur:.3f} "
                  f"U2(f)={(np.abs(F)**4).sum()**0.25:.3f}", flush=True)
