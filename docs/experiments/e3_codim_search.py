"""E''' search: best density of a cap set A on affine subspaces of codimension r = 1..R.
Beam search: an affine subspace is a list of independent functionals with levels; it is
extended by the (functional, level) maximizing |A ∩ W ∩ {f = j}|, found for all f at once from
the FFT of 1_{A ∩ W} (fibre counts a_j(f) = (|S| + 2 Re(w^{-j} S^(f)))/3). Gives lower bounds
on the true optimum (exact for r = 1). Reports gain = density/alpha and the fitted exponent e
in  log(gain_r) ~ r^e.
Usage: e3_codim_search.py lev K R BEAM | greedy N R BEAM [seed]"""
import sys, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])

def fibre_counts(S, n):
    s = S.sum(); F = np.fft.fftn(S.reshape((3,) * n).astype(np.complex64)).ravel()
    w = np.exp(-2j * np.pi / 3)
    return np.stack([(s + 2 * (F * w ** (-j)).real) / 3 for j in range(3)])   # (3, 3^n)

def digits(n):
    return np.array(np.unravel_index(np.arange(3 ** n), (3,) * n), dtype=np.int8).T

def reduce(v, basis):
    v = v.copy() % 3
    for b, p in basis:
        if v[p]: v = (v - v[p] * b) % 3
    return v

def add_basis(basis, v):
    p = int(np.flatnonzero(v)[0]); v = (v * (1 if v[p] == 1 else 2)) % 3
    return [((b - b[p] * v) % 3, pp) for b, pp in basis] + [(v, p)]

def search(A, n, R, beam):
    s = int(A.sum()); alpha = s / 3 ** n; Dg = digits(n)
    states = [(A.copy(), [])]; out = []
    for r in range(1, R + 1):
        cand = []
        for S, basis in states:
            C = fibre_counts(S, n)                      # counts of S in each fibre
            C[:, 0] = -1
            if basis:                                   # mask the span of chosen functionals
                Bm = np.array([b for b, _ in basis], dtype=np.int64)
                co = np.array(np.unravel_index(np.arange(3 ** len(basis)), (3,) * len(basis))).T
                span = (co @ Bm) % 3
                C[:, span @ (3 ** np.arange(n - 1, -1, -1))] = -1
            Cr = C.ravel(); K = min(50 * beam, Cr.size - 1)
            top = np.argpartition(Cr, -K)[-K:]; flat = top[np.argsort(Cr[top])[::-1]]
            taken = 0
            for idx in flat:
                j, f = divmod(int(idx), 3 ** n)
                fv = Dg[f].astype(np.int64)
                if not reduce(fv, basis).any(): continue  # dependent functional
                cand.append((C[j, f], S, basis, fv, j)); taken += 1
                if taken >= beam: break
        cand.sort(key=lambda t: -t[0])
        new = []; seen = set()
        for cnt, S, basis, fv, j in cand:
            vals = (Dg.astype(np.int64) @ fv) % 3
            S2 = S & (vals == j); key = hash(np.flatnonzero(S2).tobytes())
            if key in seen: continue
            seen.add(key); new.append((S2, add_basis(basis, reduce(fv, basis))))
            if len(new) >= beam: break
        states = new
        best = int(states[0][0].sum()); dens = best / 3 ** (n - r)
        out.append(dens / alpha)
        print(f"  r={r} best |A∩W|={best} density={dens:.4f} gain={dens/alpha:.3f} "
              f"log-gain/r={np.log(dens/alpha)/r:.3f}", flush=True)
    rs = np.arange(1, R + 1); g = np.log(np.array(out))
    ok = g > 1e-9
    e = np.polyfit(np.log(rs[ok]), np.log(g[ok]), 1)[0] if ok.sum() >= 2 else float('nan')
    print(f"  fitted exponent e (log gain ~ r^e) = {e:.2f}; L = {np.log2(1/alpha):.2f}", flush=True)

if __name__ == "__main__":
    kind = sys.argv[1]
    if kind == "lev":
        from e2_lev_subspaces import lev_points
        P, n = lev_points(int(sys.argv[2])); A = np.zeros(3 ** n, bool)
        A[(P % 3) @ (3 ** np.arange(n - 1, -1, -1))] = True
        print(f"Lev k={sys.argv[2]} n={n} |A|={A.sum()}", flush=True)
    else:
        from e2_stress import greedy_cap, rng
        n = int(sys.argv[2]); A = greedy_cap(n)
        print(f"greedy cap n={n} |A|={A.sum()}", flush=True)
    search(A, n, int(sys.argv[3]), int(sys.argv[4]))
