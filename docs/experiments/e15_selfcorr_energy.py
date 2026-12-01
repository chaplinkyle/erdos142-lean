"""Round 10: one-shot gain = self-correlation average = spectral energy on a frequency subspace.

By `exists_coset_card_mul_ge` (Lean) the best coset of a subgroup V has gain >= E_{x in V} h(x),
h = 1_A o 1_A * N/|A|^2 (mean 1).  By Poisson summation E_V h = sum_{xi in V^perp} |A^(xi)|^2/|A|^2,
so a one-shot power gain G at codim r needs spectral energy >= G |A|^2 on an r-dim frequency
subspace (out of a total |A| N).  We span V^perp greedily by the largest coefficients and print
E_V h for r = 1..R, the max of h off 0 and the fraction of x with h >= 2, for caps vs random sets.
Usage: e15_selfcorr_energy.py [n] [seed]"""
import sys, itertools, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import e14_power_increment as E

def energy_curve(A, n, R):
    N = 3 ** n; f = E.ind(A, n); D = E.coords(n)
    P = np.abs(np.fft.fftn(f.reshape((3,) * n)).ravel()) ** 2 / len(A) ** 2
    order = np.argsort(-P); basis = []; span = {0}; out = []
    for xi in order:
        if xi in span:
            continue
        basis.append(D[xi])
        span = set(E.index(np.array(c) @ np.array(basis), n)
                   for c in itertools.product(range(3), repeat=len(basis)))
        out.append(P[list(span)].sum())
        if len(out) == R:
            break
    h = np.fft.ifftn(np.abs(np.fft.fftn(f.reshape((3,) * n))) ** 2).real.ravel() * N / len(A) ** 2
    h[0] = 0
    return out, h.max(), (h >= 2).mean()

if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    E.rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 15)
    m = n // 2; Cm = E.best_cap(m, 50); G = E.greedy_cap(n)
    fams = [("greedy cap", G), ("random(=greedy)", E.randomset(n, len(G))),
            ("product cap", E.product(Cm, m)), ("fibred cap", E.fibred(Cm, m)),
            ("sphere cap", E.spherical(n, 2 * n // 3))]
    R = 6
    print(f"n={n}: E_V h at r=1..{R} | max h(x!=0) | frac h>=2   (gain_oneshot >= E_V h)")
    for name, A in fams:
        cur, hm, fr = energy_curve(A, n, R)
        print(f"{name:16s} a={len(A)/3**n:.4f} | " + " ".join(f"{c:5.2f}" for c in cur) +
              f" | {hm:5.2f} | {fr:.4f}")
