"""Round 11: exact statistics of threshold sets in F_p^k (p = 3, 5, 7), u = log2(1/alpha) << k.

A_lo = {z : #zeros(z) <= th},  A_hi = {z : #zeros(z) >= th}  (th chosen so alpha ~ 2^-u).
Everything depends only on zero counts, so the solution densities are exact dynamic programs over
the coordinates (state = clamped zero counts of the 3 or 4 variables):
  r3 = P_{x,d}[x, x+d, x+2d in A] / alpha^3          (3AP density ratio; < 1 means few 3APs)
  r4 = P[x, y, z, w in A | x + y + z = 3w] / alpha^4  (Schoen's equation; < 1 means few solutions)
Big jumps (one round = one coordinate subspace): fixing j coordinates to a nonzero value (A_lo)
or to 0 (A_hi) gives coset density P(Bin(k-j, 1/p) <= th) resp. P(j + Bin(k-j,1/p) >= th).
j2 = codim for gain 2, ju = codim for gain u (a power jump, delta = 1), jfull = codim to density >= 1/2.
Usage: e16_threshold_fp.py"""
import itertools, numpy as np
from math import comb


class binom:
    """Exact binomial tails (no scipy on the box)."""
    @staticmethod
    def pmf(i, n, q):
        return comb(n, i) * q ** i * (1 - q) ** (n - i) if 0 <= i <= n else 0.0

    @staticmethod
    def cdf(t, n, q):
        return sum(binom.pmf(i, n, q) for i in range(0, min(t, n) + 1)) if t >= 0 else 0.0

    @staticmethod
    def sf(t, n, q):
        return sum(binom.pmf(i, n, q) for i in range(max(t + 1, 0), n + 1))

def patterns(p, eq):
    cnt = {}
    if eq == 3:
        for x, d in itertools.product(range(p), repeat=2):
            b = tuple(int(v % p == 0) for v in (x, x + d, x + 2 * d)); cnt[b] = cnt.get(b, 0) + 1
    else:
        for x, y, w in itertools.product(range(p), repeat=3):
            z = (3 * w - x - y) % p
            b = tuple(int(v % p == 0) for v in (x, y, z, w)); cnt[b] = cnt.get(b, 0) + 1
    tot = sum(cnt.values()); return [(np.array(b), c / tot) for b, c in cnt.items()]

def prob_all(p, k, th, side, eq):
    m = 3 if eq == 3 else 4; size = th + 2 if side == "lo" else th + 1
    P = np.zeros((size,) * m); P[(0,) * m] = 1.0
    pats = patterns(p, eq)
    for _ in range(k):
        Q = np.zeros_like(P)
        for b, q in pats:
            S = P
            for ax in range(m):
                if b[ax]:
                    T = np.zeros_like(S)
                    sl = [slice(None)] * m; sl2 = [slice(None)] * m
                    sl[ax] = slice(1, None); sl2[ax] = slice(0, -1); T[tuple(sl)] = S[tuple(sl2)]
                    sl[ax] = slice(-1, None); sl2[ax] = slice(-1, None); T[tuple(sl)] += S[tuple(sl2)]
                    S = T
            Q += q * S
        P = Q
    ok = slice(0, th + 1) if side == "lo" else slice(th, th + 1)
    return P[(ok,) * m].sum()

def alpha(p, k, th, side):
    return binom.cdf(th, k, 1 / p) if side == "lo" else binom.sf(th - 1, k, 1 / p)

def jumps(p, k, th, side, a, u):
    out = []
    for target in (2 * a, u * a, 0.5):
        j = next((j for j in range(k + 1) if
                  (binom.cdf(th, k - j, 1 / p) if side == "lo" else binom.sf(th - j - 1, k - j, 1 / p))
                  >= target), None)
        out.append(j)
    return out

def pick_th(p, k, side, ut):
    return min(range(k + 1), key=lambda t: abs(np.log2(max(alpha(p, k, t, side), 1e-300)) + ut))

def table():
    print("p side  k   th   u    r3     r4    j2  ju  jfull")
    for p in (3, 5, 7):
        for k in (40, 80):
            for side in ("lo", "hi"):
                for ut in (4, 8):
                    th = pick_th(p, k, side, ut); a = alpha(p, k, th, side); u = -np.log2(a)
                    r3 = prob_all(p, k, th, side, 3) / a ** 3
                    r4 = prob_all(p, k, th, side, 4) / a ** 4 if th <= 24 else float("nan")
                    j2, ju, jf = jumps(p, k, th, side, a, u)
                    print(f"{p} {side:3s} {k:4d} {th:4d} {u:4.1f} {r3:6.3f} {r4:6.3f}  {j2} {ju} {jf}",
                          flush=True)


def scaling(p=5, C0=0.5, us=(4, 6, 8, 10, 12)):
    """k = C0 u^3 (the Kelley-Meka-hard regime of ROUTE_TO_1_5.md), lower tail."""
    print(f"scaling p={p} C0={C0}: u  k  th  r3  j2  ju  jfull  ju/(u log2 u)")
    for ut in us:
        k = int(C0 * ut ** 3); th = pick_th(p, k, "lo", ut); a = alpha(p, k, th, "lo")
        u = -np.log2(a)
        r3 = prob_all(p, k, th, "lo", 3) / a ** 3 if th <= 45 else float("nan")
        j2, ju, jf = jumps(p, k, th, "lo", a, u)
        print(f"  {u:4.1f} {k:4d} {th:4d} {r3:6.3f} {j2:3d} {ju:3d} {jf:4d}  {ju / (u * np.log2(u)):.2f}",
              flush=True)


if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1 and sys.argv[1] == "scaling":
        scaling(int(sys.argv[2]) if len(sys.argv) > 2 else 5)
    else:
        table()
