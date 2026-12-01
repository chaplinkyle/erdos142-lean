"""Round 22 (BIGJUMP_GENERAL §18): shared-centre (measure-level Mehler) pieces.

Units rho = 1, ambient nu = N(0, I_d) = N(0, x^2 I) * N(0, s^2 I), s^2 = 1 - x^2.
Pieces: t + N(0, s^2 I), centre t ~ N(0, x^2 I).
(A) Within-piece share of the variance of |z|^2 (radial) and of <u, z> (linear), Monte Carlo
    against the formulas 1 - x^4 and s^2. No d-dependence.
(B) Discrete Mehler kernel on the lattice h*Z: w(v) ~ exp(-pi v^2), K(v, .) = discrete Gaussian of
    width x centred at s*v. Worst detailed-balance error max |w(v)K(v,v') / (w(v')K(v',v)) - 1|
    as h/x grows.
(C) Re-centring does not fix the counting barrier: x, z in t + N(0, s^2 I) with shared t,
    y = (x + z)/2. Fraction of triples with all three in the bulk window ||.| - sqrt d| <= 2.
Run: python3 e29_covariant_pieces.py   (seconds; numpy)
"""
import numpy as np

rng = np.random.default_rng(1)

def part_a(n=20000):
    print("(A) within-piece share: radial (MC | 1-x^4), linear (MC | s^2)")
    for d in (100, 1000, 10000):
        row = []
        for x in (0.5, 0.8, 0.95):
            s = np.sqrt(1 - x * x)
            m = 200                                   # pieces
            t = rng.standard_normal((m, d)) * x
            g = rng.standard_normal((m, n // m, d)) * s
            z = t[:, None, :] + g
            r2 = (z ** 2).sum(-1)
            lin = z[..., 0]
            wr = r2.var(axis=1).mean() / r2.var()
            wl = lin.var(axis=1).mean() / lin.var()
            row.append(f"x={x}: {wr:.2f}|{1 - x**4:.2f} {wl:.2f}|{s*s:.2f}")
        print(f"  d={d:5d}  " + "   ".join(row))

def part_b():
    print("(B) discrete Mehler detailed-balance error on hZ (s = 0.6, x = 0.8)")
    s, x = 0.6, 0.8
    for h in (0.8, 0.4, 0.2, 0.1):
        v = np.arange(-int(4 / h), int(4 / h) + 1) * h
        w = np.exp(-np.pi * v ** 2)
        K = np.exp(-np.pi * (v[None, :] - s * v[:, None]) ** 2 / x ** 2)
        K /= K.sum(1, keepdims=True)
        J = w[:, None] * K
        err = np.abs(J / J.T - 1).max()
        print(f"  h/x={h / x:.3f}  error={err:.2e}")

def part_c(n=200000):
    print("(C) shared-centre triples with all of x, (x+z)/2, z in the bulk window")
    for d in (100, 1000, 10000):
        row = []
        for x in (0.5, 0.8, 0.95):
            s2 = 1 - x * x
            # |t + a|^2 etc. via scalar sufficient statistics
            T = x * x * rng.chisquare(d, n)
            A, B = s2 * rng.chisquare(d, n), s2 * rng.chisquare(d, n)
            # <t,a>, <t,a'>, <a,a'> are approximately normal with these variances
            ta = np.sqrt(T * A / d) * rng.standard_normal(n)
            tb = np.sqrt(T * B / d) * rng.standard_normal(n)
            ab = np.sqrt(A * B / d) * rng.standard_normal(n)
            X = T + A + 2 * ta
            Z = T + B + 2 * tb
            Y = T + ta + tb + (A + B + 2 * ab) / 4
            win = lambda q: np.abs(np.sqrt(q) - np.sqrt(d)) <= 2
            row.append(f"x={x}: {np.mean(win(X) & win(Y) & win(Z)):.3f}")
        print(f"  d={d:5d}  " + "  ".join(row))

if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
