"""Where does the 3AP deficiency of overcomplete thresholds live in Fourier space? (F_3^n, exact)

In F_3^n (-2 = 1) the normalized 3AP count (incl. trivial) is sum_g mu^(g)^3 with mu^(0) = 1, so
the deficiency is D = -sum_{g != 0} mu^(g)^3. We report D, max|mu^|*L, and the share of D coming
from coefficients with |mu^| < 1/L and < 1/(2L) -- the part a spectral (Chang at level ~1/L)
energy step cannot see.
"""
import numpy as np, itertools
rng = np.random.default_rng(7)

def run(n, k, u):
    X = np.array(list(itertools.product(range(3), repeat=n)), dtype=np.int64)
    R = rng.integers(0, 3, size=(k, n))
    Z = ((X @ R.T) % 3 == 0).sum(1)
    c = np.cumsum(np.bincount(Z, minlength=k + 1)) / len(X)
    th = max(int(np.argmax(c >= 2.0 ** -u)) - 1, 0)
    A = (Z <= th).astype(float); a = A.mean(); L = np.log(1 / a)
    F = np.fft.fftn(A.reshape((3,) * n)).ravel() / A.sum()
    m = np.abs(F); c3 = -(F ** 3).real; c3[0] = 0; m[0] = 0
    D = c3.sum()
    s1 = c3[m < 1 / L].sum() / D; s2 = c3[m < 1 / (2 * L)].sum() / D
    print(f"n={n} k={k} L={L:.2f} D={D:.3f} max|mu|L={m.max()*L:.2f} "
          f"share(|mu|<1/L)={s1:.2f} share(|mu|<1/2L)={s2:.2f} #(|mu|>=1/2L)={(m >= 1/(2*L)).sum()}")

if __name__ == "__main__":
    for k in (12, 24, 48, 96, 192, 384, 768):
        run(12, k, 5)
