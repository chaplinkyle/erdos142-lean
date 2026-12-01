"""e33: k-fold stability (S) of spectral moments T_j = sum_xi |mu_X^|^{2j} g^ (BIGJUMP_GENERAL §23).

A. Log-convexity and the single-step drop on random nonnegative spectra: T_{j+1}^2 <= T_j T_{j+2},
   and T_k <= (1-eps) T_0  =>  T_1 <= (1 - eps/k) T_0.
B. Shrink law.  Z/N, A = interval of length alpha N, g = mu_A o mu_A (g^ >= 0), X = discrete Gaussian
   of width c * alpha N.  T_{k+1}/T_1 depends on k c^2: (S) at level k needs c ~ k^{-1/2}.
C. L^2 obstruction.  A random of density alpha, X = A (small Fourier coefficients off 0, as for a
   GLC-captured set), g = mu_A o mu_A.  T_{k+1}/T_1 -> T_inf/T_1 = (xi = 0 term)/T_1, which falls
   with alpha: (S) fails as soon as off-zero spectral mass of g is not negligible.
Run: python3 e33_kfold_stability.py   (numpy, seconds).
"""
import numpy as np

rng = np.random.default_rng(33)


def moments(b, a, J):
    return np.array([(a * b ** j).sum() for j in range(J)])


def part_A():
    worst_lc, worst_drop = -np.inf, -np.inf
    for _ in range(2000):
        n = rng.integers(2, 40)
        a, b = rng.random(n) ** 3, rng.random(n)
        T = moments(b, a, 12)
        worst_lc = max(worst_lc, (T[1:-1] ** 2 - T[:-2] * T[2:]).max())
        for k in range(1, 11):
            eps = 1 - T[k] / T[0]
            worst_drop = max(worst_drop, T[1] - (1 - eps / k) * T[0])
    print(f"A  max(T_(j+1)^2 - T_j T_(j+2)) = {worst_lc:.2e}   "
          f"max(T_1 - (1 - eps/k) T_0) = {worst_drop:.2e}   (both <= 0)")


def gauss(N, w):
    x = np.arange(N)
    x = np.minimum(x, N - x).astype(float)
    s = np.exp(-x ** 2 / (2 * w * w))
    return s / s.sum()


def part_B():
    N, alpha = 40009, 0.05
    L = int(alpha * N)
    A = np.zeros(N); A[:L] = 1
    gh = np.abs(np.fft.fft(A / A.sum())) ** 2 * N        # g^ for g = mu_A o mu_A (>= 0)
    print("B  interval A, Gaussian X of width c*|A|: T_(k+1)/T_1   [rows c, cols k = 1, 4, 16, 64]")
    for c in (0.2, 0.1, 0.05, 0.025):
        b = np.abs(np.fft.fft(gauss(N, c * L))) ** 2
        T = moments(b, gh, 66)
        cells = " ".join(f"{T[k + 1] / T[1]:.3f}" for k in (1, 4, 16, 64))
        print(f"   c={c:<6} {cells}     (k c^2 at k=64: {64 * c * c:.3f})")


def part_C():
    N = 40009
    print("C  random A of density alpha, X = A: T_(k+1)/T_1 for k = 1, 4, 16, 64")
    for alpha in (0.2, 0.05, 0.01):
        A = (rng.random(N) < alpha).astype(float)
        m = np.fft.fft(A / A.sum())
        b, gh = np.abs(m) ** 2, np.abs(m) ** 2 * N
        T = moments(b, gh, 66)
        cells = " ".join(f"{T[k + 1] / T[1]:.3f}" for k in (1, 4, 16, 64))
        print(f"   alpha={alpha:<5} {cells}   (xi=0 share of T_1: {gh[0] * b[0] / T[1]:.3f})")


if __name__ == "__main__":
    part_A()
    part_B()
    part_C()
