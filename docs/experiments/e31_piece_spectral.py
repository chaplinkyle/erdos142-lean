"""e31: within-piece covariance as off-ball spectral mass (BIGJUMP_GENERAL §21).

A. Identity check on Z/N (uniform centres): sum_t Cov_t(phi, psi) = <phi, (delta - s*s~) psi>
   = (1/N) sum_xi phihat conj(psihat) (1 - |sigmahat|^2).
B. k-fold powers: A random of density alpha in Z/N, X = A, phi_k = (mu_X o mu_X)^{*k},
   psi = g = 1_A o 1_A / (alpha^2 N).  Within-piece share of <phi_k, g> for a Fejer piece of
   half-width w.  k = 1 is the L^2 route (share ~ 1 for sparse A); the share decays like eta^{2k}.
C. Thin shell: phi = 1{| |z|^2 - d | <= w/2} / alpha in N(0, I_d), centres t ~ N(0, x^2 I), pieces
   t + N(0, s^2 I), s^2 + x^2 = 1.  Within-piece share of Var(phi) = 1 - Var(E[phi | t]) / Var(phi).
   d-free; near 1 once s >> alpha, so PieceSupply fails at constant s and the step must come
   from the paid branch (e30 B: moved-centre gain ~ 0.7 / x).
Run: python3 e31_piece_spectral.py   (numpy + scipy, seconds).
"""
import numpy as np
from scipy import stats

rng = np.random.default_rng(31)


def fejer(N, w):
    s = np.zeros(N)
    for a in range(-w, w + 1):
        s[a % N] = w + 1 - abs(a)
    return s / s.sum()


def part_A():
    N, w = 211, 7
    sig = fejer(N, w)
    phi, psi = rng.random(N), rng.random(N)
    within = 0.0
    for t in range(N):
        idx = (t + np.arange(N)) % N
        mp, mq = sig @ phi[idx], sig @ psi[idx]
        within += sig @ ((phi[idx] - mp) * (psi[idx] - mq))
    sh = np.fft.fft(sig)
    spec = (np.fft.fft(phi) * np.conj(np.fft.fft(psi)) * (1 - np.abs(sh) ** 2)).real.sum() / N
    print(f"A  within (real space) = {within:.10f}   spectral = {spec:.10f}")


def part_B():
    N, w = 20011, 40
    sh2 = np.abs(np.fft.fft(fejer(N, w))) ** 2
    print("B  within-piece share of <(mu_X o mu_X)^{*k}, g>, Fejer piece w = 40, N = 20011")
    for alpha in (0.2, 0.05, 0.01):
        A = (rng.random(N) < alpha).astype(float)
        Ah = np.fft.fft(A)
        m2 = np.abs(Ah / A.sum()) ** 2            # |mu_X^|^2, X = A
        gh = np.abs(Ah) ** 2 / (A.mean() ** 2 * N)  # g^ (>= 0)
        eta = np.sqrt(m2[1:].max())
        row = []
        for k in (1, 2, 4, 8):
            tot = (m2 ** k * gh).sum()
            wit = (m2 ** k * gh * (1 - sh2)).sum()
            row.append(f"k={k}: {wit / tot:.2e}")
        print(f"   alpha={alpha:<5} eta={eta:.3f}  " + "  ".join(row))


def part_C():
    print("C  thin shell: within-piece share of Var(phi)  [rows s, cols alpha]")
    for d in (100, 1000, 10000):
        out = []
        for s in (0.1, 0.3, 0.5):
            x = np.sqrt(1 - s * s)
            cells = []
            for alpha in (0.05, 0.01):
                lo, hi = stats.chi2.ppf(0.5 - alpha / 2, d), stats.chi2.ppf(0.5 + alpha / 2, d)
                r2 = x * x * stats.chi2.ppf((np.arange(4000) + 0.5) / 4000, d)  # |t|^2 quantiles
                p = (stats.ncx2.cdf(hi / s**2, d, r2 / s**2) - stats.ncx2.cdf(lo / s**2, d, r2 / s**2))
                m = p / alpha                         # E[phi | t]
                var_phi = 1 / alpha - 1
                cells.append(1 - m.var() / var_phi)
            out.append(f"s={s}: " + " ".join(f"{c:.3f}" for c in cells))
        print(f"   d={d:<6} " + "   ".join(out))


if __name__ == "__main__":
    part_A()
    part_B()
    part_C()
