"""e27: the density-increment Gaussian local Chang iteration of BIGJUMP_GENERAL §17 on Z/N.

State: a probability measure nu(x) = prod_i psi_{b_i}((gamma_i x - s_i)/N) / Z (phase-shifted
theta-Bohr measure) and the potential xi = nu(X).  Step: if some theta has |mu^(theta)| >= eta
and |nu^(theta)| < eta/2 (mu = 1_X nu / xi), add theta at birth weight b and take the best
phase s in Z/N.  At the end: every theta in the eta-spectrum of mu has a fibre point
k (sum k_i gamma_i = -theta mod N) with q(k) = pi sum b_i k_i^2 below the §17 radius.
Run: python3 e27_gaussian_chang_iter.py   (numpy only, about a minute).
"""
import numpy as np

N = 10007
ETA = 0.3
B = 1.0          # birth weight: psi_b^(m) = exp(-pi b m^2)
M = 6            # Fourier truncation of psi_b


def psi(b, t):
    m = np.arange(-M, M + 1)
    return np.real(np.exp(-np.pi * b * m ** 2) @ np.exp(2j * np.pi * np.outer(m, t)))


def theta1(b):
    m = np.arange(-50, 51)
    return np.exp(-np.pi * b * m ** 2).sum()


def fhat(f):  # f^(theta) = sum_x f(x) e(theta x / N)
    return np.fft.ifft(f) * N


def run(name, X, gammas0=(), b0=1.0, max_steps=800):
    x = np.arange(N)
    nu = np.ones(N)
    freqs = []
    for g in gammas0:
        nu = nu * psi(b0, (g * x % N) / N)
        freqs.append((g, b0))
    nu /= nu.sum()
    one = X.astype(float)
    xi0 = (one * nu).sum()
    th = theta1(B)
    kappa = np.exp(-2 * np.pi * B) * ETA ** 2 / (4 * th ** 2)
    gains = []
    for _ in range(max_steps):
        xi = (one * nu).sum()
        mu = one * nu / xi
        mh, nh = np.abs(fhat(mu)), np.abs(fhat(nu))
        cand = np.where((mh >= ETA) & (nh < ETA / 2))[0]
        if len(cand) == 0:
            break
        t = cand[np.argmax(mh[cand])]
        # U(s), Z(s) for all phases s: push forward by x -> t x, convolve with psi_N
        pu = np.bincount(t * x % N, weights=one * nu, minlength=N)
        pz = np.bincount(t * x % N, weights=nu, minlength=N)
        k = psi(B, np.arange(N) / N)  # psi_N(y) = psi(y/N)
        U = np.real(np.fft.ifft(np.fft.fft(pu) * np.fft.fft(k)))
        Z = np.real(np.fft.ifft(np.fft.fft(pz) * np.fft.fft(k)))
        s = np.argmax(np.where(Z > 1e-300, U / np.maximum(Z, 1e-300), 0))
        new = nu * psi(B, ((t * x - s) % N) / N)
        nu = new / new.sum()
        freqs.append((int(t), B))
        gains.append((one * nu).sum() / xi)
    xi = (one * nu).sum()
    mu = one * nu / xi
    spec = np.where(np.abs(fhat(mu)) >= ETA)[0]
    # min q over fibres by DP over residues, |k_i| <= 3
    # full[r] = sum e^{-q}, half[r] = sum e^{-q/2} over the box fibre of r
    INF = 1e18
    dist = np.full(N, INF); dist[0] = 0.0
    full = np.zeros(N); full[0] = 1.0
    half = full.copy()
    for g, b in freqs:
        nd, nf, nh = np.full(N, INF), np.zeros(N), np.zeros(N)
        for kk in range(-3, 4):
            q = np.pi * b * kk * kk
            nd = np.minimum(nd, np.roll(dist, kk * g % N) + q)
            nf += np.roll(full, kk * g % N) * np.exp(-q)
            nh += np.roll(half, kk * g % N) * np.exp(-q / 2)
        dist, full, half = nd, nf, nh
    qmax = max(dist[(-spec) % N]) if len(spec) else 0.0
    eps = full[0] - 1
    bound = 2 * np.log(2 * half.max() / (ETA * (1 - eps))) if eps < 1 else float('inf')
    done = len(gains) < max_steps
    print(f"{name:20s} xi0={xi0:.4f} steps={len(gains):2d} xi_fin={xi:.4f} "
          f"min_gain={min(gains) if gains else float('nan'):.3f} kappa={kappa:.1e} "
          f"|spec|={len(spec):3d} max_q={qmax:.2f} bound={bound:.2f} eps={eps:.2f} "
          f"n={len(freqs)} done={done}")


def near(t, w):
    return np.abs(((t + 0.5) % 1.0) - 0.5) < w


if __name__ == "__main__":
    rng = np.random.default_rng(1)
    x = np.arange(N)
    run("Bohr(2 freq)", near(1234 * x / N, 0.05) & near(4321 * x / N, 0.15))
    run("Bohr in Bohr ambient", near(1234 * x / N, 0.05) & near(77 * x / N, 0.2), (77,))
    run("random 5%", rng.random(N) < 0.05)
    run("Bohr & random half", near(999 * x / N, 0.04) & (rng.random(N) < 0.5))
    run("interval (AP)", (x < 150))
    run("two-sided tails", near(321 * x / N, 0.5) & ~near(321 * x / N, 0.47))
