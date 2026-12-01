"""e28: adversarial numerical checks of Theorem GLC (§17) and Theorem Q (§12); see §19.

A. Best-phase increment with heavy aliasing (small N, wide psi): max_s U/Z >= xi (1 + s*),
   s* = Psi(1)^2 |c^(theta)|^2 / (xi^2 sup(psi) Psi(0))  (the §17.2(a) bound before
   inserting eta), over random nu, X, theta.
B. Quotient mixture lemma (§17.2(b)) for n = 2 frequencies and S' = R*l, l in L:
   Theta_W(gamma x/N - a) = sum_j g^(j+alpha) nu_{W,S',a-b'_j}(x)   (unnormalised), and every
   phase-shifted quotient measure is >= 0.
C. Normaliser of phase-shifted quotient measures: |Z_a/N - 1| <= (off-zero theta mass) for all a.
D. Final radius: on a smooth datum, |nu+^| >= eta/2 implies nu_B'^ >= 1 - nu.
Run: python3 e28_glc_audit.py   (numpy only, seconds).
"""
import numpy as np

rng = np.random.default_rng(7)
MM = 40


def psi_coeffs(b):
    m = np.arange(-MM, MM + 1)
    return m, np.exp(-np.pi * b * m ** 2)


def test_A(trials=4000):
    worst = np.inf
    for _ in range(trials):
        N = int(rng.integers(3, 13))
        b = float(rng.choice([0.02, 0.1, 0.5, 1.0, 3.0]))
        m, w = psi_coeffs(b)
        Psi = np.array([w[(m % N) == z].sum() for z in range(N)])
        y = np.arange(N)
        psiN = np.real(np.exp(2j * np.pi * np.outer(y, np.arange(N)) / N) @ Psi)
        nu = rng.random(N) ** 3; nu /= nu.sum()
        X = rng.random(N) < rng.random()
        if not X.any() or X.all():
            continue
        xi = nu[X].sum()
        th = int(rng.integers(1, N))
        x = np.arange(N)
        U = np.array([(nu * X * psiN[(th * x - s) % N]).sum() for s in range(N)])
        Z = np.array([(nu * psiN[(th * x - s) % N]).sum() for s in range(N)])
        c = (X - xi) * nu
        ch = (c * np.exp(2j * np.pi * th * x / N)).sum()
        sstar = Psi[1] ** 2 * abs(ch) ** 2 / (xi ** 2 * psiN.max() * Psi[0])
        ok = Z > 1e-15
        gain = (U[ok] / Z[ok]).max() / xi - 1
        if sstar > 1e-12:
            worst = min(worst, gain / sstar)
    print(f"A  min over trials of actual gain / proved gain s* = {worst:.3f} (must be >= 1)")


def quot_measure(N, gam, Wm, l, b):
    """nu_{W,S',b}(x) unnormalised, S' = R l, via class representatives (k1, k2 mod l2)."""
    s2 = l @ Wm @ l
    x = np.arange(N)
    t = np.outer(x, gam) / N
    out = np.zeros(N, complex)
    qmin = Wm[0, 0] * Wm[1, 1] / s2  # projected weight of (1, 0) when l2 = 1
    K = int(np.ceil(np.sqrt(45 / (np.pi * qmin)))) + 2
    for k1 in range(-K, K + 1):
        for r in range(abs(l[1])):
            k = np.array([k1, r])
            q = k @ Wm @ k - (k @ Wm @ l) ** 2 / s2
            out += np.exp(-np.pi * q) * np.exp(2j * np.pi * ((t - b) @ k))
    return out


def theta_full(N, gam, Wm, a, K=20):
    x = np.arange(N)
    t = np.outer(x, gam) / N
    out = np.zeros(N, complex)
    for k1 in range(-K, K + 1):
        for k2 in range(-K, K + 1):
            k = np.array([k1, k2])
            out += np.exp(-np.pi * k @ Wm @ k) * np.exp(2j * np.pi * ((t - a) @ k))
    return out


def test_B(trials=30):
    errs, negs = [], []
    for _ in range(trials):
        N = int(rng.choice([11, 13, 17, 19, 23]))
        g = int(rng.integers(2, N))
        gam = np.array([1, g])
        # a relation l = (-g + N*u, 1) with small entries: pick l = ((-g) mod N, 1) - shift
        l1 = (-g) % N
        if l1 > N // 2:
            l1 -= N
        l = np.array([l1, 1])
        assert (l @ gam) % N == 0
        Wm = np.diag(rng.uniform(0.05, 0.6, 2))
        a = rng.random(2)
        s2 = l @ Wm @ l
        alpha = l @ a
        lhs = theta_full(N, gam, Wm, a)
        rhs = np.zeros(N, complex)
        j0 = -int(np.round(alpha))
        J = int(np.ceil(np.sqrt(45 * s2 / np.pi))) + 2
        for j in range(j0 - J, j0 + J + 1):
            coef = np.exp(-np.pi * (j + alpha) ** 2 / s2) / np.sqrt(s2)
            bj = (j + alpha) * (Wm @ l) / s2
            q = quot_measure(N, gam, Wm, l, a - bj)
            negs.append(min(q.real.min(), -np.abs(q.imag).max()) / np.abs(q).max())
            rhs += coef * q
        errs.append(np.abs(lhs - rhs).max() / np.abs(lhs).max())
    print(f"B  mixture identity: max rel. error {max(errs):.1e}; "
          f"min (quotient measure)/max = {min(negs):.1e} (must be >= 0)")


def test_C(trials=30):
    worst = -np.inf
    for _ in range(trials):
        N = int(rng.choice([101, 211, 307]))
        g = int(rng.integers(2, N))
        gam = np.array([1, g])
        l1 = (-g) % N
        if l1 > N // 2:
            l1 -= N
        l = np.array([l1, 1])
        Wm = np.diag(rng.uniform(0.3, 3.0, 2))
        # off-zero mass of pi L: L/(L cap S') -> projected lattice; enumerate L points
        s2 = l @ Wm @ l
        tail = 0.0
        for k1 in range(-60, 61):
            for k2 in range(-60, 61):
                k = np.array([k1, k2])
                if (k @ gam) % N or k[0] * l[1] - k[1] * l[0] == 0:
                    continue
                tail += np.exp(-np.pi * (k @ Wm @ k - (k @ Wm @ l) ** 2 / s2))
        # each class in L/(L cap S') counted |l2| = 1 times per projected point
        for _ in range(5):
            a = rng.random(2)
            a = a - (l @ a) * (Wm @ l) / s2 * 0  # phase condition: make l.a integer
            a[0] += (np.round(l @ a) - l @ a) / l[0] if l[0] else 0
            Z = quot_measure(N, gam, Wm, l, a).sum().real
            worst = max(worst, abs(Z / N - 1) - tail)
    print(f"C  max over trials of |Z_a/N - 1| - tail = {worst:.2e} (must be <= 0)")


def fourier_bins(N, gam, Wm, a, K):
    """nu^(phi) * Z/N = sum_{k : k.gamma = -phi} e^{-pi |k|_W^2} e(-k.a), over a box."""
    k1, k2 = np.meshgrid(np.arange(-K, K + 1), np.arange(-K, K + 1), indexing="ij")
    k1, k2 = k1.ravel(), k2.ravel()
    q = Wm[0, 0] * k1 ** 2 + Wm[1, 1] * k2 ** 2
    val = np.exp(-np.pi * q) * np.exp(-2j * np.pi * (k1 * a[0] + k2 * a[1]))
    phi = (-(k1 * gam[0] + k2 * gam[1])) % N
    out = np.zeros(N, complex)
    np.add.at(out, phi, val)
    return out


def test_D(trials=200, smooth=True):
    """Final radius (§17.2(d)): smooth datum, |nu+^(phi)| >= eta/2 => nu_B'^(phi) >= 1 - nu."""
    worst, used = np.inf, 0
    for _ in range(trials):
        N = int(rng.choice([1009, 2003, 4001]))
        gam = np.array([1, int(rng.integers(2, N))])
        eta, nu_ = float(rng.uniform(0.05, 1)), float(rng.uniform(0.02, 1))
        eps = 0.9 * min(nu_ / 2, 1 / 3)
        R2 = 2 / np.pi * np.log(2 * (1 + eps) / ((1 - eps) * eta))
        c2 = nu_ / (2 * np.pi * R2)
        Wm = np.diag(rng.uniform(0.05, 3.0, 2))
        Kb = int(np.ceil(np.sqrt(40 / (np.pi * c2 * Wm.diagonal().min())))) + 2
        B = fourier_bins(N, gam, c2 * Wm, np.zeros(2), Kb).real
        if (B[0] - 1 > eps) == smooth:  # keep only (non-)smooth data
            continue
        used += 1
        a = rng.random(2)
        F = fourier_bins(N, gam, Wm, a, Kb)
        nuh = np.abs(F / F[0].real)
        Bh = B / B[0]
        sel = nuh >= eta / 2
        worst = min(worst, (Bh[sel] - (1 - nu_)).min())
    print(f"D  {'smooth' if smooth else 'NON-smooth'} trials {used}: min over spectrum of nu_B'^ - (1 - nu) = {worst:.3f} "
          f"(must be >= 0)")


if __name__ == "__main__":
    test_A()
    test_B()
    test_C()
    test_D()
