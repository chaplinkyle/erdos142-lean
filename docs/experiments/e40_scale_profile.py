"""e40: dyadic scale profiles and joint-peak (Riesz product) increments
(docs/BIGJUMP_GENERAL.md §30)

On Z/N (N prime). For 1_A, f_j = (1_A * beta_j) / alpha with beta_j a Gaussian of width
sigma_j = sigma_0 2^{-j}. We report the L^p profile (p = 8): total log-ratio
log(||f_J||_p / ||f_0||_p) and the largest single-level log-ratio (angles 1-3).

Joint peaks (angle 6): take the coefficients of mu_A above 4/sqrt|A| (noise level) (numpy sign convention), greedily keep
a dissociated set Delta (no nontrivial {-1,0,1} relation mod N), and form the Riesz product
R(x) = prod_{xi in Delta} (1 + cos(2 pi xi x / N + psi_xi)), psi_xi = arg muhat(xi). Then
E_U R = 1 and E_A R >= 1 + sum |muhat| + (higher terms). We report S = sum_Delta |muhat|, the
gain E_A R, and the joint-peak set P = {x : every factor >= 3/2}: gain mu_A(P)/U(P) against the
log-volume cost log(1/U(P)) compared with |Delta| log 3.
"""
import numpy as np

rng = np.random.default_rng(40)


def next_prime(n):
    def isp(m):
        if m < 2:
            return False
        i = 2
        while i * i <= m:
            if m % i == 0:
                return False
            i += 1
        return True
    while not isp(n):
        n += 1
    return n


def profile(ind, n, p=8, levels=10):
    a = ind.astype(float)
    alpha = a.mean()
    fa = np.fft.fft(a)
    freqs = np.fft.fftfreq(n)
    norms = []
    for j in range(levels + 1):
        sigma = n / 8 * 2.0 ** (-j)
        mult = np.exp(-2 * (np.pi * sigma * freqs) ** 2)
        f = np.real(np.fft.ifft(fa * mult)) / alpha
        norms.append(np.mean(np.abs(f) ** p) ** (1 / p))
    lr = np.diff(np.log(norms))
    return np.log(norms[-1] / norms[0]), lr.max()


def dissociated(cands, n, kmax=12):
    delta, sums = [], {0}
    for xi in cands:
        if len(delta) >= kmax:
            break
        new = {(s + e * xi) % n for s in sums for e in (-1, 1)}
        if new & sums:
            continue
        delta.append(xi)
        sums = sums | new
    return delta


def riesz(ind, n):
    a = ind.astype(float)
    na = a.sum()
    mh = np.fft.fft(a) / na
    mag = np.abs(mh)
    mag[0] = 0
    tau = 4 / np.sqrt(na)
    order = [k for k in np.argsort(-mag)[:400] if k <= n // 2 and mag[k] >= tau]
    delta = dissociated(order, n)
    x = np.arange(n)
    r = np.ones(n)
    peak = np.ones(n, dtype=bool)
    for xi in delta:
        fac = 1 + np.cos(2 * np.pi * xi * x / n + np.angle(mh[xi]))
        r *= fac
        peak &= fac >= 1.5
    if not delta:
        return 0, 0.0, 1.0, float("nan"), 0.0, 0.0
    s = mag[delta].sum()
    gain_r = (r * a).sum() / na / r.mean()
    up = peak.mean()
    gain_p = (a * peak).sum() / na / up if up > 0 else float("nan")
    return len(delta), s, gain_r, gain_p, np.log(1 / up), len(delta) * np.log(3)


def analyse(name, ind, n):
    tot, mx = profile(ind, n)
    k, s, gr, gp, cost, ref = riesz(ind, n)
    print(f"{name:28s} {ind.mean():.3f} {tot:6.2f} {mx:6.2f}  {k:2d} {s:6.2f} {gr:7.2f} "
          f"{gp:7.2f} {cost:6.2f} {ref:6.2f}")


def bernoulli(dens):
    return rng.random(dens.size) < np.clip(dens, 0, 1)


def main():
    n = next_prime(1 << 20)
    x = np.arange(n)
    print(f"e40. N = {n}; L^8 profile over 10 dyadic levels; Riesz product on <= 12 frequencies with |muhat| >= 4/sqrt|A|")
    print("   family                    alpha  logLp maxlvl  |D|  S=sum   E_A R  peak g  "
          "cost  |D|log3")
    analyse("interval 0.05", x < 0.05 * n, n)
    gs = rng.integers(1, n, size=3)
    analyse("Bohr set rank 3",
            np.all(np.abs(((x[:, None] * gs[None, :]) % n) / n - 0.5) > 0.5 - 0.18, axis=1), n)
    d3 = np.stack([(x // 3 ** j) % 3 for j in range(6)], axis=1)
    analyse("partial Salem-Spencer (6)", np.all(d3 <= 1, axis=1) & (x < n // 2), n)
    d5 = np.stack([(x // 5 ** j) % 5 for j in range(8)], axis=1)
    cosv = np.cos(2 * np.pi * d5 / 5).sum(axis=1)
    analyse("cosine potential (diffuse)", cosv > np.quantile(cosv, 0.95), n)
    alpha, c = 0.3, 0.3
    for d in (4, 8):
        xis = rng.integers(1, n, size=d)
        dens = alpha * (1 + (c / np.sqrt(d)) * np.cos(2 * np.pi * np.outer(x, xis) / n).sum(1))
        analyse(f"axis frame d={d}, L2 mass {c * c / 2:.3f}", bernoulli(dens), n)
    jl = 8
    dens = alpha * np.prod([1 + (c / np.sqrt(jl)) * np.cos(2 * np.pi * 37 * 2 ** j * x / n)
                            for j in range(jl)], axis=0)
    analyse(f"lacunary drift ({jl} levels)", bernoulli(dens), n)
    blob = np.zeros(n)
    width = n / 8 * 2.0 ** -9
    for ctr in rng.integers(0, n, size=int(n / width / 4)):
        blob += np.exp(-((((x - ctr + n // 2) % n) - n // 2) / width) ** 2)
    blob = blob / blob.mean()
    analyse("blob field, contrast 1+c", bernoulli(alpha * (1 + c * (blob - 1) / blob.std())), n)
    analyse("random 0.05", rng.random(n) < 0.05, n)


if __name__ == "__main__":
    main()
