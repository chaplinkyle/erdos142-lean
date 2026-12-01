"""e41: 3AP-free sets that look like a blob field (docs/BIGJUMP_GENERAL.md §31)

Base: a random-greedy 3AP-free set A0 in [0, n), embedded in Z/N with N > 2n (so it stays
3AP-free mod N). Blob field: U = {sum of Gaussian bumps of width w at K random centres >= median}.
Blob-modulated set: keep all of A0 on U, keep a fraction 1/(1+c) of A0 off U (a subset of A0, so
3AP-free; local contrast 1+c at scale w).

Reported:
* nontrivial 3AP count of A (FFT), which must be 0;
* count neutrality: Lambda(phi)/E(phi)^3 for the smooth density phi = 1 + c' 1_U (normalised);
* nu = (1_A * beta_w)/mean, the scale-w density; V = E_A nu - 1 (transference gain, Lean
  `sum_mul_selfConv_ge` gives V >= 0);
* the largest nonzero coefficient of nu with frequency in the band n/8 > 1/|xi| > w (the
  "annulus"), compared with alpha^2 / 2 (Roth scale) and 1/sqrt(K) (random-centre scale);
* for pure blob fields with K blobs, the largest nonzero coefficient of nu and its scaling in K.
"""
import numpy as np

rng = np.random.default_rng(41)


def next_prime(n):
    def isp(m):
        i = 2
        while i * i <= m:
            if m % i == 0:
                return False
            i += 1
        return m >= 2
    while not isp(n):
        n += 1
    return n


def greedy_3ap_free(n):
    inA = np.zeros(3 * n, dtype=bool)
    elems = []
    for x in rng.permutation(n):
        if elems:
            a = np.array(elems)
            if inA[2 * a - x + n].any() or inA[2 * x - a + n].any():
                continue
            s = a + x
            if inA[s[s % 2 == 0] // 2 + n].any():
                continue
        elems.append(x)
        inA[x + n] = True
    return np.sort(np.array(elems))


def count_3ap(ind):
    f = np.fft.fft(ind.astype(float))
    n = ind.size
    two = np.fft.fft(np.roll(ind.astype(float)[(np.arange(n) * pow(2, -1, n)) % n], 0))
    lam = np.real(np.sum(f * f * np.conj(two))) / n
    return lam - ind.sum()


def smooth(vec, width):
    n = vec.size
    fr = np.fft.fftfreq(n)
    return np.real(np.fft.ifft(np.fft.fft(vec) * np.exp(-2 * (np.pi * width * fr) ** 2)))


def analyse(name, ind, n_amb, width, k):
    big = ind.size
    alpha = ind[:n_amb].mean()
    lam = count_3ap(ind)
    d = smooth(ind.astype(float), width)
    nu = d / d[:n_amb].mean()
    v = nu[ind].mean() - 1
    fr = np.abs(np.fft.fftfreq(big))
    band = (fr > 8 / n_amb) & (fr < 1 / width)
    co = np.abs(np.fft.fft(nu[:n_amb] - nu[:n_amb].mean(), big))[band] / n_amb
    print(f"{name:30s} {alpha:.4f} {round(lam):6d} {v:6.3f} {co.max():.4f} "
          f"{alpha ** 2 / 2:.5f} {1 / np.sqrt(k):.4f}")


def main():
    n = 1 << 17
    big = next_prime(2 * n + 1)
    a0 = greedy_3ap_free(n)
    width, c = n / 256, 1.0
    k = int(n / width / 2)
    x = np.arange(big)
    field = np.zeros(big)
    for ctr in rng.uniform(0, n, size=k):
        field += np.exp(-((x - ctr) / width) ** 2)
    u = field >= np.median(field[:n])
    base = np.zeros(big, dtype=bool)
    base[a0] = True
    keep = u | (rng.random(big) < 1 / (1 + c))
    blob = base & keep
    print(f"e41. n = {n}, N = {big}, |A0| = {a0.size}, blob width {width:.0f}, K = {k}, c = {c}")
    print("   set                          alpha   3APs   V=E_A nu-1  max annulus coef  "
          "alpha^2/2  1/sqrt K")
    analyse("greedy 3AP-free A0", base, n, width, k)
    analyse("A0 with blob contrast 1+c", blob, n, width, k)
    rnd = rng.random(big) < a0.size / n
    rnd[n:] = False
    analyse("random, same density", rnd, n, width, k)
    analyse("random with blob contrast", rnd & keep, n, width, k)
    phi = (1 + c * u[:n]).astype(float)
    phi_z = np.zeros(big)
    phi_z[:n] = phi / phi.mean()
    f = np.fft.fft(phi_z)
    half = phi_z[(np.arange(big) * pow(2, -1, big)) % big]
    lam = np.real(np.sum(f * f * np.conj(np.fft.fft(half)))) / big
    flat = np.zeros(big)
    flat[:n] = 1.0
    g = np.fft.fft(flat)
    lam0 = np.real(np.sum(g * g * np.conj(np.fft.fft(flat[(np.arange(big)
                                                            * pow(2, -1, big)) % big])))) / big
    print(f"count neutrality: Lambda(phi)/Lambda(1_[0,n)) = {lam / lam0:.4f}")
    print("pure blob fields on Z/N, N = 2^20 + 7 (contrast 1+c on half): K, max nonzero "
          "coefficient of nu, times sqrt(K / log K)")
    m = (1 << 20) + 7
    xm = np.arange(m)
    for kk in (64, 256, 1024, 4096):
        wd = m / kk / 4
        fld = np.zeros(m)
        for ctr in rng.uniform(0, m, size=kk):
            dd = (xm - ctr + m / 2) % m - m / 2
            fld += np.exp(-(dd / wd) ** 2)
        uu = fld >= np.median(fld)
        nu = smooth(1 + c * uu, wd)
        nu = nu / nu.mean()
        co = np.abs(np.fft.fft(nu))[1:] / m
        print(f"  K = {kk:5d}: {co.max():.4f}  {co.max() * np.sqrt(kk / np.log(kk)):.3f}")


if __name__ == "__main__":
    main()
