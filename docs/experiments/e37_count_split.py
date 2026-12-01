"""e37: where does the 3AP-count deficit live in frequency space?  (BIGJUMP_GENERAL §28)

On Z/N (N prime) with F = FFT(1_A)/N, the count of solutions of x + z = 2y is
Lambda = sum_g F(g)^2 F(-2g) (trivial solutions included). The nontrivial deficit is
def = alpha^3 - (Lambda - |A|/N^2). Spreading the trivial term |A|/N^2 evenly over the N
frequencies, frequency g != 0 carries  -F(g)^2 F(-2g) + |A|/N^3,  and these add up to def.
"Coherent" frequencies: |F(g)| >= theta * alpha (theta relative); the rest are "diffuse".
Reported: Lambda'/alpha^3 (nontrivial count, normalised), #coherent at theta = 0.1, and the
share of the deficit carried by diffuse frequencies for several theta.
Families are Z/N analogues of the e34-e36 models (digit embeddings stand in for R^d).
"""
import numpy as np

rng = np.random.default_rng(37)


def next_prime(n):
    def isp(m):
        if m % 2 == 0:
            return False
        r = int(m ** 0.5)
        return all(m % p for p in range(3, r + 1, 2))
    while not isp(n):
        n += 1
    return n


def digits(x, base, k):
    out = np.zeros((len(x), k), dtype=np.int64)
    y = x.copy()
    for j in range(k):
        out[:, j] = y % base
        y //= base
    return out


def analyse(name, ind, thetas=(0.5, 0.2, 0.1, 0.05)):
    n = len(ind)
    size = int(ind.sum())
    alpha = size / n
    F = np.fft.fft(ind.astype(float)) / n
    g = np.arange(n)
    term = F ** 2 * F[(-2 * g) % n]
    lam = np.real(term.sum())
    lam_nt = lam - size / n ** 2
    deficit = alpha ** 3 - lam_nt
    carry = -np.real(term) + size / n ** 3
    carry[0] = 0.0
    absF = np.abs(F)
    row = []
    for th in thetas:
        coh = (absF >= th * alpha)
        coh[0] = False
        diff_share = carry[~coh].sum() / deficit if abs(deficit) > 1e-30 else float("nan")
        row.append(diff_share)
    ncoh = int((absF >= 0.1 * alpha).sum()) - 1
    l2bound = 0.1 * alpha * alpha / alpha ** 3      # theta*alpha*sum|F|^2 / alpha^3
    print(f"   {name:24s} {alpha:8.2e} {lam_nt / alpha ** 3:7.3f} {ncoh:8d} "
          + " ".join(f"{x:6.2f}" for x in row) + f"  {l2bound:9.1e}")


def main():
    print("e37. deficit split by Fourier coefficient size on Z/N")
    print("   family                   alpha    count'  #coh.1  diffuse share at theta ="
          " 0.5 / 0.2 / 0.1 / 0.05  L2 bound/a^3 (theta=.1)")
    # base-5 digit models, 9 digits, no carries when digits <= 2
    base, k = 5, 9
    n = next_prime(2 * base ** k + 1)
    x = np.arange(n)
    small = x < base ** k
    dg = digits(np.where(small, x, 0), base, k)
    low = small & np.all(dg <= 2, axis=1)
    sq = (dg ** 2).sum(axis=1)

    ind = (rng.random(n) < 0.05).astype(np.int8)
    analyse("random 0.05", ind)

    ind = (x < 0.05 * n).astype(np.int8)
    analyse("interval 0.05", ind)

    r = np.bincount(sq[low]).argmax()
    analyse("Behrend sphere (b=5,k=9)", (low & (sq == r)).astype(np.int8))

    analyse("thick shell |r'-r|<=2", (low & (np.abs(sq - r) <= 2)).astype(np.int8))

    cosv = np.cos(2 * np.pi * dg / base).sum(axis=1)
    t = np.quantile(cosv[small], 0.95)
    analyse("cosine potential (diffuse)", (small & (cosv > t)).astype(np.int8))

    # Salem-Spencer digits {0,1} base 3
    k3 = 13
    n3 = next_prime(2 * 3 ** k3 + 1)
    x3 = np.arange(n3)
    sm3 = x3 < 3 ** k3
    d3 = digits(np.where(sm3, x3, 0), 3, k3)
    analyse("Salem-Spencer {0,1}_3", (sm3 & np.all(d3 <= 1, axis=1)).astype(np.int8))

    # multiscale diffuse: product of random band-limited level sets at scales rho^j
    ind = np.ones(n, dtype=bool)
    freqs = np.fft.fftfreq(n)
    for j in range(6):
        band = 0.3 * (0.25 ** j)
        mask = np.exp(-((np.abs(freqs) - band) ** 2) / (2 * (band / 4) ** 2))
        h = np.real(np.fft.ifft(np.fft.fft(rng.standard_normal(n)) * mask))
        ind &= h > np.quantile(h, 0.4)
    analyse("multiscale diffuse (6 lv)", ind.astype(np.int8))


if __name__ == "__main__":
    main()
