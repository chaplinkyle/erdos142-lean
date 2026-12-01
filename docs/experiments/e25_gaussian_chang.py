"""Round 21 (BIGJUMP_GENERAL §15): Gaussian refit and the radius of the large spectrum.

For 1-D sets X (the projection of a set onto one direction, relative to N(0,1)) we compute:
xi = N(0,1)(X); mean m and variance lam of X under N(0,1)|X; KL = (m^2 + lam - 1 - log lam)/2;
refit gain G*(X)/xi with G* = N(m, lam) (Jensen: >= exp(KL)); and the large spectrum
{r : |E_X e^{irs}| >= 1/2}: its initial radius r0 (first exit from the interval around 0) and
whether it has far points (r in (r0, 60]), before and after standardising s -> (s-m)/sqrt(lam).
Run: python3 e25_gaussian_chang.py   (seconds; numpy + scipy)
"""
import numpy as np
from scipy.stats import norm

S = np.linspace(-12, 12, 96001)
DS = S[1] - S[0]
PHI = norm.pdf(S)

def analyse(name, mask):
    w = PHI * mask
    xi = w.sum() * DS
    p = w / w.sum()
    m = (p * S).sum(); lam = (p * (S - m) ** 2).sum()
    kl = (m * m + lam - 1 - np.log(lam)) / 2
    gstar = (norm.pdf(S, m, np.sqrt(lam)) * mask).sum() * DS
    rs = np.linspace(0, 60, 1201)
    sup = p > 0
    pp = p[sup]
    def spec(z):
        z = z[sup]
        ch = np.abs(np.exp(1j * np.outer(rs, z)) @ pp)
        big = ch >= 0.5
        r0 = rs[np.argmin(big)] if not big.all() else rs[-1]
        far = bool(big[rs > r0 + 0.05].any())
        return r0, far
    b, a = spec(S), spec((S - m) / np.sqrt(lam))
    print(f"{name:22s} xi={xi:.2e} m={m:6.2f} lam={lam:.3f} KL={kl:5.2f} "
          f"gain={gstar / xi:8.2f}>=e^KL={np.exp(kl):8.2f} log(1/xi)={-np.log(xi):5.2f} "
          f"r0 {b[0]:5.2f}->{a[0]:4.2f} far {b[1]}->{a[1]}")

for T in (1.0, 2.0, 3.0, 4.0):
    analyse(f"half-space T={T}", (S >= T).astype(float))
for wd in (0.5, 0.1, 0.02):
    analyse(f"slab w={wd}", (np.abs(S) <= wd).astype(float))
for T in (2.0, 3.0):
    analyse(f"two tails T={T}", (np.abs(S) >= T).astype(float))
for per in (0.5, 0.2):
    analyse(f"comb period={per}", (np.abs(((S + per / 2) % per) - per / 2) <= per / 10).astype(float))
