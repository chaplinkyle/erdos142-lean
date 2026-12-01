"""e36: can the diffuse annulus case (O1') be amortised?  (docs/BIGJUMP_GENERAL.md §27)

A. Entropy vs energy: KL drop between two Gaussian smoothing scales of a weakly perturbed
   density on a 2D torus, compared with half the chi^2 (L^2 energy) drop.
B. Persistence: annulus mass at level t = 1 - b under constant shrinks c per step.
C. Multiscale diffuse profile: n levels of isotropic structure spaced by sqrt(eps/k) in scale,
   each worth a density gain (1 + eps); events per step and potentials used.
D. Event counts allowed by each potential, against the target u/log L.
"""
import numpy as np

rng = np.random.default_rng(36)


def part_a():
    n = 512
    fx = np.fft.fftfreq(n)
    r2 = fx[:, None] ** 2 + fx[None, :] ** 2
    print("A. KL drop / (chi^2 drop / 2) between smoothing scales s1 < s2")
    print("   amp   band   KL drop      chi2/2 drop  ratio")
    for amp in (0.02, 0.1, 0.3):
        for band in (0.05, 0.15):
            noise = rng.standard_normal((n, n))
            mask = np.exp(-((np.sqrt(r2) - band) ** 2) / (2 * (band / 6) ** 2))
            h = np.real(np.fft.ifft2(np.fft.fft2(noise) * mask))
            h /= np.abs(h).max()
            f = 1 + amp * h
            f /= f.mean()

            def smooth(s):
                return np.real(np.fft.ifft2(np.fft.fft2(f) * np.exp(-2 * np.pi ** 2 * s ** 2 * r2)))

            def kl(g):
                return float(np.mean(g * np.log(g)))

            def chi(g):
                return float(np.mean((g - 1) ** 2))

            s1, s2 = 0.5 / band, 3.0 / band
            g1, g2 = smooth(s1), smooth(s2)
            dk, dc = kl(g1) - kl(g2), (chi(g1) - chi(g2)) / 2
            print(f"   {amp:4.2f}  {band:4.2f}  {dk:.3e}  {dc:.3e}  {dk / dc:5.3f}")


def part_b():
    print("B. steps a level t = 1 - b stays in the annulus [eps/k, t] under shrink c per step")
    print("   k/eps    c=0.5  c=0.1  c=0.01   (t = 1)")
    for ke in (1e2, 1e3, 1e4, 1e6):
        row = [int(np.ceil(np.log(ke) / (2 * np.log(1 / c)))) for c in (0.5, 0.1, 0.01)]
        print(f"   {ke:7.0e}  {row[0]:5d}  {row[1]:5d}  {row[2]:5d}")


def part_c():
    print("C. multiscale diffuse profile: levels at scales rho^j, energy 2 eps each, isotropic")
    print("   (tilt of a level of scale s inside an ambient of width w: 1 - b = (w/s)^2).")
    print("   Policy: no event -> shrink c; event -> capture, shrink c*sqrt(eps/k).")
    print("   L     rho          steps  event share  log-vol overhead  needed share 1/log L")
    eps, c = 1 / 2000, 0.1
    for L in (50, 200, 1000):
        k = L
        n_steps = int(L / np.log1p(eps))     # KL budget: each step gains (1 + eps)
        for name, rho in (("c", c), ("(e/k)^1/4", (eps / k) ** 0.25),
                          ("(e/k)^1/2", (eps / k) ** 0.5)):
            lr = np.log(1 / rho)
            omega, events, extra, base = 0.0, 0, 0.0, 0.0
            steps = min(n_steps, 20000)
            for _ in range(steps):
                # levels coarser than the ambient: log-scales j*lr <= omega
                jmax = int(np.floor(omega / lr))
                gaps = omega - lr * np.arange(max(0, jmax - 60), jmax + 1)
                one_minus_b = np.exp(-2 * gaps)
                ann = 2 * eps * np.sum((one_minus_b >= eps / k) & (one_minus_b < 1))
                total = 1 + 2 * eps * len(gaps)
                if ann >= eps * total:
                    events += 1
                    extra += 0.5 * np.log(k / eps)
                    omega += np.log(1 / c) + 0.5 * np.log(k / eps)
                else:
                    omega += np.log(1 / c)
                base += np.log(1 / c)
            print(f"   {L:4d}  {name:11s} {n_steps:7d}  {events / steps:11.4f}"
                  f"  {(base + extra) / base:16.2f}  {1 / np.log(L):20.3f}")


def part_d():
    print("D. event counts allowed by each potential (eps = 1/2000, k = L)")
    print("   L      energy k/(eps alpha)  log-energy kL/eps  KL (chi^2) kL/eps  steps 2000L"
          "  target L/log L")
    eps = 1 / 2000
    for L in (1e2, 1e3, 1e4, 1e6):
        k = L
        e1 = f"e^{L:.0f}*{k / eps:.0e}"
        e2 = k * L / eps
        print(f"   {L:5.0e}  {e1:>21}  {e2:17.1e}  {e2:17.1e}  {2000 * L:11.1e}"
              f"  {L / np.log(L):14.1f}")


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
