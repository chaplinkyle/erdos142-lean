"""e49: gain of a (D_full) ripple versus the LogLogFreePaidStep width cost
(docs/BIGJUMP_GENERAL.md §43)

On Z/N, a rank-R, J-scale faint Riesz product. Report:
  g_lin = 1 + Σ |hat| at the R·J designed tones (first-order joint-peak gain, κ=1);
  g_peak = mean of the density on a soft fine neighbourhood
           {x : max_r ||2^{J-1} f_r x / N|| ≤ τ}, versus the global mean 1;
  required uniform-radius gain  2^{J/C₀}  (λ₀ = 1), for C₀ in {1,4};
  required volume-form gain     2^{r J / (C₀ D)}  for several ambient ranks D.

A run is flagged paid_vol if g^{C₀ D} ≥ 2^{r J} (λ₀ = 1), using g = g_lin and g = g_peak
when the neighbourhood is nonempty.
"""
import numpy as np

rng = np.random.default_rng(49)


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
    return np.array(elems)


def tones(n, bases, J):
    return np.array([(2 ** j * f) % n for f in bases for j in range(J)])


def riesz(n, bases, J, eps):
    x = np.arange(n)
    p = np.ones(n)
    for f in bases:
        for j in range(J):
            p *= 1 + eps * np.cos(2 * np.pi * ((2 ** j * f) % n) * x / n)
    p = np.clip(p, 0, None)
    return p / p.mean()


def frac_dist(t):
    f = np.mod(t, 1.0)
    return np.minimum(f, 1.0 - f)


def main():
    n = 1 << 20
    lam0 = 16 * (n / 1024)
    f0 = int(n / lam0)
    primes = [0, 3, 5, 7, 11, 13, 17, 19]
    alpha0 = 0.02
    gset = np.zeros(n)
    gset[greedy_3ap_free(1 << 17)] = 1
    print(f"e49. N = {n}, f0 = {f0}. λ₀ = 1. paid_vol iff g^(C₀ D) ≥ 2^(r J).")
    for R, J, eps in ((8, 6, 0.10), (8, 8, 0.08)):
        bases = [f0 + p for p in primes[:R]]
        freqs = tones(n, bases, J)
        rz = riesz(n, bases, J, eps)
        U = rz >= np.median(rz)
        gr = np.zeros(n)
        gr[gset.astype(bool) & U] = 1
        bern = (rng.random(n) < np.clip(alpha0 * rz, 0, 1)).astype(float)
        x = np.arange(n)
        finest = np.array([(2 ** (J - 1) * f) % n for f in bases])
        dist = np.max([frac_dist(finest[i] * x / n) for i in range(R)], axis=0)
        print(f"-- R = {R}, J = {J}, ε = {eps:.2f} --")
        for tau in (1 / 8, 1 / 16, 1 / 32):
            mask = dist <= tau
            vol = mask.mean()
            g_peak = rz[mask].mean() if vol > 0 else float("nan")
            print(f"  soft τ={tau:.4f}: vol={vol:.6f}  g_peak={g_peak:.4f}")
        for name, wt in (("density", rz), ("Bernoulli", bern), ("greedy-on-riesz", gr)):
            alpha = wt.mean()
            fa = np.fft.fft(wt)
            c = np.abs(fa) / (alpha * n) if alpha > 0 else np.zeros(n)
            s = c[freqs].sum()
            g_lin = 1 + s
            noise = 1.0 / np.sqrt(max(wt.sum(), 1.0))
            print(f"  {name:16s} α={alpha:.4f}  Σ|c|={s:.4f}  g_lin={g_lin:.4f}  "
                  f"noise={noise:.4f}")
        # required gains
        print("  required g (λ₀=1):")
        for C0 in (1, 4):
            gunif = 2 ** (J / C0)
            print(f"    C₀={C0}:  g_unif=2^{J}/{C0}={gunif:.4f}")
            for D in (R, 10 * R, 100 * R, 10 ** 4, 10 ** 6):
                gvol = 2 ** (R * J / (C0 * D))
                # paid with g_lin of the density (reprint last density? recompute)
                fa = np.fft.fft(rz)
                gl = 1 + (np.abs(fa) / n)[freqs].sum()  # density has mean 1
                paid = gl ** (C0 * D) >= 2 ** (R * J)
                print(f"      D={D:<7d}  g_vol=2^{{{R}*{J}/({C0}*{D})}}={gvol:.6f}  "
                      f"density g_lin paid_vol={paid}")


if __name__ == "__main__":
    main()
