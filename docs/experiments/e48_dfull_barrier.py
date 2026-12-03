"""e48: strongest explicit (D_full) configuration, 3AP-freeness, and a width-cost proxy
(docs/BIGJUMP_GENERAL.md §41)

On Z/N, a rank-R, J-scale Riesz product is a coherent fine Bohr/GAP (the (D_full) shape).
For the Riesz density, a Bernoulli sample, and a greedy 3AP-free subset of the superlevel
(in [0, 2^17)), report:
  3AP = Λ/(α³ N²);
  pk  = mean |hat| at the R·J designed tones;
  r_eff = #rays with mean |hat| ≥ pk/2 (meaningful above the noise floor);
  J_eff = mean, over those rays, of the number of the J scales with |hat| ≥ pk/2;
  cost = r_eff · J_eff  (log-volume units to shrink those directions to the finest
         energetic scale); paid = r_eff (constant shrink only); ratio = J_eff.

Sweep (R, J, ε) = (8, 6, 0.10) as in e47, then (16, 6, 0.10) and (8, 8, 0.08).
"""
import numpy as np

rng = np.random.default_rng(48)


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


def stats(weight, freqs, R, J, n):
    alpha = weight.mean()
    fa = np.fft.fft(weight)
    k = np.arange(n)
    lam = np.real(np.vdot(fa * fa, fa[(-2 * k) % n]) / n)
    ratio = lam / (alpha ** 3 * n * n) if alpha > 0 else np.nan
    c = np.abs(fa) / (alpha * n)
    peaks = c[freqs].reshape(R, J)
    pk = peaks.mean()
    ray_means = peaks.mean(axis=1)
    noise = 1.0 / np.sqrt(max(weight.sum(), 1.0))
    r_eff = int(np.sum(ray_means >= 0.5 * pk)) if pk > 0 else 0
    if r_eff > 0:
        j_per = (peaks[ray_means >= 0.5 * pk] >= 0.5 * pk).sum(axis=1).mean()
    else:
        j_per = 0.0
    return alpha, ratio, pk, noise, r_eff, j_per, ray_means


def main():
    n = 1 << 20
    lam0 = 16 * (n / 1024)
    f0 = int(n / lam0)
    primes = [0, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
    alpha0 = 0.02
    g = np.zeros(n)
    g[greedy_3ap_free(1 << 17)] = 1
    print(f"e48. N = {n}, f0 = {f0}. cost = r_eff·J_eff, paid = r_eff, ratio = J_eff.")
    print("r_eff counts rays with mean |hat| ≥ pk/2; a run is flagged under-resolved when pk < 3× the sampling-noise floor.")
    for R, J, eps in ((8, 6, 0.10), (16, 6, 0.10), (16, 6, 0.07), (8, 8, 0.08)):
        bases = [f0 + p for p in primes[:R]]
        freqs = tones(n, bases, J)
        rz = riesz(n, bases, J, eps)
        U = rz >= np.median(rz)
        gr = np.zeros(n)
        gr[g.astype(bool) & U] = 1
        bern = (rng.random(n) < np.clip(alpha0 * rz, 0, 1)).astype(float)
        print(f"-- R = {R}, J = {J}, ε = {eps:.2f} --")
        for name, wt in (("density", rz), ("Bernoulli", bern), ("greedy-on-riesz", gr)):
            a, ratio, pk, noise, re, je, rm = stats(wt, freqs, R, J, n)
            cost, paid = re * je, re
            rat = je if re else 0.0
            flag = " under-resolved" if pk < 3 * noise else ""
            print(f"  {name:16s} α={a:.4f} 3AP={ratio:6.3f}  pk={pk:.4f} noise={noise:.4f}  "
                  f"r_eff={re}/{R} J_eff={je:.2f}  cost={cost:.1f} paid={paid} ratio={rat:.2f}{flag}")
            if name == "greedy-on-riesz":
                rays = " ".join(f"{v:.3f}" for v in rm)
                print(f"    greedy ray means: {rays}")


if __name__ == "__main__":
    main()
