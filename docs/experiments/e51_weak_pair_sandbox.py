"""e51 (BJ §57): weak-weak pairs in the sandbox, with controlled height.

Everything lives on Z/N (N odd prime) with f >= 0, E f = 1, F = fft(f)/N (so F(0) = 1), the
3AP density Lam = sum_g F(g)^2 F(-2g) and the deficit D = 1 - Lam (for functions there is no
trivial-AP term). Weak level u0 = 2 L^-3 (C_Ch = 2, repo normalisation), L = log(1/alpha) where
alpha = 1/max f is the density the construction can be sampled at.
D_ww = part of D from pairs (g, 2g) with |F(g)|^2 < u0 and |F(2g)|^2 < u0 (g != 0).
height = ||h||_q with h = f o f (h^ = |F|^2), q = 3*ceil(L); also ||h||_2 and ||h||_3.

E1  Riesz pair products  f = prod_i (1 + 2a cos(t_i) - 2b cos(2 t_i)), t_i = 2 pi g_i x / N,
    K = floor(L / log max factor) (aligned sup constraint).
E2  Ladder Riesz product f = prod_j (1 + 2a cos(2 pi 2^j x / N + phi_j)), phi_{j+1} = 2 phi_j + pi.
E3  Additive random-phase pairs, clipped to [0, 1/alpha] (positivity enforced by clipping).
E4  Sparse greedy 3AP-free B in Z/M; its periodic lift to Z/(MK) has the same D, spectrum and
    height, for every K (so the size condition log|G| >= L^K holds for the lift).
Output is a few lines per row.
"""
import numpy as np
rng = np.random.default_rng(51)

def stats(f, N, L=None):
    f = f / f.mean()
    if L is None: L = np.log(f.max())
    u0 = 2 * L ** -3
    F = np.fft.fft(f) / N
    g = np.arange(N)
    term = -(F ** 2 * F[(-2 * g) % N]).real; term[0] = 0
    a = np.abs(F) ** 2; a[0] = 0
    ww = (a < u0) & (a[(2 * g) % N] < u0)
    D = term.sum(); Dww = term[ww].sum()
    q = 3 * int(np.ceil(L))
    h = np.fft.ifft(np.abs(F) ** 2).real * N  # h(t) = E_x f(x) f(x+t)
    hp = np.maximum(h, 0)
    hq = (np.mean(hp ** q)) ** (1 / q)
    h2, h3 = np.mean(hp ** 2) ** 0.5, np.mean(hp ** 3) ** (1 / 3)
    return dict(L=L, u0=u0, D=D, Dww=Dww, maxa=a.max(), height=hq, sup=f.max(), h2=h2, h3=h3)

def fmt(tag, s, extra=""):
    return (f"{tag:34s} L={s['L']:.2f} u0={s['u0']:.2e} max|F|^2={s['maxa']:.2e} "
            f"D={s['D']:+.4f} D_ww={s['Dww']:+.4f} D_ww/(L*u0)={s['Dww']/(s['L']*s['u0']):+.2f} "
            f"height={s['height']:.2f} ||h||_2,3={s['h2']:.2f},{s['h3']:.2f} {extra}")

N = 1048573  # prime
x = np.arange(N)
out = []
# E1. The sup constraint is taken in its aligned (Kronecker) form K log(max factor) <= L, which
# is what holds when log N >> K; on a single Z/N of size 2^20 the factor maxima do not align.
for Lt in (8.0, 10.0, 14.0):
    eta = np.sqrt(2 * Lt ** -3); a = b = 0.9 * eta
    th = np.linspace(0, 2 * np.pi, 100001)
    m1 = (1 + 2 * a * np.cos(th) - 2 * b * np.cos(2 * th)).max()
    K = int(Lt / np.log(m1))
    f = np.ones(N)
    for gi in rng.choice(np.arange(1, N), K, replace=False):
        t = 2 * np.pi * ((int(gi) * x) % N) / N
        f = f * (1 + 2 * a * np.cos(t) - 2 * b * np.cos(2 * t))
    s = stats(f, N, Lt)
    out.append(fmt(f"E1 Riesz pairs K={K}", s, f"pred 2Ka^2b={2*K*a*a*b:.4f}"))
# E2
for Lt, a in ((8.0, 0.9 * np.sqrt(2 * 8.0 ** -3)), (8.0, 0.15), (8.0, 0.3), (10.0, 0.9 * np.sqrt(2 * 10.0 ** -3))):
    f = np.ones(N); phi = 0.0; J = 0
    while 2 ** J < N // 2:
        t = 2 * np.pi * ((pow(2, J, N) * x) % N) / N
        fn = f * (1 + 2 * a * np.cos(t + phi))
        if fn.max() / fn.mean() > np.exp(Lt): break
        f = fn; J += 1; phi = (2 * phi + np.pi) % (2 * np.pi)
    s = stats(f, N, Lt)
    out.append(fmt(f"E2 ladder a={a:.3f} J={J}", s, f"log sup={np.log(s['sup']):.2f}"))
# E3
for Lt in (8.0,):
    eta = np.sqrt(2 * Lt ** -3); a = b = 0.9 * eta
    for K in (10, 100, 1000):
        g = np.zeros(N)
        for _ in range(K):
            gi = int(rng.integers(1, N)); ph = rng.uniform(0, 2 * np.pi)
            t = 2 * np.pi * ((gi * x) % N) / N + ph
            g += 2 * a * np.cos(t) - 2 * b * np.cos(2 * t)
        f = np.clip(1 + g, 0, np.exp(Lt))
        clipped = np.mean((1 + g < 0) | (1 + g > np.exp(Lt)))
        s = stats(f, N, Lt)
        out.append(fmt(f"E3 additive K={K}", s, f"clipped={clipped:.3f}"))
# E4
def greedy_fast(M):
    inv2 = (M + 1) // 2
    inA = np.zeros(M, bool); forb = np.zeros(M, bool); A = []
    for x0 in rng.permutation(M):
        if forb[x0]: continue
        Aa = np.array(A, dtype=np.int64)
        if len(Aa):
            forb[(2 * x0 - Aa) % M] = True; forb[(2 * Aa - x0) % M] = True
            forb[((Aa + x0) * inv2) % M] = True
        inA[x0] = True; A.append(int(x0)); forb[x0] = True
    return np.array(A)
for M in (100003, 1000003):
    B = greedy_fast(M); beta = len(B) / M
    f = np.zeros(M); f[B] = 1
    s = stats(f, M, np.log(1 / beta))
    out.append(fmt(f"E4 lift of greedy B, M={M}", s,
                   f"|B|={len(B)} 1/(M b^2)={1/(M*beta**2):.3f} (y=0 term; in the lift these are real 3APs)"))
print("\n".join(out))
