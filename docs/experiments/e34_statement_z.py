"""e34: statement (Z) of BIGJUMP_GENERAL §24.

A. Exact piece mixture of the local count. With x = t + X z, t ~ N(0, (1-X^2) I), the local count
   T = E 1_A(x) 1_A(x+e) 1_A(x+2e) equals E_t T_t exactly, where T_t is the count in the piece
   N(t, X^2 I). Checked by Monte Carlo, with the Jensen gap sum w a^3 - alpha^3 - 2 alpha V >= 0.
B. A rank-1 Salem-Spencer set. A = {x : x_1 in B}, B a union of thin intervals centred on a
   scaled 3AP-free set (base-3 digits in {0, 1}). A has an essentially flat radial profile and is
   3AP-poor at sigma = d^{-1/4} once sigma/spacing is large. It lives in one coordinate, so a
   rank-1 step that narrows only x_1 gains at log-volume cost O(log(1/y)) instead of d log(1/y).
"""
import numpy as np

rng = np.random.default_rng(26)


def part_A(d=64, X=0.5, nt=3000, ns=400, reps=2):
    sig = d ** -0.25
    w = 0.4
    m, s = d, np.sqrt(2 * d)

    def member(y):
        return np.abs((y * y).sum(-1) - m) <= w * s
    # global
    hits = tot = 0
    acount = 0
    for _ in range(400):
        x = rng.standard_normal((4000, d))
        e = sig * rng.standard_normal((4000, d))
        hits += (member(x) & member(x + e) & member(x + 2 * e)).sum()
        acount += member(x).sum()
        tot += 4000
    T, al = hits / tot, acount / tot
    # pieces
    Ts, As = [], []
    for _ in range(nt):
        t = np.sqrt(1 - X * X) * rng.standard_normal(d)
        x = t + X * rng.standard_normal((ns * reps, d))
        e = sig * rng.standard_normal((ns * reps, d))
        mx = member(x)
        Ts.append((mx & member(x + e) & member(x + 2 * e)).mean())
        As.append(mx.mean())
    Ts, As = np.array(Ts), np.array(As)
    V = As.var()
    print(f'A  d={d} X={X}: T={T:.5f}  E_t T_t={Ts.mean():.5f}  alpha={al:.4f} '
          f'mean a_t={As.mean():.4f}')
    print(f'   Jensen: mean a^3 - alpha^3 - 2 alpha V = '
          f'{(As ** 3).mean() - As.mean() ** 3 - 2 * As.mean() * V:.2e}  (>= 0)')
    print(f'   T / alpha^3 = {T / al ** 3:.3f};  pieces with T_t < a_t^3/2: '
          f'{np.mean(Ts < As ** 3 / 2):.2f}')


def part_C(d=256, X=0.5, nt=300, ns=1000):
    """Dilation mismatch in pieces: a_t, b_t, c_t = densities of A under the laws of x, x+e,
    x+2e given the piece centre t. Reported: the a^3-weighted mean of |b-a|/a and |c-a|/a, the
    piece count ratio, and sum w a b c / alpha^3."""
    sig = d ** -0.25
    h = d ** -0.25

    def radial(y):
        return np.abs((y * y).sum(-1) - d) <= 0.4 * np.sqrt(2 * d)

    def lattice(y):
        r = y - h * np.round(y / h)
        f = (r * r).sum(-1)
        return np.abs(f - d * h * h / 12) <= 0.4 * np.sqrt(d / 180) * h * h

    for name, mem in (('radial shell', radial), ('lattice shells h=d^-1/4', lattice)):
        A, B, Cc, T = [], [], [], []
        for _ in range(nt):
            t = np.sqrt(1 - X * X) * rng.standard_normal(d)
            x = t + X * rng.standard_normal((ns, d))
            e = sig * rng.standard_normal((ns, d))
            m0, m1, m2 = mem(x), mem(x + e), mem(x + 2 * e)
            A.append(m0.mean()); B.append(m1.mean()); Cc.append(m2.mean())
            T.append((m0 & m1 & m2).mean())
        A, B, Cc, T = map(np.array, (A, B, Cc, T))
        al = A.mean()
        wt = A ** 3 / (A ** 3).sum()
        ok = A > 0
        mb = (wt[ok] * np.abs(B[ok] - A[ok]) / A[ok]).sum()
        mc = (wt[ok] * np.abs(Cc[ok] - A[ok]) / A[ok]).sum()
        print(f'C  {name:26s} alpha={al:.3f}  mismatch b:{mb:.2f} c:{mc:.2f}  '
              f'E abc/alpha^3={(A * B * Cc).mean() / al ** 3:.2f}  '
              f'T/alpha^3={T.mean() / al ** 3:.2f}')
    print(f'   piece KL between x and x+e laws ~ 1/(4 X^4) = {1 / (4 * X ** 4):.1f}')


def base3_points(K):
    """All n < 3^K with base-3 digits in {0, 1} (a 3AP-free set, 2^K points)."""
    n = np.zeros(1, dtype=np.int64)
    for i in range(K):
        n = np.concatenate([n, n + 3 ** i])
    return np.sort(n)


def part_B(d, K=22, frac=0.45):
    """Centres c_n = -4 + u n, u = 8/3^K, n in the base-3 set; intervals of width w = frac u.
    Since frac < 1/2, c_1 + c_3 - 2 c_2 is within 2w < u of 0 only for exact integer 3APs,
    which the set has none of; so every 3AP of A lies in one interval (|e| <= w). For w << sigma
    the count is T = sum_n phi(c_n) w^2 / (2 sqrt(2 pi) sigma) (1 + O(w/sigma))."""
    sig = d ** -0.25
    u = 8.0 / 3 ** K
    w = frac * u
    c = -4.0 + u * base3_points(K).astype(float)
    phi = np.exp(-c * c / 2) / np.sqrt(2 * np.pi)
    beta = w * phi.sum()
    T = phi.sum() * w * w / (2 * np.sqrt(2 * np.pi) * sig)
    M = sig / u
    rad = (w * (phi * (c * c - 1)).sum()) / np.sqrt(2 * beta * (1 - beta)) / np.sqrt(d / 2)
    print(f'B  d={d} sigma={sig:.3f}: M = sigma/u = {M:.2e}, w/sigma = {w / sig:.1e}, '
          f'beta = {beta:.2e}, T/beta^3 = {T / beta ** 3:.3f}, radial corr ~ {rad:.1e}')
    for y in (0.5, 0.1, sig, sig / 100):
        edges = np.arange(-4.0, 4.0 + y, y)
        mass, _ = np.histogram(c, bins=edges, weights=phi * w)
        mid = (edges[:-1] + edges[1:]) / 2
        amb = np.exp(-mid ** 2 / 2) / np.sqrt(2 * np.pi) * y
        ok = amb > 1e-3 * y
        g = (mass[ok] / amb[ok]).max() / beta
        print(f'   rank-1 window y={y:.4f}: best gain {g:9.2f}, log-volume cost '
              f'log(1/y) = {np.log(1 / y):.1f} (isotropic: d log(1/y) = {d * np.log(1 / y):.0f})')


if __name__ == '__main__':
    part_A()
    for d in (256, 4096):
        part_B(d)
    part_C()
