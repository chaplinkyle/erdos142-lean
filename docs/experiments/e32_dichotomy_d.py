"""e32: candidates for the open case of dichotomy (D) (BIGJUMP_GENERAL §22).

Ambient N(0, I_d). A candidate is a level window A = {|F - m| <= w s} of a potential F
(m, s = ambient median / std of F), with w chosen so alpha ~ 0.1. For each candidate:
  * alpha;
  * local 3AP ratio  r = P(x+e, x+2e in A | x in A) / alpha^2,  e ~ N(0, sigma^2 I),
    sigma = c d^{-1/4}  (the local count of §16/§18; r < 1 means 3AP-poor);
  * pieces N(t, X^2 I), t ~ N(0, (1-X^2) I) (exact mixture of the ambient), at shrinks
    X = 0.5, 0.25 (constant) and X = d^{-1/4}, 0.5 d^{-1/4}:
      V = noise-corrected variance of piece densities / alpha^2  (energy),
      g = mean of the top 5% piece densities / alpha, minus the same for binomial noise, + 1,
    and for lattice candidates also pieces centred at lattice points.
Classification: CONST if g >= 1.2 at a constant X; BIG if g at X = d^{-1/4} grows like d^delta;
otherwise NEITHER (a (D)-violation candidate).
"""
import numpy as np

rng = np.random.default_rng(20261201)


def dist_lat(x, h):
    return x - h * np.round(x / h)


def F_radial(x, d, P):
    return (x * x).sum(-1)


def F_cubic(h):
    def F(x, d, P):
        r = dist_lat(x, h(d))
        return (r * r).sum(-1)
    return F


def nearest_Dd(y):
    f = np.round(y)
    odd = (f.sum(-1) % 2) != 0
    err = y - f
    i = np.argmax(np.abs(err), axis=-1)
    rows = np.nonzero(odd)[0]
    ii = i[rows]
    f[rows, ii] += np.where(err[rows, ii] > 0, 1.0, -1.0)
    return f


def F_Dd(h):
    def F(x, d, P):
        hh = h(d)
        r = x - hh * nearest_Dd(x / hh)
        return (r * r).sum(-1)
    return F


def F_blocks(k, h):
    def F(x, d, P):
        y = x @ P['Q']
        r = np.sqrt((y.reshape(len(x), d // k, k) ** 2).sum(-1))
        r = dist_lat(r, h)
        return (r * r).sum(-1)
    return F


def two_scale(Fa, Fb):
    return ('and', Fa, Fb)


CANDS = [
    ('C1 radial shell |x|^2', F_radial, None),
    ('C2a cubic lattice shells h=1', F_cubic(lambda d: 1.0), lambda d: 1.0),
    ('C2b cubic lattice shells h=d^-1/4', F_cubic(lambda d: d ** -0.25), lambda d: d ** -0.25),
    ('C3 sphere-of-spheres C1 & C2a', two_scale(F_radial, F_cubic(lambda d: 1.0)), lambda d: 1.0),
    ('C4 rotated 8-dim Behrend blocks', F_blocks(8, 1.0), None),
    ('C5a D_d lattice shells h=1', F_Dd(lambda d: 1.0), 'Dd1'),
    ('C5b D_d lattice shells h=d^-1/4', F_Dd(lambda d: d ** -0.25), 'Dd'),
    ('C6 multi-scale cubic h=1,1/3,1/9', None, None),
    ('C7 zero-radial quartic sum x_i^4 - 3|x|^4/(d+2)', 'quartic', None),
    ('C2a-thin cubic lattice shells h=1, alpha~0.01', F_cubic(lambda d: 1.0), lambda d: 1.0),
    ('C8 four block shells |P_b x|^2 (intersection)', 'blocks4', None),
]


def F_block_vec(x, d, P):
    return (x.reshape(len(x), 4, d // 4) ** 2).sum(-1)



def F_quartic(x, d, P):
    r2 = (x * x).sum(-1)
    return (x ** 4).sum(-1) - 3 * r2 * r2 / (d + 2)



def F_multi(x, d, P):
    out = 0.0
    for h in (1.0, 1 / 3, 1 / 9):
        r = dist_lat(x, h) / h
        out = out + (r * r).sum(-1)
    return out


class Cand:
    def __init__(self, name, F, lat, d, w=0.125):
        self.name, self.d, self.lat = name, d, lat
        self.P = {}
        if 'C4' in name:
            self.P['Q'] = np.linalg.qr(rng.standard_normal((d, d)))[0]
        if F is None:
            F = F_multi
        if F == 'quartic':
            F = F_quartic
        if F == 'blocks4':
            F = F_block_vec
            w = 0.47
        if 'thin' in name:
            w = 0.0125
        self.F = F
        x = rng.standard_normal((20000, d))
        if isinstance(F, tuple):
            fa, fb = F[1](x, d, self.P), F[2](x, d, self.P)
            self.ma, self.sa = np.median(fa), fa.std()
            self.mb, self.sb = np.median(fb), fb.std()
            self.w = 0.35
        else:
            f = F(x, d, self.P)
            self.m, self.s = np.median(f, axis=0), f.std(axis=0)
            self.w = w

    def member(self, x):
        d, F = self.d, self.F
        if F is F_block_vec:
            return (np.abs(F(x, d, self.P) - self.m) <= self.w * self.s).all(-1)
        if isinstance(F, tuple):
            fa, fb = F[1](x, d, self.P), F[2](x, d, self.P)
            return (np.abs(fa - self.ma) <= self.w * self.sa) & (
                np.abs(fb - self.mb) <= self.w * self.sb)
        return np.abs(F(x, d, self.P) - self.m) <= self.w * self.s


def batched(c, gen, n, bs):
    out = []
    for i in range(0, n, bs):
        out.append(c.member(gen(min(bs, n - i))))
    return np.concatenate(out)


def alpha_of(c, n=40000):
    return batched(c, lambda m: rng.standard_normal((m, c.d)), n, 4000).mean()


def ap_ratio(c, alpha, sigma, n=60000, reps=4):
    d = c.d
    hits = tot = 0
    for i in range(0, n, 4000):
        x = rng.standard_normal((4000, d))
        x = x[c.member(x)]
        for _ in range(reps):
            e = sigma * rng.standard_normal(x.shape)
            hits += (c.member(x + e) & c.member(x + 2 * e)).sum()
            tot += len(x)
    return hits / tot / alpha ** 2


def pieces(c, alpha, X, nt, ns, lattice=False):
    d = c.d
    a = np.empty(nt)
    for j in range(nt):
        t = np.sqrt(1 - X * X) * rng.standard_normal(d)
        if lattice:
            if c.lat == 'Dd':
                hh = d ** -0.25
                t = hh * nearest_Dd((t / hh)[None])[0]
            elif c.lat == 'Dd1':
                t = nearest_Dd(t[None])[0]
            else:
                hh = c.lat(d)
                t = hh * np.round(t / hh)
        y = t + X * rng.standard_normal((ns, d))
        a[j] = c.member(y).mean()
    V = (a.var() - (a * (1 - a)).mean() / ns) / alpha ** 2
    k = max(1, nt // 20)
    top = np.sort(a)[-k:].mean() / alpha
    null = np.sort(rng.binomial(ns, alpha, (200, nt)) / ns, axis=1)[:, -k:].mean() / alpha
    return V, top - null + 1


def run(dims=(64, 256, 1024), only=None):
    res = {}
    for name, F, lat in CANDS:
        if only and not name.startswith(only):
            continue
        print(name)
        for d in dims:
            c = Cand(name, F, lat, d)
            al = alpha_of(c)
            r1 = ap_ratio(c, al, d ** -0.25)
            r2 = ap_ratio(c, al, 0.5 * d ** -0.25)
            nt, ns = (192, 768) if d < 1024 else (128, 512)
            row = []
            for X in (0.5, 0.25, d ** -0.25, 0.5 * d ** -0.25):
                V, g = pieces(c, al, X, nt, ns)
                if lat is not None:
                    _, gl = pieces(c, al, X, nt // 4, ns, lattice=True)
                    g = max(g, gl)
                row.append((V, g))
            res[(name, d)] = (al, r1, r2, row)
            s = '  '.join(f'{V:5.2f}/{g:4.2f}' for V, g in row)
            print(f'  d={d:5d} a={al:.3f} r(1)={r1:4.2f} r(.5)={r2:4.2f}  V/g @X=.5,.25,'
                  f'd^-1/4,.5d^-1/4: {s}', flush=True)
    return res


def bias(dims=(256, 1024), n=20000):
    """Mean and spread of the second difference F(x) - 2F(x+e) + F(x+2e), x ~ N(0, I),
    e ~ N(0, d^{-1/2} I), in units of the window half-width w s. A 3AP barrier needs
    |mean| >~ 1 with spread <~ 1. By Cameron-Martin the mean equals E[F K(|x|)] with K radial
    (§22.3), so it vanishes when F has no radial part."""
    print('bias: mean / spread of second difference, in window units')
    for name, F, lat in CANDS:
        if isinstance(F, tuple) or F == 'blocks4':
            continue
        row = []
        for d in dims:
            c = Cand(name, F, lat, d)
            x = rng.standard_normal((n, d))
            e = d ** -0.25 * rng.standard_normal((n, d))
            f = lambda y: c.F(y, d, c.P)
            dd = (f(x) - 2 * f(x + e) + f(x + 2 * e)) / (c.w * c.s)
            row.append(f'd={d}: {dd.mean():6.2f} / {dd.std():5.2f}')
        print(f'  {name:52s} ' + '   '.join(row), flush=True)


def thin(dims=(64, 256, 1024), n=200000, reps=200):
    """3AP ratio at alpha ~ 0.01 (w = 0.0125) with enough samples to resolve it
    (about 2.4e3 x in A, 200 differences each)."""
    print('thin: alpha ~ 0.01, local 3AP ratio r(1) with hit counts')
    for name, F, lat in CANDS:
        if isinstance(F, tuple) or 'thin' in name or name[:2] in ('C1', 'C7', 'C8'):
            continue
        row = []
        for d in dims:
            c = Cand(name, F, lat, d, w=0.0125)
            al = alpha_of(c, 100000)
            hits = tot = 0
            for i in range(0, n, 4000):
                x = rng.standard_normal((4000, d))
                x = x[c.member(x)]
                for _ in range(reps // 20):
                    xx = np.repeat(x, 20, axis=0)
                    e = d ** -0.25 * rng.standard_normal(xx.shape)
                    hits += (c.member(xx + e) & c.member(xx + 2 * e)).sum()
                    tot += len(xx)
            row.append(f'd={d}: a={al:.4f} r={hits / tot / al ** 2:4.2f} ({hits})')
        print(f'  {name:40s} ' + '  '.join(row), flush=True)


def kernel():
    """Check of the Cameron-Martin form of the mean bias (§22.3): for F = |x|^2,
    E[F K(|x|)] = E[second difference] = 2 d sigma^2, sigma^2 = d^{-1/2}."""
    from scipy import integrate, stats
    print('kernel: E[|x|^2 K] vs 2 d sigma^2')
    for d in (16, 64, 256):
        s2 = d ** -0.5

        def K(r2):
            return (1 - 2 * (1 + s2) ** (-d / 2) * np.exp(s2 * r2 / (2 * (1 + s2)))
                    + (1 + 4 * s2) ** (-d / 2) * np.exp(2 * s2 * r2 / (1 + 4 * s2)))
        v, _ = integrate.quad(lambda t: t * K(t) * stats.chi2.pdf(t, d), 0, 20 * d, limit=400)
        print(f'  d={d:4d}: {v:.6f}  vs  {2 * d * s2:.6f}')


def packing():
    """Disjoint local shells (no lattice kinks) sit in disjoint balls, so their density is at most
    a packing density: 2^{-0.599 d (1+o(1))} for any packing (Kabatiansky-Levenshtein). Printed:
    that bound and the D_d packing density V_d (1/sqrt 2)^d / 2."""
    from scipy.special import gammaln
    print('packing: log2 density bounds for disjoint local shells')
    for d in (16, 64, 256, 1024):
        lv = (d / 2) * np.log(np.pi) - gammaln(d / 2 + 1) + d * np.log(2 ** -0.5) - np.log(2)
        print(f'  d={d:5d}: KL bound log2 = {-0.599 * d:8.1f}   D_d: {lv / np.log(2):9.1f}')


if __name__ == '__main__':
    import sys
    parts = sys.argv[1:] or ['run', 'bias', 'thin', 'kernel', 'packing']
    if 'run' in parts:
        run()
    if 'C8' in parts:
        run(only='C8')
    if 'bias' in parts:
        bias()
    if 'thin' in parts:
        thin()
    if 'kernel' in parts:
        kernel()
    if 'packing' in parts:
        packing()
