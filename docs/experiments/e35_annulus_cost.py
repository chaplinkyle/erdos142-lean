"""e35: log-volume cost of moving annulus mass to the high branch (BIGJUMP_GENERAL §25).

Units: the current measure X has covariance c^2 I, so 1 - b(xi) ~ c^2 |xi|^2. Annulus frequencies
sit at c^2 |xi|^2 = t with t in [eps/k, 1]. A new measure with covariance
Sigma = c^2 (I - (1 - tau) P_E) (E of dimension r) puts xi on the high branch iff
c^{-2} xi^T Sigma xi <= eps/k, i.e. alignment q = |P_E u|^2 >= (1 - beta)/(1 - tau) with
beta = (eps/k)/t. Cost in log-volume: (r/2) log(1/tau).
For each mass model we report the least cost (over r and tau) capturing a fraction phi of the
annulus mass, divided by the isotropic cost (d/2) log(t k/eps).
"""
import numpy as np

rng = np.random.default_rng(27)


def best_cost(U, wts, d, beta, phi):
    """U: unit directions (n x d), principal subspaces from the weighted second moment."""
    M = (U * wts[:, None]).T @ U
    evals, evecs = np.linalg.eigh(M)
    order = np.argsort(evals)[::-1]
    best = np.inf
    proj = (U @ evecs[:, order]) ** 2          # squared coordinates in principal basis
    cum = np.cumsum(proj, axis=1)
    for r in list(range(1, d + 1, max(1, d // 256))) + [d]:
        q = cum[:, r - 1]
        for tau in beta * np.array([1e-3, 1e-2, 0.1, 0.3, 0.5, 0.9]):
            cap = wts[q >= (1 - beta) / (1 - tau)].sum() / wts.sum()
            if cap >= phi:
                best = min(best, 0.5 * r * np.log(1 / tau))
    return best


def models(d, n=4000, r0=5):
    out = {}
    # rank-r0: directions inside a random r0-dim subspace
    B = np.linalg.qr(rng.standard_normal((d, r0)))[0]
    V = rng.standard_normal((n, r0)) @ B.T
    out[f'rank-{r0} subspace'] = V / np.linalg.norm(V, axis=1, keepdims=True)
    # axis frame (lattice shells: single-coordinate characters)
    out['axis frame (lattice shells)'] = np.eye(d)
    # isotropic
    V = rng.standard_normal((n, d))
    out['isotropic'] = V / np.linalg.norm(V, axis=1, keepdims=True)
    # mixture: half rank-r0, half isotropic
    out['half rank-5, half isotropic'] = np.vstack([out[f'rank-{r0} subspace'][: n // 2],
                                                   out['isotropic'][: n // 2]])
    return out


def main(k_over_eps=1000.0, t=1.0):
    beta = 1 / (k_over_eps * t)
    print(f'cost / ((d/2) log(t k/eps)),  k/eps = {k_over_eps:.0f}, t = {t}')
    for phi in (0.5, 0.9):
        print(f' capture fraction phi = {phi}')
        for d in (64, 256, 1024):
            row = []
            for name, U in models(d).items():
                c = best_cost(U, np.ones(len(U)), d, beta, phi)
                row.append(f'{name}: {c / (0.5 * d * np.log(1 / beta)):.3f}')
            print(f'  d={d:5d}  ' + ' | '.join(row), flush=True)


if __name__ == '__main__':
    main()
