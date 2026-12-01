"""Round 12 shared metrics for the big-jump search (imported by e18_*.py).

Group G = F_p^n, flat index x = sum_i x_i p^(n-1-i).  For f = 1_A (alpha = |A|/N, u = log2(1/alpha)):
  r3      = #{nontrivial 3APs in A} / (alpha^3 N (N-1))              (1 = random; < 1 = few 3APs)
  P(xi)   = |1_A^(xi)|^2 / |A|^2,  P(0) = 1
  E(r)    = max over codim-r subgroups V of E_{x in V} h(x), h = 1_A o 1_A / (alpha^2 N)
          = max over dim-r subspaces W of the dual of sum_{xi in W} P(xi)      (Parseval)
            -> computed by GREEDY span growth over the top-K coefficients (a lower bound on the max)
  gain(r) = max coset density / alpha on V = W^perp for the greedy W; Lean `exists_coset_card_mul_ge`
            gives gain(r) >= E(r).
  Meshulam floor: max_{xi != 0} P(xi) >= ((1 - r3) alpha / (1 - alpha))^2 for every set.
A "big one-round jump" means E(r) >= u^delta at codim r = poly(u); a counterexample candidate is a set
with r3 well below 1 whose E(r) stays at the level of a random set of the same density (noise)."""
import numpy as np

class Grp:
    def __init__(self, p, n):
        self.p, self.n, self.N = p, n, p ** n
        N = self.N
        self.D = np.stack([(np.arange(N) // p ** (n - 1 - i)) % p for i in range(n)], 1).astype(np.int64)
        self.W = p ** np.arange(n - 1, -1, -1)
        self.neg2 = self.idx((-2) * self.D)

    def idx(self, X):
        return (X % self.p) @ self.W

    def fft(self, f):
        return np.fft.fftn(f.reshape((self.p,) * self.n)).ravel()

    def rand_inv(self, rng):
        p, n = self.p, self.n
        while True:
            M = rng.integers(0, p, (n, n))
            if rank_mod_p(M, p) == n:
                return M

def rank_mod_p(M, p):
    M = M.copy() % p; r = 0; rows, cols = M.shape
    for c in range(cols):
        piv = [i for i in range(r, rows) if M[i, c]]
        if not piv:
            continue
        M[[r, piv[0]]] = M[[piv[0], r]]
        M[r] = (M[r] * pow(int(M[r, c]), p - 2, p)) % p
        for i in range(rows):
            if i != r and M[i, c]:
                M[i] = (M[i] - M[i, c] * M[r]) % p
        r += 1
    return r

def r3(G, f, F=None):
    F = G.fft(f) if F is None else F
    A = f.sum(); N = G.N; T = (F * F * F[G.neg2]).sum().real / N
    return (T - A) / (A * (A / N) ** 2 * (N - 1))   # nontrivial 3APs (d != 0) relative to random

def greedy_energy(G, f, R, K=300, F=None):
    """Greedy dual subspaces W_1 < ... < W_R; returns (E list, gain list, maxP)."""
    p, N, D = G.p, G.N, G.D
    F = G.fft(f) if F is None else F
    P = np.abs(F) ** 2 / F[0].real ** 2; P[0] = 1.0
    a = f.mean()
    order = np.argsort(-P[1:])[:K] + 1
    cand = D[order]
    Wc = np.zeros((1, G.n), np.int64); inW = np.zeros(N, bool); inW[0] = True
    E = 1.0; Es, gains, basis = [], [], []
    for _ in range(R):
        best, bc = -1.0, None
        for c in cand:
            if inW[G.idx(c[None])[0]]:
                continue
            add = 0.0
            for t in range(1, p):
                add += P[G.idx(Wc + t * c)].sum()
            if add > best:
                best, bc = add, c
        if bc is None:
            break
        Wc = np.concatenate([(Wc + t * bc) % p for t in range(p)]); inW[G.idx(Wc)] = True
        E += best; Es.append(E); basis.append(bc)
        B = np.array(basis); lab = ((D @ B.T) % p) @ (p ** np.arange(len(basis)))
        cA = np.bincount(lab, weights=f, minlength=p ** len(basis)); cW = np.bincount(lab, minlength=p ** len(basis))
        gains.append((cA / np.maximum(cW, 1)).max() / a)
    return Es, gains, P[1:].max()

def random_like(G, f, rng):
    g = np.zeros(G.N); g[rng.choice(G.N, int(f.sum()), replace=False)] = 1
    return g

def summary(G, f, R, rng, K=300):
    a = f.mean(); F = G.fft(f)
    E, g, mp = greedy_energy(G, f, R, K, F)
    Er, gr, _ = greedy_energy(G, random_like(G, f, rng), R, K)
    return dict(alpha=a, u=float(np.log2(1 / a)), r3=float(r3(G, f, F)), E=E, gain=g, Erand=Er,
                grand=gr, maxP=float(mp))
