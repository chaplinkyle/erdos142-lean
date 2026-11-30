"""Overcomplete thresholds of random linear forms in F_3^n (exact, via FFT).

A = {x : #{i <= k : <r_i, x> = 0} <= th}, r_i random in F_3^n, k >= n (not a junta when k > n).
Reports: alpha, L = ln(1/alpha), 3AP ratio T/alpha^3, max nontrivial |mu_A^(g)| * L,
for eta in (1/L, 1/(2L)): dim W = span Spec_eta, energy E_W = sum_{g in W, g != 0} |mu^|^2,
the best density ratio on cosets of V = W^perp (L^inf increment), and for a sifted set
A1 = A cap (A + s) (s a popular difference) the relative doubling log K_V = log(|A1+V|/|A1|)
against the raw cost log(1/alpha1). Lead (1): CS relative to V costs ~ log K_V per sample.
"""
import numpy as np, itertools
rng = np.random.default_rng(5)

def rank3(M):
    M = M.copy() % 3; r = 0
    for c in range(M.shape[1]):
        piv = next((i for i in range(r, M.shape[0]) if M[i, c]), None)
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        M[r] = (M[r] * M[r, c]) % 3          # inverse of 1 is 1, of 2 is 2
        for i in range(M.shape[0]):
            if i != r and M[i, c]: M[i] = (M[i] - M[i, c] * M[r]) % 3
        r += 1
    return r, M[:r]

def run(n, k, target_u):
    X = np.array(list(itertools.product(range(3), repeat=n)), dtype=np.int64)
    R = rng.integers(0, 3, size=(k, n))
    Z = ((X @ R.T) % 3 == 0).sum(1)
    cnt = np.bincount(Z, minlength=k + 1) / len(X)
    th = int(np.argmax(np.cumsum(cnt) >= 2.0 ** -target_u)) - 1
    if th < 0: th = 0
    A = (Z <= th).astype(float); alpha = A.mean(); L = np.log(1 / alpha)
    F = np.fft.fftn(A.reshape((3,) * n)) / A.sum()          # normalized, F[0] = 1
    N = 3 ** n
    cnt3 = (np.fft.fftn(A.reshape((3,) * n)) ** 3).real.sum() / N   # #{x+y+z=0} = 3APs
    T = (cnt3 - A.sum()) / (N ** 2 * alpha ** 3)                      # nontrivial, / alpha^3
    mag = np.abs(F).ravel(); mag[0] = 0
    G = np.array(list(itertools.product(range(3), repeat=n)), dtype=np.int64)
    out = [f"n={n} k={k} alpha=2^{np.log2(alpha):.1f} L={L:.2f} T/a^3={T:.3f} max|mu|L={mag.max()*L:.2f}"]
    for eta in (1 / L, 1 / (2 * L)):
        S = G[mag >= eta]
        d, basis = rank3(S) if len(S) else (0, np.zeros((0, n), int))
        if d:
            Wpts = np.array(list(itertools.product(range(3), repeat=d))) @ basis % 3
            idx = (Wpts * (3 ** np.arange(n - 1, -1, -1))).sum(1)
            EW = (np.abs(F).ravel()[idx] ** 2).sum() - 1
            lab = (X @ basis.T) % 3 @ (3 ** np.arange(d))   # coset label of V = W^perp
            dens = np.bincount(lab, weights=A, minlength=3 ** d) / np.bincount(lab, minlength=3 ** d)
            inc = dens.max() / alpha
            f = np.fft.ifftn(np.abs(np.fft.fftn(A.reshape((3,) * n))) ** 2).real.ravel() / (alpha ** 2 * N)
            s = X[np.argsort(-f)[1]]                          # most popular nonzero difference
            sh = ((X - s) % 3) @ (3 ** np.arange(n - 1, -1, -1))
            A1 = A * A[sh]; a1 = A1.mean()
            KV = np.log(len(np.unique(lab[A1 > 0])) * N / 3 ** d / A1.sum()) if a1 > 0 else np.nan
            out.append(f"eta=1/({1/(eta*L):.0f}L): dimW={d} E_W={EW:.2f} inc={inc:.2f} "
                       f"logK_V={KV:.2f} vs log1/a1={np.log(1/a1):.2f}")
        else:
            out.append(f"eta: empty spectrum")
    print(" | ".join(out))

if __name__ == "__main__":
    for n, k, u in ((10, 10, 4), (10, 30, 4), (10, 60, 4), (11, 44, 5), (11, 110, 5), (12, 60, 5), (12, 150, 6)):
        run(n, k, u)
