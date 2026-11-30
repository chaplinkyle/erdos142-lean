"""Generic deficient sets in F_3^n by greedy swaps; does D <= C * L * max|mu^| hold?

Start from a random A of density alpha, repeatedly swap the member on most 3APs (x+y+z=0)
for the non-member on fewest, then report D = -sum_{g!=0} mu^(g)^3 (deficiency of the
normalized 3AP count) against L * max_{g != 0} |mu^(g)|, and the dimension/energy of the
spectrum at level 1/(2L).
"""
import numpy as np
rng = np.random.default_rng(11)

def stats(A, n):
    a = A.mean(); L = np.log(1 / a)
    F = np.fft.fftn(A.reshape((3,) * n)).ravel() / A.sum()
    m = np.abs(F); m[0] = 0
    D = -(F ** 3).real.sum() + 1
    return a, L, D, m.max(), (m >= 1 / (2 * L)).sum(), (m[m >= 1 / (2 * L)] ** 2).sum()

def run(n, u, swaps):
    N = 3 ** n
    A = (rng.random(N) < 2.0 ** -u).astype(float)
    digits = np.array(np.unravel_index(np.arange(N), (3,) * n)).T
    neg = np.ravel_multi_index(((-digits) % 3).T, (3,) * n)
    for t in range(swaps + 1):
        if t % (swaps // 4) == 0:
            a, L, D, mx, ns, es = stats(A, n)
            print(f"n={n} swaps={t} alpha=2^{np.log2(a):.1f} D={D:.3f} L*max|mu|={L*mx:.3f} "
                  f"ratio={D/(L*mx):.2f} #spec(1/2L)={ns} E_spec={es:.3f}")
        Fa = np.fft.fftn(A.reshape((3,) * n))
        conv = np.fft.ifftn(Fa ** 2).real.ravel()       # (A*A)(x) = #{y+z = x}
        c = conv[neg]                                    # 3APs through x: y+z = -x
        mem = np.flatnonzero(A > 0); non = np.flatnonzero(A == 0)
        A[mem[np.argmax(c[mem])]] = 0; A[non[np.argmin(c[non])]] = 1

if __name__ == "__main__":
    run(7, 3, 400)
    run(8, 4, 800)
