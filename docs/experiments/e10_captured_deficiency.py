"""Round 7: how much 3AP deficiency can a low-codimension subspace capture?

For K = ker B (B: F3^n -> F3^e, rows = e independent frequencies), the deficiency seen by K^perp is
    D_K = 1 - |W| #{(a,b,c) in A^3 : a+b+c in K} / (|K| |A|^3)  ( = -sum_{xi in K^perp, xi != 0} mu^(xi)^3 ).
Lean (CapSet/CapturedDeficiency.lean, exists_coset_increment_of_captured): some coset of K has
density >= alpha (1 + sqrt(D_K)). So an E'''-type step needs a K of codimension r with
D_K >~ (r D / L)^2.

Search: grow B greedily from the top non-trivial Fourier lines, adding at each step the line that
maximises D_K (computed exactly from the compressed counts a(v), v in F3^e, by an FFT on F3^e);
8 starting lines. Reports, per codimension e: best D_K, the guaranteed gain sqrt(D_K)+, the actual
best coset gain of that K, and D, D^2, e*D/L. Random sets of the same size are the baseline.
threshold mode: A = {x : #zeros(x) <= T} (few zeros; pairwise-independent coordinates, positive
third cumulant of the zero indicator on 3APs, so these sets are 3AP-deficient). Reports D (FFT),
L, and the best gain from fixing d coordinates to non-zero values, log(alpha_d/alpha), against
d*D/L: the E‴ rate.
Usage: e10_captured_deficiency.py caps N1 N2 | kill N1 N2 | lev | threshold   (one line per set)"""
import sys, time, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import e9_slice_detector as E

def captured(S, B):
    e = len(B); a = S.compress(B); ah = np.fft.fftn(a.reshape((3,) * e))
    T = float((ah ** 3).real.sum()) / 3 ** e
    K = 3.0 ** (S.n - e); DK = 1 - S.N * T / (K * S.s ** 3)
    gain = a.max() / (S.alpha * K) - 1
    return DK, gain

EMAX = int(__import__("os").environ.get("EMAX", "10"))

def run(name, A, n, emax=None, starts=8):
    emax = emax or EMAX
    t0 = time.time(); S = E.Spec(A, n, K=40); best = {}
    for g0 in range(min(starts, len(S.top))):
        T = [g0]
        for e in range(1, emax + 1):
            if e > 1:
                cand = None
                for g in range(len(S.top)):
                    if g in T: continue
                    B = E.rref3(S.top[T + [g]])
                    if len(B) < e: continue
                    dk, gn = captured(S, B)
                    if cand is None or dk > cand[0]: cand = (dk, gn, g)
                if cand is None: break
                T = T + [cand[2]]
            dk, gn = captured(S, E.rref3(S.top[T]))
            if e not in best or dk > best[e][0]: best[e] = (dk, gn)
    row = " ".join(f"e{e}:DK={best[e][0]:.3f}/g={best[e][1]:.2f}" for e in sorted(best))
    print(f"{name}: n={n} |A|={S.s} L={S.L:.2f} D={S.D:.3f} D^2={S.D**2:.3f} D/L={S.D/S.L:.3f} | {row} [{time.time()-t0:.0f}s]", flush=True)

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "caps":
        from e2_stress import greedy_cap
        for n in range(int(sys.argv[2]), int(sys.argv[3]) + 1):
            A = greedy_cap(n); run(f"greedy cap n={n}", A, n)
            run(f"random, same size as [greedy cap n={n}]", E.random_like(A, n), n)
    elif mode == "kill":
        for n in range(int(sys.argv[2]), int(sys.argv[3]) + 1):
            A, _ = E.batch_kill(n, 0.02, 0.6); run(f"random 2% set, 3APs killed to D>=0.6, n={n}", A, n)
            run(f"random, same size as [3AP-killed n={n}]", E.random_like(A, n), n)
    elif mode == "threshold":
        from math import comb, log
        for n in (10, 12, 14, 15):
            fl = np.arange(3 ** n, dtype=np.int64); z = np.zeros(3 ** n, np.int16)
            for w in E.pw(n): z += ((fl // w) % 3 == 0)
            del fl
            for T in range(n // 3 - 1, max(-1, n // 3 - 5), -1):
                A = z <= T; s_ = int(A.sum()); al = s_ / 3 ** n
                F = np.fft.fftn(A.reshape((3,) * n).astype(np.complex128)); D = 1 - float((F ** 3).real.sum()) / s_ ** 3
                del F; L = np.log2(1 / al)
                def dens(m, t):   # P(Bin(m, 1/3) <= t)
                    return sum(comb(m, k) * 2 ** (m - k) for k in range(0, t + 1)) / 3 ** m if t >= 0 else 0.0
                g = [log(dens(n - d, T) / al) / (d * D / L) if D > 0 else float('nan') for d in range(1, 7)]
                print(f"threshold n={n} #zeros<={T}: alpha={al:.4f} L={L:.2f} D={D:.3f} D/L={D/L:.3f} | "
                      f"log-gain/(d D/L) for d=1..6: {[round(x, 2) for x in g]}", flush=True)
    elif mode == "lev":
        for pad in (2, 4, 6):
            A, n = E.lev_lift(pad); run(f"Lev lift n={n}", A, n)
            run(f"Lev lift n={n}, 25% outliers", E.outliers(A, 0.25), n)
            run(f"random, same size as [Lev lift n={n}]", E.random_like(A, n), n)
