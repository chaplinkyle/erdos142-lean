"""Radius budget of the 1/6 proof, factor by factor (exact parameters from the Lean files).

log|G| < log(16*4^l) + 2*D*(K*log(1/lam) + log(44*J))   (km_group_bound_of_supply)
lam = r / (65536 * J^4 * 12 * J0)                          (kmLamW7, FullStep7.lean)
Prints, for several l, each factor of log(1/lam) divided by log(u), and the share of
log|G| that comes from log(1/lam).  If log(1/lam) were O(1), the log u factor would vanish.
"""
from math import log

def params(l):
    kK = 2 * l + 5; kP = 25 * (8 * kK + 7); kQ = (l + 1) * kP + 5
    Q7 = kQ + (9 * l + 11) * (l + 2); N7 = (1600 * 12) ** 2 * Q7
    M = 8 * (3 + N7 * Q7); K = 2000 * (l + 1); D = (K + 1) * M
    J = 2 * (36000 * D + 1); J17 = 36 * D + 1; J26 = 57600 * D + 1
    J0 = 4 * J17 * M * J26; r = 1 / (1600 * M)
    return M, K, D, J, J0, r

print("l          u          log(1/lam)/log u  [J^4  J0  1/r  const]/log u   lam-share of log|G|")
for l in [10, 100, 1000, 10**4, 10**6, 10**9]:
    u = l + 1; M, K, D, J, J0, r = params(l)
    parts = [4 * log(J), log(J0), log(1 / r), log(65536 * 12)]
    L = sum(parts)
    total = log(16) + l * log(4) + 2 * D * (K * L + log(44 * J))
    share = 2 * D * K * L / total
    print(f"{l:<11}{u:<11}{L/log(u):8.1f}         " +
          " ".join(f"{p/log(u):5.1f}" for p in parts) + f"        {share:.4f}")
