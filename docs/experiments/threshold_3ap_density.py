import numpy as np, sys
from scipy.stats import binom
rng=np.random.default_rng(2)
def run(u,C0,side,n=200000):
    k=int(C0*u**3); alpha=2.0**-u
    if side=='lo':
        cdf=binom.cdf(np.arange(k+1),k,1/3); th=int(np.argmax(cdf>=alpha))-1; a=cdf[th]; ok=lambda N:N<=th
    else:
        sf=binom.sf(np.arange(k+1)-1,k,1/3); th=int(np.argmax(sf<=alpha)); a=sf[th]; ok=lambda N:N>=th
    # 9 patterns (x,y), z=-x-y mod 3; feature vector of zeros
    pats=[(x,y,(-x-y)%3) for x in range(3) for y in range(3)]
    F=np.array([[p[0]==0,p[1]==0,p[2]==0] for p in pats],float)
    best=None
    for lam in np.linspace(-1.5,1.5,31):
        q=np.exp(lam*F.sum(1)); q/=q.sum()
        mean=k*(q[:,None]*F).sum(0)[0]
        if best is None or abs(mean-th)<abs(best[1]-th): best=(lam,mean,q)
    lam,_,q=best
    counts=rng.multinomial(k,q,size=n)          # n x 9
    N=counts@F                                   # n x 3
    logw=counts@(np.log(1/9)-np.log(q))
    good=ok(N[:,0])&ok(N[:,1])&ok(N[:,2])
    P=np.exp(logw[good]).sum()/n
    print(f"u={u} C0={C0} {side} k={k} alpha=2^{np.log2(a):.2f} P3/alpha^3={P/a**3:.3f} (hits {good.sum()})")
for C0 in [4,16]:
    for side in ['hi','lo']:
        for u in [6,8]: run(u,C0,side)
