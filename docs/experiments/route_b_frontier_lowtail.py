import numpy as np, sys
from scipy.stats import binom, hypergeom
rng=np.random.default_rng(1)
def run(u,C0):
    k=int(C0*u**3); alpha=2.0**-u
    # theta: smallest t with P(Bin(k,1/3)>=t)<=alpha
    sf=binom.sf(np.arange(k+1)-1,k,1/3)   # P(N>=t)
    cdf=binom.cdf(np.arange(k+1),k,1/3); th=int(np.argmax(cdf>=alpha))-1; a_=cdf[th]
    ms=np.arange(k+1); pm=binom.pmf(ms,k,1/3)
    lo,hi=int(k/3-8*np.sqrt(2*k/9)),int(k/3+8*np.sqrt(2*k/9))
    g=np.ones(k+1)
    for m in range(lo,hi+1):
        r=k-m; A=np.arange(m+1); pa=binom.pmf(A,m,1/3); keep=pa>1e-15; A=A[keep]; pa=pa[keep]
        U=np.arange(r+1); pu=binom.pmf(U,r,1/3); ku=pu>1e-15; U=U[ku]; pu=pu[ku]
        need=th-A[:,None]               # need U<=need and V<=need
        sv=binom.cdf(need,(r-U)[None,:],0.5)
        P=(pa[:,None]*pu[None,:]*(U[None,:]<=need)*sv).sum()
        g[m]=P/a_**2
    w=pm[lo:hi+1]; gg=g[lo:hi+1]
    mean=(w*gg).sum()
    p0=next(p for p in range(1,50*u) if ((w*gg**p).sum())**(1/p)>=1.125)
    sig=1.125; Tm=lo+int(np.argmax(gg>=(1-2**-7)*sig)); muS=pm[Tm:].sum()
    # halfspace sets X={n0>=t1}: sample n0 from truncated binomial
    lpm=binom.logpmf(ms,k,1/3)
    def samp(t,n):
        lp=lpm[t:]-lpm[t:].max(); p=np.exp(lp); p/=p.sum(); return rng.choice(np.arange(t,k+1),size=n,p=p)
    def frac(t1,t2,n=40000):
        i=samp(t1,n); j=samp(t2,n); h=rng.hypergeometric(i,k-i,j)
        ag=h+rng.binomial(k-i-j+h,0.5); return (ag>=Tm).mean()
    from scipy.special import logsumexp
    lpm0=binom.logpmf(ms,k,1/3); lsf=np.array([logsumexp(lpm0[t:]) for t in range(k+1)])
    L=lambda t: -lsf[t]
    res=[]
    for c2 in [1,2,4]:
        t2=int(np.argmax(-lsf>=c2*u*np.log(2)))
        # find minimal t1 with frac>=1-2^-7
        ts=range(int(k/3),k); best=None
        lo1,hi1=int(k/3),k
        while hi1-lo1>1:
            mid=(lo1+hi1)//2
            if frac(mid,t2)>=1-2**-7: hi1=mid
            else: lo1=mid
        res.append((c2,L(t2)/np.log(2),L(hi1)/np.log(2) if hi1<k else -1))
    # symmetric
    lo1,hi1=int(k/3),k
    while hi1-lo1>1:
        mid=(lo1+hi1)//2
        if frac(mid,mid)>=1-2**-7: hi1=mid
        else: lo1=mid
    sym=L(hi1)/np.log(2)
    print(f"u={u} k={k} meang={mean:.3f} p0={p0} muS=2^{np.log2(muS):.1f} sym L1=L2={sym:.0f}(={sym/u**2:.2f}u^2) "+
          " ".join(f"[L2={b:.0f}: L1={c:.0f}={c/u**3:.2f}u^3 L1L2/u^4={b*c/u**4:.2f}]" for a,b,c in res))
C0=float(sys.argv[1])
for u in map(int,sys.argv[2:]): run(u,C0)
