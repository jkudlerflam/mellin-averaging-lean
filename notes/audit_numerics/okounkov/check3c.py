from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations
from mpmath import mp, mpf, exp, sqrt, pi, quad, inf, erf, cbrt
import itertools, time
mp.dps = 30
def dfact(m):  # (2x-1)!! style: m odd>=-1
    r=1
    while m>1: r*=m; m-=2
    return r
@lru_cache(None)
def corr(g, ds):
    ds = tuple(sorted(ds)); n=len(ds)
    if any(d<0 for d in ds): return Fr(0)
    if 3*g-3+n != sum(ds) or n==0: return Fr(0)
    if (g,ds)==(0,(0,0,0)): return Fr(1)
    if (g,ds)==(1,(1,)): return Fr(1,24)
    k=ds[0]; S=ds[1:]
    tot=Fr(0)
    for j in range(len(S)):
        dj=S[j]; rest=S[:j]+S[j+1:]
        tot+=Fr(dfact(2*k+2*dj-1),dfact(2*dj-1))*corr(g,(k+dj-1,)+rest)
    for r in range(0,k-1):
        s=k-2-r
        c=Fr(dfact(2*r+1)*dfact(2*s+1),2)
        if g>=1: tot+=c*corr(g-1,(r,s)+S)
        idx=range(len(S))
        for m in range(len(S)+1):
            for I in combinations(idx,m):
                Iv=tuple(S[i] for i in I); Jv=tuple(S[i] for i in idx if i not in I)
                for g1 in range(g+1):
                    tot+=c*corr(g1,(r,)+Iv)*corr(g-g1,(s,)+Jv)
    return tot/dfact(2*k+1)
assert corr(0,(0,0,0,1))==1 and corr(1,(0,2))==Fr(1,24) and corr(2,(4,))==Fr(1,1152) and corr(2,(2,3))==Fr(29,5760)
def Fg3(g,x):
    s=0
    for d in itertools.product(range(3*g+1),repeat=3):
        if sum(d)==3*g:
            s+=float(corr(g,d))*x[0]**d[0]*x[1]**d[1]*x[2]**d[2]
    return s
def E1(z): return exp(z**3/12)/(2*sqrt(pi)*z**1.5)
def E2(x1,x2):
    s=x1+x2
    return 1/(2*sqrt(pi))*exp(s**3/12)/s**1.5*(1-erf(sqrt(x1*x2*s)/2))
def E3(x):
    n=3
    pref=1/(2**n*pi**1.5)*exp(sum(xi**3 for xi in x)/12)/sqrt(x[0]*x[1]*x[2])
    def f(s0,s1,s2):
        s=[s0,s1,s2]
        return exp(-sum((s[i]-s[(i+1)%3])**2/(4*x[i]) for i in range(3)) - sum((s[i]+s[(i+1)%3])/2*x[i] for i in range(3)))
    from mpmath import erfc
    x0,x1,x2=x
    A=1/(4*x0)+1/(4*x2)
    def g(s1,s2):
        B=s1/(2*x0)+s2/(2*x2)-(x0+x2)/2
        C=-s1**2/(4*x0)-s2**2/(4*x2)-s1*x0/2-s2*x2/2-(s1-s2)**2/(4*x1)-(s1+s2)*x1/2
        return exp(C)*sqrt(pi/A)/2*exp(B**2/(4*A))*erfc(-B/(2*sqrt(A)))
    I=quad(g,[0,2,8,40],[0,2,8,40])
    return pref*I
def G3(y):
    y1,y2,y3=y
    return (E1(y1+y2+y3)-E2(y1+y2,y3)-E2(y1+y3,y2)-E2(y2+y3,y1)+E3((y1,y2,y3))+E3((y1,y3,y2)))
x=(mpf('0.5'),mpf('0.7'),mpf('0.9'))
t0=time.time()
F=sum(Fg3(g,x) for g in range(0,8))
print('F series', F, [Fg3(g,x) for g in range(4)])
c=cbrt(2)
R=(2*pi)**1.5/sqrt(x[0]*x[1]*x[2])*G3(tuple(xi/c for xi in x))
print('RHS', R, time.time()-t0)
