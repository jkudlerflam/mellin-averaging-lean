import sys; sys.path.insert(0, sys.argv[1])
from kern import *
print("== Lemma 5.6 check: LHS vs series(N) + finite ==")
for k in [1,2,3,4]:
    for (x,y) in [(0.7,-0.3),(-0.4,0.9),(1.3,1.1),(-1.2,-2.0)]:
        lhs = lemma_lhs(k,x,y); fin = lemma_finite(k,x,y)
        vals = [lemma_series(k,x,y,N)+fin for N in (500, 2000, 8000)]
        print(k, (x,y), "LHS=%.6f"%lhs, "RHS(N=500,2000,8000)=", ["%.6f"%v for v in vals])
print("== K^GUE(r,xi;s,eta), r>s: printed Def1.2 / Lemma-corrected / series (5.7) ==")
for (r,s) in [(2,1),(3,1),(4,1),(4,2),(5,2)]:
    for (xi,eta) in [(0.7,-0.3),(-0.4,0.9),(1.3,0.2)]:
        print((r,s),(xi,eta), "printed=%.6f corrected=%.6f series=%.6f" % (K_printed(r,xi,s,eta), K_corrected(r,xi,s,eta), K_series(r,xi,s,eta, N=20000)))
