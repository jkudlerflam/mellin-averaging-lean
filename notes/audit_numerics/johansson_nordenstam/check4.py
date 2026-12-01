import sys; sys.path.insert(0, sys.argv[1])
exec(open(sys.argv[1]+"/check3.py").read().split("fs = [")[0])
print("== pointwise: project block at (sqrt2 xi, sqrt2 eta) vs 2^{-1/2} * gauge * JN (corrected Def 1.2) ==")
P=20000
for (r,rp) in [(1,3),(2,4),(2,5),(3,6)]:
    for (xi,eta) in [(0.7,-0.3),(-0.4,0.9),(1.3,0.2)]:
        X=np.array([sqrt(2)*xi]); Y=np.array([sqrt(2)*eta])
        PX=phi_all(rp+P+2,X); PY=phi_all(rp+P+2,Y)
        up = Kup(r,rp,PX,PY)[0,0]; lo = Klow(r,rp,PY,PX,P)[0,0]
        upJN = 2**-0.5*sqrt(factorial(r)/factorial(rp))*K_corrected(r,xi,rp,eta)
        loJN = 2**-0.5*sqrt(factorial(rp)/factorial(r))*K_corrected(rp,eta,r,xi)
        loPR = 2**-0.5*sqrt(factorial(rp)/factorial(r))*K_printed(rp,eta,r,xi)
        print((r,rp),(xi,eta),"upper: proj=%.7f JN=%.7f | lower: proj=%.7f JNcorr=%.7f JNprinted=%.7f"%(up,upJN,lo,loJN,loPR))
print("== 3-point: E sum_i sum_{j!=j'} f(lam^r_i) g1(lam^r'_j) g2(lam^r'_j') and k=2,l=1 ==")
grid = np.linspace(-8, 8, 161); h = grid[1]-grid[0]; w = np.full(grid.shape, h); w[0]=w[-1]=h/2
P=3000
f = lambda X: np.exp(-(X-0.5)**2); g1 = lambda Y: np.exp(-(Y-1.5)**2/2); g2 = lambda Y: 1/(1+(Y+1)**2)
for (r,rp) in [(1,3),(2,4)]:
    PX = phi_all(rp+P+2, grid)
    Kr = sum(np.multiply.outer(PX[j],PX[j]) for j in range(r))
    Krp = sum(np.multiply.outer(PX[j],PX[j]) for j in range(rp))
    U = Kup(r,rp,PX,PX); L = Klow(r,rp,PX,PX,P)   # U[x,y], L[y,x]
    n = len(grid)
    # k=1,l=2: points x; y1,y2. matrix [[Kr(x,x),U(x,y1),U(x,y2)],[L(y1,x),Krp(y1,y1),Krp(y1,y2)],[L(y2,x),Krp(y2,y1),Krp(y2,y2)]]
    M = np.zeros((n,n,n,3,3))
    ix = np.arange(n)
    M[...,0,0] = np.diag(Kr)[:,None,None]
    M[...,0,1] = U[:,:,None]; M[...,0,2] = U[:,None,:]
    M[...,1,0] = L.T[:,:,None]; M[...,2,0] = L.T[:,None,:]
    M[...,1,1] = np.diag(Krp)[None,:,None]; M[...,2,2] = np.diag(Krp)[None,None,:]
    M[...,1,2] = Krp[None,:,:]; M[...,2,1] = Krp.T[None,:,:]
    D = np.linalg.det(M)
    th12 = np.einsum('i,j,k,ijk->', w*f(grid), w*g1(grid), w*g2(grid), D)
    # k=2,l=1: x1,x2 at level r, y at level r'
    M2 = np.zeros((n,n,n,3,3))
    M2[...,0,0] = np.diag(Kr)[:,None,None]; M2[...,1,1] = np.diag(Kr)[None,:,None]
    M2[...,0,1] = Kr[:,:,None]; M2[...,1,0] = Kr.T[:,:,None]
    M2[...,0,2] = U[:,None,:]; M2[...,1,2] = U[None,:,:]
    M2[...,2,0] = L.T[:,None,:]; M2[...,2,1] = L.T[None,:,:]
    M2[...,2,2] = np.diag(Krp)[None,None,:]
    D2 = np.linalg.det(M2)
    th21 = np.einsum('i,j,k,ijk->', w*g1(grid), w*g2(grid), w*f(grid), D2)
    s12=[]; s21=[]
    for b in range(4):
        G = sample_gue(rp, 500000)
        lr = np.linalg.eigvalsh(G[:,:r,:r]); lrp = np.linalg.eigvalsh(G)
        a1 = g1(lrp); a2 = g2(lrp)
        pair = a1.sum(1)*a2.sum(1) - (a1*a2).sum(1)
        s12.append(f(lr).sum(1)*pair)
        if r >= 2:
            b1 = g1(lr); b2 = g2(lr)
            pr = b1.sum(1)*b2.sum(1) - (b1*b2).sum(1)
            s21.append(pr*f(lrp).sum(1))
    v = np.concatenate(s12); print((r,rp),"k=1,l=2: MC=%.5f +- %.5f kernel=%.5f"%(v.mean(), v.std()/sqrt(len(v)), th12))
    if s21:
        v = np.concatenate(s21); print((r,rp),"k=2,l=1: MC=%.5f +- %.5f kernel=%.5f"%(v.mean(), v.std()/sqrt(len(v)), th21))
