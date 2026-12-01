import sys; sys.path.insert(0, sys.argv[1])
from kern import *
rng = np.random.default_rng(12345)
# ---- project (paper) normalization kernel ----
def phi_all(nmax, X):  # phi_j(X) = 2^{-1/4} psi_j(X/sqrt2)
    return 2**-0.25*psi_all(nmax, np.asarray(X)/sqrt(2))
def lf(n): return special.gammaln(n+1)
def upperCoeff(r, rp, q): return exp(0.5*(lf(rp-q)+lf(r)-lf(rp)-lf(r-q)))
def lowerCoeff(r, rp, p): return exp(0.5*(lf(r+p)+lf(rp)-lf(rp+p)-lf(r)))
def Kdiag(r, X, Y, PX, PY):  # gueKernel r
    return sum(np.multiply.outer(PX[j], PY[j]) for j in range(r))
def Kup(r, rp, PX, PY):  # minorKernelUpper r r' (X)(Y), matrix [X,Y]
    return sum(upperCoeff(r,rp,q)*np.multiply.outer(PX[r-q], PY[rp-q]) for q in range(1, r+1))
def Klow(r, rp, PY, PX, P):  # minorKernelLower r r' (Y)(X), matrix [Y,X]
    c = np.array([lowerCoeff(r,rp,p) for p in range(P)])
    A = PY[rp:rp+P]*c[:,None]; B = PX[r:r+P]
    return -A.T @ B

def sample_gue(M, n):  # paper GUE: diag N(0,1), offdiag Re,Im N(0,1/2)
    A = rng.normal(size=(n,M,M)) + 1j*rng.normal(size=(n,M,M))
    G = (A + np.conj(np.transpose(A,(0,2,1))))/2  # offdiag: (a+conj b)/2: Re var 1/2, Im var 1/2
    # diag: (A_ii + conj A_ii)/2 = Re A_ii, var 1 -> ok
    return G

fs = [(lambda X: np.exp(-(X-0.5)**2), "exp(-(X-.5)^2)"), (lambda X: 1/(1+(X+1)**2), "1/(1+(X+1)^2)")]
gs = [(lambda Y: np.exp(-(Y-1.5)**2/2), "exp(-(Y-1.5)^2/2)"), (lambda Y: np.tanh(Y), "tanh Y"), (lambda Y: (Y>0.3125).astype(float), "1{Y>0.3125}")]

grid = np.linspace(-9, 9, 721); h = grid[1]-grid[0]
w = np.full(grid.shape, h); w[0]=w[-1]=h/2
P = 6000
for (r, rp) in [(1,3),(1,4),(2,4),(2,5)]:
    M = rp
    PX = phi_all(rp+P+2, grid)
    Kr = np.array([sum(PX[j]**2 for j in range(r))])[0]
    Krp = sum(PX[j]**2 for j in range(rp))
    U = Kup(r, rp, PX, PX)           # [X,Y]
    L = Klow(r, rp, PX, PX, P)       # [Y,X]
    det = np.multiply.outer(Kr, Krp) - U*L.T   # [X,Y]
    # MC
    nS = 2_000_000; acc = {}
    for b in range(4):
        G = sample_gue(M, nS//4)
        lr = np.linalg.eigvalsh(G[:, :r, :r]); lrp = np.linalg.eigvalsh(G)
        for fi,(f,fn) in enumerate(fs):
            for gi,(g,gn) in enumerate(gs):
                vals = f(lr).sum(axis=1)*g(lrp).sum(axis=1)
                acc.setdefault((fi,gi), []).append(vals)
    print("== (r,r') = (%d,%d): E sum_i sum_j f(lam^r_i) g(lam^r'_j)  [MC 2e6]  vs  int f g det[project kernel]" % (r,rp))
    for fi,(f,fn) in enumerate(fs):
        for gi,(g,gn) in enumerate(gs):
            v = np.concatenate(acc[(fi,gi)]); mc = v.mean(); se = v.std()/sqrt(len(v))
            th = (w*f(grid)) @ det @ (w*g(grid))
            print("  f=%-16s g=%-18s MC=%.5f +- %.5f   kernel=%.5f   (z=%.2f)" % (fn, gn, mc, se, th, (mc-th)/se))
