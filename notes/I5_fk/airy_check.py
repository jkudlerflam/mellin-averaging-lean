# Sanity check: model W (iid N(0,2) diagonal, hopping sqrt(i)) thermal trace vs Airy one-point.
import numpy as np, scipy.linalg as sl, sys, time
PY = sys.executable
def airy1(tau): return np.exp(tau**3/12)/(2*np.sqrt(np.pi)*tau**1.5)
def trace_samples(L, M, tau_list, nsamp, rng, sigma2=2.0):
    i = np.arange(L-M+1, L+1, dtype=float)          # paper sites L-M+1..L
    off = np.sqrt(i[:-1])                              # bond i~i+1 carries sqrt(i)
    out = np.zeros((nsamp, len(tau_list)))
    for s in range(nsamp):
        a = rng.normal(0, np.sqrt(sigma2), M)
        ev = sl.eigvalsh_tridiagonal(a, off, select='i', select_range=(M-400, M-1))
        xi = L**(1/6)*(2*np.sqrt(L) - ev)
        for j,t in enumerate(tau_list):
            out[s,j] = np.exp(-t*xi).sum()
    return out
if __name__ == "__main__":
    rng = np.random.default_rng(1)
    taus = [0.5, 1.0]
    for L in [2**12, 2**15, 2**18, 2**21]:
        M = int(min(L-1, 60*L**(1/3)))
        t0=time.time(); o = trace_samples(L, M, taus, 4000, rng)
        m = o.mean(0); se = o.std(0)/np.sqrt(len(o))
        print(L, M, ["%.4f+-%.4f (airy %.4f, diff %.4f)"%(m[j],se[j],airy1(t),m[j]-airy1(t)) for j,t in enumerate(taus)], "%.1fs"%(time.time()-t0), flush=True)
