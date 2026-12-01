# Sanity check of Step B: grid-sinc (lowpass) Gaussian diagonal vs white N(0,2) diagonal.
# Paired samples: a_P = lowpass(a_W). Prediction (one loop, leading order):
#   E_W F - E_P F ~ m(tau) * 2 tau / (pi Omega)   (relative gap 2 tau/(pi Omega)).
import numpy as np, scipy.linalg as sl, sys, time
def run(L, tau, Omegas, nsamp, rng, xmax=25.0):
    h = L**(-1/3); M = int(xmax/h)
    i = np.arange(L-M+1, L+1, dtype=float); off = np.sqrt(i[:-1])
    P = 4*M; theta = 2*np.pi*np.fft.fftfreq(P)
    res = {Om: [] for Om in Omegas}; base = []
    for s in range(nsamp):
        xi = rng.normal(0, np.sqrt(2.0), P)
        X = np.fft.fft(xi)
        aW = xi[P//2 - M//2: P//2 - M//2 + M]
        ev = sl.eigvalsh_tridiagonal(aW, off, lapack_driver='stemr')
        FW = np.exp(-tau*L**(1/6)*(2*np.sqrt(L)-ev)).sum(); base.append(FW)
        for Om in Omegas:
            th0 = Om*h
            aP = np.real(np.fft.ifft(np.where(np.abs(theta) < th0, X, 0)))[P//2 - M//2: P//2 - M//2 + M]
            ev = sl.eigvalsh_tridiagonal(aP, off, lapack_driver='stemr')
            FP = np.exp(-tau*L**(1/6)*(2*np.sqrt(L)-ev)).sum()
            res[Om].append(FW - FP)
    mW = np.mean(base)
    out = []
    for Om in Omegas:
        d = np.array(res[Om]); out.append((Om, mW, d.mean(), d.std()/np.sqrt(nsamp), d.mean()/mW, 2*tau/(np.pi*Om)))
    return M, out
if __name__ == "__main__":
    rng = np.random.default_rng(7)
    L = 2**15; tau = 0.5
    t0 = time.time()
    M, out = run(L, tau, [2, 4, 8, 16], 3000, rng)
    print("L", L, "M", M, "tau", tau, "%.0fs" % (time.time()-t0))
    for o in out: print("Omega %3d  E_W F %.4f  gap %.5f +- %.5f  rel %.4f  pred %.4f  rel*Omega %.3f" % (o[0], o[1], o[2], o[3], o[4], o[5], o[4]*o[0]))
