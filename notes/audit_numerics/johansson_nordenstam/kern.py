import numpy as np
from math import factorial, sqrt, pi, exp, gamma
from scipy import integrate, special

def psi_all(nmax, x):
    """psi_n(x) = h_n(x) e^{-x^2/2}, n=0..nmax (JN h_n orthonormal for e^{-x^2})."""
    x = np.asarray(x, dtype=float)
    out = np.zeros((nmax+1,)+x.shape)
    out[0] = pi**-0.25*np.exp(-x**2/2)
    if nmax >= 1:
        out[1] = sqrt(2)*x*out[0]
    for n in range(1, nmax):
        out[n+1] = sqrt(2/(n+1))*x*out[n] - sqrt(n/(n+1))*out[n-1]
    return out

def hfun(n, x):  # h_n(x) (polynomial), 0 for n<0
    if n < 0: return 0.0
    return psi_all(n, x)[n]*np.exp(x**2/2)

def I(m, y):  # int_y^inf (t-y)^m e^{-t^2} dt
    return integrate.quad(lambda t: (t-y)**m*np.exp(-t*t), y, np.inf, epsabs=1e-14, epsrel=1e-13)[0]

def lemma_lhs(k, x, y):
    return sqrt(2**k)/factorial(k-1)*(x-y)**(k-1)*(1.0 if x-y >= 0 else 0.0)

def lemma_finite(k, x, y):
    return pi**-0.25*sum(hfun(n,x)*sqrt(2**(k-n))/(sqrt(factorial(n))*factorial(k-1-n))*I(k-1-n,y) for n in range(k))

def lemma_series(k, x, y, N):
    # sum_{n=k}^{N} sqrt((n-k)!/n!) h_{n-k}(y) h_n(x) e^{-y^2}
    #  = e^{(x^2-y^2)/2} sum psi_{n-k}(y) psi_n(x) sqrt((n-k)!/n!)
    px = psi_all(N, x); py = psi_all(N, y)
    s = 0.0
    lr = 0.0
    tot = 0.0
    for n in range(k, N+1):
        coef = exp(0.5*(special.gammaln(n-k+1)-special.gammaln(n+1)))
        tot += coef*py[n-k]*px[n]
    return np.exp((x*x-y*y)/2)*tot

def phi_printed(r, xi, s, eta):
    if r <= s: return 0.0
    k = r - s
    t1 = (xi-eta)**(k-1)*sqrt(2**k)/factorial(k-1)*exp((eta**2-xi**2)/2)*(1.0 if xi-eta >= 0 else 0.0)
    t2 = 0.0
    for j in range(-r, -(s+1)+1):
        t2 += hfun(r+j, xi)*sqrt(2.0**(-s-j))/sqrt(factorial(r+j)*factorial(-s-j-1))*I(-s-j-1, eta)
    return t1 - 0.5*exp((eta**2-xi**2)/2)/pi**0.25*t2

def phi_corrected(r, xi, s, eta):
    if r <= s: return 0.0
    k = r - s
    t1 = (xi-eta)**(k-1)*sqrt(2**k)/factorial(k-1)*exp((eta**2-xi**2)/2)*(1.0 if xi-eta >= 0 else 0.0)
    t2 = 0.0
    for j in range(-r, -(s+1)+1):
        t2 += hfun(r+j, xi)*sqrt(2.0**(-s-j))/(sqrt(factorial(r+j))*factorial(-s-j-1))*I(-s-j-1, eta)
    return t1 - exp((eta**2-xi**2)/2)/pi**0.25*t2

def finite_part(r, xi, s, eta):
    # sum_{j=-inf}^{-1} sqrt((s+j)!/(r+j)!) h_{r+j}(xi) h_{s+j}(eta) e^{-(xi^2+eta^2)/2}
    tot = 0.0
    for j in range(-max(r,s)-1, 0):
        if r+j < 0 or s+j < 0: continue
        tot += sqrt(factorial(s+j)/factorial(r+j))*hfun(r+j,xi)*hfun(s+j,eta)
    return tot*exp(-(xi**2+eta**2)/2)

def K_printed(r, xi, s, eta):
    return -phi_printed(r, xi, s, eta) + finite_part(r, xi, s, eta)

def K_corrected(r, xi, s, eta):
    return -phi_corrected(r, xi, s, eta) + finite_part(r, xi, s, eta)

def K_series(r, xi, s, eta, N=4000):
    # (5.6) for s>=r, (5.7) for s<r
    if s >= r:
        return finite_part(r, xi, s, eta)
    px = psi_all(N+r, xi); py = psi_all(N+r, eta)
    tot = 0.0
    for j in range(0, N):
        coef = exp(0.5*(special.gammaln(s+j+1)-special.gammaln(r+j+1)))
        tot += coef*px[r+j]*py[s+j]
    return -tot
