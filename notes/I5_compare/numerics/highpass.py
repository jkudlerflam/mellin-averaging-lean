"""Free high-pass pairing S(Omega) for the paper's lattice edge operator.

S = (1/2) sum_{jk} CZ_{jk} d_j d_k F(0),   F(x) = Tr exp(-t (H0 - L^{1/6} diag x)),
CZ = CW - CP,  CW = 2 I (white, the GUE/DE effective strength),
CP_{jk} = 2 (jk)^{-1/6} sinc_Omega(y_j - y_k)   (paper's model with an ideal sinc kernel).

By Feynman-Kac positivity, E_W F - E_P F >= S (rigorous lower bound), and to leading
order in the noise E_W F - E_P F ~ S.  Continuum prediction (small t, bulk heat kernel):
S ~ t^{-1/2} / (pi^{3/2} Omega).
"""
import sys
import numpy as np
from scipy.linalg import eigh_tridiagonal

def build(L, N):
    # paper indexing: sites j = L-N+1 .. L ; H0 = L^{1/6}(2 sqrt L - J0), J0 offdiag sqrt(j)
    j = np.arange(L - N + 1, L + 1, dtype=float)
    diag = np.full(N, L ** (1 / 6) * 2 * np.sqrt(L))
    off = -L ** (1 / 6) * np.sqrt(j[:-1])          # entry (j, j+1) = sqrt(j)
    E, Psi = eigh_tridiagonal(diag, off)
    return j, E, Psi

def Kmatrix(t, E, Psi, nq=120):
    # K = int_0^1 A(s) o A(1-s) ds, A(s) = exp(-s t H); symmetric in s -> 2 int_0^{1/2}
    # substitute s = exp(-v), v in [log 2, vmax]; ds = s dv
    vmax = np.log(1e9)
    xg, wg = np.polynomial.legendre.leggauss(nq)
    a, b = np.log(2.0), vmax
    v = 0.5 * (b - a) * xg + 0.5 * (b + a)
    w = 0.5 * (b - a) * wg
    N = len(E)
    K = np.zeros((N, N))
    for vi, wi in zip(v, w):
        s = np.exp(-vi)
        A1 = (Psi * np.exp(-s * t * E)) @ Psi.T
        A2 = (Psi * np.exp(-(1 - s) * t * E)) @ Psi.T
        K += 2 * wi * s * A1 * A2
    return K

def main():
    L = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 6
    t = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0
    D = float(sys.argv[3]) if len(sys.argv) > 3 else 40.0   # depth kept, in x units
    N = int(D * L ** (1 / 3))
    j, E, Psi = build(L, N)
    F0 = np.exp(-t * E).sum()
    print(f"L={L:.1e} N={N} t={t} lowest E={E[:3]}  F(0)={F0:.6f}  airy~{1/(2*np.sqrt(np.pi)*t**1.5)*np.exp(t**3/12):.6f}(SAO)")
    K = Kmatrix(t, E, Psi)
    y = 1.5 * j ** (2 / 3)
    pref = t * t * L ** (1 / 3)
    diagK = np.diag(K).sum()
    for Om in [1, 2, 4, 8, 16, 32]:
        dy = y[:, None] - y[None, :]
        with np.errstate(divide='ignore', invalid='ignore'):
            sinc = np.where(dy == 0, Om / np.pi, np.sin(Om * dy) / (np.pi * dy))
        CP = 2 * np.outer(j ** (-1 / 6), j ** (-1 / 6)) * sinc
        S = 0.5 * pref * (2 * diagK - (CP * K).sum())
        pred = t ** (-0.5) / (np.pi ** 1.5 * Om)
        print(f"Omega={Om:3d}  S={S:.6e}  S*Omega={S*Om:.5f}  continuum pred*Omega={pred*Om:.5f}  S/F0={S/F0:.3e}")

if __name__ == "__main__":
    main()
