"""Monte Carlo: E Tr exp(-t H) for the edge-truncated models at rank L.

D : Dumitriu-Edelman (GUE law): diag N(0,1), offdiag chi_{2j}/sqrt2 (paper's site order)
W : white diagonal N(0,2), offdiag sqrt(j)
P : paper's Gaussian model, diag a_j with cov 2 (jk)^{-1/6} sinc_Omega(y_j - y_k), offdiag sqrt(j)
SAO value: exp(t^3/12)/(2 sqrt(pi) t^{3/2}).
"""
import sys
import numpy as np
from scipy.linalg import eigvalsh_tridiagonal

rng = np.random.default_rng(12345)

def trace(L, N, diag_noise, off):
    d = L ** (1 / 6) * (2 * np.sqrt(L) - diag_noise)
    e = -L ** (1 / 6) * off
    return d, e

def run(L, t, D, M, Oms):
    N = int(D * L ** (1 / 3))
    j = np.arange(L - N + 1, L + 1, dtype=float)
    sq = np.sqrt(j[:-1])
    out = {}
    def est(sampler):
        vals = np.empty(M)
        for s in range(M):
            dn, off = sampler()
            d, e = trace(L, N, dn, off)
            ev = eigvalsh_tridiagonal(d, e)
            vals[s] = np.exp(-t * ev).sum()
        return vals.mean(), vals.std() / np.sqrt(M)
    out['D'] = est(lambda: (rng.standard_normal(N), np.sqrt(rng.chisquare(2 * j[:-1]) / 2)))
    out['W'] = est(lambda: (np.sqrt(2) * rng.standard_normal(N), sq))
    y = 1.5 * j ** (2 / 3)
    dy = y[:, None] - y[None, :]
    for Om in Oms:
        with np.errstate(divide='ignore', invalid='ignore'):
            sinc = np.where(dy == 0, Om / np.pi, np.sin(Om * dy) / (np.pi * dy))
        CP = 2 * np.outer(j ** (-1 / 6), j ** (-1 / 6)) * sinc
        w, V = np.linalg.eigh(CP)
        R = V * np.sqrt(np.clip(w, 0, None))
        out[f'P{Om}'] = est(lambda: (R @ rng.standard_normal(N), sq))
    return out

if __name__ == "__main__":
    L = int(float(sys.argv[1])); t = float(sys.argv[2]); D = float(sys.argv[3]); M = int(sys.argv[4])
    Oms = [int(x) for x in sys.argv[5:]] or [2, 4, 8]
    res = run(L, t, D, M, Oms)
    sao = np.exp(t ** 3 / 12) / (2 * np.sqrt(np.pi) * t ** 1.5)
    print(f"L={L:.1e} t={t} M={M}  SAO={sao:.5f}")
    for k, (m, se) in res.items():
        print(f"  {k:5s} {m:.5f} +- {se:.5f}   diff from SAO {m - sao:+.5f}")
