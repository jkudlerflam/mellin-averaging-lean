# Numerical illustration for notes/tridiag_plateau/PROOF.md, section 3.2.
# Discretized stochastic Airy operator H0 + v N on [0, X] (Dirichlet), N = white noise of
# strength sqrt(2) smoothed over three sites.  Form factor z(v) = Tr e^{-t(H0+vN)} Tr e^{-conj(t)(H0+vN)},
# t = s + i sigma.  We compute the Taylor coefficients of z in v (Cauchy/FFT on |v| = r) and the
# smallest degree d* from which the Taylor polynomial at v = 1 is within 1e-3 of z(1), and
# compare with W = sigma^2 Var(X_1 - X_2)/2 (X_j = <psi_j, N psi_j>), and with the growth of
# sup_{|v|=r} |z(v)| against the bound of Theorem 1.
import numpy as np
h, X, s, r, M = 0.1, 10.0, 0.4, 1.25, 1024
n = int(X / h)
x = (np.arange(n) + 1) * h
H0 = np.diag(2 / h**2 + x) - np.diag(np.ones(n - 1) / h**2, 1) - np.diag(np.ones(n - 1) / h**2, -1)
sigmas = [0.0, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0]
th = 2 * np.pi * np.arange(M) / M
vs = r * np.exp(1j * th)
rows = {sg: [] for sg in sigmas}
for seed in range(6):
    rng = np.random.default_rng(seed)
    g = rng.standard_normal(n + 2)
    xi = (g[:-2] + g[1:-1] + g[2:]) / np.sqrt(3) * np.sqrt(2 / h)
    N = np.diag(xi)
    E1, P1 = np.linalg.eigh(H0 + N)
    Xj = np.einsum('ij,i,ij->j', P1, xi, P1)
    spread = np.max(Xj[:6]) - np.min(Xj[:6])
    ev = np.array([np.linalg.eigvals(H0 + v * N) for v in vs])        # eigenvalues on the circle
    for sg in sigmas:
        t = s + 1j * sg
        vals = np.exp(-t * ev).sum(axis=1) * np.exp(-np.conj(t) * ev).sum(axis=1)
        c = np.fft.fft(vals) / M / r ** np.arange(M)
        f1 = abs(np.exp(-t * E1).sum()) ** 2
        err = np.abs(np.cumsum(c) - f1)
        bad = np.nonzero(err[:400] > 1e-3)[0]
        dstar = (bad[-1] + 1) if len(bad) else 0
        # Theorem 1 on the circle (sampled)
        dom = 0.0
        for v in vs[::32]:
            b = 1.0
            for tt in (t, np.conj(t)):
                lam = (tt * v).real / s
                b *= np.exp(-s * np.linalg.eigvalsh(H0 + lam * N)).sum()
            dom = max(dom, b)
        rows[sg].append((f1, dstar, np.log(np.abs(vals).max()), np.log(dom), spread))
print(f"s={s} r={r}  (means over 6 noise samples)")
print(" sigma   F(1)   d*   log sup|z|   log Thm1   sigma^2   r*sigma*spread")
for sg in sigmas:
    a = np.array(rows[sg]).mean(axis=0)
    print(f"{sg:6.1f} {a[0]:6.3f} {a[1]:5.0f} {a[2]:10.1f} {a[3]:10.1f} {sg**2:8.1f} {r*sg*a[4]:10.1f}")
