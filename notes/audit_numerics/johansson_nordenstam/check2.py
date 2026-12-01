import sys; sys.path.insert(0, sys.argv[1])
from kern import *
print("== exact 2-level correlation, JN GUE (e^{-tr H^2}), levels r=1 (xi), s=2 (eta) ==")
def rho_exact(xi, eta):
    if eta >= xi:
        v = integrate.quad(lambda t: (eta-t)*np.exp(-eta**2-t**2), -np.inf, xi)[0]
    else:
        v = integrate.quad(lambda t: (t-eta)*np.exp(-t**2-eta**2), xi, np.inf)[0]
    return 2/pi*v
for (xi,eta) in [(0.3,0.8),(0.3,-0.5),(-1.0,0.2),(1.1,0.4),(0.0,1.5)]:
    K11 = finite_part(1,xi,1,xi); K22 = finite_part(2,eta,2,eta); K12 = finite_part(1,xi,2,eta)
    dp = K11*K22 - K12*K_printed(2,eta,1,xi)
    dc = K11*K22 - K12*K_corrected(2,eta,1,xi)
    print((xi,eta), "exact=%.6f  det(printed Def1.2)=%.6f  det(corrected)=%.6f" % (rho_exact(xi,eta), dp, dc))
