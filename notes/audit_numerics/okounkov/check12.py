from mpmath import mp, mpf, exp, sqrt, pi, quad, inf, erf, factorial, cbrt
mp.dps = 30
def lapE(t): return exp(t**3/12)/(2*sqrt(pi*t))
def lapP(t,a,b): return exp(-(t*(a+b)/2) - (a-b)**2/(4*t))
# Okounkov E via (1.3)
def E1(x): return 1/(2*sqrt(pi))*exp(x**3/12)/sqrt(x)*quad(lambda s: exp(-s*x), [0,inf])
def E2(x1,x2):
    pref = 1/(4*pi)*exp((x1**3+x2**3)/12)/sqrt(x1*x2)
    I = quad(lambda s1,s2: exp(-(s1-s2)**2/(4*x1)-(s2-s1)**2/(4*x2)-(s1+s2)*x1/2-(s2+s1)*x2/2),[0,inf],[0,inf])
    return pref*I
def E2erf(x1,x2):
    s=x1+x2
    return 1/(2*sqrt(pi))*exp(s**3/12)/s**1.5*(1-erf(sqrt(x1*x2*s)/2))
def G1(x): return E1(x)
def G2(x1,x2): return E1(x1+x2)-E2(x1,x2)
# F from (2.13) and n=1
def F1(x): return exp(x**3/24)/x**2
def F2(x1,x2):
    z = x1*x2*(x1+x2)/2
    return exp((x1**3+x2**3)/24)/(x1+x2)*sum(factorial(k)/factorial(2*k+1)*z**k for k in range(60))
c = cbrt(2)
for x in [mpf('0.5'), mpf('1.3')]:
    print('n=1', F1(x), (2*pi)**0.5/sqrt(x)*G1(x/c))
for (x1,x2) in [(mpf('0.6'),mpf('1.1')),(mpf('1.5'),mpf('0.4'))]:
    print('E2 orthant vs erf', E2(x1,x2), E2erf(x1,x2))
    print('n=2', F2(x1,x2), (2*pi)/sqrt(x1*x2)*G2(x1/c,x2/c))
# normalization: topGravAmp for n=1 g: u^{1-2g} <tau_{3g-2}> 2^{3g-2} beta^{3g-3/2}/sqrt(pi); compare with (2pi)^{-1/2} sqrt(x) F_g(x) at x=2 beta u^{-2/3}
beta=mpf('0.8'); u=mpf('3.0')
x=2*beta*u**(-mpf(2)/3)
for g in range(0,4):
    Fg = x**(3*g-2)/(24**g*factorial(g))
    lhs = (2*pi)**(-0.5)*sqrt(x)*Fg
    if g==0: rhs = u/(4*sqrt(pi)*beta**1.5)
    else: rhs = u**(1-2*g)*(1/(24**g*factorial(g)))*2**(3*g-2)*beta**(3*g-2+0.5)/sqrt(pi)
    print('norm n=1 g',g,lhs,rhs)
# cylinder normalization
b1,b2=mpf('0.8'),mpf('1.7'); x1,x2=2*b1*u**(-mpf(2)/3),2*b2*u**(-mpf(2)/3)
print('cyl', (2*pi)**(-1)*sqrt(x1*x2)/(x1+x2), sqrt(b1*b2)/(2*pi*(b1+b2)))
# full moment n=2: airyMoment = G(t1)G(t2)+G(t1,t2) vs integrals E(t1)E(t2)-E(t1,t2)+E(t1+t2)
t1,t2=mpf('0.7'),mpf('1.1')
print('lapE vs E1', lapE(t1)/t1, E1(t1))
