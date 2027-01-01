#!/usr/bin/env python3
# Companion to WILSON_LANGEVIN_TIME.md (exact symbolic arithmetic, no floats before the last block).
# One-loop slow-mode Langevin equation for SU(2) YM in d=4, abelian background B (T3),
# charged fluctuation a; Zwanziger drift gauge force (1/al) D(D.a).
#   (1+z1 l) dB/dt = (1+s l) DF + noise 2g^2 (1+nu l),  l = g^2 log/(8 pi^2)
# Control: s+z1-nu must be -22/3 (beta function) for every al.
import sympy as sp, itertools
al=sp.symbols('alpha',positive=True); e=sp.symbols('e')
d=4
p=sp.Matrix(sp.symbols('p0:4',real=True)); 
I=sp.eye(4)
def ang(expr):
    """average over S^3 of polynomial in p at |p|=1"""
    P=sp.Poly(sp.expand(expr),*p); tot=0
    for mon,c in P.terms():
        if any(m%2 for m in mon): continue
        n=sum(mon)
        num=1
        for m in mon: num*=sp.factorial2(m-1) if m>0 else 1
        den=1
        for j in range(n//2): den*=(d+2*j)
        tot+=c*sp.Rational(num,1)/den
    return sp.simplify(tot)
R=sp.symbols('R',positive=True)  # R = 1/p^2, tracked symbolically
p2=sum(x*x for x in p)
def onshell(M): return M
def Msym(k):    # M(k)=k^2 P_T + k^2/al P_L
    k2=(k.T*k)[0]; return k2*I-(1-1/al)*k*k.T
def Ninv(k):    # N0/g^2
    k2=(k.T*k)[0]; return I/k2-(1-al)*k*k.T/k2**2
# --- vertices for a uniform B: force operator W_mu (Hermitian) : Q_mu = a^* W_mu a
def W0(k,mu):
    em=I[:,mu]
    return 2*k[mu]*I-(1+1/al)*(em*k.T+k*em.T)
unit={}
def at_unit(expr):  # homogeneous expr: evaluate with p^2=1 in denominators
    return expr
# z1 : solve M dN + dN M = E.d_p N0 , E=e_0
mu=0
N0=Ninv(p); dN0=N0.diff(p[mu])
PL=p*p.T/p2; PT=I-PL
def solveL(X): # inverse of M. + .M using projectors
    mT,mL=p2,p2/al
    return PT*X*PT/(2*mT)+PL*X*PL/(2*mL)+(PT*X*PL+PL*X*PT)/(mT+mL)
dN=solveL(dN0)
f=(W0(p,mu)*dN).trace()
def red(expr,deg):
    # expr homogeneous of degree deg in p: multiply so denominators are powers of p2 -> set p2=1
    expr=sp.together(expr); n,dn=sp.fraction(expr)
    # dn should be c*p2^k
    c=sp.simplify(dn.subs(dict(zip(p,[1,0,0,0]))))
    k=sp.Poly(sp.expand(dn),*p).total_degree()
    assert sp.expand(dn-c*p2**(k//2))==0
    return ang(n)/c
z1=-red(f,-4)       # Q = -z1 l E   (int d4p/(2pi)^4 p^-4 = log/(8pi^2))
z1=sp.simplify(z1)
# nu : 2g^2 nu l = int dt <Q Q>
X=N0*W0(p,mu)*N0    # equal-time; two-time: int dt tr(W e^{-Mt} N W N e^{-Mt}) both signs => 2*tr(W solveL(N W N))
nu=sp.simplify(red((W0(p,mu)*solveL(X)).trace()*2,-4)/2)
print('z1=',sp.factor(z1),' nu=',sp.factor(nu))
# s : static response at momentum q=e*(0,1,0,0) direction, B along mu=0
q=sp.Matrix([0,1,0,0])*e
pp=p+q/2; pm=p-q/2     # out pp, in pm
em=I[:,0]
# D_m -> i(k-B).  -D^2 -> first order: -(pp+pm).B ; D_mD_n first order: -(k k^T) -> +(B k_in^T + k_out B^T) with sign
# operator S2 = -D^2 delta + D_m D_n + (-1)*[D_m,D_n]*2 pieces : derive from |D_m a_n - D_n a_m|^2/2 + F a a
# a*_n(pp)[ ... ]a_m(pm)
def V_S():   # dS2/dB_0 matrix element
    # from |D x a|^2/2 : (P_m a_n - P_n a_m), P=k-B ; S=sum_{m<n}|..|^2 = a^*[P.P d_mn - P_n P_m(order: a_m^* P_n P_m a_n)]
    A=sp.zeros(4,4)
    for m in range(4):
        for n in range(4):
            t=0
            if m==n: t+=-(pp+pm)[0]
            # - a_m^* P_n(out) P_m(in) a_n : first order in B:  +(em_n * pm_m + pp_n * em_m)
            t+= em[n]*pm[m]+pp[n]*em[m]
            A[m,n]=t
    return A
# F a a term: S contains (1/2)F^3_{mn} (a x a)^3 ; coefficient fixed by background gauge invariance:
# total operator must be  P.P d_mn - P_m P_n + 2*c [P_m,P_n]-type, i.e. replace P_nP_m by  2 P_nP_m - P_mP_n
def V_S_full():
    A=sp.zeros(4,4)
    for m in range(4):
        for n in range(4):
            t=0
            if m==n: t+=-(pp+pm)[0]
            nm= em[n]*pm[m]+pp[n]*em[m]     # -(first order of P_n P_m)
            mn= em[m]*pm[n]+pp[m]*em[n]     # -(first order of P_m P_n)
            t+= 2*nm-mn
            A[m,n]=t
    return A
VS=V_S_full()
VG=sp.zeros(4,4)       # (1/al) P_m P_n first order
for m in range(4):
    for n in range(4):
        VG[m,n]=-(em[m]*pm[n]+pp[m]*em[n])/al
VM=VS+VG
# N = M^-1 -> first order  dN(pm? ) = -N0(pp) VM N0(pm)  : <a(pp) a^*(pm)>
dNq=-(Ninv(pp)*VM*Ninv(pm))
# force: Q_0(-q) = - tr( VS(reverse) dN ) - (1/al)( a_0^* P.a + c.c.)
VSr=VS.subs(e,-e)    # element <pm|..|pp>
G=sp.zeros(4,4)      # a^*(pm)_m [..] a(pp)_n : a_0^*(P.a)+(P.a)^* a_0
for m in range(4):
    for n in range(4):
        G[m,n]=(em[m]*pp[n]+pm[m]*em[n])/al
Qop=-VSr-G
expr=(Qop*dNq).trace()
print('q=0 check of Q op:',sp.simplify(Qop.subs(e,0)-W0(p,0))==sp.zeros(4,4))
# expand to e^2
def taylor2(expr):
    g=expr; 
    return sp.diff(g,e,2).subs(e,0)/2
# do it via series of matrices for speed
def ser(M):
    return [M.subs(e,0), M.diff(e).subs(e,0), (M.diff(e,2)/2).subs(e,0)]
A=ser(Qop);B1=ser(Ninv(pp));C=ser(VM);D1=ser(Ninv(pm))
tot=0
for i,j,k,l in itertools.product(range(3),repeat=4):
    if i+j+k+l==2: tot+= -(A[i]*B1[j]*C[k]*D1[l]).trace()
val=red(tot,-4)
# DF for transverse B at momentum q: -q^2 B ; Q = s l * (-q^2 B)
s=sp.simplify(-val)
print('s=',sp.factor(s))
print('control s+z1-nu =',sp.simplify(s+z1-nu),' (need -22/3)')
print('rate exponent s-z1 =',sp.simplify(s-z1))

assert sp.simplify(s+z1-nu+sp.Rational(22,3))==0      # beta function, every gauge parameter
assert sp.simplify(s-z1+sp.Rational(13,3))==0          # Baulieu-Zwanziger (6.43) at N=2
# One factor-two step: l = log2/(2 pi^2 b), b=4/g^2.  lambda_{j+1}/lambda_j = 4(1-(22/3)l+(13/3)l) = 4-c1/b
c_star=4*sp.Rational(22,3)*sp.log(2)/(2*sp.pi**2)
c_inf =4*(sp.Rational(22,3)-sp.Rational(13,3))*sp.log(2)/(2*sp.pi**2)
assert sp.simplify(c_star-44*sp.log(2)/(3*sp.pi**2))==0
assert sp.simplify(c_inf/c_star-sp.Rational(9,22))==0
print('c1* =',sp.N(c_star,9),'  c1_inf = 6 log2/pi^2 =',sp.N(c_inf,9),'  ratio 9/22')
import math
cs,ci=float(c_star),float(c_inf); bt=cs/4
def loss(b,c1,stop=20.0):
    L=0.0
    while b-bt>=stop: L+=math.log((1-c1/(4*b))*b/(b-bt)); b-=bt
    return L,b
for c1 in (0.0,ci,cs):
    (A,x),(C,y)=loss(1e4,c1),loss(2e5,c1)
    pw=(C-A)/(math.log(2e5/y)-math.log(1e4/x)); print('c1=%.6f  power of b lost in lambda/b: %.5f'%(c1,pw))
    assert abs(pw-(1-c1/cs))<1e-3
print('ALL PASS')
