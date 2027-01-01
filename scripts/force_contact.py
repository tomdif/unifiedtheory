#!/usr/bin/env python3
"""Tests for FORCE_CONTACT.md. Run from a checkout with assertions enabled."""
import os
for k in ('OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[k]='1'
import math
import json
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy import linalg as la
from scipy.special import roots_legendre
from scipy.optimize import brentq
import mpmath as mp
from winding_selector import endpoint,square_target,full_square,lab_edge
from shape_plane_maxwell import eig
from shape_oscillator_exchange import weight_grid,twisted
from shape_clock_connection import rotation
BASE=Path(__file__).resolve().parents[1]
G=.83
RHO=10/13
I=np.eye(2)
# active outer band, active middle band, reference band, cells per pair, base winding
BANDS=[((720,723),(725,728),(10,100),1,0),((835,839),(841,845),(720,754),7,1)]

def data_for(family):
    a,b,t,d,m=BANDS[family]
    return [np.array(v)/1000 for v in (a,b,t)]+[d,m]

def static_exact(a,b,t):
    # Autocorrelation of 1 / [(1-Pz)^3 (1-Qz)^3]. Solve normalized
    # Yule-Walker equations using fractions. No floating point in this check.
    P,Q=F(a*b,10**6),F(a*t,10**6)
    h=[F(1)]
    for r in [P]*3+[Q]*3:
        h=[x-r*y for x,y in zip(h+[0],[0]+h)]
    mat=[]
    for i in range(1,7):
        row=[F(0) for _ in range(7)]
        for k,v in enumerate(h):
            row[abs(i-k)]+=v
        mat.append(row[1:]+[-row[0]])
    for i in range(6):
        assert mat[i][i]
        mat[i]=[x/mat[i][i] for x in mat[i]]
        for j in range(6):
            if j!=i:
                mult=mat[j][i]
                mat[j]=[a-mult*b for a,b in zip(mat[j],mat[i])]
    res=mat[1][-1]
    # Independent quadrature of the fixed-radius angular density.
    x=np.arange(4096)*(2*np.pi/4096)
    D=lambda r: 1-2*float(r)*np.cos(x)+float(r)**2
    w=(D(P)*D(Q))**-3
    assert abs(np.cos(2*x)@w/w.sum()-float(res))<2.e-14
    return res

def brackets(family):
    a,b,t,d,_=BANDS[family]
    low=static_exact(a[1],b[1],t[0])
    high=static_exact(a[0],b[0],t[1])
    assert 0<low**d<F(10,13)<high**d<1
    return dict(upper_at_start=float(low),lower_at_end=float(high),
                exact_upper=str(low),exact_lower=str(high),power=d,target=RHO**(1/d))

def kinetic(interval,n,q):
    x,w=roots_legendre(q)
    x,w=(x+1)/2,w/2
    a,b=2*np.arctanh(interval)
    r=np.tanh((a+(b-a)*x)/2)
    basis=np.cos(np.pi*np.outer(x,np.arange(n)))*math.sqrt(2)
    basis[:,0]=1.
    products=np.einsum('ia,ib,i->abi',basis,basis,w).reshape(n*n,q)
    H=np.diag((np.pi*np.arange(n)/(b-a))**2)
    H+=(products@(-3*np.log1p(-r*r))).reshape(n,n)
    return r,products,H

class Heat:
    def __init__(self,family,n,angles,quad):
        a,b,t,d,m=data_for(family)
        self.args=(n,angles,quad)
        self.d=d
        self.bounds=t
        r,u,A=kinetic(a,n,quad)
        h,v,B=kinetic(b,n,quad)
        I=np.eye(n)
        H=np.kron(A,np.kron(I,I))+np.kron(I,np.kron(B,I))+np.kron(I,np.kron(I,A))
        self.terms=[]
        self.r=r
        self.u=u
        self.I=np.eye(n*n)
        p=np.outer(r,h)
        for i in range(angles//2+1):
            cos=math.cos(2*math.pi*i/angles)
            f=1.5*np.log(1-2*p*cos+p*p)
            pair=(u@f@v.T).reshape((n,)*4).transpose(0,2,1,3)
            # A-B and B-C act on the SAME B.
            ab=pair.reshape(n*n,n*n)
            bc=pair.transpose(1,0,3,2).reshape(n*n,n*n)
            self.terms.append((cos,H+np.kron(ab,I)+np.kron(I,bc)))
    def calc(self,t):
        n,angles,q=self.args
        y=[]
        p=t*self.r
        for cos,H0 in self.terms:
            T=(self.u@(1.5*np.log(1-2*p*cos+p*p))).reshape(n,n)
            H=H0+np.kron(T,self.I)+np.kron(self.I,T)
            # Drop additive constants depending on t only.
            ev=la.eigvalsh((H+H.T)/2)
            y.append(float(np.exp(-ev).sum()))
        y=np.array(y+y[-2:0:-1])
        spec=np.fft.rfft(y).real
        spec=spec[0:26:2]/spec[0]
        assert len(spec)==13 and np.all(np.diff(spec)<0) and spec[-1]>0
        return dict(modes=n,angles=angles,quad=q,t=t,rho=spec[1],
                    coeff=spec.tolist(),effective=spec[1]**self.d)
    def tune(self):
        goal=RHO**(1/self.d)
        # Bracketed secant on the two endpoints is only a numerical estimate.
        l,h=self.bounds
        f=lambda t:self.calc(t)['rho']-goal
        a,b=f(l),f(h)
        assert a<0<b
        for _ in range(6):
            if abs(b)<1.e-10: break
            l,h=h,h-b*(h-l)/(b-a)
            assert self.bounds[0]<h<self.bounds[1]
            a,b=b,f(h)
        out=self.calc(h)
        assert abs(out['effective']-RHO)<2.e-8
        return out

def scalar(family):
    fits=[Heat(family,n,angles,q).tune() for n,angles,q in
          [(2,128,20),(3,160,24),(4,192,28)]]
    t=fits[-1]['t']
    check=Heat(family,5,256,32).calc(t)
    assert abs(check['effective']-RHO)<2.e-7
    return dict(bracket=brackets(family),fits=fits,check=check)

def square(family,coeff):
    d=BANDS[family][3]
    target=square_target(1/G**2,24)
    rows=[]
    for N in (3,5,7,9):
        L=40*d*N
        x=2*G**2*RHO**(8*N)
        r=1-G*math.sqrt(x)
        mu=eig(r,np.arange(7))
        err=None
        if N<=5:
            pts=max(1024,2**math.ceil(math.log2(55/(-math.log(r)))))
            Z=weight_grid(L,-math.log(r),pts)
            actual=np.fft.rfft(Z).real
            actual=actual[:7]/actual[0]
            err=max(abs(actual-mu))
            assert err<1.e-10
            mu=actual
        row=[full_square(d*N,x,k,mu,coeff) for k in (4,6)]
        rows.append(dict(N=N,length=L,x=x,small=row[0],large=row[1],mode_error=err,
                         unit=-math.log(mu[1])/x,difference=abs(row[0]['gap']-row[1]['gap'])))
    assert abs(rows[-1]['large']['gap']-target['gap'])<.001
    return dict(target=target,rows=rows)

def sqroot(S):
    return (S+I)/math.sqrt(np.trace(S)+2)

def recover(S):
    C=la.solve(S+I,S-I)
    return -C[0,0]-1j*C[1,0]

def force_parts(z):
    C=np.array([[-z.real,-z.imag],[-z.imag,z.real]])
    U=la.inv(I-C)
    tangents=[2*U@W@U for W in [np.diag([-1.,1.]),np.array([[0.,-1.],[-1.,0.]])]]
    return (I+C)@U,tangents

def from_logdet(u,v):
    # From -3/2 log det(A+B), rows at v, columns at u. No complex kernel used.
    A,X=force_parts(u)
    B,Y=force_parts(v)
    T=la.inv(A+B)
    C=np.array([[np.trace(T@y@T@x) for x in X] for y in Y])
    return C*(1-abs(u)**2)*(1-abs(v)**2)/2

def fft_response():
    rng=np.random.default_rng(617)
    err=fft_err=0.
    cases=[(0j,.76+.04j),(.5+0j,.9j)]
    for family in (0,1):
        a,b,t,d,m=data_for(family)
        for pair in [(a,b),(a,t),(t,t)]:
            for _ in range(8):
                cases.append(tuple(rng.uniform(*r)*np.exp(2j*np.pi*rng.random()) for r in pair))
    cases.extend([(.89+.02j,.86j),(.85j,.92+0j)])
    pts=192
    labels=[]
    for u,v in cases:
        sample=[]
        scale=(1-abs(u)**2)*(1-abs(v)**2)
        for k in range(pts):
            z=u*np.exp(2j*np.pi*k/pts)
            mat=from_logdet(z,v)
            obs=mat[0,0]+1j*mat[1,0]
            expected=scale/(1-z*v.conjugate())**2
            err=max(err,la.norm(mat-rotation(expected)))
            sample.append(obs)
        ff=np.fft.fft(sample)/pts
        n=np.arange(24)
        pred=scale*(n+1)*(u*v.conjugate())**n
        fft_err=max(fft_err,max(abs(ff[:len(n)]-pred)))
        m=abs(ff).argmax()
        assert m==abs(pred).argmax()
        labels.append(int(m))
    assert max(err,fft_err)<1.e-12
    return dict(pairs=len(cases),angles=pts,hessian_error=err,fft_error=fft_err,
                winners=labels)

def response(z,s=None):
    p=abs(z)
    ks=np.arange(128)
    a=(ks+1)*p**ks
    n=int(a.argmax())
    char=(z/p)**ks if p else np.ones_like(a,dtype=complex)
    if s is None: return n,char[n]
    # Scaled amplitudes avoid overflow. This is a contraction, including
    # at a tie. Do not normalize away the drop in visibility.
    a=a/a[n]
    A=a**s
    B=A*a
    T=np.dot(A*B,char)/(la.norm(A)*la.norm(B))
    assert abs(T)<1+2.e-13
    return n,T

def distance(S,T):
    return math.acosh(max(1.,.5*np.trace(la.solve(S,T))))

def recognize(nodes):
    L=len(nodes)
    hits=[i for i in range(L) if distance(nodes[i],nodes[(i+4)%L])<.002]
    if len(hits)*5!=L or not all((i+5)%L in hits for i in hits):
        raise ValueError('unresolved pattern')
    means=[]
    for i in hits:
        V=nodes[(i+4)%L]+nodes[(i+5)%L]
        means.append(V/math.sqrt(la.det(V)))
    if not all(la.norm(m-means[0])<1e-11 for m in means):
        raise ValueError('inconsistent centers')
    return hits,means[0]

def build(family,n,rng):
    a,b,interval,d,m=data_for(family)
    t=rng.uniform(*interval)
    lam=rng.uniform(-math.pi,math.pi,2*n)
    nodes=[]
    for j,v in enumerate(lam):
        sign=(-1)**j
        x,y,z=[rng.uniform(*q) for q in (a,b,a)]
        for h in [t,x*np.exp(1j*v),y,z*np.exp(-1j*v),t]:
            nodes.append(endpoint(complex(sign*h))[0])
    return np.array(nodes),2*sum(lam)

def curve_random():
    # Arbitrary lab coordinates with either orientation, cyclic shifts
    # of the origin of the path, and both directions of traversal.
    rng=np.random.default_rng(58842)
    worst=center_error=spectral=finite=0.
    cases=rings=reverse=0
    for family in (0,1):
        for group in range(72):
            base,angle=build(family,1+group%3,rng)
            L=len(base)
            sign=(-1)**(group//2)
            rev=(-1)**group
            T=rotation(np.exp(1j*rng.uniform(-math.pi,math.pi)))@np.array(
                [[1.,rng.uniform(-.7,.7)],[0.,sign]])
            path=np.roll(T.T@base[::rev]@T,rng.integers(L),axis=0)
            hits,M=recognize(path)
            center_error=max(center_error,la.norm(M-T.T@T))
            H=sqroot(M)
            D=la.inv(H)
            whitened=D.T@path@D
            z=[recover(a) for a in whitened]
            steps=[a*b.conjugate() for a,b in zip(z,z[1:]+z[:1])]
            ideal=[response(a) for a in steps]
            actual=np.prod([w[1] for w in ideal])
            worst=max(worst,abs(actual-np.exp(1j*sign*rev*angle)))
            assert sorted(m for m,w in ideal)==[family]*(3*L//5)+[family+1]*(2*L//5)
            cases+=1
            reverse+=int(sign*rev<0)
            if group>=12: continue
            E=[sqroot(A)@H for A in whitened]
            alpha=1.6
            J=.5/math.cosh(alpha/L)
            for s in [None,12,100]:
                V=la.block_diag(*path)
                P=la.block_diag(*[la.inv(A) for A in path])
                h=np.eye(L,dtype=complex)
                for i,z0 in enumerate(steps):
                    j=(i+1)%L
                    w=response(z0,s)[1]
                    U=rotation(w)
                    X=E[j].T@U@E[i]
                    Y=la.inv(E[j])@U@la.inv(E[i]).T
                    for mat,block in [(V,X),(P,Y)]:
                        mat[2*j:2*j+2,2*i:2*i+2]=-J*block
                        mat[2*i:2*i+2,2*j:2*j+2]=-J*block.T
                    h[j,i]=-J*w
                    h[i,j]=-J*w.conjugate()
                root=la.cholesky(P,lower=True)
                lab=np.sqrt(la.eigvalsh(root.T@V@root))
                ref=la.eigvalsh(h) if s else np.sort(twisted(L,angle,alpha))
                difference=max(abs(lab-np.repeat(ref,2)))
                if s: finite=max(finite,difference)
                else: spectral=max(spectral,difference)
                rings+=1
    assert max(worst,center_error)<2.e-12 and max(finite,spectral)<1.e-10
    # Two failure controls. A collapsed five-site pattern is ambiguous.
    bad=np.array([I]*10)
    distinct,_=build(0,2,rng)
    distinct[5]=distinct[9]=endpoint(.12j)[0]
    rejected=[]
    for test in (bad,distinct):
        try: recognize(test)
        except ValueError as ex: rejected.append(str(ex))
    assert len(rejected)==2
    return dict(tests=cases,orientation_reversals=reverse,rings=rings,
                ideal_error=spectral,finite_error=finite,loop_error=worst,
                center_error=center_error,rejected=rejected)

def dark():
    # True odd-power crossing on the negative real axis. At k=3 the
    # exact numerator is 1-4*p^3+p^6.
    rows=[]
    for s in (1,2,4,8,16,32):
        k=2*s+1
        h=lambda p:float(response(complex(-p),s)[1].real)
        root=brentq(h,.5,.66,xtol=1.e-15,rtol=2.e-15)
        if s==1:
            assert abs(root-(2-math.sqrt(3))**(1/3))<1.e-13
        assert abs(h(root))<1.e-12
        rows.append(dict(s=s,k=k,root=root,value=h(root),tie=h(.5),
                         leading=.5+.75**k/(2*k)))
    # A spectral switch when changing one radius in the previous window.
    scale=.9177686227
    lam=math.pi/3
    changes=[]
    for A in [.72*scale,.86*scale]:
        vals=[response(a*np.exp(1j*lam)) for a in (A*.730,.730*.754)]
        changes.append(dict(radius=A,orders=[v[0] for v in vals],
                            angle_deg=math.degrees(np.angle(np.prod([v[1] for v in vals])))))
    assert abs(changes[1]['angle_deg']-changes[0]['angle_deg']-60)<1.e-9
    crossing=[]
    controls=[0.,0.]
    for A in np.linspace(.65,.72,141):
        # Repeat the prior physical exchange in two distinct controls.
        for j,t in enumerate([0.,.05]):
            nodes=[t+0j,A*np.exp(1j*lam),.730+0j,.754*np.exp(-1j*lam),t+0j]
            R=I
            for start,end in zip(nodes,nodes[1:]):
                R=lab_edge(start,end)[2]@R
            goal=rotation(np.exp(2j*lam)) if j==0 else I
            controls[j]=max(controls[j],la.norm(R-goal))
        z=A*.730*np.exp(1j*lam)
        _,_,B=finite_contact(1/(1-z)**2,1/(1+z)**2)
        pair=B*np.exp(1j*lam)
        crossing.append([float(A),math.degrees(np.angle(pair)),abs(pair)])
    z=.5*np.exp(1j*lam)
    _,_,B=finite_contact(1/(1-z)**2,1/(1+z)**2)
    assert abs(B*np.exp(1j*lam)-1j*math.sqrt(3)/2)<1.e-12
    assert max(controls)<1.e-12
    return dict(zeros=rows,original_interval=changes,sweep=crossing,threshold=.5/.73,
                old_pinned_error=controls[0],old_all_active_error=controls[1])

def real_amp(p,s):
    # High precision contraction on real products. Tail below the
    # smallest reported changes here. Scale out the winning term first.
    a=abs(p)
    v=[(n+1)*a**n for n in range(80)]
    z=max(v)
    v=[x/z for x in v]
    u=[x**s for x in v]
    w=[x*y for x,y in zip(v,u)]
    signs=[(-1)**n if p<0 else 1 for n in range(len(v))]
    return mp.fsum(x*y*t for x,y,t in zip(u,w,signs))/mp.sqrt(mp.fdot(u,u)*mp.fdot(w,w))

def drift(N,s,x,q):
    # One aligned static low-band ring, weakest inner channel.
    # The connector crosses pi and is included. J weights are unchanged.
    t=mp.mpf('.051584892986')
    a,b=mp.mpf('.720'),mp.mpf('.725')
    L=40*N
    g=mp.mpf('.83')
    alpha=-mp.log(1-g*mp.sqrt(x))
    J=1/(2*mp.cosh(alpha/L))
    A=real_amp(t*a,s)
    B=real_amp(a*b,s)
    W=real_amp(-t*t,s)
    assert min(A,B,W)>0
    R=mp.eye(2)
    for w in [A,B,B,A,W]:
        r=J*w
        R=mp.matrix([[1/r,-1/r],[r,0]])*R
    arg=(R[0,0]+R[1,1])/2
    # Leading determinant, not a simulated mobile Fock trace.
    val=mp.log(mp.cosh((L//5)*mp.acosh(arg)))/x
    frozen=mp.log(mp.cosh(alpha))/x
    beta=L*L*q**(2*s)/x
    delta=beta*(1-q)**2/5
    return dict(N=N,L=L,s=s,worst_loss=float(1-B),electric=float(val),
                frozen=float(frozen),excess=float(val-frozen),leading=float(delta),
                ratio=float((val-frozen)/delta),beta=float(beta))

def depth():
    out=[]
    for digits in (92,125):
        with mp.workdps(digits):
            q=1/(2*mp.mpf('.720')*mp.mpf('.725'))
            rows=[]
            for N in [3,6,9,12,18,24]:
                x=2*mp.mpf('.83')**2*(mp.mpf(10)/13)**(8*N)
                cutoff=lambda value: int(mp.ceil(mp.log(value)/(-2*mp.log(q))))
                for regime,s in [('short',cutoff(1/x)),('critical',cutoff((40*N)**2/x)),
                                 ('long',50*N)]:
                    r=drift(N,s,x,q)
                    r['rule']=regime
                    rows.append(r)
            out.append(rows)
    for r,h in zip(*out):
        assert abs(r['excess']/h['excess']-1)<1.e-8
        if r['N']>=9:
            assert abs(r['ratio']-1)<1.e-4
    return out[-1]

def finite_protocol():
    # Validate convolution interpretation from an actual sampled circulant.
    rng=np.random.default_rng(917)
    worst=0.
    K=96
    phi=np.arange(K)*2*math.pi/K
    for p in [.1,.5,.522,.65,.706,.744]:
        for angle in [0.,math.pi,*rng.uniform(-math.pi,math.pi,2)]:
            z=p*np.exp(1j*angle)
            T=1/(1-z*np.exp(1j*(phi[:,None]-phi[None,:])))**2/K
            T/=la.svdvals(T)[0]
            M=T.conj().T@T
            for s in (1,4,20):
                B=np.linalg.matrix_power(M,s)
                obs=np.trace(T@B)/np.sqrt(np.trace(B)*np.trace(B@M))
                want=response(z,s)[1]
                worst=max(worst,abs(obs-want))
    assert worst<1.e-8
    rows=[]
    for family in [0,1]:
        a,b,t,d,m=data_for(family)
        q=max([1/(2*a[0]*b[0]),1.5*a[1]*b[1],2*a[1]*t[1],2*t[1]**2] if not family else [
            2/(3*a[0]*b[0]),4*a[1]*b[1]/3,1/(2*t[0]*a[0]),1.5*t[1]*a[1],
            1/(2*t[0]**2),1.5*t[1]**2])
        rate=-np.log(q)
        rows.append(dict(q=q,one_face=4*math.log(1/RHO)/rate,whole=8*math.log(1/RHO)/rate))
    return dict(circulant=round(float(worst),14),measurements=72,rates=rows)

def plateau(x):
    # Smooth flat tails, with half-width .05 in the squared score test.
    if x<=-.05: return 0.
    if x>=.05: return 1.
    a,b=math.exp(-1/(1+20*x)),math.exp(-1/(1-20*x))
    return a/(a+b)

def finite_contact(first,opposite):
    u=np.sqrt(complex(first/opposite))
    z=(u-1)/(u+1)
    p=abs(z)
    assert p<1
    z0=z/p if p else 1.+0j
    now=1.
    val=0j
    n=0
    winner=None
    while now>0.:
        nxt=plateau((n+2)**2*p*p-(n+1)**2)
        assert nxt<=now
        val+=(now-nxt)*z0**n
        if now-nxt==1.: winner=n
        n+=1
        now=nxt
    return z,winner,val

def two_setting_checks():
    rng=np.random.default_rng(9792)
    stages=[]
    for family in [0,1]:
        a,b,t,d,m=data_for(family)
        worst=err=drift=loop_noise=0.
        hits=0
        for trial in range(96):
            angles=rng.uniform(-math.pi,math.pi,2)
            out=1.
            for i,h in enumerate(angles):
                sign=(-1)**i
                rad=t[trial%2]
                corners=[sign*complex(r) for r in [rad,rng.uniform(*a)*np.exp(1j*h),
                          rng.uniform(*b),rng.uniform(*a)*np.exp(-1j*h),rad,-rad]]
                for l,r in zip(corners,corners[1:]):
                    z=l*r.conjugate()
                    n,ideal=response(z)
                    meas=[]
                    for L in [l,-l]:
                        mat=from_logdet(L,r)
                        meas.append(mat[0,0]+1j*mat[1,0])
                    recovered,k,value=finite_contact(*meas)
                    worst=max(worst,abs(value-ideal),abs(z-recovered))
                    assert n==k
                    noise=np.exp(2j*np.pi*rng.random(2))*.001
                    noisy,order,v=finite_contact(*(np.array(meas)*(1+noise)))
                    err=max(err,abs(noisy-z))
                    assert order==n
                    drift=max(drift,abs(np.angle(v/ideal)))
                    hits+=1
                    out*=v
            loop_noise=max(loop_noise,abs(np.angle(out*np.exp(-2j*sum(angles)))))
        assert worst<1.e-12 and err<=.00401
        stages.append(dict(hops=hits,ideal_error=float(worst),recovery_error=float(err),
                           measured_max_deg=round(math.degrees(drift),10),
                           paired_loop_max_deg=round(math.degrees(loop_noise),10)))
    # At the two negative-axis ties the convex combination vanishes.
    zeros=[]
    for r in [.5,2/3]:
        z,n,v=finite_contact(1/(1+r)**2,1/(1-r)**2)
        assert n is None and abs(v)<1.e-12
        zeros.append(abs(v))
    return dict(results=stages,dark=zeros)

def main():
    scalar_data=[scalar(i) for i in range(2)]
    obj=dict(readout=two_setting_checks(),scalar=scalar_data,loops=curve_random(),shear=fft_response(),
             switch=dark(),protocol=finite_protocol(),depth=depth(),
             squares=[square(i,v['fits'][-1]['coeff']) for i,v in enumerate(scalar_data)])
    dest=BASE/'data'/'force_contact.json'
    dest.parent.mkdir(exist_ok=True)
    # Round after the assertions. Dense eigensolvers and array reductions
    # can differ in the last digits even with one thread.
    def report(x):
        if isinstance(x,dict): return {k:report(y) for k,y in x.items()}
        if isinstance(x,list): return [report(y) for y in x]
        if isinstance(x,(float,np.floating)): return float(format(x,'.11g'))
        return x
    dest.write_text(json.dumps(report(obj),indent=2,sort_keys=True,allow_nan=False)+'\n')
    print('Force, cycle, calibration, depth and square checks passed.')

if __name__=='__main__':
    main()
