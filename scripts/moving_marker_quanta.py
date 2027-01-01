#!/usr/bin/env python3
"""Experiments for MOVING_MARKER_QUANTA.md. Derivations and limits live in the note."""
from shape_clock_connection import marker, phase, frame
from shape_plane_maxwell import half, blocks
from shape_oscillator_exchange import basis, exchange, parts
from scipy import linalg as la
from scipy.special import eval_laguerre, roots_hermitenorm, roots_legendre
from scipy.integrate import quad
from pathlib import Path
import math
import itertools
import json
import numpy as np
import sympy as sp

BASE=Path(__file__).resolve().parents[1]
O=(0.,1.)

def check(a,b,tol=2.e-12):
    np.testing.assert_allclose(a,b,rtol=0.,atol=tol)

def radial():
    # Direct integration with the Gaussian product covariance in laboratory coordinates.
    x,w=roots_hermitenorm(12)
    u,v=np.meshgrid(x,x)
    pts=np.stack([u.ravel(),v.ravel()])
    wt=np.outer(w,w).ravel()/(2*np.pi)
    worst=[]
    for angle in np.arange(23)*(2*math.pi/23):
        for y in [.005,.12,.37,.66,.81]:
            s=half(math.sqrt(y)*np.exp(1j*angle))
            F=frame(s)
            cov=la.inv(np.eye(2)+F.T@F)
            lab=la.cholesky(cov,lower=True)@pts
            sq=np.sum(lab**2,axis=0)
            h=marker(O,s)[0]
            for n in range(9):
                raw=h*np.dot(wt,eval_laguerre(n,sq))
                pred=0. if n%2 else h*math.comb(n,n//2)*y**(n//2)/2**n
                worst.append(abs(raw-pred))
    assert max(worst)<2e-11
    # Independent Cartesian Hermite basis. The balanced four-quantum row has
    # coefficients sqrt(6)/4, 1/2, sqrt(6)/4 for (4,0), (2,2), (0,4).
    e=[]
    for j in range(19):
        s=half(.64*np.exp(2j*math.pi*j/19))
        M=blocks(O,s,4,full=True)
        val=np.dot([math.sqrt(6)/4,.5,math.sqrt(6)/4],M[[10,12,14],0])
        e.append(abs(val-marker(O,s)[0]*.64**2/2))
    assert max(e)<1e-13
    steps=[]
    for B in [2,4,8,16,64,256,1024,4096]:
        # Transform the radial measure with y = 1 - exp(-t/(B-1)).
        def integrand(t,n):
            y=-math.expm1(-t/(B-1))
            return math.exp(-t-t/(2*(B-1)))*y**n*math.comb(2*n,n)/(4.**n)
        a=[quad(integrand,0,90,args=(n,),epsabs=1e-17)[0] for n in [0,1,2]]
        check(a[0],(B-1)/(B-.5))
        check(a[1]/a[0],1/(2*B+1))
        check(a[2]/a[0],3/(4*(B+.5)*(B+1.5)))
        steps.append(dict(B=B,vac=a[0],four=a[1],ratio=a[1]/a[0],generator=-B*a[1],eight=-B*a[2]))
    return dict(gaussian_cases=len(worst),max_error=max(worst),hermite_error=max(e),steps=steps)

def quartic():
    x,y,p,m=sp.symbols('x y p m')
    poly=((x*x-y*y)**2+(2*x*y)**2)/16
    assert sp.expand(poly.subs({x:(p+m)/sp.sqrt(2),y:sp.I*(p-m)/sp.sqrt(2)})-p**2*m**2/4)==0
    # Differentiate the original overlap directly with a Cartesian stencil on the shape plane.
    rows=[]
    for step in [.24,.12,.06,.03,.015,.0075]:
        a=b=0.
        for phi in np.arange(4)*math.pi/2:
            s=half(math.tanh(step/2)*np.exp(1j*phi))
            M=blocks(O,s,4,full=True)
            a-=np.dot([math.sqrt(6)/4,.5,math.sqrt(6)/4],M[[10,12,14],0])/step**2
            b-=M[10,0]/step**2
        check(b,a*math.sqrt(6)/4,1e-9)
        rows.append(dict(dx=step,amplitude=a))
    assert abs(a+.5)<2e-5
    return rows

def bridge():
    # Lab transfer, direct three-swap synthesis, and exact reverse on the same shape.
    worst=bad=0.
    for a in np.arange(61)*math.pi*2/61:
        s=half(.59*np.exp(1j*a))
        T=exchange(s,O)
        R=exchange(O,s)
        direct=parts(basis(s)@la.inv(basis(O)))[1]
        bad=max(bad,la.norm(direct,2))
        worst=max(worst,la.norm(parts(T)[1],2),np.max(abs(R@T+np.eye(4))))
    assert worst<2e-11 and bad>.5
    return dict(count=61,raw_beta=bad,protected=worst)

def shape_forms(K,quadrature=36):
    # Square Dirichlet patch. Galerkin in two sine coordinates. The connection
    # is in the disk radial frame in which the two backtracking links are real.
    v,w=roots_legendre(quadrature)
    t=(v+1)/2
    u,y=[a.ravel() for a in np.meshgrid(t,t)]
    W=np.outer(w/2,w/2).ravel()
    lab=u-.5+1j*(y+.5)
    z=(lab-1j)/(lab+1j)
    dz=2j/(lab+1j)**2
    ax=-np.imag(z.conjugate()*dz)/(1-abs(z)**2)
    ay=-np.imag(z.conjugate()*1j*dz)/(1-abs(z)**2)
    f,g,h=[],[],[]
    for i,j in itertools.product(range(1,K+1),repeat=2):
        a,b=i*math.pi,j*math.pi
        f.append(2*np.sin(a*u)*np.sin(b*y))
        g.append(2*a*np.cos(a*u)*np.sin(b*y))
        h.append(2*b*np.sin(a*u)*np.cos(b*y))
    mu=W/(y+.5)**2
    F,X,Y=[np.array(a).T for a in [f,g,h]]
    L=la.cholesky(F.T@(mu[:,None]*F),lower=True)
    R=la.inv(L.T)
    F,X,Y=[a@R for a in [F,X,Y]]
    check(F.T@(mu[:,None]*F),np.eye(K*K))
    V=F.T@((mu*(-3*np.log1p(-abs(z)**2)))[:,None]*F)
    def kinetic(m):
        DX=X-1j*m*ax[:,None]*F
        DY=Y-1j*m*ay[:,None]*F
        A=DX.conj().T@(W[:,None]*DX)+DY.conj().T@(W[:,None]*DY)
        check(A,A.conj().T,1e-10)
        return A
    return kinetic,V

def magnetism():
    out=[]
    for K in [4,7,11,16]:
        kinetic,V=shape_forms(K,52)
        rows=[]
        for m in [0,12,48,96,168]:
            W=kinetic(m)
            ground=la.eigvalsh(W,subset_by_index=[0,0])[0]
            assert ground>=m/2-1e-8
            rows.append(dict(m=m,energy=ground,lower=m/2))
        out.append(dict(order=K,steps=rows))
    return out

def block(n,ang,J):
    states=[q for q in itertools.product(range(n+1),repeat=3) if sum(q)==n]
    H=n*np.eye(len(states),dtype=complex)
    for i,s in enumerate(states):
        for a in range(3):
            b=(a+1)%3
            if s[a]==0:
                continue
            v=list(s)
            v[a]-=1
            v[b]+=1
            j=states.index(tuple(v))
            amplitude=-J*math.sqrt(s[a]*v[b])*np.exp(1j*ang/3)
            H[j,i]+=amplitude
            H[i,j]+=amplitude.conjugate()
    return H,np.array([s[0] for s in states])

def contact_blocks(twirl):
    # Full coupled shape plus ring matrix within the stated finite Galerkin and Fock cuts.
    rows=[]
    J=.46
    for K in (2,3):
        kinetic,V=shape_forms(K)
        for mobility in (.01,.075):
            geo={m:mobility*kinetic(m)+V for m in range(-2,3)}
            z={m:np.exp(-la.eigvalsh(h)).sum() for m,h in geo.items()}
            for ang in (0.,1.2,math.pi):
                raw=upper=free=lo=0.
                for p,m in itertools.product(range(3),repeat=2):
                    A,na=block(p,ang,J)
                    B,nb=block(m,-ang,J)
                    F=np.kron(A,np.eye(len(B)))+np.kron(np.eye(len(A)),B)
                    charge=(na[:,None]-nb[None,:]).ravel()
                    local=(na[:,None]**2+na[:,None]+nb[None,:]**2+nb[None,:]+2).ravel()/4
                    penalty=mobility*local if twirl else np.zeros_like(local)
                    H=np.kron(F+np.diag(penalty),np.eye(K*K))+la.block_diag(*(geo[q] for q in charge))
                    check(H,H.conj().T,1e-11)
                    raw+=np.exp(-la.eigvalsh(H)).sum()
                    E,U=la.eigh(F)
                    diag=(abs(U)**2)@np.exp(-E)
                    upper+=sum(d*z[q]*math.exp(-b) for d,q,b in zip(diag,charge,penalty))
                    free+=z[0]*sum(diag)
                    # Gibbs trial with the uncoupled shape state.
                    G=la.expm(-geo[0])/z[0]
                    lo+=sum(d*(np.trace(G@(geo[q]-geo[0])).real+b) for d,q,b in zip(diag,charge,penalty))
                low=math.exp(-lo*z[0]/free)
                assert low-1e-10<=raw/free<=upper/free+1e-10
                rows.append(dict(order=K,kappa=mobility,angle=ang,lower=low,exact_cut=raw/free,GT=upper/free))
    return rows

def coupled():
    return dict(parallel=contact_blocks(False),three_phase=contact_blocks(True))

def time_slice():
    # The transported phase alone need not give a positive transfer on all charges.
    # An extra half-step followed by its adjoint is positive for every finite sample.
    R=.08
    nodes=[O,half(R),half(1j*R)]
    B=3
    out=[]
    for m in (0,4,6,7,12):
        T=np.empty((3,3),complex)
        for j,t in enumerate(nodes):
            for i,s in enumerate(nodes):
                h,D=marker(t,s)
                T[j,i]=h**(2*B)*(phase(D)/h**2)**m
        check(T,T.conj().T)
        v=la.eigvalsh(T)[0]
        u=la.eigvalsh(T.conj().T@T)[0]
        assert (v<0)==(m>2*B) and u>-2e-12
        out.append(dict(m=m,min_one=v,min_square=u))
    return out

def thermal():
    # The previous 512-site point with two extra sites in the last note and refinements. Occupation is per
    # polarization at the one moving site. This uses every Bose occupation.
    from shape_oscillator_exchange import twisted
    kappa=.001
    C=(2/(math.pi*kappa))/((4/5)**3*(1/(3*math.sqrt(math.pi*kappa))-1)**2)
    rows=[]
    g=.83
    for p in [4,8,12,16,20,24,28]:
        x=2.**(-p)
        L=32*p+2
        a=-math.log1p(-g*math.sqrt(x))
        freq=twisted(L,0.,a)
        rho=np.mean(1/np.expm1(freq))
        trace=(2*math.sinh(a/(2*L))**2+1)/math.sinh(a/L)/math.tanh(a/2)
        check(np.mean(1/freq)/trace,1.,5e-13)
        assert 0.<=trace-rho<=1.
        # Stable form of (1+z*exp(-kappa/4))/((1+2*rho)*(1-z*exp(-kappa/4))).
        f=-math.expm1(-kappa/4)
        bound=min(1.,C*(1+(2-f)*rho)/((1+2*rho)*(1+f*rho)))
        rows.append(dict(step=x,L=L,rho=rho,thermal_upper=bound))
    # Independent normalization of the two-sided geometric local charge law.
    for r in [.02,.2,.8,.97]:
        weights=(1-r)*r**np.arange(2048)
        both=np.correlate(weights,weights,mode="full")
        for k in [0,2,4,12]:
            check(both[2047+k],r**k*(1-r)/(1+r))
    return dict(kappa=kappa,comparison=C,rows=rows)

def moment_checks():
    # Integrate the analytic comparison functions, not a simulated interacting field.
    # y=2(1-cos theta), x< b, normalized angular integration.
    rows=[]
    for p in [5,10,15,20]:
        x=2.**-p
        b=x*(1+32*p+2)
        def weight(t):
            return 4*math.sin(t/2)**2
        def moment(a,c,n):
            def f(t):
                y=weight(t)
                return (.5*y)**n/((a+y)*(c+y))
            return quad(f,0.,math.pi,epsabs=1.e-11,epsrel=2.e-11)[0]/math.pi
        lo=moment(b,b,1)
        hi=moment(x,b,0)
        M=lambda v:1/math.sqrt(v*(v+4))
        check(lo*math.sqrt(b)*(b+4)**1.5,1.,2e-10)
        check(hi*(b-x)/(M(x)-M(b)),1.,2e-10)
        assert hi<=M(x)/b
        assert moment(x,b,2)<=.25
        rows.append(dict(p=p,x=x,b=b,first_lower_integral=lo,mass_upper_integral=hi,
                         scale_factor=lo/(hi*x)))
    return rows

def filter_test():
    # Work in full circular Fock pairs with a buffer above the tested subspace.
    cut=12
    a=np.diag(np.sqrt(np.arange(1,cut,dtype=float)),1)
    p=np.kron(a,np.eye(cut))
    m=np.kron(np.eye(cut),a)
    X=(p+m)/math.sqrt(2.)
    Y=1j*(p-m)/math.sqrt(2.)
    P=X@X-Y@Y
    Q=2*X@Y
    S=(P-P.conj().T)/4
    T=(Q-Q.conj().T)/4
    W=-S@S-T@T
    levels=np.array(list(itertools.product(range(cut),repeat=2)))
    number=levels.sum(axis=1)
    inside=(levels[:,0]<=7)&(levels[:,1]<=7)
    u,v=levels.T
    diag=(u*u+u+v*v+v+2)/4
    exact=np.diag(diag)-((p@p@m@m)+(p@p@m@m).T)/4
    check(W[:,inside],exact[:,inside])
    rows=[]
    for k in [1,2,3,4,5,6,8]:
        A=np.zeros_like(W)
        B=np.zeros_like(S)
        for j in range(k):
            phase=np.exp(2j*math.pi*j*number/k)
            U=phase[:,None]*phase.conjugate()[None,:]
            A+=U*W/k
            B+=U*S/k
        expected=exact if 4%k==0 else np.diag(diag)
        check(A[:,inside],expected[:,inside])
        check(B,S if 2%k==0 else np.zeros_like(S))
        rows.append(dict(order=k,vac_to_four=float(A[2*cut+2,0].real),
                         cost_7_7=float(A[7*cut+7,7*cut+7].real),
                         shear_max=float(np.max(abs(B[:,inside])))))
    # Check the vacuum transition probability for the isolated radial difference
    # operator in a finite sector at short real times.
    short=[]
    for t in [.1,.05,.025,.0125,.00625,.003125]:
        A=expm_radial(80,t)
        short.append(dict(time=t,ratio=abs(A[1])**2/t**2))
    assert abs(short[-1]['ratio']-.25)<2.e-5
    return dict(orders=rows,radial=short,columns=int(sum(inside)))

def expm_radial(dim,t):
    n=2*np.arange(dim)
    off=(n[:-1]+1)*(n[:-1]+2)/4
    w,V=la.eigh_tridiagonal((n*n+n+1)/2,-off)
    return V@(np.exp(-1j*t*w)*V[0])

def main():
    results=dict(radial=radial(),stencil=quartic(),bridge=bridge(),filters=filter_test(),
                 slice=time_slice(),magnetic=magnetism(),coupled=coupled(),
                 thermal=thermal(),integrals=moment_checks())
    out=BASE/'data'/'moving_marker_quanta.json'
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(results,indent=2,sort_keys=True,allow_nan=False)+'\n')
    print('Moving marker checks passed. Stencil %.10f, contact bound %.8f.' %
          (results['stencil'][-1]['amplitude'],results['thermal']['rows'][3]['thermal_upper']))

if __name__=='__main__':
    main()
