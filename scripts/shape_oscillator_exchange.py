#!/usr/bin/env python3
"""Untruncated canonical dynamics and independent quantum checks for the oscillator note."""
from shape_clock_connection import marker, frame, phase, rotation
from shape_plane_maxwell import half, K, RHO
import numpy as np
from scipy import linalg as la
from scipy.special import eval_hermite, gammaln, roots_hermite
from pathlib import Path
import itertools
import json
import math

BASE=Path(__file__).resolve().parents[1]
I=np.eye(2)
Z=0*I
J=np.block([[Z,I],[-I,Z]])

def check(a,b,tol=2e-11):
    np.testing.assert_allclose(a,b,rtol=0,atol=tol)

def err(A,B):
    return float(np.max(np.abs(A-B)))

def shape(s):
    E=frame(s)
    return E.T@E

def basis(s):
    E=frame(s)
    return la.block_diag(E,la.inv(E).T)

def gen(S):
    return J@la.block_diag(S,la.inv(S))

def parts(M):
    a,b,c,d=M[:2,:2],M[:2,2:],M[2:,:2],M[2:,2:]
    return (a+d+1j*(c-b))/2,(a-d+1j*(c+b))/2

def expected(t,s):
    h,D=marker(t,s)
    return h,D/h**2

def exchange(t,s,offset=0.):
    # One state visits s,t,s, changing residents by ordinary SWAP after each wait.
    h=marker(t,s)[0]
    a=math.asin(h/2)+offset
    F,G=[la.expm(a*gen(shape(v))) for v in (s,t)]
    return basis(t)@F@G@F@la.inv(basis(s))

def pair_tests():
    rng=np.random.default_rng(7112)
    errors=np.zeros(7)
    raw=[]
    for _ in range(512):
        s,t=[(x,np.exp(y)) for x,y in rng.uniform([-1.8,-1.3],[1.8,1.3],(2,2))]
        h,R=expected(t,s)
        A,B=shape(s),shape(t)
        M=h*(A+B)/2
        X,Y=gen(A),gen(B)
        W,V=basis(s),basis(t)
        T=exchange(t,s)
        target=la.block_diag(R,R)@J
        direct=V@la.expm(math.pi/2*gen(M))@la.inv(W)
        U,D=parts(T)
        raw.append(la.norm(parts(V@la.inv(W))[1],2))
        check(R.T@R,I)
        check(X@X,-np.eye(4))
        check(la.det(M),1.)
        cross=la.block_diag(M,la.inv(M))
        errors=np.maximum(errors,[err(T,target),err(direct,target),
              err(la.inv(V).T@cross@la.inv(W),la.block_diag(R,R)),
              err(X@Y+Y@X,-2*(2/h**2-1)*np.eye(4)),
              err(M@la.inv(A)@M,B),err(D,Z),err(U,-1j*R)])
    assert max(errors)<4e-11
    return dict(pairs=512,three_swap=errors[0],midpoint=errors[1],bilinear=errors[2],
                anticommutator=errors[3],congruence=errors[4],leakage=errors[5],
                annihilation=errors[6],raw_swap_median=float(np.median(raw)))

def quantum():
    # Direct integrals of two squeezed, normalized Hermite bases in one dimension.
    # The second axis has the reciprocal squeezing. No canonical-angle input to phases.
    rows=[]
    for cut in [20,40,64,96]:
        t=.42
        h=1/math.cosh(t)
        a=math.asin(h/2)
        z,w=roots_hermite(cut+12)
        n=np.arange(cut)
        fac=np.exp(-.5*(gammaln(n+1)+n*math.log(2.)))
        wait=np.exp(-1j*a*(n+.5))
        links=[]
        for q in [math.exp(t),math.exp(-t)]:
            X=z*math.sqrt(2/(1+q*q))
            def f(x): return eval_hermite(n[:,None],x)*fac[:,None]
            D=(f(q*X)*w)@f(X).T*math.sqrt(2*q/(math.pi*(1+q*q)))
            # Final overlap, last evolution at source, change back, evolve at destination,
            # change to destination, first evolution at source.
            v=((D*wait)@(D.T*wait)@(D*wait))
            links.append(v[:6,:6])
        target=np.diag([(-1j)**(k+l+1) for k in range(6) for l in range(6)])
        resid=err(np.kron(*links),target)
        rows.append(dict(cutoff=cut,max_error=resid))
    assert resid<3e-10
    return rows

def rhombus(phi):
    b=RHO*np.exp(1j*phi)
    return [half(w) for w in [0.,b,2*b.real/(1+K),b.conjugate(),0.]]

def loops():
    # Never feed the expected phase to exchange.
    worst=0.
    for phi in np.linspace(0,math.pi,65):
        corners=rhombus(phi)
        T=np.eye(4)
        for s,t in zip(corners,corners[1:]):
            T=exchange(t,s)@T
        U,V=parts(T)
        z=1-K*np.exp(2j*phi)
        worst=max(worst,err(U,rotation(z.conjugate()/z)),err(V,Z))
    assert worst<2e-11
    s,t=rhombus(.38)[:2]
    h=marker(t,s)[0]
    return dict(cells=65,worst=worst,h=h,wait=math.asin(h/2),raw_probability=h**6,
                projection_probability_16=h**(6*4*16))

def timing():
    s,t=rhombus(.38)[:2]
    h=marker(t,s)[0]
    a=math.asin(h/2)
    ideal=exchange(t,s)
    def echo(delta,e):
        T=la.inv(ideal)@exchange(t,s,e)
        u,v=parts(T)
        x=2*math.sin(a+e)/h
        alpha=x*(3-x*x)/2+1j*(1-x*x)*math.cos(a+e)/h
        check(u,alpha*I)
        leak=abs(1-x*x)*math.sqrt(1/h**2-1)
        check(la.norm(v,2),leak)
        # Stable evaluation of |Tr rho U_ideal^* U_fault| at arbitrary occupation.
        r=1-delta
        re=delta**2-(1+r*r)*(x-1)**2*(x+2)/2
        im=-(1-r*r)*alpha.imag
        return delta**2/math.hypot(re,im),leak
    rows=[]
    rate=(2*math.cos(a)/h)**2
    k=.05
    ref=1/math.hypot(1-3*rate*k*k,2*rate*k)
    for delta in [.2,.05,.01,.002,.0004,.00008,.000016]:
        const,leak=echo(delta,.001)
        lin=echo(delta,k*delta)[0]
        fast=echo(delta,k*delta**1.5)[0]
        rows.append(dict(delta=delta,fixed=const,linear=lin,faster=fast))
    assert const<2e-5 and fast>.9999 and abs(lin-ref)<3e-5
    return dict(limit=ref,rows=rows,one_milliradian_beta=leak)

def twisted(L,angle,alpha):
    # Positive spectrum in units with omega = beta = 1. Avoid cancellation close to the pole.
    den=math.cosh(alpha/L)
    return (2*math.sinh(alpha/(2*L))**2+
            2*np.sin((2*math.pi*np.arange(L)+angle)/(2*L))**2)/den

def direct_ring(nodes,alpha,mismatch=0.):
    # Actual laboratory q,p quadratic forms. No prescribed angles.
    L=len(nodes)
    J0=.5/math.cosh(alpha/L)
    A=[shape(s) for s in nodes]
    B=[la.inv(x) for x in A]
    V=la.block_diag(*A)
    P=la.block_diag(*B)
    W=la.block_diag(*(frame(s) for s in nodes))
    product=1.
    for i in range(L):
        j=(i+1)%L
        h,D=marker(nodes[j],nodes[i])
        product*=phase(D)/h**2
        src,dst=slice(2*i,2*i+2),slice(2*j,2*j+2)
        for mat,tensor,delta in [(V,A,mismatch),(P,B,-mismatch)]:
            block=-.5*J0*(1+delta)*h*(tensor[i]+tensor[j])
            mat[src,dst]=block
            mat[dst,src]=block.T
    W1=la.inv(W)
    U=W1.T@V@W1
    T=W@P@W.T
    difference=err(U,T)
    low=min(la.eigvalsh(U)[0],la.eigvalsh(T)[0])
    if mismatch:
        return difference,low
    # Eigenvalues of PV are the squared frequencies.
    Lp=la.cholesky(P,lower=True)
    freq=np.sqrt(la.eigvalsh(Lp.T@V@Lp))
    return freq,difference,np.angle(product)

def logZ(e):
    return -np.log(-np.expm1(-e)).sum()

def ring_checks():
    rows=[]
    alpha=1.3
    for L in [4,8,16,32]:
        seq=[node for i in range(L//4) for node in rhombus(.38+.2*i)[:-1]]
        vals,diff,angle=direct_ring(seq,alpha)
        ideal=twisted(L,angle,alpha)
        flat=twisted(L,0.,alpha)
        error=err(vals,np.repeat(np.sort(ideal),2))
        observed=logZ(vals)-2*logZ(flat)
        direct=2*(logZ(ideal)-logZ(flat))
        main=2*math.log((math.cosh(alpha)-1)/(math.cosh(alpha)-math.cos(angle)))
        check(observed,direct,2.e-7)
        assert error<2.e-10 and diff<1e-11
        rows.append(dict(L=L,angle=angle,balance=diff,spectral_error=error,
                         lab_log_weight=observed,thermal_log_weight=direct,main_log_weight=main,
                         thermal_remainder=abs(direct-main)))
    assert rows[0]['thermal_remainder']>1.e-7 and rows[2]['thermal_remainder']<1.e-11
    # At zero winding, physical Hessian becomes unstable exactly at the predicted margin.
    alpha0=.2
    nodes=rhombus(0.)[:-1]*4
    margin=2*math.sinh(alpha0/(2*len(nodes)))**2
    stable=direct_ring(nodes,alpha0,.9*margin)
    unstable=direct_ring(nodes,alpha0,1.1*margin)
    assert stable[1]>0 and unstable[1]<0 and stable[0]>0
    return dict(rings=rows,margin=margin,below=stable,above=unstable)

def weight_grid(L,alpha,points):
    # Full finite-temperature spectrum. Sum over every eigenfrequency in blocks.
    angles=2*math.pi*np.arange(points)/points
    angles[angles>math.pi]-=2*math.pi
    log_weights=[]
    den=math.cosh(alpha/L)
    base=2*math.sinh(alpha/(2*L))**2
    shifts=2*math.pi*(np.arange(L)-L//2)
    zero=(base+2*np.sin(shifts/(2*L))**2)/den
    norm=np.log(-np.expm1(-zero))
    for i in range(0,points,128):
        a=angles[i:i+128,None]
        rates=(base+2*np.sin((shifts+a)/(2*L))**2)/den
        log_weights.append(2*(norm-np.log(-np.expm1(-rates))).sum(axis=1))
    logW=np.concatenate(log_weights)
    return np.exp(logW)

def maxwell():
    from shape_plane_maxwell import eig
    rows=[]
    g=.83
    for tau in [2.**-p for p in [4,6,8,10,12,14,16]]:
        N=math.ceil(2*math.log(1/tau,4))
        L=32*N
        r=1-g*math.sqrt(tau)
        time=-math.log(r)
        space=math.acosh(1+2*g*g/tau)
        points=max(1024,int(2**math.ceil(math.log2(52/time))))
        val=weight_grid(L,time,points)
        coeff=np.fft.rfft(val)
        check(np.max(abs(coeff.imag))/coeff[0].real,0.,2e-11)
        mu=coeff[:9].real/coeff[0].real
        err2=err(mu,eig(r,np.arange(9)))
        gap=-math.log(mu[1])/tau
        ratio=math.log(mu[2])/math.log(mu[1])
        B=-math.log(weight_grid(L,space,4)[1])/tau
        assert err2<5e-11
        margin=2*math.sinh(time/(2*L))**2
        rows.append(dict(tau=tau,N=N,L=L,grid=points,unit=gap,ratio=ratio,magnetic=B,
                         margin=margin,frequency_min=margin/(1+margin),
                         coefficient_error=err2,haar_bound=6.*4**(-N)))
    assert abs(gap-g*g/2)<.002 and abs(ratio-4.)<.014 and abs(B-1/g**2)<.00005
    return dict(g=g,target_unit=g*g/2,target_magnetic=1/g**2,steps=rows)

def automatic():
    # A common 1/24-period wait on every side. Four edges, no overlap-dependent feedback.
    k=math.sqrt(3.)-1.
    rho=math.sqrt(k)
    wait=math.pi/12
    worst=0.
    for phi in np.arange(129)*math.pi/129:
        b=rho*np.exp(1j*phi)
        nodes=[half(z) for z in [0.,b,2*b.real/(1+k),b.conjugate(),0.]]
        seq=np.eye(4)
        for s,t in zip(nodes,nodes[1:]):
            check(marker(t,s)[0],2*math.sin(wait))
            X,Y=[la.expm(wait*gen(shape(v))) for v in (s,t)]
            seq=X@Y@X@seq
        angle=1-k*np.exp(2j*phi)
        out=rotation(angle.conjugate()/angle)
        worst=max(worst,err(seq,la.block_diag(out,out)))
    assert worst<2e-11
    return dict(cells=129,error=worst,max_angle_degrees=2*math.degrees(math.asin(k)))

def symmetry():
    # Free propagation for a quarter period defines a symmetry of the balanced interaction.
    # Compare the direct mixed quadratic form to a canonical laboratory rotation of two ports.
    rng=np.random.default_rng(177)
    good=comm=mixed=0.
    bad=0.
    for _ in range(48):
        s,t=[(x,np.exp(y)) for x,y in rng.uniform([-1.,-1.],[1.,1.],(2,2))]
        h=marker(t,s)[0]
        A,B=shape(s),shape(t)
        u,v=[la.block_diag(x,la.inv(x)) for x in (A,B)]
        L0=np.zeros((4,4))
        M=h*(u+v)/2
        C=np.block([[L0,M],[M,L0]])
        F=la.block_diag(gen(A),gen(B))
        J2=la.block_diag(J,J)
        G=np.block([[L0,-np.eye(4)],[np.eye(4),L0]])
        H=la.block_diag(u,-v)
        mixed=max(mixed,err(-h/2*(G.T@H+H@G),C))
        good=max(good,err(F.T@C@F,C))
        comm=max(comm,err(F@J2@C,J2@C@F))
        faulty=C.copy()
        faulty[2:4,6:8]=faulty[6:8,2:4]=Z
        bad=max(bad,err(F.T@faulty@F,faulty))
    assert max(good,comm,mixed)<2e-11 and bad>.1
    return dict(ports=48,quarter_symmetry=good,continuous=comm,lab_derivative=mixed,
                missing_momentum=bad)

def quantum_echo():
    # Check the detuned thermal trace formula against direct Hermite-basis propagation.
    cut=112
    x,w=roots_hermite(cut+16)
    n=np.arange(cut)
    fac=np.exp(-.5*(gammaln(n+1)+n*math.log(2.)))
    t=.29
    h=1/math.cosh(t)
    errors=[]
    for e,r in itertools.product([-.04,.013,.075],[.15,.37,.55]):
        a=math.asin(h/2)+e
        wait=np.exp(-1j*a*(n+.5))
        trace=1.
        for scale in [math.exp(t),math.exp(-t)]:
            y=x*math.sqrt(2/(1+scale**2))
            f=lambda z:eval_hermite(n[:,None],z)*fac[:,None]
            D=(f(scale*y)*w)@f(y).T*math.sqrt(2*scale/(math.pi*(1+scale**2)))
            output=(D*wait)@(D.T*wait)@(D*wait)
            trace*=sum((1-r)*r**n*np.diag(output)*np.exp(1j*math.pi/2*(n+.5)))
        u=2*math.sin(a)/h
        z=u*(3-u*u)/2+1j*(1-u*u)*math.cos(a)/h
        pred=(1-r)**2/(z.conjugate()-2*r+z*r*r)
        errors.append(abs(trace-pred))
    assert max(errors)<5e-10
    return dict(detuned=9,error=max(errors))

def main():
    data=dict(frames=pair_tests(),quantum=quantum(),loops=loops(),fixed_clock=automatic(),
              echo=timing(),direct_echo=quantum_echo(),symmetry=symmetry(),
              station=ring_checks(),field=maxwell())
    out=BASE/'data'/'shape_oscillator_exchange.json'
    out.parent.mkdir(parents=True,exist_ok=True)
    out.write_text(json.dumps(data,sort_keys=True,indent=2,allow_nan=False)+'\n')
    print('Unprojected transport, Hermite phases, detuning, ring spectra and stability checks passed.')
    print('512-pair residual %.3g, thermal flux ratio %.8f' %
          (data['frames']['three_swap'],data['field']['steps'][-1]['ratio']))

if __name__=='__main__':
    main()
