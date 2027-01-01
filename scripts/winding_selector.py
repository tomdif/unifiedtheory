#!/usr/bin/env python3
"""Pinned-axis winding exchange, independent radial motion and old-link controls."""
import os
for k in ('OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[k]='1'
import math
import json
from pathlib import Path
from functools import lru_cache
import numpy as np
from scipy import linalg as la
from scipy.sparse.linalg import LinearOperator,eigsh
from scipy.special import roots_legendre
from shape_clock_connection import marker,phase,frame
from shape_plane_maxwell import half,eig
from shape_oscillator_exchange import twisted,weight_grid
BASE=Path(__file__).resolve().parents[1]
G=.83
EYE=np.eye(2)
LO,HI=.72,.86

def endpoint(z):
    F=frame(half(z))
    S=F.T@F
    E=(S+EYE)/math.sqrt(np.trace(S)+2)
    if z==0:
        return S,E,None
    C=la.solve(S+EYE,S-EYE)
    radius=math.sqrt(.5*np.trace(C@C))
    return S,E,C/radius

def lab_edge(a,b):
    # Source a, destination b. U is from the endpoint matrices, without an angle input.
    A,E,P=endpoint(a)
    B,F,Q=endpoint(b)
    U=EYE if a==0 or b==0 else P@Q
    X=F.T@U@E
    Y=la.inv(X).T
    return X,Y,U

def lab_tests():
    rng=np.random.default_rng(73025)
    worst=balance=closed=0.
    for _ in range(384):
        a,b,c=rng.uniform(LO,HI,3)*np.exp(2j*np.pi*rng.random(3))
        X,Y,U=lab_edge(a,b)
        rev=lab_edge(b,a)[0]
        A,E,P=endpoint(a)
        B,F,Q=endpoint(b)
        worst=max(worst,abs(phase(U)-a*np.conjugate(b)/abs(a*b)),
                  la.norm(U.T@U-EYE),abs(la.det(U)-1),la.norm(X.T-rev))
        balance=max(balance,la.norm(la.inv(F).T@X@la.inv(E)-U),
                    la.norm(F@Y@E.T-U),la.norm(E@E-A))
        closed=max(closed,la.norm(lab_edge(c,a)[2]@lab_edge(b,c)[2]@U-EYE))
    assert max(worst,balance,closed)<2e-12
    edge_error=worst
    lam=math.pi/3
    ratios=[]
    for a in np.linspace(LO,HI,17):
        b=.78
        c=.80
        nodes=[0j,a*np.exp(1j*lam),b+0j,c*np.exp(-1j*lam)]
        old=1+0j
        new=1+0j
        for i,z in enumerate(nodes):
            dst=nodes[(i+1)%4]
            h,D=marker(half(dst),half(z))
            old*=phase(D)/h**2
            new*=phase(lab_edge(z,dst)[2])
        ratios.append([float(a),np.angle(old),np.angle(new)])
        assert abs(new-np.exp(2j*lam))<1.e-12
    assert np.ptp(np.array(ratios)[:,1])>.02
    rings=[]
    for length in (4,8,12,20):
        bends=rng.uniform(-np.pi,np.pi,length//4)
        worst=0.
        for _ in range(9):
            nodes=[]
            for lam in bends:
                a,b,c=rng.uniform(LO,HI,3)
                nodes.extend([0j,a*np.exp(1j*lam),b+0j,c*np.exp(-1j*lam)])
            shapes=[endpoint(z)[0] for z in nodes]
            V=la.block_diag(*shapes)
            P=la.block_diag(*(la.inv(S) for S in shapes))
            alpha=1.3
            J=.5/math.cosh(alpha/length)
            for i,z in enumerate(nodes):
                j=(i+1)%length
                X,Y,_=lab_edge(z,nodes[j])
                for M,block in ((V,X),(P,Y)):
                    M[2*j:2*j+2,2*i:2*i+2]=-J*block
                    M[2*i:2*i+2,2*j:2*j+2]=-J*block.T
            root=la.cholesky(P,lower=True)
            obs=np.sqrt(la.eigvalsh(root.T@V@root))
            pred=np.repeat(np.sort(twisted(length,2*sum(bends),alpha)),2)
            worst=max(worst,max(abs(obs-pred)))
        assert worst<1.e-9
        rings.append(dict(sites=length,cases=9,spectrum=worst))
    # Invariant test with arbitrary common angle zero and either orientation.
    end=np.array([ratios[0][1],ratios[-1][1]])
    arc=lambda a,b: abs(np.angle(np.exp(1j*(a-b))))
    d=arc(*end)
    z=math.pi/3
    analytic=np.angle((1-.72*.78*np.exp(1j*z))/(1-.86*.78*np.exp(1j*z)))
    assert abs(d-analytic)<3.e-15
    assert abs(max(arc(np.asarray(ratios)[:,1],end.mean()))-d/2)<3.e-15
    cases=0
    err=math.radians(1.)
    for sign in (-1,1):
        for offset in np.linspace(-math.pi,math.pi,33):
            for e1 in (-err,0.,err):
                for e2 in (-err,0.,err):
                    obs=offset+np.array([e1,e2])
                    assert arc(*(obs+sign*end))>=d-2*err-1e-14
                    assert arc(*(obs+sign*2*z))<=2*err+1e-14
                    cases+=1
    joint=np.array([-d/4,d/4])
    assert max(arc(joint,0))==max(arc(joint,2*joint))
    robust=dict(tests=cases,separation_deg=math.degrees(d),fit_deg=math.degrees(d)/2,
                error_threshold_deg=math.degrees(d)/4,one_degree_bounds=[2,math.degrees(d)-2])
    return dict(edges=384,two_readings=robust,edge_error=edge_error,max_unit_error=balance,phase_test_error=max([abs(r[2]-2*np.pi/3) for r in ratios]),
                no_pin=closed,drift=ratios,rings=rings)

def scattering():
    # Two lossless gates. Capture an exit on the first or the second gate.
    rows=[]
    for a,b in [(.45,.9),(.72,.86),(2**(-.25),)*2,(.86,.86)]:
        wa=math.sqrt(1-a*a)
        wb=math.sqrt(1-b*b)
        disks=np.arange(128)*2*np.pi/128
        T=np.array([[a,-wa],[wa,a]])
        U=np.array([[b,-wb],[wb,b]])
        assert max(la.norm(k.T@k-EYE) for k in (T,U))<1e-14
        amp=np.ones(len(disks),complex)
        collected=[]
        for n in range(2):
            cont,one=T@np.array([amp,np.zeros_like(amp)])
            cont,two=U@np.array([cont,np.zeros_like(amp)])
            collected.append(np.array([one,two]))
            amp=cont*np.exp(1j*disks)
        seen=np.mean(np.sum(abs(collected[1])**2,axis=0))
        mass=sum(np.sum(abs(t)**2,axis=0) for t in collected)+abs(amp)**2
        assert max(abs(mass-1))<2e-14
        p=a*b
        assert abs(seen-p*p*(1-p*p))<2e-14
        # Infinite outgoing Fourier generating function for each exit history.
        env=np.array([wa,a*wb])
        z=env[:,None]/(1-p*np.exp(1j*disks))
        lab=[]
        for phi in disks:
            src=a*np.exp(1j*phi)
            h,D=marker(half(b+0j),half(src))
            lab.append(phase(D)/h*((1-src)/abs(1-src)).conjugate())
        lab=np.asarray(lab)
        lab/=math.sqrt(np.mean(abs(lab)**2))
        residual=max(abs(env@z/la.norm(env)-lab))
        assert residual<5.e-12
        rows.append(dict(a=a,b=b,neighbor=seen,tail=p**4,lab_error=residual))
    return rows

def traces(modes,angles,quad=24,scale=1.):
    # Three independent radial arclengths with Neumann endpoints.
    # Cosine Ritz basis and Gauss-Legendre integration of the full scalar potential.
    x,w=roots_legendre(quad)
    w=w/2
    x=(x+1)/2
    low,high=2*np.arctanh(np.array([LO,HI])*scale)
    length=high-low
    r=np.tanh((low+length*x)*.5)
    P=np.cos(np.pi*np.outer(x,np.arange(modes)))*math.sqrt(2)
    P[:,0]=1.
    R=np.einsum('ia,ib,i->abi',P,P,w).reshape(modes*modes,quad)
    D=(np.pi*np.arange(modes)/length)**2
    one=np.diag(D)+(R@(-3*np.log1p(-r*r))).reshape(modes,modes)
    I=np.eye(modes)
    const=np.kron(one,np.kron(I,I))+np.kron(I,np.kron(one,I))+np.kron(I,np.kron(I,one))
    product=r[:,None]*r[None,:]
    z=[]
    for i in range(angles//2+1):
        t=2*np.pi*i/angles
        cost=1.5*np.log(1-2*product*math.cos(t)+product**2)
        pair=(R@cost@R.T).reshape((modes,)*4).transpose(0,2,1,3).reshape(modes**2,modes**2)
        H=const+np.kron(pair,I)+np.kron(I,pair)
        spec=la.eigvalsh((H+H.T)*.5)
        z.append(float(np.exp(-spec).sum()))
    z=np.array(z+z[-2:0:-1])
    coeff=np.fft.rfft(z).real
    coeff=coeff/coeff[0]
    lower,upper=[6*w/(1+4*w+w*w) for w in [(LO*scale)**4,(HI*scale)**4]]
    assert lower<coeff[2]<upper
    assert np.all(np.diff(coeff[0:26:2])<0) and coeff[24]>0
    return dict(scale=scale,bounds=[lower,upper],modes=modes,angles=angles,quad=quad,constant=z.mean(),first=coeff[2],
                second=coeff[4],coeff=coeff[0:26:2].tolist(),zero=z[0],half=z[angles//2])

def square_target(beta,cut):
    flux=np.arange(-cut,cut+1)
    diag=2*G*G*flux**2+beta
    off=-.5*beta*np.ones(2*cut)
    E=la.eigvalsh_tridiagonal(diag,off)
    return dict(ground=E[0],gap=E[1]-E[0],second=E[2]-E[0])

def step_modes(N,x,cut):
    L=32*N
    r=1-G*math.sqrt(x)
    alpha=-math.log(r)
    pts=max(1024,2**math.ceil(math.log2(55/alpha)))
    W=weight_grid(L,alpha,pts)
    raw=np.fft.rfft(W)
    vals=raw[:cut+1].real/raw[0].real
    assert max(abs(raw.imag))/abs(raw[0])<2e-12
    error=max(abs(vals-eig(r,np.arange(cut+1))))
    assert error<2e-10
    return vals,pts,error

def full_square(N,x,cut,vals,c,seed=1596):
    # Spatial D mixes link occupations. The temporal links penalize
    # nonzero divergence at EACH vertex, without imposing a hard Gauss cut.
    p=np.arange(-cut,cut+1)
    axis=2*cut+1
    shape=(axis,)*4
    dim=axis**4
    cf=np.array(c[:axis])**(2*N)
    M=cf[abs(p[:,None]-p[None,:])]
    flux=np.ix_(p,p,p,p)
    Kdiag=np.ones(shape)
    divfree=np.ones(shape,dtype=bool)
    for i in range(4):
        div=abs(flux[i]-flux[i-1])
        Kdiag*=cf[div]*vals[abs(flux[i])]
        divfree &= div==0
    sqrtK=np.sqrt(Kdiag)
    def apply(v):
        y=v.reshape(shape)*sqrtK
        for _ in range(4):
            y=np.tensordot(y,M,axes=([0],[0]))
        return (y*sqrtK).reshape(-1)
    A=LinearOperator((dim,dim),matvec=apply,dtype=float)
    rng=np.random.default_rng(seed+N+cut)
    T,V=eigsh(A,k=3,which='LA',tol=1.5e-14,v0=rng.normal(size=dim),ncv=min(28,dim))
    T=T[::-1]
    V=V[:,::-1]
    residual=max(la.norm(apply(v)-v*t) for v,t in zip(V.T,T))
    assert residual<1e-12
    E=-np.log(T)/x
    # Five faces per time step on the strip, four temporal, one spatial.
    rate=2*c[1]**(8*N)/x
    ground=E[0]+5*rate
    bad=float(np.sum(V[~divfree.reshape(-1),0]**2))
    return dict(cut=cut,dimension=dim,ground=ground,gap=E[1]-E[0],
                second=E[2]-E[0],outside=bad,residual=residual)


def transfer(c,matched=False):
    target=square_target(1/G**2,24)
    rows=[]
    for N in ((3,5,7,8,9) if matched else (4,6,8,10,12,14,16)):
        x=2*G**2*((10/13) if matched else c[1])**(8*N)
        vals=eig(1-G*math.sqrt(x),np.arange(7))
        mode_check=None
        if N in ((3,5) if matched else (4,6,8)):
            full,pts,err=step_modes(N,x,6)
            assert max(abs(full-vals))<1.e-11
            vals=full
            mode_check=dict(points=pts,err_bound=1.e-11)
        E=-np.log(vals)/x
        lo=full_square(N,x,4,vals,c)
        hi=full_square(N,x,6,vals,c)
        rows.append(dict(N=N,L=32*N,x=x,unit=E[1],ratio=E[2]/E[1],low=lo,high=hi,
                         above_gap=hi['gap']-target['gap'],cut_error=abs(hi['gap']-lo['gap']),
                         check_modes=mode_check,old_clock_multiplier=(c[1]/(10/13))**(8*N)))
    assert abs(hi["gap"]-target["gap"])<.002 and abs(E[1]-G**2/2)<.0001
    return dict(target=target,rows=rows)

def tune(modes,points,quad):
    # Calibrate only the overall size of the reflecting interval.
    lo,hi=.8,1.03
    target=10/13
    for _ in range(6):
        a=traces(modes,points,quad,lo)['first']-target
        b=traces(modes,points,quad,hi)['first']-target
        if abs(b)<1e-10: break
        lo,hi=hi,hi-b*(hi-lo)/(b-a)
    row=traces(modes,points,quad,hi)
    assert abs(row['first']-target)<1e-8
    return row

def paired_trials():
    rows=[]
    for u in [.32,.5,.54]:
        for z in (.125,1.3,5.):
            w=.25
            one=w*(u*u+(1-u)**2)+2*u*(1-u)
            s=sum((z*one)**n/math.factorial(n) for n in range(80))
            pred=math.exp(z*(1+w)/2-2*z*(1-w)*(u-.5)**2)
            assert abs(s/pred-1)<4e-15
            rows.append(dict(u=u,activity=z,tau=w,strength=2*z*(1-w),partition=s))
    return rows

def probe_lower():
    # Comparator in one transverse variable. This is not a full Fock simulation.
    # Neumann linear finite elements, Gaussian weight and the actual phase.
    lo,hi=.25,.5625
    lam=math.pi/3
    def phi(u):
        return -np.angle(1-np.sqrt(u)*np.exp(1j*lam))
    k=(math.sin(lam)/(2*math.sqrt(.5)*(1-2*math.sqrt(.5)*math.cos(lam)+.5)))**2
    def run(g,a,m):
        ell=(g*g+a*k)**.25
        l,h=max(-9.,ell*(lo-.5)),min(9.,ell*(hi-.5))
        y=np.linspace(l,h,m+1)
        x=.5+y/ell
        dx=(h-l)/ell/m
        w=np.exp(-g*(x-.5)**2)
        mid=np.exp(-g*((x[:-1]+x[1:])*.5-.5)**2)
        w[[0,-1]]*=.5
        b=(np.r_[0,mid]+np.r_[mid,0])/(dx**2*w)
        d=a*(phi(x)-phi(.5))**2
        c=-mid/dx**2/np.sqrt(w[:-1]*w[1:])
        # The upper and lower walls matter only for modest a or g. End the
        # auxiliary grid at nine rescaled lengths to avoid tiny tail weights.
        return float(la.eigvalsh_tridiagonal(b+d,c,select='i',select_range=(0,0))[0])
    rows=[]
    for g in (1.,1.e3,1.e5):
        for a in (1.e5,1.e8,1.e11):
            results=[run(g,a,j) for j in (1200,2400)]
            assert min(results)>0
            assert abs(results[-1]-results[0])<.002*max(results)
            rows.append(dict(g=g,a=a,coarse=results[0],fine=results[1],
                             comparator=a*k/(math.sqrt(g*g+a*k)+g)))
    return rows

def centered_quantum():
    """One-particle check, direct Ritz assembly with dynamic u, v and b."""
    import primitive_clock_dynamics as prior
    from unittest.mock import patch
    def compute(H,M,active,lam,Gamma):
        J=.45
        E,V=la.eigh(H,M)
        dim=len(E)
        fixed=prior.unit_phase(.5,lam)
        eye=np.eye(dim)
        mat=np.kron(np.eye(4),np.diag(E-E[0]+2*J)).astype(complex)
        hops=[eye]+[V.T@a@V/fixed for a in active]+[eye]
        for i,A in enumerate(hops):
            j=(i+1)%4
            src=slice(i*dim,(i+1)*dim)
            dst=slice(j*dim,(j+1)*dim)
            mat[dst,src]=-J*A
            mat[src,dst]=-J*A.conj().T
        # Isolate the soft state. Taking the Schur complement avoids differencing
        # large eigenvalues of two separately diagonalized stiff matrices.
        T=np.kron(np.fft.fft(np.eye(4))/2,eye)
        h=T.conj().T@mat@T
        b=h[1:,0]
        e=0.
        for _ in range(4):
            inv=la.solve(h[1:,1:]-e*np.eye(len(b)),b,assume_a='pos')
            e=float(h[0,0].real-np.vdot(b,inv).real)
        resid=la.norm(mat@(T@np.r_[1,-inv])-e*(T@np.r_[1,-inv]))
        S=math.sin(lam)**2/(2*(1.5-math.sqrt(2)*math.cos(lam))**2)
        ratio=Gamma*e/(J*S/4)
        assert resid<1.e-10 and abs(ratio-1)<.002
        return dict(dim=4*dim,strength=Gamma,angle=lam,energy_lift=e,
                    scaled=Gamma*e,target=J*S/4,ratio=ratio,residual=resid)
    with patch.object(prior,'coupling_audit',compute):
        return [prior.pencil(n,2,g,lam=lam,quad=72,coupled=True)
                for lam in [math.pi/3,math.pi/2] for n in [8,12]
                for g in [1.e4,1.e5,1.e6]]

def critical():
    # Independent quadrature, both angular integrals and the leading
    # tilted mixture after eliminating a ring. No finite-N Fock truncation.
    def angular(pts):
        angle=np.arange(pts)*2*math.pi/pts
        D=1.5-math.sqrt(2)*np.cos(angle)
        power=np.sin(angle)**2/(2*D**2)
        mass=np.mean(D**-3)
        w=D**-3/(pts*mass)
        ans=power@w
        assert abs(ans-11/13)<1.e-11 and abs(mass-104)<1.e-10
        return ans,power,w,mass
    coarse=angular(128)
    ans,S,w,mass=angular(512)
    def prediction(N,regime,size):
        L=32*N
        beta=1. if regime=='critical' else L**2
        # W=g^2 + beta * mean(S) / 4. The leading integrated angular
        # weight is proportional to W^(-3/2). Integrate both inverse moments.
        # Apply t=exp(y)/(g^2 + beta * E[S] / 4) to the Laplace integral.
        typical=G*G+beta*ans/4
        ln=np.linspace(-74,math.log(66*typical/G**2),size)
        t=np.exp(ln)/typical
        M=L//4
        fac=np.exp(-(beta/(4*M))*t[:,None]*S)@w
        wt=np.exp(-G*G*t)*fac**M
        # Use the trapezoidal formula with the negligible end terms halved.
        wt[[0,-1]]*=.5
        e=(np.sqrt(t)@wt)/(t**1.5@wt)/4
        return float(e)
    rows=[]
    for regime in ['critical','bare']:
        for N in [1,4,16,64,256,1024,4096]:
            lo,hi=[prediction(N,regime,sz) for sz in (651,1301)]
            assert abs(hi-lo)<2.e-10*hi
            val=hi if regime=='critical' else hi/(32*N)**2
            target=11/104+(G*G/2 if regime=='critical' else 0)
            rows.append(dict(N=N,regime=regime,electric=hi,
                             displayed=val,limit=target))
        assert abs(val-target)<4.e-6
    return dict(normalizer=mass,mean=ans,quadrature_error=abs(ans-coarse[0]),
                critical_shift=ans/8,mixture=rows,quantum=centered_quantum())

def main():
    samples=[traces(3,96),traces(4,128),traces(5,128),traces(6,160,32)]
    matches=[tune(3,96,24),tune(4,128,24),tune(5,144,28)]
    s=matches[-1]['scale']
    independent=traces(6,160,32,s)
    assert abs(independent['first']-10/13)<1.e-6
    assert abs(samples[-1]['first']-samples[-2]['first'])<1.e-6
    displaced=[traces(4,96,24,s+b)['first'] for b in (-.001,.001)]
    assert displaced[0]<10/13<displaced[1]
    obs=dict(critical=critical(),gates=scattering(),pairs=paired_trials(),laboratory=lab_tests(),
             unadjusted=samples,matched=matches,independent=independent,
             displaced=displaced,normal=probe_lower(),
             new_calibration=transfer(samples[-1]['coeff']),
             old_calibration=transfer(matches[-1]['coeff'],matched=True))
    out=BASE/'data'/'winding_selector.json'
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(obs,indent=2,sort_keys=True,allow_nan=False)+'\n')
    print('Gate, axis, spectral, confinement and four-link checks passed.')

if __name__=='__main__':
    main()
