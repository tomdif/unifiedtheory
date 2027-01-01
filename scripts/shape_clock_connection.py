#!/usr/bin/env python3
"""Conditional marker experiment for SHAPE_CLOCK_CONNECTION.md.
No input links. The exchange, readout sector, and transfer prescription are choices.
"""
import os
for key in ('OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
import itertools
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp
from numpy.polynomial.hermite import hermgauss
from scipy.integrate import solve_ivp, quad
from scipy.linalg import expm
import gauge_walk_audit as walk
import tensor_two_fiber_shear_vacuum as original

HERE=Path(__file__).resolve().parents[1]
OUTPUT=HERE/'data'/'shape_clock_connection.json'
A,B,C=np.array([[0.,1.],[1.5,1.],[0.,2.]])
STATES=np.array([A,B,C])
ZPLUS=np.array([1.,0.])
YMINUS=np.array([1.,-1j])/np.sqrt(2)
PROBES=np.array([ZPLUS,YMINUS,np.array([1.,1.])/np.sqrt(2),np.array([1.,-1.])/np.sqrt(2)]).T
P=[np.asarray(x,complex) for x in walk.PLUS]


def close(a,b,tol=2.e-12):
    np.testing.assert_allclose(a,b,rtol=0,atol=tol)


def frame(s):
    u,v=s
    assert v>0
    return np.array([[1.,u],[0.,v]])/np.sqrt(v)


def marker(dst,src):
    """Real Gaussian integral. First axis of D labels the arriving mode."""
    J,I=frame(dst),frame(src)
    S=J.T@J+I.T@I
    h=2./np.sqrt(np.linalg.det(S))
    D=2*h*J@np.linalg.solve(S,I.T)
    return h,D


def analytic(dst,src):
    u,v=src
    x,w=dst
    a,b=v+w,x-u
    G=2*np.sqrt(v*w)/(a+1j*b)
    return abs(G),G/abs(G)


def phase(D):
    return complex(D[0,0],D[1,0])


def pair(z):
    return [float(z.real),float(z.imag)]


def rotation(z):
    return np.array([[z.real,-z.imag],[z.imag,z.real]])


def direct_integral(dst,src,order=36):
    # Cartesian quadrature in flat laboratory coordinates. No pair formula.
    x,w=hermgauss(order)
    nodes=np.stack(np.meshgrid(x,x,indexing='ij'),axis=-1).reshape(-1,2)
    J,I=nodes@frame(dst).T,nodes@frame(src).T
    weight=np.outer(w,w).ravel()*np.exp((nodes*nodes).sum(axis=1)
                             -.5*(J*J+I*I).sum(axis=1))/math.pi
    return weight.sum(),2*J.T@(weight[:,None]*I)


def local_tests():
    # The installed shape code computes the carrier stiffness two different ways.
    I=original.shape_stiffness(.83,1.2,1.)
    direct=original.transfer_inertia(.83,1.2,1.)
    close(I,direct)
    src,dst=sp.symbols('u v',real=True),sp.symbols('x w',real=True)
    u,v=src
    x,w=dst
    a,b=v+w,x-u
    D=a**2+b**2
    logh=(sp.log(4*v*w)-sp.log(D))/2
    H=sp.Matrix(2,2,lambda i,j:4*v*w*sp.diff(logh,dst[i],src[j]))
    ref=4*v*w/D**2*sp.Matrix([[a*a-b*b,2*a*b],[-2*a*b,a*a-b*b]])
    assert (H-ref).applyfunc(sp.factor)==sp.zeros(2)
    # Symbolic equality of the orthonormal fiber connection for all positive areas.
    U,V,R=sp.symbols('U V R',positive=True)
    F=sp.Matrix([[1,U],[0,V]])/sp.sqrt(V)
    E=sp.sqrt(R)*F
    metric=E.T*E
    for coord,val in [(U,-1/(2*V)),(V,0),(R,0)]:
        K=E.diff(coord)*E.inv()-E*metric.inv()*metric.diff(coord)*E.inv()/2
        assert (K-sp.Matrix([[0,-val],[val,0]])).applyfunc(sp.simplify)==sp.zeros(2)
    rng=np.random.default_rng(120821)
    maxerr=0.
    for _ in range(96):
        l,r=rng.uniform([-.55,.7],[.55,1.65],(2,2))
        h,d=marker(l,r)
        m,t=direct_integral(l,r,44)
        maxerr=max(maxerr,abs(h-m),np.max(abs(d-t)))
        hh,k=analytic(l,r)
        close(h,hh)
        close(d,h*h*rotation(k))
        # Change of physical charts at both ends by one global unimodular map.
        L=np.array([[1.,.7],[-.3,.79]])
        J,F=frame(l)@L,frame(r)@L
        close(np.linalg.det(L),1.)
        close(2*h*J@np.linalg.solve(J.T@J+F.T@F,F.T),d)
    assert maxerr<2.e-9,maxerr
    loop=1.+0j
    scalar=1.
    tangent=1.+0j
    triangle_integral=1.+0j
    for f,g in ((A,B),(B,C),(C,A)):
        h,d=marker(g,f)
        q,qq=direct_integral(g,f,128)
        close(qq,d,4.e-10)
        close(q,h,4.e-10)
        triangle_integral*=phase(qq)/abs(phase(qq))
        loop*=phase(d)/h**2
        scalar*=h
        mtx=np.array(H.subs({u:f[0],v:f[1],x:g[0],w:g[1]}),float)
        tangent*=phase(mtx)/h**2
    close(loop,(11-2j)/(5*np.sqrt(5)))
    close(tangent,loop**2)
    close(triangle_integral,loop,1.e-9)
    return dict(random_pairs=96,cartesian_error=maxerr,vacuum_stiffness=I,
                transfer_inertia=direct,scalar_overlap_product=scalar,
                primitive_triangle=pair(loop),tangent_triangle=pair(tangent),
                angle_degrees=np.angle(loop,deg=True))


def calibrate(probs):
    z,y,a,b=probs
    mid=(a+b)/2
    assert min(a,b)>1.e-13
    return complex(z-mid,y-mid)/np.sqrt(a*b)


def all_paths(ngeom,edges,ticks,eta):
    """Propagate all positions, all spin paths and all geometry states.
    Geometry depends only on x. The other two coordinate hops are passive.
    edges[t,x] is the forward matrix from x-1 into x, diagonal in geometry.
    """
    L=edges.shape[1]
    sites,perm=walk.lattice(L)
    xs=np.array(sites)[:,0]
    start=sites.index((0,0,0))
    state=np.zeros((len(sites),2,ngeom,4),complex)
    state[start]=PROBES[:,None,:]*eta[None,:,None]
    for t in range(2):
        for j,p in enumerate(P):
            q=perm[j]
            f=state[np.argsort(q)]
            r=state[q]
            if j==0:
                f=f*edges[t,xs,None,:,None]
                r=r*edges[t,xs[q],None,:,None].conj()
            state=np.einsum('ij,njkp->nikp',p,f)+np.einsum('ij,njkp->nikp',np.eye(2)-p,r)
        for x in range(L):
            take=xs==x
            state[take]=np.einsum('ij,nkjp->nkip',ticks[t,x],state[take])
    success=(abs(state)**2).sum(axis=(0,1,2))
    assert max(success)<1+1.e-10
    ports=[]
    for s,r in itertools.product((1,-1),repeat=2):
        j=sites.index((0,2*s%L,2*r%L))
        ps=(abs(state[j])**2).sum(axis=(0,1))
        ports.append((ps,r*calibrate(ps)))
    for _,value in ports:
        close(value,ports[0][1],1.e-10)
    return ports[0][0],ports[0][1],success

def hamiltonian(T,scale):
    assert np.linalg.norm(T-T.conj().T)<1.e-11
    w,V=np.linalg.eigh(T)
    assert w[0]>1.e-8 and w[-1]<=scale+1.e-11
    H=(V*(-np.log(w/scale)))@V.conj().T
    close(expm(-H),T/scale,1.e-11)
    return (H+H.conj().T)/2


class Ring:
    """Pinned three-site real marker kernel with one mobile excitation."""
    def __init__(self,shapes=STATES,copies=3):
        self.b=copies
        m=len(shapes)
        self.config=np.array([(0,i,j) for i in range(m) for j in range(m)])
        self.n=len(self.config)
        # Input is a list of shapes, never a link angle or flux.
        h=np.empty((m,m))
        d=np.empty((m,m),complex)
        for i,j in itertools.product(range(m),repeat=2):
            h[i,j],matrix=marker(shapes[i],shapes[j])
            d[i,j]=phase(matrix)
        self.h=h
        self.d=d
        close(abs(d),h**2)
        self.labels=[]
        D=np.ones(self.n)
        K=np.ones((self.n,self.n))
        self.local=[]
        for axis in range(3):
            v=self.config[:,axis]
            p=self.config[:,(axis-1)%3]
            D*=h[v,p]**copies
            K*=h[v[:,None],v[None,:]]**copies
            self.labels.append((v,p))
            self.local.append((v[:,None],v[None,:]))
        self.T=np.sqrt(D[:,None]*D[None,:])*K
        w,V=np.linalg.eigh(self.T)
        assert w[0]>0
        self.scale=w[-1]
        self.ground=V[:,-1]
        self.H=hamiltonian(self.T,self.scale)
        close(self.H@self.ground,np.zeros(self.n))
        # Geometry observable, with all flux-dependent operations still absent.
        component=0 if np.ptp(shapes[:,0])>1.e-8 else 1
        self.rod=np.diag(shapes[self.config[:,1],component])
        self.speed=np.linalg.norm(self.H@self.rod-self.rod@self.H)
        assert self.speed>1.e-3

    def blocks(self,hand=1,scramble=None,real_only=False):
        # Replace one carrier factor on the temporal edge by its excitation.
        # The exchange of neighboring registers yields d*h for a successful hop.
        d=self.d if hand>0 else self.d.conj()
        if real_only:
            d=abs(d)
        X=np.array([d[v,p]*self.h[v,p] for v,p in self.labels])
        G=np.array([self.T*d[i]/self.h[i] for i in self.local])
        if scramble is not None:
            X*=scramble*np.roll(scramble.conj(),1,axis=0)
            G*=scramble[:,:,None]*scramble.conj()[:,None,:]
        return X,np.array([hamiltonian(T,self.scale) for T in G])


def measure(ring,t,initial,hand=1,raw=False,scramble=None,real_only=False,full=True):
    X,H=ring.blocks(hand,scramble,real_only)
    if not raw:
        X=X/abs(X)
    if scramble is not None:
        initial=scramble[0]*initial
    V=np.array([expm(-1j*t*h) for h in H])
    def course(j):
        out=X[1] if j==1 else X[0].conj()
        return V[0]@(out.conj()*(V[j]@(out*initial)))
    a,b=course(1),course(2)
    z=np.vdot(b,a)/np.linalg.norm(a)/np.linalg.norm(b)
    record=dict(signal=pair(z),visibility=float(abs(z)))
    if full:
        ps,seen,success=all_paths(ring.n,np.stack([X,X]),np.stack([V,V]),initial)
        close(seen,z)
        close(ps[2:],[(np.linalg.norm(a)**2)/32,(np.linalg.norm(b)**2)/32])
        if not raw:
            close(success,np.ones(4))
            close(complex(32*ps[0]-1,32*ps[1]-1),z)
        record.update(probabilities=ps.tolist(),survival=success.tolist())
    return z,record


def quantum_tests():
    g=Ring()
    a,b=3,6  # configurations (A,B,A), (A,C,A)
    single=np.eye(g.n,dtype=complex)
    eta=(single[a]+1j*single[b])/np.sqrt(2)
    def pulled(hand):
        X,H=g.blocks(hand)
        R=X/abs(X)
        lhs=R[1].conj()[:,None]*H[1]*R[1][None,:]
        rhs=R[0][:,None]*H[2]*R[0].conj()[None,:]
        return lhs,rhs,lhs-rhs
    K,L,D=pulled(1)
    close(pulled(-1)[2],D.conj())
    slope=np.vdot(eta,((D-D.conj())/2)@eta).real
    close(slope,D[b,a].imag)
    assert abs(slope)>1.e-4
    # With the other site fixed, real and imaginary parts of the transfer
    # at these two configurations reconstruct the same marker triangle.
    R=g.d[:,0]/abs(g.d[:,0])
    ix=g.local[1]
    X=g.config[:,1]
    TG=R[X].conj()[:,None]*(g.T*g.d[ix]/g.h[ix])*R[X][None,:]
    close(TG[b,a]/abs(TG[b,a]),(11-2j)/(5*np.sqrt(5)))
    assert np.linalg.norm(K-L)>0
    def odd(t,geometry=g,wave=eta,real_only=False):
        def read(hand):
            return measure(geometry,t,wave,hand,real_only=real_only,full=False)[0]
        return (read(-1).imag-read(1).imag)/(2*t)
    short=[]
    for dt in (.08,.04,.02,.01,.005,.0025):
        # Symmetric time difference cancels the even part.
        est=(odd(dt)+odd(-dt))/2
        short.append(dict(t=dt,slope=est,error=abs(est-slope)))
    assert short[-1]['error']<1.e-4 and short[-1]['error']<short[0]['error']/500
    # A real, reflection-even ground state has no signed mean. Visibility
    # can still fall. The quadratic coefficient is an independent test.
    predicted=np.linalg.norm(D@g.ground)**2/2
    dt=.0008
    z0=measure(g,dt,g.ground,full=False)[0]
    close(z0.imag,0)
    close((1-z0.real)/dt**2,predicted,1.e-6)
    assert predicted>1.e-7
    T=.45
    rng=np.random.default_rng(18293)
    gauge=np.exp(2j*np.pi*rng.uniform(size=(3,g.n)))
    cases={}
    err=0.
    for raw in [False,True]:
        for hand in [-1,1]:
            z,row=measure(g,T,eta,hand,raw)
            zg,other=measure(g,T,eta,hand,raw,gauge)
            err=max(err,abs(zg-z))
            close(zg,z)
            close(other['probabilities'],row['probabilities'])
            cases[('swap' if raw else 'polar')+str(hand)]=row
    ground=measure(g,T,g.ground)[1]
    close(ground['signal'][1],0.)
    frozen=measure(g,0.,eta)[0]
    close(frozen,1.)
    real=odd(T,real_only=True)
    close(real,0.)
    # A single vertical geodesic, then a tilted geodesic (a semicircle).
    flat=[]
    for line in (np.array([[0.,1.],[0.,2.],[0.,4.]]),
                 np.array([[0.,1.],[.8,.6],[-.6,.8]])):
        val=odd(T,Ring(line))
        close(val,0.)
        flat.append(val)
    reversed_signal=odd(T,Ring(STATES*np.array([-1,1])))
    close(reversed_signal,-odd(T))
    # Compare what happens to a geometry superposition when the marker
    # propagates at two distinct sites. Choose a diagonal shape readout.
    def rod_at(H):
        v=expm(-1j*T*H)@eta
        return np.vdot(v,g.rod@v).real
    rod=[rod_at(g.H),rod_at(K),rod_at(L)]
    assert abs(rod[1]-rod[0])>1.e-4
    # Compare the same branch with the opposite circular excitation.
    other_rod=rod_at(pulled(-1)[0])
    assert abs(rod[1]-other_rod)>1.e-4
    # A change of a bare geometric eigenvalue would not test coupling.
    # An off-diagonal entry of the source-frame transfer around a shape
    # triangle tests curvature before applying the logarithm.
    source_angle=np.angle(TG[b,a])
    assert abs(source_angle)>1.e-3
    close(expm(-K),TG/g.scale)
    # Pin both spectator sites to A. The log of this marked transfer
    # cannot be real, since the transfer itself has an imaginary entry.
    ix=np.array([0,3,6])
    Tpin=TG[np.ix_(ix,ix)]
    Hpin=hamiltonian(Tpin,g.scale)
    lower=np.linalg.norm(Tpin.imag,2)/g.scale
    observed=np.linalg.norm(Hpin.imag,2)
    assert observed>=lower>1.e-5
    # Independent random geometry vectors and local basis rephasings.
    random_states=0
    for _ in range(20):
        psi=rng.normal(size=g.n)+1j*rng.normal(size=g.n)
        psi/=np.linalg.norm(psi)
        for raw in (False,True):
            z=measure(g,T,psi,1,raw)[0]
            zg=measure(g,T,psi,1,raw,gauge)[0]
            err=max(err,abs(z-zg))
            close(z,zg)
            random_states+=1
    assert abs(odd(T))>1.e-4
    return dict(geometry_states=g.n,copies=g.b,geometry_transfer_eigenvalues=np.linalg.eigvalsh(g.T).tolist(),
                geometry_motion_commutator=g.speed,rod_mean_free_plus_minus=rod,
                opposite_hand_positive_branch=other_rod,source_triangle_angle=source_angle,
                pinned_time_transfer_bound=lower,pinned_log_response=observed,
                bare_ground_symmetry=ground,visibility_coefficient=predicted,
                observed_visibility_coefficient=(1-z0.real)/dt**2,
                derivative_predicted=slope,derivative_check=short,walk_time=T,
                cases=cases,gauge_error=err,random_gauge_comparisons=random_states,
                geodesic_odd_responses=flat,real_overlap_odd=real,odd_response=odd(T),
                mirrored_response=reversed_signal,frozen_signal=pair(frozen))

def gowdy_tests():
    """Separate classical control. Solve the reduced equations, with area clock supplied."""
    t0,k=1.2,2
    r0=.45
    rd0=k*np.sinh(r0)
    initial=[r0,rd0,0.]
    def rhs(t,R):
        r,rd,_=R
        return [rd,-rd/t-k*k*np.sinh(r)*np.cosh(r),t*(rd**2+k*k*np.sinh(r)**2)]
    def ivp(sign):
        ode=solve_ivp(rhs,[t0,t0+sign*.72],initial,dense_output=True,
                      rtol=8.e-14,atol=2.e-15,method='DOP853')
        assert ode.success
        return ode.sol
    back,fwd=ivp(-1),ivp(1)
    def sol(t):
        return (fwd if t>=t0 else back)(t)
    def sheet(t,x):
        r=sol(t)[0]
        s=math.cosh(r)+math.cos(k*x)*math.sinh(r)
        return np.array([math.sin(k*x)*math.sinh(r)/s,1/s])
    def flux(t):
        r,rd,_=sol(t)
        return k/2*np.sinh(r)*rd
    # Independently compute vertical Riemann curvature in the 4D metric.
    # The two base-fiber Christoffel blocks are half the logarithmic derivatives.
    def direct(t,x):
        r,rd,_=sol(t)
        g=rotation(np.exp(.5j*k*x))
        s=np.diag(np.exp([r,-r]))
        J=np.array([[0.,-1.],[1.,0.]])
        S=g@s@g.T
        gx=.5*k*t*(J@S-S@J)
        gt=S+t*rd*g@(np.diag([1.,-1.])@s)@g.T
        W=frame(sheet(t,x))
        close(W.T@W,S)
        X=np.linalg.solve(t*S,gx)
        T=np.linalg.solve(t*S,gt)
        R=-(X@T-T@X)/4.
        close(-W@R@np.linalg.inv(W),J*flux(t))
        return float((-W@R@np.linalg.inv(W))[1,0])
    error=0.
    for x,t in itertools.product(np.linspace(0,2*np.pi,7),np.linspace(t0-.6,t0+.6,11)):
        error=max(error,abs(direct(t,x)-flux(t)))
        r,rd,lam=sol(t)
        assert 4*t*abs(flux(t))<=rhs(t,[r,rd,lam])[2]+1.e-11
    expected=direct(t0,0)
    close(expected,rhs(t0,initial)[2]/(4*t0))
    rows=[]
    for h in [.24,.12,.06,.03,.015,.0075,.00375,.001875,.0009375]:
        points=[0,h,2*h,-2*h,-h]
        grid=[[sheet(t0+(i-.5)*h,x) for x in points] for i in range(3)]
        # Scalar amplitude of the actual swap (two local vacuum projections).
        def swap(dst,src):
            v,d=marker(dst,src)
            return v*phase(d)
        edges=np.array([[swap(g[j],g[j-1]) for j in range(5)] for g in grid[:2]])
        ticks=np.array([[swap(g1[j],g0[j]) for j in range(5)]
                        for g0,g1 in zip(grid,grid[1:])])
        ps,z,survive=all_paths(1,edges[:,:,None],ticks[:,:,None,None],np.ones(1))
        close(abs(z),1.)
        # The closed expression for the finite loop uses the two *endpoint*
        # squeezing frames. The true spacetime flux integrates the entire strip.
        rm=sol(t0-h/2)[0]
        rp=sol(t0+h/2)[0]
        angle=lambda r: math.atan(math.cosh(r)*math.tan(k*h/2))
        closed=2*(angle(rp)-angle(rm))
        continuous=k*h*(np.cosh(rp)-np.cosh(rm))
        close(z,np.exp(1j*closed))
        close(continuous,2*h*quad(flux,t0-h/2,t0+h/2)[0])
        estimate=np.angle(z)/(2*h*h)
        rows.append(dict(step=h,read=estimate,abs_error=abs(estimate-expected),
                         integrated_flux=continuous,marker_angle=closed,
                         min_survival=float(min(survive)),probabilities=ps.tolist()))
    assert rows[-1]['abs_error']<1.e-6
    for first,last in zip(rows,rows[1:]):
        ratio=first['abs_error']/last['abs_error']
        assert 3.5<ratio<4.5
    return dict(wave_number=k,center_time=t0,radial_shape=r0,radial_speed=rd0,
                riemann_error=error,reference_curvature=expected,
                constraint_cap=rhs(t0,initial)[2]/(4*t0),convergence=rows)

def disk_control(Bn):
    """No finite shape alphabet. One moving site with both neighbors pinned.
    Compare an infinite positive series with direct invariant disk integration.
    The asymptotic generator here is B (I-T), not a finite-B logarithm.
    """
    Bn=int(Bn)
    assert Bn>=8
    p=1.5*(1-1/Bn)
    norm=(2*p)*(2*p-1)
    prefactor=.5*Bn*(Bn-1)*norm
    # Positive beta series after angular integration. Use 1024 terms.
    n=np.arange(1024,dtype=float)
    factor=np.cumprod(np.r_[1.,(n[:-1]+2)/(n[:-1]+Bn+3)])/((Bn+1)*(Bn+2))
    terms=(n+1)/((n+3)*(n+4))*factor
    total=prefactor*np.sum(terms)
    # Beta(N+2,B) bounds the tail after terms 0..N-1. A B-independent
    # upper estimate using B>=8 avoids floating underflow at large B.
    remainder=prefactor*math.factorial(7)/math.prod(len(n)+i for i in range(2,10))
    lower=Bn*(Bn-1)*norm/(24*(Bn+1)*(Bn+2))
    upper=Bn*norm/(24*(Bn-2))
    assert lower<=total and total+remainder<=upper
    # Independent angular and radial integration. Set the receiver to sqrt(x)
    # by symmetry and integrate the source in its recentered Poincare disk.
    from scipy.special import roots_jacobi,roots_legendre
    y,wy=roots_jacobi(76,Bn-2,0)
    wy=wy/wy.sum()
    x,wx=roots_legendre(88)
    x=(x+1)/2
    wx=wx/2
    offsets=np.sqrt((1+y[:,None])/2)*np.exp(2j*np.pi*(np.arange(144)+.5)/144)
    result=0.
    for X,W in zip(x,wx):
        z=math.sqrt(X)
        w=(z+offsets)/(1+z*offsets)
        source=np.maximum(1-abs(w)**2,0)
        G=np.sqrt((1-X)*source)/(1-z*w)
        f=w*source**1.5
        integral=wy@np.mean((G.conj()-G)*f,axis=1)
        result+=W*z/np.sqrt(1-X)*integral.real
    measured=result*norm*Bn/2
    close(measured,total,3.e-10)
    return dict(B=Bn,temporal_copies=2*Bn,series=total,truncation_bound=remainder,
                independent=measured,disagreement=abs(measured-total),lo=lower,hi=upper)

def main():
    disk=[disk_control(b) for b in (8,16,32,64,128,256,512)]
    assert 0.<.25-disk[-1]['series']<.0021
    result=dict(local=local_tests(),quantum=quantum_tests(),gowdy=gowdy_tests(),
                time_refinement=disk,limit=.25)
    def clean(x):
        if isinstance(x,dict):
            return {k:clean(v) for k,v in x.items()}
        if isinstance(x,list):
            return [clean(v) for v in x]
        if isinstance(x,(float,np.floating)):
            return float(format(x,'.14g'))
        return x
    OUTPUT.parent.mkdir(exist_ok=True,parents=True)
    OUTPUT.write_text(json.dumps(clean(result),indent=2,allow_nan=False)+'\n')
    print('Passed Gaussian, response, quantum evolution, walk, gauge, spacetime and disk controls.')


if __name__=='__main__':
    main()
