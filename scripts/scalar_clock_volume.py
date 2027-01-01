#!/usr/bin/env python3
"""Check the scalar, screen, Weyl and mass readings in SCALAR_CLOCK_VOLUME.md.

The collective-wave cell is an independent assembly of the repository cell.
Frozen site controls are clamped tests. They do not simulate a four-sphere.
Run from the repository or the reproduction folder.
"""
import os
for name in ("VECLIB_MAXIMUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[name]="1"
import itertools
import math
import json
from pathlib import Path
import numpy as np
from scipy.linalg import eigh,expm
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from tensor_chiral_lapse_bracket import matrix_a,symbol
from tensor_chiral_cone_selection import PAULI

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"data"/"scalar_clock_volume.json"


def br(A,B):
    return A@B-B@A


def sites(n):
    return list(itertools.product(range(n),repeat=3))


def inside_spin():
    # Direct 128 by 128 spin-half matrix assembly. K7 tests degree six
    # and the all-to-all analytic counterexample, not a spatial continuum.
    n=7
    S=.5
    k=.25
    dim=2**n
    def site(op,i):
        return np.kron(np.eye(2**i),np.kron(op/2,np.eye(2**(n-i-1))))
    X,Y,Z=[[site(s,i) for i in range(n)] for s in PAULI]
    h=-k/S*sum(X[i]@X[j]+Y[i]@Y[j] for i,j in itertools.combinations(range(n),2))
    q=sum(Z)/np.sqrt(S)
    assert np.linalg.norm(br(q,h)) < 1.e-11
    start=np.ones(dim,dtype=complex)/np.sqrt(dim)
    times=[0,math.pi/8,math.pi/4]
    waves=[expm((-1j*t/k)*h)@start for t in times]
    rows=[]
    for gain in (.037,1.,17.):
        y=gain*Y[0]/np.sqrt(S)
        rotation=1j*br(q,y)
        kick=br(y,br(h,y))
        np.testing.assert_allclose(rotation,gain*X[0]/S,atol=2.e-13)
        np.testing.assert_allclose(kick,gain**2*k/S**2*X[0]@sum(X[1:]),atol=2.e-12)
        for state,t in zip(waves,times):
            r=float(np.vdot(state,rotation@state).real)
            c=float(np.vdot(state,kick@state).real)
            ratio=c/r**2
            expected=6*k*(1+np.cos(2*t)**5)/(2*np.cos(t)**12)
            assert abs(ratio/expected-1)<2.e-12
            rows.append(dict(gain=gain,kappa_time=t,relative_to_polarized=round(ratio/(6*k),10)))
    return dict(spin=S,degree=n-1,hilbert_dimension=dim,aligned=6*k,rows=rows)


def switch_cell():
    # Positive-direction reference edges. Replace 4-5,6-7 by 4-6,5-7
    # along x at y=z=4, with the quantum switch probability.
    n=12
    k=.25
    p=(1-.31/math.hypot(.31,.8))/2
    nodes=sites(n)
    lookup={x:i for i,x in enumerate(nodes)}
    edges=[]
    for i,x in enumerate(nodes):
        for j in range(3):
            choices=[(1,1.)]
            if j==0 and x[1:]==(4,4):
                if x[0] in (4,6):
                    choices=[(1,1-p)]
                if x[0] in (4,5):
                    choices.append((2,p))
            for step,w in choices:
                y=list(x)
                y[j]=(y[j]+step)%n
                edges.append((i,lookup[tuple(y)],k*w,np.eye(3)[j]*step))
    B=coo_matrix((np.tile([-1.,1.],len(edges)),(np.repeat(np.arange(len(edges)),2),
                np.array([[i,j] for i,j,w,v in edges]).ravel())),
                shape=(len(edges),len(nodes))).tocsr()
    w=np.array([x[2] for x in edges])
    dx=np.array([x[3] for x in edges])
    K=B.T@B.multiply(w[:,None])
    np.testing.assert_allclose(K.diagonal(),6*k,atol=1.e-13)
    rhs=-B.T@(w[:,None]*dx)
    corrector=np.zeros_like(rhs)
    corrector[1:]=spsolve(K[1:,1:].tocsc(),rhs[1:])
    strain=dx+B@corrector
    D=strain.T@(w[:,None]*strain)/len(nodes)
    ref=np.array([.2502248847171456,.25,.25])
    np.testing.assert_allclose(D,np.diag(ref),atol=1.e-12,rtol=1.e-12)
    chi=1/(6*k)
    A=D/chi
    det=math.sqrt(np.linalg.det(A))
    lapse=math.sqrt(det*chi)
    volume=chi*lapse
    return dict(cell=len(nodes),p=p,weighted_degree=6*k,stiffness=np.diag(D).tolist(),chi=chi,
                cone_eigenvalues=np.diag(A).tolist(),speed_product=det,
                lapse=lapse,spatial_density=volume,four_density=det*chi**2,
                metric_diag=[-lapse**2,*(lapse**2/np.diag(A))])


def local_pulse_test():
    # The two flag sectors are simple 6-regular graphs on 8 sites.
    # An off-diagonal flag Hamiltonian does not commute with either projector.
    n=8
    dim=2**n
    k=.25
    def lift(j,i):
        return np.kron(np.eye(2**i),np.kron(PAULI[j],np.eye(2**(n-i-1))))
    X,Y,Z=[[lift(j,i) for i in range(n)] for j in range(3)]
    hs=[]
    for mask in (1,2):
        h=np.zeros((dim,dim),complex)
        for i,j in itertools.combinations(range(n),2):
            if i^mask != j:
                h-=k/2*(X[i]@X[j]+Y[i]@Y[j])
        hs.append(h)
    H=np.block([[hs[0],-.23*np.eye(dim)],[-.23*np.eye(dim),hs[1]]])
    R=np.kron(np.eye(2),sum(Z)/math.sqrt(2))
    assert np.linalg.norm(br(R,H))<1.e-11
    errors=[]
    # At spin 1/2, independent sign reversals of X on the possible
    # neighbors suffice. Eight Walsh sign patterns cancel pair cross terms.
    patterns=np.ones((8,dim))
    for p in range(8):
        for j in range(1,n):
            if (bin(p & j).count('1')%2)==1:
                patterns[p]*=Z[j].diagonal().real
    patterns=np.tile(patterns,(1,2))
    mask=patterns.T@patterns/8
    for gain in (.32,3.7):
        y=gain*np.kron(np.eye(2),Y[0])/math.sqrt(2)
        rot=1j*br(R,y)
        kick=br(y,br(H,y))
        R2=rot@rot
        C2=kick@kick
        rotated=mask*C2
        np.testing.assert_allclose(R2,gain**2*np.eye(dim*2),atol=1.e-10)
        target=6*k*k*gain**4*np.eye(dim*2)
        errors.append(float(abs(rotated-target).max()))
        assert errors[-1]<1.e-10 and abs(C2-target).max()>.01*gain**4
    return dict(sites=n,dimension=2*dim,patterns=8,calibrated_inverse=6*k,
                worst_operator_entry_error=max(errors))


def cone_read(E):
    # The unchanged chiral symbol, read by a pair of symmetric band
    # energies on each axis and each pair sum. A common shift drops out.
    shift=np.array([.03,.05,-.04])
    def length2(z):
        p=np.sin(.19*z)
        h=matrix_a(p,E,E)+(shift@p)*np.eye(4)
        ev=np.linalg.eigvalsh(h)
        return ((ev[-1]-ev[0])/(2*np.sin(.19)))**2
    axes=np.eye(3)
    G=np.diag([length2(v) for v in axes])
    for i,j in itertools.combinations(range(3),2):
        G[i,j]=G[j,i]=(length2(axes[i]+axes[j])-G[i,i]-G[j,j])/2
    return G


def read_mass(nr,frames):
    # Unknown static Hermitian hopping terms can be inhomogeneous.
    # Change ONLY the proper mass. Use the on-site Clifford component
    # of the change in the generator, not a spatially global spectral gap.
    n=len(nr)
    J=np.kron([[0,1],[1,0]],np.eye(2))
    rng=np.random.default_rng(3111)
    A=rng.normal(size=(4*n,4*n))+1j*rng.normal(size=(4*n,4*n))
    base=.002*(A+A.conj().T)
    multipliers=[]
    for m in (.52,1.37):
        H=base.copy()
        for i,N in enumerate(nr):
            sl=slice(4*i,4*i+4)
            H[sl,sl]+=N*symbol(np.array([.21,-.34,.82]),frames[i],frames[i],m,.15)
        multipliers.append(H)
    delta=(multipliers[1]-multipliers[0])/(1.37-.52)
    return np.array([np.trace(J@delta[4*i:4*i+4,4*i:4*i+4]).real/4 for i in range(n)])


def screen(q):
    # Reconstruct V, q^-1 and the quartic pin by product Gauss-Hermite.
    z,w=np.polynomial.hermite.hermgauss(4)
    idx=np.array(list(itertools.product(range(4),repeat=3))).T
    weights=np.prod(w[idx],axis=0)
    ev,U=eigh(q)
    A=np.prod(ev)**.5
    y=U@(z[idx]/np.sqrt(ev)[:,None])
    amp=A/np.pi**.75
    norm=amp**2*np.sum(weights)/A
    fourth=amp**4*np.sum(weights)/(A*2**1.5)
    inv=2*amp**2*((y*weights)@y.T)/(A*norm)
    assert abs(fourth*(2*np.pi)**1.5/norm**3-1)<3.e-12
    return norm,inv


def inhomogeneous():
    side=5
    nodes=sites(side)
    n=len(nodes)
    rng=np.random.default_rng(188593)
    N=np.exp(rng.uniform(-.5,.5,n))
    # Proper inverse spatial coframes using arbitrary skew and unequal scales.
    frames=np.eye(3)+.16*rng.normal(size=(n,3,3))
    A=N[:,None,None]*frames
    q=np.linalg.inv(frames.transpose(0,2,1)@frames)
    V=np.sqrt(np.linalg.det(q))
    chi=V/N
    truth=N*V
    G=np.array([cone_read(e) for e in A])
    d=np.sqrt(np.linalg.det(G))
    Vscreen,inv=map(np.array,zip(*(screen(x) for x in q)))
    Nscreen=np.cbrt(d*Vscreen)
    Nmass=read_mass(N,frames)
    cone_defect=np.max(abs(G-Nscreen[:,None,None]**2*inv))
    # Massless scalar with strictly positive spring energy off constants.
    # Lattice cell and Planck constant are set to one.
    grid=np.arange(n).reshape((side,)*3)
    F=np.stack([np.eye(n)[np.roll(grid,-1,axis=j).ravel()]-np.eye(n) for j in range(3)],axis=1)
    K=np.einsum('sia,sij,sjb,s->ab',F,inv,F,N*Vscreen,optimize=True)
    L=K/np.sqrt(np.outer(chi,chi))
    val,U=eigh(L)
    assert abs(val[0])<1.e-11 and val[1]>1.e-3
    val[0]=0.
    # Measured displacement returns are invariant under diagonal similarity.
    gains=10.**rng.uniform(-3,3,n)
    diag=gains/np.sqrt(chi)
    Lsensor=diag[:,None]*L/diag[None,:]
    assert np.max(abs(Lsensor@gains)/gains)<2.e-11
    P=(diag*U[:,0])[:,None]*(U[:,0]/diag)[None,:]
    w=np.diag(P)
    chi_return=chi[0]*w/w[0]
    # Independent kick and symmetry responses of the canonical phase space.
    I=np.eye(n)
    zz=0*I
    J=np.block([[zz,I],[-I,zz]])
    H=np.block([[K,zz],[zz,np.diag(1/chi)]])
    Y=np.hstack([np.diag(gains),zz])
    rotation=Y@J@np.r_[np.zeros(n),np.ones(n)]
    kick=np.diag(Y@J@(Y@J@H).T)
    chi_kick=rotation**2/kick
    errors={name:float(np.max(abs(v/truth-1))) for name,v in {
        'mass':Nmass**4/d,'screen':Nscreen*Vscreen,'return':d*chi_return**2,
        'kick':d*chi_kick**2}.items()}
    assert max(errors.values())<1.e-10 and cone_defect<1.e-10
    filters=[]
    # Triangular time averaging on [0,T] using the exact cosine weights.
    for T in [10.,50.,250.,1250.,6250.]:
        f=np.sinc(np.sqrt(val)*T/(2*np.pi))**2
        w_est=(U*U)@f
        leakage=4/(val[1]*T*T)
        assert np.all(w_est-w>=-1.e-12) and np.max(w_est-w)<leakage
        est=d*(chi[0]*w_est/w_est[0])**2
        err=float(np.max(abs(est/truth-1)))
        bound=(1+leakage/np.min(w))**2-1
        assert err<bound+1.e-10
        filters.append(dict(duration=T,max_relative=err,bound=float(bound)))
    # Two exact failures. Pinning loses the uniform null mode, and an
    # arbitrary scalar wave-function coefficient biases the inferred volume.
    pin=L+.35*I
    assert eigh(pin,eigvals_only=True)[0]>.349
    Z=np.exp(.5*np.cos(np.arange(n)))
    # In a physically dressed action Z multiplies BOTH the mass and the spring.
    Kd=np.einsum('sia,sij,sjb,s->ab',F,inv,F,N*Vscreen*Z,optimize=True)
    Ld=Kd/np.sqrt(np.outer(chi*Z,chi*Z))
    eig,Ud=eigh(Ld)
    wd=Ud[:,0]**2
    dressed=chi[0]*wd/wd[0]
    np.testing.assert_allclose(d*dressed**2/truth,(Z/Z[0])**2,rtol=1.e-11)
    return dict(n=n,gain_span=float(gains.max()/gains.min()),errors=errors,
                max_cone_defect=float(cone_defect),first_positive=float(val[1]),
                min_weight=float(np.min(w)),filter=filters,
                dressed_max_bias=float(np.max(abs(d*dressed**2/truth-1))),
                pinned_smallest=float(eigh(pin,eigvals_only=True)[0]))


def moving_gain():
    # Independent integrations of two ring waves. A positive solution u
    # of the original wave equation with u(0)=1 changes the site gains.
    from scipy.integrate import solve_ivp
    n=9
    j=np.arange(n)
    B=np.eye(n)-np.roll(np.eye(n),1,axis=0)
    K=B.T@B
    e=np.cos(2*np.pi*j/n)
    w=2*np.sin(np.pi/n)
    def factors(t):
        return 1+.08*t+.35*np.sin(w*t)*e, .08+.35*w*np.cos(w*t)*e
    def dynamics(t,z,other):
        q,v=np.split(z,2)
        if not other:
            return np.r_[v,-K@q]
        u,ud=factors(t)
        force=B.T@((u*np.roll(u,1))*(B@q))
        return np.r_[v,-force/u**2-2*ud/u*v]
    times=np.linspace(0,3,151)
    U,Ud=(np.stack(x,axis=1) for x in zip(*(factors(t) for t in times)))
    assert np.min(U)>.6
    err=[]
    # All initial values and velocities in the measured variables.
    for initial in np.eye(2*n):
        paths=[]
        for other in (False,True):
            z=initial.copy()
            if other:
                z[n:]-=Ud[:,0]*z[:n]
            path=solve_ivp(dynamics,(0,3),z,t_eval=times,args=(other,),
                           method='DOP853',rtol=2.e-12,atol=1.e-14)
            assert path.success
            Q,V=np.split(path.y,2)
            paths.append(np.vstack((Q,V)) if not other else np.vstack((U*Q,U*V+Ud*Q)))
        err.append(float(np.max(abs(paths[1]-paths[0]))))
    assert max(err)<1.e-10
    return dict(sites=n,initial_conditions=len(err),times=len(times),worst_error=max(err),
                max_pointwise_scale_fourth=float(np.max(U**4)))


def paired_test():
    # A common orthonormal chart per pair. The signs of the two unit
    # conormals do not affect the quadratic readings. Shifts can be large.
    rng=np.random.default_rng(3118)
    def one():
        F=np.eye(3)+.26*rng.normal(size=(3,3))
        q=F.T@F+.04*np.eye(3)
        lapse=math.exp(rng.uniform(-1,1))
        volume=math.sqrt(np.linalg.det(q))
        chi=volume/lapse
        shift=rng.normal(size=3)*rng.uniform(0,2)
        G=np.zeros((4,4))
        G[0,0]=-lapse**2+shift@q@shift
        G[0,1:]=G[1:,0]=q@shift
        G[1:,1:]=q
        D=math.sqrt(-np.linalg.det(G))*np.linalg.inv(G)
        b=D[0,1:]
        S=D[1:,1:]+np.outer(b,b)/chi
        lam=np.linalg.eigvalsh(q)
        area=np.sqrt(lam[0]*lam[1])
        cost=.25*(sum(lam)+sum(1/lam)-6)
        assert cost+1+1.e-11>=.5*(area+1/area)
        assert abs(D[0,0]+chi)<1.e-10
        assert abs(chi*np.linalg.eigvalsh(S)[0]-area**2)<1.e-10
        eig=np.linalg.eigvalsh(D)
        gap=np.prod(eig[1:]-eig[0])
        assert 8*volume**2<=gap+1.e-10
        return D,b,area,chi
    ratios=[]
    for _ in range(2048):
        X,b,p,c=one()
        Y,d,q,h=one()
        t=np.linalg.svd(np.stack([b,d]))[2][-1]
        Delta=np.linalg.norm(X+Y,ord=2)
        assert c+h<=Delta+1.e-10
        assert p+q<=.5*(c+h+t@(X[1:,1:]+Y[1:,1:])@t)+1.e-10
        assert p+q<=Delta+1.e-10
        ratios.append(float((p+q)/Delta))
    return dict(pairs=len(ratios),max_area_over_defect=max(ratios))


def controls():
    # M in the orthonormal quaternion frame is block diagonal. Rotating
    # back would preserve the norms, areas and eigenvalues computed here.
    rows=[]
    for j in range(7):
        r=2.**(-j)
        t=r*r
        for label in 'ABC':
            E=np.eye(3)
            if label=='B':
                E[:,2]=[math.cos(t),0.,math.sin(t)]
            V=r**3 if label=='C' else r
            M=np.eye(4)*V
            M[1:,1:]=V*E
            D=M.T@np.diag([-1.,1.,1.,1.])@M/np.cbrt(np.linalg.det(M))
            chi=-D[0,0]
            # Invert the measured cone and susceptibility.
            G=cone_read(E)
            d=math.sqrt(np.linalg.det(G))
            N=math.sqrt(d*chi)
            four=d*chi**2
            assert abs(N*chi/V-1)<5.e-8
            assert abs(four/np.cbrt(np.linalg.det(M))-1)<5.e-8
            expected=dict(A=r**(2/3),B=np.cbrt(t/np.sin(t)),C=t)[label]
            assert abs(chi/expected-1)<1.e-12
            # Stable eigenvalues for the screen near the nearly-parallel pair.
            speeds=np.ones(3) if label!='B' else np.array(
                [1+math.cos(t),1.,2*math.sin(t/2)**2])
            lam=(V/chi)**2/speeds
            np.testing.assert_allclose(np.linalg.eigvalsh(G),speeds[::-1],atol=3.e-14,rtol=0)
            area=np.sqrt(lam[0]*lam[1])
            cost=(sum(lam)+sum(1/lam)-6)/4
            defect=2*np.linalg.norm(D,ord=2)
            assert 2*area<=defect+1.e-12 and 2*chi<=defect+1.e-12
            assert cost+1+1.e-10>=.5*(area+1/area)
            if label!='B':
                assert abs(2*area-defect)<1.e-12
            rows.append(dict(model=label,r=r,chi=float(chi),kick=float(1/chi),
                             area=float(area),screen_number=float(cost),pair_norm=float(defect),
                             lapse=N,four_density=float(four)))
    return rows


def cone_turn():
    # Angular response extracted directly from the derivative of a cone
    # representative. K and exp(3 w0 - 2 w1) K share the same turn.
    def frame(w):
        a,b,c,d=w
        return np.array([[a,b,c,d],[-b,a,d,-c],[-c,-d,a,b],[-d,c,-b,a]])
    def symbol_at(w,G,scale):
        O=frame(w)
        K=np.zeros((4,4))
        K[0,0]=-1
        K[1:,1:]=G
        return (math.exp(3*w[0]-2*w[1]) if scale else 1.)*(O.T@K@O)
    def read(w,G,scale):
        K=symbol_at(w,G,scale)
        val,U=eigh(K)
        T=U[:,0]
        assert abs(abs(w@T)-1)<1.e-12 and val[0]<0<val[1]
        P=np.eye(4)-np.outer(T,T)
        volume2=-(w@K@w)*math.sqrt(-np.linalg.det(K))
        ratio=np.prod(val[1:]-val[0])/(8*volume2)
        # The tangent frame is orthonormal. The derivative in each of
        # the three great-circle directions uses a centered stencil.
        step=2.e-5
        total=0.
        for v in frame(w)[1:]:
            plus,minus=(math.cos(step)*w+s*math.sin(step)*v for s in [1,-1])
            dK=(symbol_at(plus,G,scale)-symbol_at(minus,G,scale))/(2*step)
            total+=np.linalg.norm(P@dK@T)**2
        relative=(2*total/np.cbrt(volume2)**2)**2/576
        assert ratio>=1-1.e-10 and relative>=ratio**(4/3)-2.e-8*relative
        return relative
    rng=np.random.default_rng(2004)
    rows=[]
    for j in range(7):
        r=2.**(-j)
        t=r*r
        E=np.eye(3)
        E[:,2]=[math.cos(t),0.,math.sin(t)]
        G=cone_read(E)
        ref=(1+math.cos(t)**2/6)**2/math.sin(t)**(4/3)
        err=0.
        for idx in range(5):
            H=np.ones(4)
            H[:idx]=-1
            for _ in range(3):
                start=rng.normal(size=4)
                w=H*start/np.linalg.norm(start)
                for scale in (True,False):
                    raw=read(w,G,scale)
                    ordinary=read(w,np.eye(3),scale)
                    err=max(abs(raw/ref-1),abs(ordinary-1),err)
        assert err<2.e-6
        rows.append(dict(r=r,A_and_C=1.,B=ref,relative_check_error=float(err)))
    return rows


def run():
    result=dict(spin=inside_spin(),cell=switch_cell(),pulse=local_pulse_test(),
                static=inhomogeneous(),time=moving_gain(),pairs=paired_test(),
                controls=controls(),turn=cone_turn())
    def rounded(x):
        if isinstance(x,dict):
            return {k:rounded(v) for k,v in x.items()}
        if isinstance(x,list):
            return [rounded(v) for v in x]
        if isinstance(x,(float,np.floating)):
            return float(format(x,'.12g'))
        return x
    OUT.parent.mkdir(parents=True,exist_ok=True)
    OUT.write_text(json.dumps(rounded(result),indent=2,allow_nan=False)+'\n')
    print('Passed all scalar calibration, counterexample and paired area controls.')


if __name__=='__main__':
    run()
