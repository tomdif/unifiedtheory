"""Independent response tests for the Airy clock and a possible bond extension.

Requires NumPy, SciPy, SymPy and python-flint. Run from the repository root.
The results distinguish the original endpoint prescription from an added
marked path and an added plaquette interaction. See AIRY_CLOCK_ATTACK.md.
"""
from itertools import combinations
from fractions import Fraction
from math import comb
import json
import numpy as np
import scipy
from scipy.linalg import expm, eigh, det
from scipy.optimize import root
import sympy as sy

from airy_colour import adj, rotate, band, polar, I, orientation_clock
from airy_bond_certificate import REF, ACTIVE, certificate


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def norm(a):
    return float(np.linalg.norm(a))


def close(a,b,tol=1.e-10):
    e=norm(a-b)
    require(e<tol,(e,tol))
    return e


def traceless(a):
    return a-np.trace(a)*I/3


def anti(a):
    return (a-adj(a))/2


def coords(m):
    return np.array([z.imag for z in np.diag(m)]+
                    [v for i,j in combinations(range(3),2) for v in (m[i,j].real,m[i,j].imag)])


def product(steps):
    a=I
    for b in steps:
        a=b@a
    return a


def invert(steps):
    return [adj(w) for w in reversed(steps)]


def harmonic():
    n=3
    h=sum(Fraction(1,i) for i in range(1,n+1))
    r=1+h/(2*(n-1))
    require(r==Fraction(35,24),'harmonic')
    r=sy.Rational(r.numerator,r.denominator)
    raw=[r**(m*(m-1))*sy.I**m for m in range(4)]
    mass=[comb(n,m)*v for m,v in enumerate(raw)]
    z=sum(mass)
    require(z!=0 and mass[1]==3*sy.I,'aggregate')
    v=sy.Matrix([sy.I/z]*3)
    ctr=sy.eye(3)-sy.ones(3)/3
    require(ctr*v==sy.zeros(3,1),'centering')
    return dict(pair_coupling=str(r),raw_plus=list(map(str,raw)),
                aggregate_plus=list(map(str,mass)),partition=str(z),singleton_directional_current=0)


def exact_tangents():
    # Compute the traceless curvature for the two clocks directly from
    # the six pair contractions in the eight-dimensional state space.
    y=sy.Matrix([[0,1],[-1,0]])
    signs=sy.diag(-7,-2,-2,2,-2,2,2,7)
    real=[sy.kronecker_product(*[y if j==k else sy.eye(2) for j in range(3)]) for k in range(3)]
    absflip=sy.Matrix([[0,1],[1,0]])
    shared=sy.I*sum([sy.kronecker_product(*[absflip if j==k else sy.eye(2) for j in range(3)])
                     for k in range(3)],sy.zeros(8))
    ys=sum(real,sy.zeros(8))
    clocks=[shared,sy.I*(ys*signs-signs*ys)]
    t=sy.eye(8)[:,[4,2,1]]
    out={}
    for name,clk in zip(('cover','cube'),clocks):
        for label,g in [('shape',sy.diag(3,2,2,2,2,2,2,3)/2),('uniform',sy.eye(8))]:
            ds=[k*t for k in [clk]+real]
            fs=[]
            for a,b in combinations(ds,2):
                z=a.H*g*b
                f=z-z.H
                fs.append(f-f.trace()*sy.eye(3)/3)
            m=sy.Matrix([[sy.re((a.H*b).trace()) for b in fs] for a in fs])
            key=name+'_'+label
            out[key]=dict(su3_curvature_rank=int(m.rank()),gram_determinant=str(m.det()),
                          space_time_pair_norm_squared=str(m[0,0]),space_pair_norm_squared=str(m[3,3]))
            if label=='shape':
                require(m.det()>0,'not injective')
            if key=='cover_shape':
                require(m[0,0]==sy.Rational(53,3) and m[3,3]==sy.Rational(1,2),'normalization')
    return out


def frame(t,x):
    return band(rotate([q for u in x for q in (t,u)]))


def transport(qs):
    return [polar(adj(b)@a) for a,b in zip(qs,qs[1:])]


def special(w):
    return w*np.exp(-1j*np.angle(det(w))/3)


def original_plaquette(a,b,h):
    q=[np.zeros(4),h*a,h*(a+b),h*b,np.zeros(4)]
    fs=[frame(x[0],x[1:]) for x in q]
    w=special(product(transport(fs)))
    # Same as 1 - Re Tr W/3 with cancellation avoided.
    return norm(w-I)**2/6


def original_weak_field():
    t,x,y,_=np.eye(4)
    out={}
    for lbl,a,b,c in [('xy',x,y,1/12),('tx',t,x,53/18)]:
        rows=[]
        for n in (4,5,6,7,8,9):
            h=2.**(-n)
            w=original_plaquette(a,b,h)
            rows.append(dict(h=h,wilson=w,scaled=w/h**4,ratio=None if not rows else rows[-1]['wilson']/w))
        require(abs(rows[-1]['scaled']/c-1)<1e-4,(lbl,rows[-1]))
        out[lbl]=dict(predicted=c,series=rows)
    return out


T=.25
X=np.array(REF)/4
PATTERN=np.zeros((9,6,3))
for col,(station,v) in enumerate(ACTIVE):
    PATTERN[col,station]=v
ZERO=np.zeros(9)


def path(p,t=T,scale=1.,direction=0):
    # Orient the marked axis along the physical bond. All site endpoints
    # have x=0. All time and reverse reference points stay fixed.
    x=scale*X
    out=x+np.einsum('i,ijk->jk',p,PATTERN)
    seq=np.vstack([out,x[-2::-1]])
    qs=[frame(t,np.roll(z,direction)) for z in seq]
    return transport(qs)


def link(p,**kw):
    return product(path(p,**kw))


def derivative(h=2.e-5,**kw):
    return np.array([anti((link(h*u,**kw)-link(-h*u,**kw))/(2*h)) for u in np.eye(9)])


def gram(zs):
    return np.array([[np.vdot(a,b).real for b in zs] for a in zs])


def reference_sensitivity():
    # Negative controls. Keep the clock at a single value on the entire
    # path and vary only the unscaled internal spatial controls.
    rows=[]
    for t in (0.,.25,.5,1.,np.pi/2,4.,8.,16.,32.,64.):
        s=np.linalg.svd(np.array([coords(z) for z in derivative(t=t)]),compute_uv=False)
        rows.append(dict(t=float(t),maximum=float(s[0]),minimum=float(s[-1])))
    return rows


def chart(cert):
    zs=(4*derivative(1.e-5)-derivative())/3
    j=np.stack([coords(z) for z in zs])
    require(6.58<det(j)<6.60,'differential')
    err=close(gram(zs),np.array(cert['kinematic_gram_approx']),1.e-7)
    phase=zs.trace(axis1=1,axis2=2).imag
    constrained=zs[1:]-zs[0]*((phase[1:]/phase[0])[:,None,None])
    require(np.linalg.eigvalsh(gram(constrained))[0]>.1,'special tangent')
    close(constrained.trace(axis1=1,axis2=2),np.zeros(8))
    ref=path(ZERO)
    close(product(ref),I)
    min_overlap=float(min(np.linalg.svd(adj(frame(T,a))@frame(T,b),compute_uv=False)[-1]
                          for a,b in zip(X[1:],X)))
    # Principal test of whether a shrinking reference stroke is uniform.
    small=[]
    for f in [1,.5,.25,.125,.0625,.03125,.015625]:
        s=np.linalg.svd(np.array([coords(z) for z in derivative(scale=f)]),compute_uv=False)
        small.append(dict(scale=f,sigma_min=float(s[-1]),sigma_max=float(s[0])))
    real=np.array([coords(z) for z in derivative(t=0)])
    require(np.linalg.matrix_rank(real,tol=1.e-8)==3,'zero clock')
    return zs,constrained,j,dict(reference_link_error=norm(product(ref)-I),min_overlap=min_overlap,
              fd_gram_error=err,zero_clock_rank=3,refinement=small,
              constrained_metric_eigenvalues=np.linalg.eigvalsh(gram(constrained)).tolist())


def random_generator(rng):
    a=traceless(anti(rng.normal(size=(3,3))+1j*rng.normal(size=(3,3))))
    return a/norm(a)


def solve_steps(z,j,direction):
    # Relabel the marked bit by a cyclic shift, then solve for real offsets.
    r=np.roll(I,direction,axis=0)
    target=expm(z)
    f=lambda p:coords(anti(adj(target)@link(p,direction=direction)))
    start=np.linalg.solve(j.T,coords(adj(r)@z@r))
    solve=root(f,start,tol=1e-10)
    seq=path(solve.x,direction=direction)
    e=close(product(seq),target,1.e-10)
    require(np.linalg.norm(solve.x)<.25,'outside trial chart')
    return seq,e


def pinned(w):
    # Positive unit edge Laplacians on a ring. Only the first colour moves.
    m=len(w)
    beta=I.reshape(9)/np.sqrt(3)
    pin=np.eye(9)-np.outer(beta,beta.conj())
    H=2*np.eye(9*m,dtype=complex)
    H[:9,:9]+=pin
    for i,l in enumerate(w):
        j=(i+1)%m
        H[9*j:9*(j+1),9*i:9*(i+1)]-=np.kron(l,I)
        H[9*i:9*(i+1),9*j:9*(j+1)]-=np.kron(adj(l),I)
    return H


def ring_hessian(zs,m=40):
    h=pinned([I]*m)
    psi=np.tile(I.ravel(),m)/np.sqrt(m*3)
    close(h@psi,np.zeros(9*m))
    # Operator derivative applied to flat ground vector, in tree gauge.
    v=np.zeros((9*m,len(zs)),complex)
    v[:9,:]=-zs.reshape(len(zs),9).T/np.sqrt(m*3)
    v[-9:,:]=-v[:9,:]
    close(psi.conj()@v,np.zeros(len(zs)))
    response=np.linalg.solve(h+np.outer(psi,psi.conj()),v)
    direct=gram(zs)/(3*m)
    coefficient=direct-(adj(v)@response).real
    predicted=gram(zs)/(3*m*m)
    rel=norm(predicted-coefficient)/norm(predicted)
    require(rel<1e-10,'pin discrepancy')
    eig=eigh(h,eigvals_only=True,subset_by_index=[0,2])
    require(eig[1]>0.0001,'flat gap')
    return dict(m=m,dimension=9*m,flat_gap=float(eig[1]),relative_error=rel,
                predicted_scale=1/(3*m*m),observed_odd_cross_term=float(coefficient[-4,-3]))


def small_plaquettes(j):
    rng=np.random.default_rng(20261218)
    errs=[]
    actions=[]
    dirs=[random_generator(rng) for _ in range(4)]
    for scale in [.08,.04,.02]:
        units=[]
        for i in range(4):
            steps,e=solve_steps(scale*dirs[i],j,i%2)
            units.append(steps)
            errs.append(e)
        # Two positive bonds and two reversed bonds.
        ring=units[0]+units[1]+invert(units[2])+invert(units[3])
        w=product(ring)
        close(det(w),1)
        evals=eigh(pinned(ring),eigvals_only=True,subset_by_index=[0,1])
        fixed=eigh(pinned([I]*39+[w]),eigvals_only=True,subset_by_index=[0,1])
        ge=close(evals,fixed)
        cost=norm(w-I)**2/6
        predicted=2*cost/40**2
        relative=float(abs(evals[0]/predicted-1))
        actions.append(dict(rotation=scale,ground_energy=float(evals[0]),wilson=cost,
                            relative_to_quadratic=relative,tree_gauge_error=ge))
    require(actions[-1]['relative_to_quadratic']<.001 and
            actions[-1]['relative_to_quadratic']<actions[0]['relative_to_quadratic']/8,'response')
    return dict(solved=len(errs),max_link_residual=max(errs),tests=actions)


def free_spectrum(zs):
    # Three differently oriented spatial bonds per cell. Work at nonzero
    # lattice momentum with an assumed quadratic electric term and Gauss law.
    # J converts the internal point variations to a common colour basis.
    g=gram(zs)
    vals,vec=np.linalg.eigh(g)
    whiten=vec@np.diag(1/np.sqrt(vals))@vec.T
    basis=np.einsum('ab,bij->aij',whiten,zs)
    n=len(zs)
    jac=np.zeros((3*n,3*n))
    for i in range(3):
        r=np.roll(I,i,axis=0)
        jac[n*i:n*(i+1),n*i:n*(i+1)]=np.array(
            [[np.vdot(b,r@z@adj(r)).real for z in zs] for b in basis])
    motion=jac.T@jac
    err=[]
    anis=[]
    for p in [[.2,.3,.5],[.67,0,0],[1.7,-2.,.7],[np.pi]*3]:
        d=np.exp(1j*np.array(p))-1.
        khat2=float(np.vdot(d,d).real)
        curl=np.array([[0,-d[2],d[1]],[d[2],0,-d[0]],[-d[1],d[0],0]])
        fac=np.kron(curl,np.eye(n))@jac
        k=adj(fac)@fac
        expected=[0]*n+[khat2]*(2*n)
        err.append(close(eigh(k,motion,eigvals_only=True)/khat2,np.array(expected)/khat2,1.e-8))
        # With a unit microscopic inertia instead, the positive eigenvalues split.
        spec=eigh(k,eigvals_only=True)[n:]/khat2
        anis.append([float(spec[0]),float(spec[-1])])
    return dict(link_dimension=n,longitudinal_null=n,positive_transverse=2*n,
                max_normalized_spectral_defect=max(err),momenta=len(err),
                unit_control_inertia_min_max_ratios=anis)



def transfer_test():
    """Dark-state transfer from measured overlaps, without polar gates in H.

    A singular-value decoupling is used for analysis and efficient time
    integration only. The physical 9x9 Hamiltonian uses M, I and two real
    pulses. The norm estimates include leakage into source and middle.
    """
    from scipy.integrate import solve_ivp
    seq=np.vstack([X,X[-2::-1]])
    fs=[frame(T,x) for x in seq]
    raw=[adj(q)@p for p,q in zip(fs,fs[1:])]
    vals=np.linalg.eigvalsh(product(raw))
    require(np.max(vals)<.019,'direct projection control')
    triples=[np.linalg.svd(a) for a in raw]
    sig=np.stack([r[1] for r in triples])
    min_sigma=float(sig.min())
    results=[]
    for duration in (16,32,64,128):
        # All thirty independent 3-level channels advanced in one solve.
        def generator(t,z):
            a,b,c=z.reshape(3,len(raw),3)
            theta=np.pi*t/(2*duration)
            u,v=sig*np.sin(theta),np.cos(theta)
            return -1j*np.stack([u*b,u*a-v*c,-v*b]).ravel()
        ini=np.zeros((3,len(raw),3),complex)
        ini[0]=1
        sol=solve_ivp(generator,(0,duration),ini.ravel(),method='DOP853',rtol=3.e-12,atol=3.e-14)
        require(sol.success,'ODE')
        a,b,c=sol.y[:,-1].reshape(3,len(raw),3)
        err=np.sqrt(abs(a)**2+abs(b)**2+abs(c-1)**2)
        bound=np.pi/(duration*sig**2)
        require(np.max(err/bound)<1.000001,'transfer bound')
        actual=product([(u*z)@vh for (u,s,vh),z in zip(triples,c)])
        results.append(dict(duration=duration,max_isometry_error=float(np.max(err)),
                          max_error_over_analytic_bound=float(np.max(err/bound)),
                          endpoint_block_spectral_error=float(np.linalg.norm(actual-I,ord=2))))
    # Compare to a full three-register evolution without an SVD on
    # one deliberately chosen short-overlap step.
    index=int(np.argmin(sig.min(axis=1)))
    M=raw[index]
    def full(t,z):
        theta=np.pi*t/(2*duration)
        a,b,c=z.reshape(3,3,3)
        m=M*np.sin(theta)
        return -1j*np.stack([adj(m)@b,m@a-np.cos(theta)*c,-np.cos(theta)*b]).ravel()
    init=np.zeros((3,3,3),complex)
    init[0]=I
    sol=solve_ivp(full,(0,duration),init.ravel(),method='DOP853',rtol=3.e-12,atol=3.e-14)
    require(sol.success,'direct ODE')
    u,_,vh=triples[index]
    check=close(sol.y[:,-1].reshape(3,3,3)[2],(u*c[index])@vh,1e-9)
    # A separate check with smooth endpoint velocities and a fixed time
    # allocation, tuned to spend longer near the smallest instantaneous gap.
    # The linear-sweep bound above is not used for this control.
    def slower(t,z):
        a,b,c=z.reshape(3,len(raw),3)
        s=t/duration
        phi=np.pi*(10*s**3-15*s**4+6*s**5)/2
        theta=np.arctan2(np.sin(phi),.5*np.cos(phi))
        u,v=sig*np.sin(theta),np.cos(theta)
        return -1j*np.stack([u*b,u*a-v*c,-v*b]).ravel()
    smooth=[]
    for duration in (64,128,256):
        sol=solve_ivp(slower,(0,duration),ini.ravel(),method='DOP853',rtol=3.e-12,atol=3.e-14)
        require(sol.success,'shaped ODE')
        a,b,c=sol.y[:,-1].reshape(3,len(raw),3)
        err=np.sqrt(abs(a)**2+abs(b)**2+abs(c-1)**2)
        actual=product([(u*z)@vh for (u,s,vh),z in zip(triples,c)])
        smooth.append(dict(duration=duration,max_isometry_error=float(np.max(err)),
                           endpoint_block_spectral_error=float(np.linalg.norm(actual-I,ord=2))))
    require(smooth[-1]['max_isometry_error']<.005,'smooth transfer')
    return dict(smooth_pulse_numerical=smooth,
                raw_return_eigenvalues=vals.tolist(),max_direct_success_probability=float(vals[-1]**2),
                min_dark_gap=min_sigma,direct_ode_defect=check,experiments=results)


def determinant_test(zs):
    # A supplied parallel determinant line couples through the exterior cube.
    # It penalizes exactly one scalar combination at first order in the phase.
    from itertools import permutations
    eps=np.zeros((3,3,3),complex)
    for i,j,k in permutations(range(3)):
        eps[i,j,k]=(-1)**((i>j)+(j>k)+(i>k))/np.sqrt(6)
    w=link(np.arange(9)/350)
    e=close(np.einsum('ai,bj,ck,ijk->abc',w,w,w,eps),det(w)*eps)
    grad=zs.trace(axis1=1,axis2=2).imag
    r=int(np.linalg.matrix_rank(np.outer(grad,grad),tol=1e-10))
    require(r==1,'phase pin rank')
    return dict(exterior_cube_error=e,phase_hessian_rank=r,
                phase_gradient_norm=float(np.linalg.norm(grad)),phase_derivative0=float(grad[0]))


def main():
    cert=certificate()
    zs,con,j,control=chart(cert)
    result=dict(scope='Airy endpoint obstruction and conditional finite bond extension',
                numpy=np.__version__,scipy=scipy.__version__,sympy=sy.__version__,
                harmonic=harmonic(),tangent=exact_tangents(),clock_ranks=orientation_clock(),
                original_cost=original_weak_field(),chart=control,clock_sensitivity=reference_sensitivity(),
                hessian=ring_hessian(zs),finite_rings=small_plaquettes(j),
                dark_transfer=transfer_test(),determinant=determinant_test(zs),
                u3_spectrum=free_spectrum(zs),su3_spectrum=free_spectrum(con))
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
