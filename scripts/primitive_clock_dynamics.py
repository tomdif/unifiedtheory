#!/usr/bin/env python3
"""Audits for PRIMITIVE_CLOCK_DYNAMICS.md. Run with assertions enabled."""
import os
for env in ('OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[env]='1'
import math
import json
from pathlib import Path
import itertools
import numpy as np
from scipy import linalg as la, optimize as opt
from scipy.special import roots_legendre
from shape_clock_connection import marker,phase
from shape_plane_maxwell import half
BASE=Path(__file__).resolve().parents[1]
g=.83
R=2.**(-.25)
bLo,bHi=.76,.96
uLo,uHi=.25,.5625

def response():
    # Real laboratory Gaussian overlaps first, then remove the endpoint frames.
    rows=[]
    for a,b in [(.34,.77),(.56,.86),(R,R),(.94,.90),(.98,.91)]:
        count=512
        vals=[]
        for phi in np.arange(count)*(2*math.pi/count):
            z=a*np.exp(1j*phi)
            h,M=marker(half(b+0j),half(z))
            U=phase(M)/h**2*((1-z)/abs(1-z)).conjugate()
            vals.append(h*U)
        p=a*b
        vals=np.asarray(vals)
        m2=np.mean(abs(vals)**2)
        amp=np.fft.fft(vals)/count/math.sqrt(m2)
        powers=abs(amp)**2
        ref=(1-p*p)*p**(2*np.arange(32))
        err=max(abs(powers[:32]-ref))
        assert err<1e-13 and abs(np.sum(powers)-1)<1e-13
        obs=np.fft.fft(abs(vals)**2)/count/m2
        assert max(abs(obs[:32]-p**np.arange(32)))<5.e-13
        rows.append(dict(radii=[a,b],product=p,unit_power=powers[1],second_power=powers[2],
                         raw_unit=powers[1]*m2,lag_one=obs[1].real,lag_two=obs[2].real,
                         upper_error=math.ceil(err*1e14)*1.e-14))
    return dict(angles=count,rows=rows)

def scores(n,step,time,beta=1/g**2):
    # Only one spatial square in this calculation. Open flux cutoff.
    n=np.array(n)
    H=np.diag(2*g**2*n**2+beta)-beta*.5*(abs(n[:,None]-n)==step)
    K=la.expm(-time*H)
    D=np.sqrt(K.diagonal())
    assert min(D)>0
    S=K/D[:,None]/D[None,:]
    return K,(S+S.T)*.5

def recover(S):
    # Use comparisons within each row, without labels or any fixed threshold.
    E=set()
    margin=1.e100
    for i,j in itertools.combinations(range(len(S)),2):
        both=np.minimum(S[i]-S[i,j],S[j]-S[j,i])
        both[[i,j]]=-np.inf
        w=max(both)
        if w<0:
            E.add((i,j))
        margin=min(margin,abs(w))
    return E,margin

def ideal(n,step):
    return set((i,j) for i,j in itertools.combinations(range(len(n)),2)
               if abs(n[i]-n[j])==step)

def shuffle_test(S,n,step,rng,reps):
    for _ in range(reps):
        p=rng.permutation(len(S))
        rows=S[np.ix_(p,p)]
        # Unknown positive slopes, powers and offsets, one choice per row.
        transformed=rng.normal(size=(len(p),1))+rng.uniform(.8,2,(len(p),1))*np.expm1(
            rng.uniform(.3,2,(len(p),1))*rows)
        observed,_=recover(transformed)
        assert observed==ideal(np.asarray(n)[p],step)
    return reps

def distances(size,edges,root):
    seen={root:0}
    while True:
        length=len(seen)
        for a,b in sorted(edges):
            if a in seen and b not in seen: seen[b]=seen[a]+1
            if b in seen and a not in seen: seen[a]=seen[b]+1
        if length==len(seen): return seen

def prime_depth(n):
    out={}
    for p in range(2,n+1):
        count=0
        while n%p==0:
            count+=1
            n//=p
        if count: out[str(p)]=count
    return out

def mutual_two(S):
    A=S.copy()
    np.fill_diagonal(A,-np.inf)
    # Deterministic tie breaking at the second slot.
    selected=np.argsort(-A,axis=1,kind='stable')[:,:2]
    pairs=set((i,int(j)) for i,row in enumerate(selected) for j in row)
    return {(i,j) for i,j in pairs if i<j and (j,i) in pairs}

def local_test(S,n,t,rng):
    J=.5/g**2
    width=2*g*g*(max(n)**2)
    A=math.exp(-(width+2*J)*t)*J*t
    B=math.exp((width+2*J)*t)*2*(J*t)**2
    assert A>B
    near=abs(n[:,None]-n)==1
    far=abs(n[:,None]-n)>1
    assert S[near].min()>=A and S[far].max()<=B
    C=math.exp(-(width+2*J)*t)*(J*t)**2/2
    D=math.exp((width+2*J)*t)*(2*J*t)**3/6
    assert A>B and C>D
    assert S[abs(n[:,None]-n)==2].min()>=C and S[abs(n[:,None]-n)>=3].max()<=D
    err=.49*min(A-B,C-D)
    target=ideal(n,1)
    for _ in range(64):
        noisy=S+rng.uniform(-err,err,S.shape)
        observed=noisy*rng.uniform(.5,2,(len(n),1))+rng.normal(size=(len(n),1))
        assert mutual_two(observed)==target
    adverse=S+np.where(near,-err,err)
    assert mutual_two(adverse)==target
    # With only the near/far margin, endpoints may select one another in their spare slots.
    ends=tuple(sorted([int(np.argmin(n)),int(np.argmax(n))]))
    trap=S.copy()
    trap[ends]=trap[ends[::-1]]=1.e-6
    assert 1.e-6<(A-B)/2 and mutual_two(trap)==target|{ends}
    return dict(lower=A,upper=B,lower_two=C,upper_three=D,extra_from_endpoint_trap=1,
                guarantee=min(A-B,C-D)/2,simulated_noise=err,trials=65,
                observed_low=np.min(S[near]),observed_high=np.max(S[far]))

def heat_test():
    rng=np.random.default_rng(1893)
    n=np.arange(-6,7)
    trials=[]
    vis={}
    shuffles=0
    for step in (1,2,3):
        for time in (.025,.10,.25,.50):
            K,S=scores(n,step,time)
            E,m=recover(S)
            assert E==ideal(n,step)
            shuffles+=shuffle_test(S,n,step,rng,24)
            raw,_=recover(K)
            triples=[(i,j,k) for i,j,k in itertools.combinations(range(len(n)),3)
                     if (j-i)%step==0 and (k-j)%step==0]
            ratio=max(S[i,k]/(S[i,j]*S[j,k]) for i,j,k in triples)
            assert ratio<1
            if time==.25:
                vis[str(step)]=np.round(S,14).tolist()
            trials.append(dict(step=step,time=time,edges=len(E),raw_false=len(raw-E),
                               raw_lost=len(E-raw),rank_margin=m,worst_minor_ratio=ratio))
    assert any(r['raw_false']+r['raw_lost'] for r in trials)
    assert recover(np.eye(13))[0]==set()
    # The original window omits no flux. Removing the middle state creates a false edge.
    incomplete=np.delete(np.arange(len(n)),6)
    S=scores(n,1,.25)[1]
    Ei,_=recover(S[np.ix_(incomplete,incomplete)])
    extra=Ei-ideal(n[incomplete],1)
    assert extra=={(5,6)}
    labels=rng.permutation(np.arange(-36,37))
    base=scores(np.arange(-36,37),1,.0005)[1]
    shuffled=base[np.ix_(labels+36,labels+36)]
    noise=local_test(shuffled,labels,.0005,rng)
    E,margin=recover(shuffled)
    assert E==ideal(labels,1)
    ends=[i for i in range(len(labels)) if sum(i in e for e in E)==1]
    assert len(ends)==2
    dist=distances(len(labels),E,ends[0])[ends[1]]
    assert dist==72 and prime_depth(dist)=={'2':3,'3':2}
    return dict(trials=trials,shuffled_cases=shuffles,missing_origin_false_edge=[-1,1],
                matrices=vis,window=dict(noise=noise,points=len(labels),edges=len(E),margin=margin,
                distance=dist,depth=prime_depth(dist)))

def finite_transfer():
    # First two b values from the exact bend law of COLLECTIVE_SHAPE_MOTION.md.
    rows=[]
    for N in [2,3,4,6,9]:
        threshold=(2/5)**(2*N)
        for factor in (0.,.8,1.,1.25):
            v=threshold*factor
            a=v*(10/13)**(2*N)
            b=(4/13)**(2*N)
            ratio=(a/b)**4
            assert abs(ratio-factor**4)<2e-13
            rows.append(dict(pairs=N,visibility=v,unit_vs_double=ratio))
    return rows

def kinetic_comparison():
    def modes(t):
        a=math.sinh(-math.log(R)-t)
        b=math.sinh(-math.log(R)+t)
        return a+math.sqrt(a*a+2*b*b)
    lo,hi=math.log(R/bHi),math.log(R/bLo)
    t=opt.minimize_scalar(modes,method='bounded',bounds=(lo,hi),options=dict(xatol=1.e-13)).x
    assert .052<t<.055 and modes(0)>modes(t)
    return dict(optimum=t,b=R*math.exp(-t),minimum=modes(t),center=modes(0),
                interval=[lo,hi],ends=[modes(lo),modes(hi)])

def basis_b(count,points):
    # Endpoints of the collective coordinate are Dirichlet.
    z,w=roots_legendre(points)
    b=(bLo+bHi)/2+(bHi-bLo)*z/2
    B=np.polynomial.legendre.legvander(z,count-1)
    deriv=np.polynomial.legendre.legvander(z,count-2)
    rows=[-2*z]
    for i in range(1,count):
        rows.append(-2*z*B[:,i]+i*(deriv[:,i-1]-z*B[:,i]))
    return b,w*(bHi-bLo)/2,(1-z[:,None]**2)*B,np.array(rows).T*2/(bHi-bLo)

def gauss_basis(order,points,strength):
    scale=math.sqrt(strength)
    l,h=max(-9,(uLo-.5)*scale),min(9,(uHi-.5)*scale)
    x,w=roots_legendre(points)
    y=(l+h)*.5+(h-l)*.5*x
    weight=w*(h-l)*.5*np.exp(-y*y)/math.sqrt(math.pi)
    H=np.polynomial.hermite.hermvander(y,order)
    H/=np.sqrt([2**j*math.factorial(j) for j in range(order+1)])
    deriv=np.zeros_like(H)
    deriv[:,1:]=H[:,:-1]*np.sqrt(np.arange(1,order+1)*2)*scale
    return .5+y/scale,weight,H,deriv

def pencil(nb,order,Gamma,lam=math.pi/3,quad=56,coupled=False):
    # Ritz assembly in b, u, v with exact metric cross terms in the integrand.
    # The normal weights factorize at fixed b, so the transverse blocks are Kronecker products.
    bgrid,wb,B,Bd=basis_b(nb,quad)
    limiting=Gamma is None
    if not limiting:
        u,wu,P,Pd=gauss_basis(order,quad,Gamma)
    dim=nb if limiting else nb*(order+1)**2
    M=np.zeros((dim,dim))
    H=np.zeros_like(M)
    R2=np.zeros_like(M)
    if coupled:
        assert not limiting
        active=[np.zeros_like(M,dtype=complex) for _ in range(2)]
    for b,w,f,df in zip(bgrid,wb,B,Bd):
        W=2*w/(1-b*b)
        ff=np.outer(f,f)
        if limiting:
            u=.5
            jac=b/(math.sqrt(u)*(b*b-u))
            density=W*jac*jac
            mobility=1/(4/(1-b*b)**2+8*u/(b*b-u)**2)
            V=-3*math.log((1-u/b**2)**2*(1-b*b)/(1-2*math.sqrt(u)*math.cos(lam)+u))
            H+=density*(mobility*np.outer(df,df)+V*ff)
            M+=density*ff
            continue
        Wt=wu*b/(np.sqrt(u)*(b*b-u))
        def gram(v,a=P,d=P):
            return a.T@((Wt*v)[:,None]*d)
        w0=gram(1)
        e=gram((u-.5)**2)
        d=gram(u,P,Pd)
        e2=gram(u*u,Pd,Pd)
        trans=gram(u/b**2*(b*b-u)**2,Pd,Pd)
        h=gram(-3*np.log((1-u/b**2)/np.sqrt(1-2*np.sqrt(u)*math.cos(lam)+u)))
        h+=trans
        def pair(x):
            return np.kron(x,w0)+np.kron(w0,x)
        M0=np.kron(w0,w0)
        if coupled:
            phase_block=gram(unit_phase(u,lam))
            active[0]+=W*np.kron(ff,np.kron(phase_block,w0))
            active[1]+=W*np.kron(ff,np.kron(w0,phase_block))
        K0=pair(h)-3*math.log(1-b*b)*M0
        # B-site derivative is db/ds times (d/db + 2u/b d/du + 2v/b d/dv).
        db2=(1-b*b)**2/4
        K0+=db2*(2/b)**2*(pair(e2)+np.kron(d.T,d)+np.kron(d,d.T))
        cross=np.kron(np.outer(df,f),pair(d))*db2*(2/b)
        H+=W*(np.kron(ff,K0)+cross+cross.T+db2*np.kron(np.outer(df,df),M0))
        M+=W*np.kron(ff,M0)
        R2+=W*np.kron(ff,pair(e))
    if coupled:
        return coupling_audit((H+H.T)/2,(M+M.T)/2,active,lam,Gamma)
    energies,vecs=la.eigh((H+H.T)*.5,(M+M.T)*.5,subset_by_index=[0,3])
    V=vecs[:,0]
    sq=V@R2@V/2
    return dict(dimension=dim,nb=nb,order=order,strength=Gamma,ground=energies[0],
                gap=energies[1]-energies[0],width=math.sqrt(max(sq,0)),
                scaled_width=None if limiting else math.sqrt(sq*Gamma),
                four_level_trace=float(np.sum(np.exp(-energies))))

def soft_checks():
    refs=[pencil(nb,0,None) for nb in (12,18,24)]
    rows=[]
    for Gamma in (1.e3,1.e4,1.e5,1.e6,1.e7):
        rows.append([pencil(10,2,Gamma),pencil(14,3,Gamma),pencil(18,4,Gamma,quad=72)])
    domain=[]
    for Gamma in (1.e4,1.e5,1.e6,1.e7):
        domain.append([pencil(32,2,Gamma,quad=80),pencil(48,2,Gamma,quad=100),
                       pencil(48,3,Gamma,quad=100)])
    assert abs(refs[-1]['gap']-refs[-2]['gap'])<1e-7
    assert all(abs(x[-1]['scaled_width']-1/math.sqrt(2))<.001 for x in domain)
    assert abs(domain[-1][-1]['gap']-refs[-1]['gap'])<.03
    assert abs(domain[-1][-1]['ground']-refs[-1]['ground'])<.01
    return dict(limit=refs,rows=rows,longitudinal=domain)


def unit_phase(u,lam):
    c=1-np.sqrt(u)*np.exp(1j*lam)
    return c.conjugate()/abs(c)

def coupling_audit(H,M,active,lam,Gamma):
    J=.45
    dim=H.shape[0]
    rows=[]
    for theta in [0.,.9]:
        hc=np.kron(np.eye(4),H+M).astype(complex)
        ref=np.eye(4,dtype=complex)
        fixed=unit_phase(.5,lam)
        for i,mat in enumerate([M,active[0],active[1],M]):
            j=(i+1)%4
            v=-J*np.exp(1j*theta/4)
            block=mat*v
            sr=slice(i*dim,(i+1)*dim)
            dr=slice(j*dim,(j+1)*dim)
            hc[dr,sr]=block
            hc[sr,dr]=block.conj().T
            ref[j,i]=v*(fixed if i in (1,2) else 1.)
            ref[i,j]=ref[j,i].conjugate()
        ev=la.eigvalsh(hc,np.kron(np.eye(4),M))
        ref_G=la.eigvalsh(H,M)
        ref_F=la.eigvalsh(ref)
        d=math.log(sum(np.exp(-ev))/(sum(np.exp(-ref_G))*sum(np.exp(-ref_F))))
        rows.append(dict(strength=Gamma,dimension=4*dim,twist=theta,
                         log_trace_shift=d,scaled=Gamma*d,
                         energy_shift=ev[0]-ref_G[0]-ref_F[0]))
    return rows

def coupled_tests():
    rows=[]
    for Gamma in (1.e3,1.e4,1.e5,1.e6):
        for n in (8,12):
            rows.extend(pencil(n,2,Gamma,coupled=True))
    assert len(rows)==16
    assert all(-.03<r['scaled']<-.02 for r in rows)
    for k in range(0,16,4):
        for j in (0,1):
            assert abs(rows[k+j]['scaled']-rows[k+j+2]['scaled'])<.001
    return rows

def main():
    result=dict(response=response(),heat=heat_test(),finite=finite_transfer(),
                ordinary=kinetic_comparison(),soft=soft_checks(),coupled=coupled_tests())
    out=BASE/'data'/'primitive_clock_dynamics.json'
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(result,indent=2,allow_nan=False,sort_keys=True)+'\n')
    print('Primitive-winding, flux-order and soft-confinement checks passed.')

if __name__=='__main__':
    main()
