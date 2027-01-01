"""Finite reflection, gauge-slice and block replacement diagnostics only."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product, combinations
from fractions import Fraction as F
from math import pi


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_boundary_cooling_checks.json"


def reflection(cnt,rng):
    # Actual positive, symmetric kernels for a finite set of SU(2) slots.
    # Duplicating halves uses the original middle layer on an odd ring.
    slots=rng.normal(size=(7,3,4))
    slots/=np.linalg.norm(slots,axis=2,keepdims=True)
    diff=slots[:,None]-slots[None,:]
    kernels=[]
    for _ in range(2):
        a=rng.uniform(0,4,3)
        S=np.sum(diff**2,axis=-1)@a
        weights=rng.uniform(.15,1.,len(slots))
        T=weights[:,None]*weights[None,:]*np.exp(-S/2)
        assert np.linalg.eigvalsh(T)[0]>-1.e-13
        kernels.append(T)
    def integral(word):
        p=np.eye(len(slots))
        for bit in word:
            p=p@kernels[bit]
        return float(np.trace(p))
    disagree=lambda z: sum(x!=y for x,y in zip(z,z[1:]+z[:1]))
    for n in range(3,13):
        h=n//2
        for z in product((0,1),repeat=n):
            a,b,m=z[:h],z[-h:],z[h:n-h]
            left,right=a+m+a[::-1],b[::-1]+m+b
            assert len(left)==len(right)==n
            assert sum(left)+sum(right)==2*sum(z)
            drops=2*((z[0]!=z[-1])+(not n%2 and z[h-1]!=z[h]))
            assert 2*disagree(z)-disagree(left)-disagree(right)==drops
            assert integral(z)**2<=integral(left)*integral(right)*(1+1.e-11)
            cnt["odd_reflections" if n%2 else "even_reflections"]+=1


def grid(t):
    vertices=list(product(range(t),repeat=4))
    index={x:i for i,x in enumerate(vertices)}
    edges={}
    step=lambda x,i: x[:i]+(x[i]+1,)+x[i+1:]
    for x in vertices:
        for i in range(4):
            if x[i]+1<t:
                edges[x,i]=len(edges)
    D=np.zeros((len(edges),len(vertices)))
    boundary=[]
    for (x,i),e in edges.items():
        y=step(x,i)
        D[e,index[x]]=-1
        D[e,index[y]]=1
        if any(q in (0,t-1) for q in x+y):
            boundary.append(e)
    faces=[]
    for x in vertices:
        for i,j in combinations(range(4),2):
            if x[i]+1<t and x[j]+1<t:
                faces.append((edges[x,i],edges[step(x,i),j],
                              edges[step(x,j),i],edges[x,j]))
    d=np.zeros((len(faces),len(edges)))
    for r,f in enumerate(faces):
        d[r,list(f)]=[1,1,-1,-1]
    return D,d,np.array(boundary),np.array(faces)


def mul(p,q):
    return np.concatenate((p[...,:1]*q[...,:1]-np.sum(p[...,1:]*q[...,1:],axis=-1,keepdims=True),
        p[...,:1]*q[...,1:]+p[...,1:]*q[...,:1]+np.cross(p[...,1:],q[...,1:])),axis=-1)


def inv(p):
    return p*np.array([1,-1,-1,-1])


def expq(a):
    r=np.linalg.norm(a,axis=-1,keepdims=True)
    return np.concatenate((np.cos(r),np.sinc(r/pi)*a),axis=-1)


def logq(q):
    r=np.linalg.norm(q[...,1:],axis=-1,keepdims=True)
    return np.arctan2(r,q[...,:1])/np.where(r==0,1,r)*q[...,1:]


def action(p,Fc):
    a,b,c,d=p[Fc.T]
    word=mul(mul(a,b),inv(mul(d,c)))
    return float(np.sum((word-np.eye(4)[0])**2)/2)


def slice_tests(cnt,rng):
    for t in (2,3,4):
        D,d,B,Fc=grid(t)
        m,n=D.shape
        assert n==t**4 and m==4*(t-1)*t**3
        assert np.count_nonzero(d@D)==0
        Q=np.linalg.qr(D[:,1:],mode="complete")[0][:,n-1:]
        U,R=np.linalg.qr(d@Q)
        # A transforms iid scalar normals to a Gaussian on the Coulomb slice.
        A=np.linalg.solve(R.T,Q.T).T
        np.testing.assert_allclose(D.T@A,0.,atol=1.e-11)
        np.testing.assert_allclose(d@A,U,atol=1.e-11)
        _,s,V=np.linalg.svd(A[B],full_matrices=False)
        V=V[s>1.e-10]
        assert len(V)<=len(B) and len(V)<=m-n+1
        if t==4:
            assert len(V)<m-n+1
        cnt["boundary_projection_ranks"]+=1
        for _ in range(6):
            Z=rng.normal(size=(m-n+1,3))
            Y=V.T@(V@Z)
            x=A@Z
            y=A@Y
            np.testing.assert_allclose(x[B],y[B],atol=1.e-10)
            np.testing.assert_allclose(np.sum((d@y)**2),np.sum(Y**2),atol=1.e-9)
            assert abs(np.sum((d@y)*(d@(x-y))))<1.e-8
            cnt["boundary_projection_samples"]+=1
            for h in (0.01,0.002):
                link,trial=expq(h*x),expq(h*y)
                np.testing.assert_allclose(link[B],trial[B],atol=1.e-12)
                S=action(trial,Fc)
                P=S+np.sum((link-trial)**2)/(t*t)
                scale=h*h*(np.sum(Y**2)+np.sqrt(np.sum(np.sum(x*x,axis=1)**2)))
                assert 0<=P<5*scale
                assert abs(np.sqrt(2*S)-h*np.linalg.norm(d@y))<=20*h*h*np.linalg.norm(np.sum(y*y,axis=1))
                cnt["quaternion_replacements"]+=1
        # Check one full gauge differential, including the three global
        # rotations, whose projected columns must vanish.
        if t<=3:
            l=D.argmin(axis=1)
            r=D.argmax(axis=1)
            a=x*.02
            un=expq(a)
            def gauge(w):
                g=expq(w)
                return logq(mul(mul(g[l],un),inv(g[r])))
            def diff(w):
                return (gauge(1.e-5*w)-gauge(-1.e-5*w))/(2.e-5)
            for w in np.eye(3):
                delta=diff(np.tile(w,(n,1)))
                np.testing.assert_allclose(delta,2*np.cross(w,a),atol=2.e-9)
                np.testing.assert_allclose(D.T@delta,0.,atol=1.e-9)
                cnt["constant_rotation_columns"]+=1
            gmap=np.linalg.qr(D[:,1:],mode="reduced")[0]
            root=np.eye(n)[:,1:]
            mean=root-root.mean(axis=0)
            def projected(Basis):
                cols=[]
                for v in Basis.T:
                    for c in np.eye(3):
                        cols.append((gmap.T@diff(v[:,None]*c)).ravel())
                return np.stack(cols,axis=1)
            G1,G2=projected(root),projected(mean)
            np.testing.assert_allclose(G1,G2,atol=1.e-9)
            assert np.linalg.slogdet(G1)[0]!=0
            cnt["gauge_differential_columns"]+=G1.shape[1]


def exponents(cnt):
    for j in range(1,500):
        u=F(1,4)+F(j,8000)
        d=(4*u-1+F(1,4))/2
        v=(d+F(1,4))/2
        assert 0<4*u-1<d<v<F(1,4)<u<F(5,16)
        assert 4*u-d<1 and 2*d-2*v<0 and 2*d<F(1,2)
        assert u-F(3,8)<0
        cnt["rational_exponent_sets"]+=1
    assert F(2,3)*F(5,16)==F(5,24)==F(5,4)*F(1,6)
    assert (1-F(3,10))*F(5,24)==F(7,48)


def nested_interfaces(cnt):
    # Periodic 4D grid with four unequal-depth coarse quadrants.
    # Some leaves have genuine interior links, others are all boundary.
    size=13
    leaf=np.full((size,)*4,-1,dtype=int)
    wall=np.zeros_like(leaf,dtype=bool)
    leaf_num=0
    axes=[(0,6),(6,size)]
    for index,outer in enumerate(product(axes,repeat=4)):
        if index%3==0:
            tiles=[outer]
        else:
            tiles=product(*[[(a,(a+b)//2),((a+b)//2,b)] for a,b in outer])
        for box in tiles:
            full=tuple(slice(a,b) for a,b in box)
            inside=tuple(slice(a+1,b-1) for a,b in box)
            assert (leaf[full]==-1).all()
            leaf[full]=leaf_num
            wall[full]=True
            wall[inside]=False
            leaf_num+=1
    assert leaf.min()==0
    shifts=lambda x,i:np.roll(x,-1,axis=i)
    free=[(~wall)&(~shifts(wall,i))&(leaf==shifts(leaf,i)) for i in range(4)]
    assert all(f.any() for f in free)
    for i,j in combinations(range(4),2):
        split=(leaf!=shifts(leaf,i))|(leaf!=shifts(leaf,j))|(leaf!=shifts(shifts(leaf,i),j))
        changed=free[i]|shifts(free[j],i)|shifts(free[i],j)|free[j]
        assert not (split&changed).any()
        cnt["nested_seam_faces"]+=int(split.sum())
        cnt["nested_free_faces"]+=int(changed.sum())
    b=F(1,4)
    for n in range(48):
        assert F(1,3)-b==F(1,12)*F(1,4)**n
        assert 3*b<1 and 6*b-1<3*b
        b=(1+b)/4
        cnt["exact_recursion_depths"]+=1
    assert F(2,9)==F(4,3)*F(1,6)
    assert F(7,10)*F(2,9)==F(7,45)


def cubic_summation(cnt,rng):
    for n in range(2,20):
        U=rng.normal(size=(n,3))
        B=rng.normal(size=(n-1,4,3))
        # Products in cyclic traversal order, including reversed edges.
        B[:,2:]*=-1
        Q=sum(np.cross(B[:,j,:],B[:,k,:]) for j,k in combinations(range(4),2))
        s1=np.sum(np.diff(U,axis=0)*Q)
        s2=U[-1]@Q[-1]-U[0]@Q[0]-np.sum(U[1:-1]*np.diff(Q,axis=0))
        assert abs(s1-s2)<1.e-10
        cnt["cubic_boundary_summations"]+=1


def capacity(cnt,rng):
    # Two independent quaternion words, random axes. Deterministic checks
    # of the smaller-vector estimate and of the exact rotation identity.
    n=10000
    P=rng.normal(size=(2,n,4))
    P/=np.linalg.norm(P,axis=-1,keepdims=True)
    e=rng.normal(size=(n,3))
    e/=np.linalg.norm(e,axis=-1,keepdims=True)
    u=np.column_stack([np.zeros(n),e])
    bracket=np.linalg.norm(mul(mul(P,u),inv(P))-u,axis=-1)
    sine=np.linalg.norm(np.cross(P[...,1:],e),axis=-1)
    np.testing.assert_allclose(bracket,2*sine,atol=2.e-14)
    cross=np.linalg.norm(np.cross(P[0,:,1:],P[1,:,1:]),axis=-1)
    norm=np.linalg.norm(P[...,1:],axis=-1)
    assert np.all(cross/norm.max(axis=0)<=2*sine.max(axis=0)+1.e-13)
    cnt["capacity_direction_pairs"]+=n
    # Integrate the uncut continuum flux on the faces of unit cells.
    # Reflection/permutation invariance reduces the 4D set of cells.
    from functools import lru_cache
    t,w=np.polynomial.legendre.leggauss(20)
    grid=np.stack(np.meshgrid(t,t,t,indexing="ij"),axis=-1).reshape(-1,3)/2
    weights=np.einsum("i,j,k->ijk",w,w,w).ravel()/8
    @lru_cache(None)
    def face(a,b):
        r2=a*a+np.sum((grid+np.array(b))**2,axis=1)
        return float(np.sum(weights*a/r2**2)/(2*pi**2))
    for y in product(range(4),repeat=4):
        if tuple(sorted(y))!=y:
            continue
        total=0.
        for i in range(4):
            b=y[:i]+y[i+1:]
            total+=face(y[i]+.5,b)-face(y[i]-.5,b)
        assert abs(total-int(sum(y)==0))<1.e-10
        cnt["unit_flux_cells"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(298141)
    reflection(cnt,rng)
    slice_tests(cnt,rng)
    exponents(cnt)
    nested_interfaces(cnt)
    cubic_summation(cnt,rng)
    capacity(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"finite reflection kernels, boundary projections, group identities, flux and scale algebra only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

