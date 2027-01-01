"""Finite diagnostics for the growing first moment, curvature and logarithmic gauge estimates."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import combinations, product
from math import log, pi, sqrt

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_growing_charge_checks.json"


def conditional_checks(cnt,rng):
    for n,m in product(range(2,9),repeat=2):
        for _ in range(4):
            p=rng.dirichlet(np.ones(n))[:,None]
            q=rng.dirichlet(np.ones(m))[None,:]
            E=lambda A: float(np.sum(A*p*q))
            norm=lambda A: sqrt(E(A*A))
            H=rng.normal(size=(n,m))
            u=np.sum(H*q,axis=1,keepdims=True)-E(H)
            v=np.sum(H*p,axis=0,keepdims=True)-E(H)
            b=H-E(H)-u-v
            ai=u+b
            aj=v+b
            s=rng.normal(size=(1,m))
            t=rng.normal(size=(n,1))
            dv=s-t
            M=np.max(np.abs(dv))
            r=norm(s-E(s))*norm(u)
            w=norm(t-E(t))*norm(v)
            assert abs(E(dv*u*v))<1e-12
            assert abs(E(dv**2*u*v)+2*E(s*v)*E(t*u))<1e-12
            assert abs(E(dv*ai*aj))<=M*norm(b)**2+(r+w)*norm(b)+1e-12
            assert abs(E(dv**2*ai*aj))<=M*M*norm(b)**2+2*M*(r+w)*norm(b)+2*r*w+1e-12
            cnt["conditional_pair_bounds"]+=1


def mul(a,b):
    real=a[...,0]*b[...,0]-np.sum(a[...,1:]*b[...,1:],axis=-1)
    imag=a[...,:1]*b[...,1:]+b[...,:1]*a[...,1:]+np.cross(a[...,1:],b[...,1:])
    return np.concatenate((real[...,None],imag),axis=-1)


def inv(a):
    return a*np.array([1.,-1.,-1.,-1.])


def adj(U,q):
    return mul(mul(U,q),inv(U))


def shift(A,i):
    return np.roll(A,-1,axis=i)


def plaquettes(U):
    P={}
    for i,j in combinations(range(4),2):
        P[i,j]=mul(mul(U[i],shift(U[j],i)),inv(mul(U[j],shift(U[i],j))))
        P[j,i]=inv(P[i,j])
    return P


def curvature(cnt,rng):
    # Periodic probes for all local identities. No thermal samples.
    e=np.eye(4)[0]
    for sigma in [0.005,0.03,0.4,2.0]:
        U=rng.normal(size=(4,4,4,4,4,4))*sigma+e
        U/=np.linalg.norm(U,axis=-1,keepdims=True)
        P=plaquettes(U)
        F={ij:q-np.sum(q*e,axis=-1,keepdims=True)*e for ij,q in P.items()}
        def T(i,G):
            return adj(U[i],shift(G,i))
        def back(i,G):
            return np.roll(adj(inv(U[i]),G),1,axis=i)
        for i,j,k in combinations(range(4),3):
            A,B,C=P[i,j],T(j,P[i,k]),P[j,k]
            X,Y,Z=T(i,P[j,k]),P[i,k],T(k,P[i,j])
            np.testing.assert_allclose(mul(mul(A,B),C),mul(mul(X,Y),Z),atol=1e-13)
            h2=sum(np.sum((s-e)**2,axis=-1) for s in (A,B,C,X,Y,Z))
            dF=T(i,F[j,k])-F[j,k]-(T(j,F[i,k])-F[i,k])+T(k,F[i,j])-F[i,j]
            assert np.all(np.linalg.norm(dF,axis=-1)<=3*h2+1.e-12)
            cnt["cube_bianchi_identities"]+=h2.size
        G=rng.normal(size=U[0].shape)
        for i,j in product(range(4),repeat=2):
            if i==j:
                continue
            left=np.linalg.norm(T(i,back(j,G))-back(j,T(i,G)),axis=-1)
            h=np.linalg.norm(np.roll(P[i,j],1,axis=j)-e,axis=-1)
            right=2*h*np.linalg.norm(shift(np.roll(G,1,axis=j),i),axis=-1)
            assert np.all(left<=right+1.e-12)
            cnt["commutator_bounds"]+=left.size
        def action(A):
            return sum(np.sum(1-p[...,0]) for (i,j),p in plaquettes(A).items() if i<j)
        for i in range(4):
            J=sum(F[i,j]-back(j,F[i,j]) for j in range(4) if i!=j)
            vec=rng.normal(size=U[i].shape)
            vec[...,0]=0
            def price(t):
                W=U.copy()
                q=e+t*vec
                W[i]=mul(q/np.linalg.norm(q,axis=-1,keepdims=True),U[i])
                return action(W)
            diff=(price(1.e-5)-price(-1.e-5))/(2.e-5)
            np.testing.assert_allclose(diff,np.sum(vec*J),atol=1e-6,rtol=1e-7)
            cnt["force_differentials"]+=1

def paths(cnt):
    # Count the base/endpoint multiplicities of actual swaps, both signs.
    for s in (1,2):
        V=list(product(range(-s,s+1),repeat=4))
        N=2*s+1
        for mu in range(3):
            multiplicity=Counter()
            for a in V:
                for y in V:
                    if y[mu]==s:
                        continue
                    length=0
                    for nu in range(mu+1,4):
                        for r in range(min(a[nu],y[nu]),max(a[nu],y[nu])):
                            p=y[:nu]+(r,)+a[nu+1:]
                            multiplicity[p,nu]+=1
                            length+=1
                    assert length<=3*(N-1)
                    cnt["ordered_path_loops"]+=1
            # A face fixes all prefix and suffix coordinates. The number
            # of crossing ordered endpoints is 2*left*(N-left).
            for (p,nu),v in multiplicity.items():
                left=p[nu]+s+1
                assert v==2*left*(N-left)*N**3 and v<=N**5
                cnt["face_multiplicities"]+=1


def radial(M,m):
    # Marked link in axis zero. Group the other two transverse coordinates
    # by squared norm to avoid allocating a full 4D grid.
    y=np.arange(-M,M+1)
    sq=y*y
    freq=np.bincount((sq[:,None]+sq[None,:]).ravel())
    r2=np.nonzero(freq)[0]
    K=(r2[None,:]+sq[:,None]).astype(float)
    total=0.
    phi=lambda u: np.maximum(0.,1-np.log(np.maximum(u,1))/(2*log(M)))
    for a in y:
        d=(phi(K+a*a)-phi(K+(a+1)**2))**2
        for z2,scale in [(K+a*a,1),
                          (K-y[:,None]+0.25+(a+0.5)**2,3)]:
            b=np.sqrt(m*m+z2)-m+1
            assert np.all(1<=b) and np.all(b*b<=1+z2+1.e-10)
            total+=scale*np.sum(d/b**2*freq[r2])
    return total*log(M)


def geometry(cnt):
    for m in (1,4):
        errors=[]
        for M in (8,16,32):
            value=radial(M,m)
            assert 0.<value<100
            errors.append(abs(value-2*pi*pi))
            cnt["radial_grid_sums"]+=1
        assert errors[-1]<errors[0]
    assert abs(8/(2*pi*pi*6*6)-1/(9*pi*pi))<1.e-17


def rank_floor(cnt):
    # Interior link columns of the curl. Rank mod 2 is a lower bound over R.
    for m in range(3,10):
        cells={}
        pivots={}
        for x in product(range(1,m-1),repeat=4):
            for i in range(4):
                v=0
                for j in range(4):
                    if i==j:
                        continue
                    y=x[:j]+(x[j]-1,)+x[j+1:]
                    for z in (x,y):
                        face=(z,min(i,j),max(i,j))
                        v^=1<<cells.setdefault(face,len(cells))
                assert bin(v).count('1')==6
                cnt["interior_curl_columns"]+=1
                while v:
                    a=v.bit_length()-1
                    if a not in pivots:
                        pivots[a]=v
                        break
                    v^=pivots[a]
        assert len(pivots)==4*(m-2)**4-(m-3)**4
        cnt["rank_checks"]+=1


def dirac(cnt,rng):
    # All exterior degrees and three colors on a 2^4 periodic test.
    sites=list(product(range(2),repeat=4))
    e=np.eye(4)[0]
    U=e+0.05*rng.normal(size=(4,2,2,2,2,4))
    U/=np.linalg.norm(U,axis=-1,keepdims=True)
    def operator(A):
        d=np.zeros((16,16,3,16,16,3))
        for mu in range(4):
            rot=adj(A[mu].reshape(16,1,4),np.eye(4)[1:])[...,1:]
            for mask in range(16):
                if mask&(1<<mu):
                    continue
                new=mask|(1<<mu)
                sign=(-1)**bin(mask&((1<<mu)-1)).count('1')
                for j in range(16):
                    d[new,j,:,mask,j^(8>>mu),:]=sign*rot[j].T
                    d[new,j,:,mask,j,:]=-sign*np.eye(3)
        d=d.reshape(768,768)
        return d+d.T
    def field(A):
        z=np.zeros((16,16,3))
        for (i,j),p in plaquettes(A).items():
            if i<j:
                z[(1<<i)|(1<<j)]=p.reshape(-1,4)[:,1:]
        return z.ravel()
    D=operator(U)
    z=field(U)
    assert np.allclose(D,D.T)
    G=plaquettes(U)
    b=(D@z).reshape(16,16,3)
    for i in range(4):
        force=sum(G[i,j]-np.roll(adj(inv(U[j]),G[i,j]),1,axis=j)
                  for j in range(4) if j!=i)
        np.testing.assert_allclose(force.reshape(16,4)[:,1:],b[1<<i],atol=1.e-13)
        cnt["dirac_link_forces"]+=16
    step=1.e-5
    A=U.copy()
    link=(0,0,1,0,1)
    def shifted(t):
        W=A.copy()
        W[link]=mul(np.array([np.cos(t),0.,np.sin(t),0.]),A[link])
        return W
    Ap,Am=shifted(step),shifted(-step)
    Dp,Dm=operator(Ap),operator(Am)
    zp,zm=field(Ap),field(Am)
    for s in (2,7,23):
        I=1j*np.eye(768)/s
        w=np.linalg.solve(D+I,z)
        assert np.linalg.norm(w)<=s*np.linalg.norm(z)
        assert np.linalg.norm(D@w)<=np.linalg.norm(z)+1.e-12
        assert abs((D@z).dot(w).real+z.dot(I@w).real-z.dot(z))<1.e-10
        dw=np.linalg.solve(D+I,(zp-zm-(Dp-Dm)@w)/(2*step))
        ref=(np.linalg.solve(Dp+I,zp)-np.linalg.solve(Dm+I,zm))/(2*step)
        np.testing.assert_allclose(dw,ref,rtol=2.e-6,atol=2.e-8)
        cnt["dirac_inverse_derivative_entries"]+=len(w)


def sorted_triangles(cnt,rng):
    # Two increasing lists, all signs of segment lengths allowed.
    n=3000
    a=rng.integers(-3,4,(n,4))
    b=rng.integers(-6,7,(n,4))
    y=rng.integers(-12,13,(n,4))
    turns=[(axis,point) for point in (b,y) for axis in range(4)]
    areas=np.zeros(n,dtype=int)
    switches=0
    for i in range(1,len(turns)):
        j=i
        while j and turns[j-1][0]>turns[j][0]:
            mu,p=turns[j-1]
            nu,q=turns[j]
            assert p is b and q is y
            head=a.copy()
            for k,h in turns[:j-1]:
                head[:,k]=h[:,k]
            assert np.array_equal(head[:,mu],a[:,mu])
            assert np.array_equal(head[:,nu],b[:,nu])
            for k in set(range(4))-{mu,nu}:
                assert any(np.array_equal(head[:,k],v[:,k]) for v in (a,b,y))
            areas+=abs((p[:,mu]-head[:,mu])*(q[:,nu]-head[:,nu]))
            turns[j],turns[j-1]=turns[j-1],turns[j]
            switches+=1
            j-=1
    assert switches==6 and np.max(areas)<=6*9*18
    assert all(i==j//2 and p is (y if j%2 else b)
               for j,(i,p) in enumerate(turns))
    cnt["shell_triangle_swaps"]+=switches*n


def green_kernel(cnt,rng):
    # Free full-form symbol. Check both products, gradients and curvature
    # channels, with the finite periodic zero mode treated separately.
    ext=np.zeros((4,16,16))
    for i,mask in product(range(4),range(16)):
        if mask&(1<<i):
            continue
        ext[i,mask|(1<<i),mask]=(-1)**bin(mask&((1<<i)-1)).count("1")
    for n in (2,3,4,5):
        k=np.array(list(product(range(n),repeat=4)))[1:]
        g=np.exp(2j*pi*k/n)-1
        D=np.einsum("xi,ijk->xjk",g,ext)
        D+=np.conj(D.transpose(0,2,1)).copy()
        K=D/np.sum(abs(g)**2,axis=1)[:,None,None]
        v=rng.normal(size=(len(k),16,1))+1j*rng.normal(size=(len(k),16,1))
        np.testing.assert_allclose(K@(D@v),v,atol=1.e-12)
        np.testing.assert_allclose(D@(K@v),v,atol=1.e-12)
        cnt["free_kernel_nonzero_frequencies"]+=len(k)


def shell_weights(cnt):
    # The first cutoff is on the squared chord sum. The second weight
    # damps link updates at a fixed distance but leaves the radial tail.
    for lb,m in product((18.,30.,60.,100.),(4,16,64)):
        ell=lb**1.5*np.exp(-lb)
        r=np.arange(0.,4*m*lb+1)
        b=1+r*r/(np.sqrt(m*m+r*r)+m)
        w=b*b*np.exp(np.minimum(0.,np.log(ell)+r/m))
        assert np.all(w<=1+r*r+1.e-7)
        assert np.max(np.abs(np.diff(np.log(w))))<=4/sqrt(m)
        assert np.all(w[r>=3*m*lb]==(b*b)[r>=3*m*lb])
        cnt["reduced_weight_neighbors"]+=len(r)-1


def overlap_coefficients(cnt):
    # Exact unnormalized endpoint overlaps on the cover, with p*R^2
    # integral. Compare the two kinds of noncommuting pairs and the
    # normalized separate losses. Only one direction of distance needed.
    for R in (8,12,20,28):
        x=np.arange(-R,R+1,dtype=np.int64)
        z=x*x
        freq=np.bincount((z[:,None]+z[None,:]).ravel())
        r=np.nonzero(freq)[0]
        P=np.maximum(0,R*R-z[:,None,None]-z[None,:,None]-r[None,None,:])
        def value(a,b):
            return int(np.sum(P[:len(x)-a,:len(x)-b]*P[a:,b:]*freq[r]))
        S=int(np.sum(P*freq[r]))
        D2=value(0,0)+value(1,0)
        O2=value(1,0)+value(1,1)
        A4=D2+O2
        assert D2>O2>0
        assert A4==value(0,0)+2*value(1,0)+value(1,1)
        for a in range(2,min(R,8)+1):
            Q2=value(a,0)+value(a,1)
            # (A4/4 - (1+tau)*Q2/2) / (S * a^2)
            # A4/(2*O2) = 1+tau. Powers of R cancel in this ratio.
            num=A4*(O2-Q2)
            den=4*O2*S*a*a
            assert 3*den<10*num<11*den
            cnt["integer_separated_overlaps"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(217194)
    conditional_checks(cnt,rng)
    curvature(cnt,rng)
    paths(cnt)
    geometry(cnt)
    rank_floor(cnt)
    dirac(cnt,rng)
    sorted_triangles(cnt,rng)
    green_kernel(cnt,rng)
    shell_weights(cnt)
    overlap_coefficients(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite conditional, quaternion and geometry checks only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

