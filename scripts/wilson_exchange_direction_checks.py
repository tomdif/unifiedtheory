"""Exact SU(2) cube witness, contour budgets and exchange geometry checks."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from itertools import product, combinations
from flint import fmpz_mat, arb as A, ctx


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_exchange_direction_checks.json"

rng=np.random.default_rng(1287)
def qu(n):
 a=rng.normal(size=(n,4))
 return a/np.linalg.norm(a,axis=1)[:,None]
D=np.diag([1,-1,-1,-1])
def left(q):
 a,b,c,d=q
 return np.array([[a,-b,-c,-d],[b,a,-d,c],[c,d,a,-b],[d,-c,b,a]])
def right(q):return D@left(D@q)@D
def geom(shape):
 d=len(shape)
 pts=list(product(*(range(n) for n in shape)))
 ids={x:i for i,x in enumerate(pts)}
 def step(x,k):return x[:k]+(x[k]+1,)+x[k+1:]
 edges=[]
 faces=[]
 for p in pts:
  dirs=[k for k in range(d) if p[k]<shape[k]-1]
  for i in dirs:edges.append((ids[p],ids[step(p,i)]))
  for i,j in combinations(dirs,2):
    faces.append(tuple(ids[t] for t in (p,step(p,i),step(step(p,i),j),step(p,j))))
 return pts,edges,faces

def design(es,fs,S):
    rows=[]
    for face in fs:
        for j in range(2):
            a,b,c,d=face[j:]+face[:j]
            M=np.zeros((4,len(es),4),dtype=S.dtype)
            def edge(i,k):
                return es.index((min(i,k),max(i,k))),D if i>k else np.eye(4,dtype=S.dtype)
            for mid,sign in [(b,1),(d,-1)]:
                k,U=edge(a,mid)
                l,V=edge(mid,c)
                M[:,k,:]+=sign*right(V@S[l])@U
                M[:,l,:]+=sign*left(U@S[k])@V
            rows.append(M)
    C=np.einsum('ij,ik->ijk',np.eye(len(es),dtype=S.dtype),S)
    return np.concatenate(rows+[C],axis=0).reshape(-1,4*len(es))


def exact_cube(cnt):
    pts,es,fs=geom((2,2,2))
    assert len(pts)==8 and len(es)==12 and len(fs)==6
    g=np.array([[0,-1,2,2],[-2,1,0,-2],[-2,-2,0,1],[2,0,1,2],
                [0,2,-1,-2],[1,-2,0,2],[1,0,2,2],[-3,0,0,0]],dtype=np.int64)
    assert np.all((g*g).sum(1)==9)
    y=np.array([left(D@g[i])@g[k] for i,k in es])
    S=y+[9,0,0,0]
    R=S-2*y
    assert np.all((S*R).sum(1)==0) and np.all((R*R).sum(1)>0)
    M=design(es,fs,S)[:48]
    assert M.shape==(48,48) and np.all(M@R.ravel()==0)
    assert np.max(np.abs(M))<=18
    # Bareiss integer determinant on the first 47 equations, omitting column 0.
    d=int(fmpz_mat(M[:47,1:].tolist()).det())
    assert d==-3433953882000262070865870890297063953661952
    assert d%101==76
    # Independent modular elimination on the same minor.
    p=[[int(i)%101 for i in row] for row in M[:47,1:]]
    a=1
    for k in range(47):
        i=next(i for i in range(k,47) if p[i][k])
        p[i],p[k]=p[k],p[i]
        a=a*p[k][k]*(-1 if i!=k else 1)%101
        inv=pow(p[k][k],-1,101)
        for j in range(k+1,47):
            v=p[j][k]*inv%101
            p[j]=[(x-y*v)%101 for x,y in zip(p[j],p[k])]
    assert a==d%101
    cnt['rank']=47
    return dict(denominator=18,vertices=g.tolist(),determinant=d,mod_101=a)


def residuals(cnt):
    pts,es,fs=geom((2,2,2))
    def edge(L,i,j):
        e=L[es.index((min(i,j),max(i,j)))]
        return e if i<j else D@e
    for _ in range(60):
        X,Y=qu(12),qu(12)
        S=(X+Y)/2
        R=(X-Y)/2
        M=design(es,fs,S)[:48]
        out=(M@R.ravel()).reshape(-1,4)
        for k,f in enumerate(fs):
            for j in range(2):
                a,b,c,d=f[j:]+f[:j]
                def defect(L):
                    return left(edge(L,a,b))@edge(L,b,c)-left(edge(L,a,d))@edge(L,d,c)
                assert np.linalg.norm(out[2*k+j]-(defect(X)-defect(Y))/2)<1e-12
                cnt['diagonal_identities']+=1
        u,v=qu(8),qu(8)
        X=np.array([left(D@u[i])@u[k] for i,k in es])
        Y=np.array([left(D@v[i])@v[k] for i,k in es])
        S=(X+Y)/2
        R=(X-Y)/2
        M=design(es,fs,S)[:48]
        assert np.linalg.norm(M@R.ravel())<1e-12
        values=np.linalg.svd(M,compute_uv=False)
        assert values[-1]<1e-12<values[-2]
        cnt['flat_cubes_float']+=1

def budget(cnt):
    p=Q(1,10**16)
    x=Q(18,10**4)
    assert 18**4*p==x**4
    assert 4*x*(1+x)/(1-x)**3<Q(1,100)
    assert Q(1,10)-Q(1,100)>Q(2,25)
    assert Q(9,10)*Q(19,20)-Q(1,10)>Q(3,4)
    assert 12*(Q(1,100)**2)<Q(1,16)**2
    assert 8*(Q(1,16)**2)<Q(1,20)
    cnt['contour_and_rank_checks']=6
    ctx.prec=140
    assert A(3)*A.pi()/11<A('.858')
    assert (A('1.4')/2).exp()>2
    cnt['profile_checks']=2


def geometry(cnt):
    # One common-frame gauge action fixing the first quaternion.
    h=qu(1)[0]
    B=left(h)[:,1:]
    a=B@np.array([3.,-1.,5.])
    Q0=np.eye(4)-np.outer(h,h)
    for t in [.08,.19,.29,.55,.87]:
        m=np.zeros((4,4))
        for y in [t,-t]:
            for j in range(3):
                w=B[:,j]
                P=Q0-np.outer(w,w)
                m+=(1-y)/2*P/6
        assert np.linalg.norm(m-Q0/3)<1e-12
        assert abs(a@m@a-a@a/3)<1e-12
        cnt['frame_averages']+=1
    # Lie group cross gradients average to zero over the stabilizer.
    s=np.array([1.,2.,-2.])
    family=np.stack([s*np.array(w) for w in product((1,-1),repeat=3) if np.prod(w)==1])
    assert np.max(np.abs(family.mean(0)))==0
    cnt['stabilizers']+=1


def oriented_loop(cnt):
    # Two passive small loops, made with one decorated edge each.
    q=np.array([0,1.,0,0])
    v=np.array([0,0,1.,0])
    e=np.array([1.,0,0,0])
    P=(e+q)/2
    Qp=(e+v)/2
    for z in qu(128):
        n=z[1:]/np.linalg.norm(z[1:])
        a,b=.75,np.sqrt(3)/4
        def read(sign):
            m=np.array([a,*(b*sign*n)])
            return (left(P)@left(m)@left(Qp)@(D@m))[0]
        assert abs(read(1)-read(-1)-a*b*n[2])<1e-12
        cnt['contractible_loops']+=1


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write",action="store_true")
    cnt=Counter()
    witness=exact_cube(cnt)
    residuals(cnt)
    budget(cnt)
    geometry(cnt)
    oriented_loop(cnt)
    s=json.dumps(dict(counts=cnt,cube=witness,
               scope="One exact rank witness, local arithmetic and finite diagnostics only"),
               sort_keys=True,indent=2)+"\n"
    if cli.parse_args().write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

