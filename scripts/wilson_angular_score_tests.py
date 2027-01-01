"""Full lattice oriented lifts for angles, independently differentiated on a cut."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product,combinations
from wilson_target_rotation_tests import inv,mul,unit,cayley,norm
from wilson_octahedron_tests import EDGES,rows


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_angular_score_tests.json"


class Torus:
    def __init__(self,L):
        self.L=L
        self.vertices=list(product(*(range(n) for n in L)))
        self.idx={x:j for j,x in enumerate(self.vertices)}
        self.size=3*len(self.vertices)
        self.faces=[(x,i,j) for x in self.vertices for i,j in combinations(range(3),2)]
        self.words=[self.face(*f) for f in self.faces]
        self.fidx={tuple(sorted(e for e,_ in q)):j for j,q in enumerate(self.words)}

    def step(self,x,i):
        t=i%3
        pos=i<3
        y=list(x)
        y[t]=(y[t]+(1 if pos else -1))%self.L[t]
        y=tuple(y)
        return y,(3*self.idx[x if pos else y]+t,1 if pos else -1)

    def face(self,x,i,j):
        q=[]
        z=x
        for d in [i,j,(i+3)%6,(j+3)%6]:
            z,e=self.step(z,d)
            q.append(e)
        assert z==x
        return q

    def star(self,X,x,f):
        words=[self.face(x,i,j) for i,j in EDGES]
        idx=[self.fidx[tuple(sorted(e for e,_ in w))] for w in words]
        H=hol(X,words)
        A=rows(unit(H[:,1:]))
        s=np.linalg.svd(A,compute_uv=False)[-1]
        v=A.T@np.linalg.solve(A@A.T,np.eye(12)[idx.index(f)])
        assert np.max(abs(A@v-np.eye(12)[idx.index(f)]))<1.e-9
        W=np.zeros((len(X),3))
        for i,a in enumerate(v.reshape(6,3)):
            _,(e,sign)=self.step(x,i)
            if sign==1:
                W[e]=a
            else:
                W[e]=-mul(mul(X[e],np.r_[0.,a]),inv(X[e]))[1:]
        return s,W

    def lift(self,X,f):
        x,i,j=self.faces[f]
        y=self.step(self.step(x,i)[0],j)[0]
        s,U=self.star(X,x,f)
        t,V=self.star(X,y,f)
        return (s*s*U+t*t*V)/(s*s+t*t)


def hol(X,words):
    e=np.asarray(words)
    Q=X[e[:,:,0]]
    R=np.where(e[:,:,1:2]>0,Q,inv(Q))
    return mul(mul(R[:,0],R[:,1]),mul(R[:,2],R[:,3]))


def angle(X,T,h):
    H=hol(X,T.words)
    return np.arctan2(norm(H[:,1:])[:,0],H[:,0])/h

def test(T,h,rng,cnt):
    X=cayley(h*rng.normal(size=(T.size,3)))
    v=0.
    target=np.zeros(T.size)
    for f in [0,2,T.size-1,27,int(rng.integers(T.size))]:
        u=T.lift(X,f)
        eps=3.e-6
        d=(angle(mul(cayley(eps*h*u),X),T,h)-angle(mul(cayley(-eps*h*u),X),T,h))/(2*eps)
        assert np.max(abs(d-np.eye(T.size)[f]))<1.e-6
        cnt["full_lattice_lifts"]+=1
        cnt["face_derivatives"]+=len(d)
        c=rng.normal()
        v+=c*u
        target[f]+=c
    dt=(angle(mul(cayley(eps*h*v),X),T,h)-angle(mul(cayley(-eps*h*v),X),T,h))/(2*eps)
    assert np.max(abs(dt-target))<3.e-6
    cnt["joint_directions"]+=1


def divergence(T,rng,cnt):
    # Exact orbit tilt from spatial plaquettes, with two fixed temporal staples.
    X=unit(rng.normal(size=(T.size,4)))
    f=0
    v=T.lift(X,f)
    e,j=np.unravel_index(np.argmax(abs(v)),v.shape)
    A=unit(rng.normal(size=4))
    B=unit(rng.normal(size=4))
    b=.9
    h=(1+b)**(-.5)
    def sample(t):
        U=X.copy()
        U[e]=mul(np.r_[np.cos(t),np.sin(t)*np.eye(3)[j]],X[e])
        angles=angle(U,T,h)
        s=b*(np.sum(np.cos(h*angles))+np.dot(A+B,U[e]))
        g=np.sin(.7*angles[0]+.8*angles[1])
        return T.lift(U,f)[e,j],s,g
    for n in [256,512,1024,2048]:
        dt=2*np.pi/n
        v,s,g=np.array([sample(dt*i) for i in range(n)]).T
        weight=np.exp(s-s.max())
        weight/=weight.sum()
        def diff(x):
            coeff=1j*np.fft.fftfreq(n)*n
            return np.fft.ifft(np.fft.fft(x)*coeff).real
        lhs=np.dot(weight,v*diff(g))
        rhs=-np.dot(weight,g*(diff(v)+v*diff(s)))
        if abs(lhs-rhs)<1.e-9:
            break
    assert abs(lhs-rhs)<1.e-8
    assert abs(np.dot(weight,g*v*diff(s)))>1.e-7
    cnt["componentwise_divergences"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(70809)
    for L in [(3,3,3),(3,4,3),(4,4,4),(5,4,6)]:
        T=Torus(L)
        for h in [1.,.7,.3,.08,.01]:
            test(T,h,rng,cnt)
    for _ in range(3):
        divergence(Torus((3,3,3)),rng,cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

