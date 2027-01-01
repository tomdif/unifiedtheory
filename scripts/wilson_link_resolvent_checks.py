"""Checks for the link comparison, Gaussian budget and conditional mode arithmetic."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import prod, factorial

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_link_resolvent_checks.json"


def budgets(cnt):
    def series(n, k):
        return sum(Q((-1)**i, n**(2*i+1)*(2*i+1)) for i in range(k))

    # Machin's formula, by two doublings and a subtraction.
    x = Q(1, 5)
    for _ in range(2):
        x = 2*x/(1-x*x)
    assert (x-Q(1, 239))/(1+x/239) == 1
    lo = 16*series(5, 8)-4*series(239, 5)
    hi = 16*series(5, 9)-4*series(239, 4)
    assert Q(333,106) < lo < hi < Q(355,113)
    # e^(1/2) exceeds this partial sum.
    assert (1-1/sum(Q(1,2**j*factorial(j)) for j in range(7)))/2-hi**2/80 > Q(73,1000)
    result = {}
    odd = range(1, 32, 2)
    for d in (3,4):
        z = Q(0)
        for idx in combinations_with_replacement(odd,d):
            mul = factorial(d)//prod(factorial(n) for n in Counter(idx).values())
            z += Q(mul, prod(idx)**2*sum(i*i for i in idx))
            cnt[f"sine_modes_{d}d"] += mul
        assert cnt[f"sine_modes_{d}d"] == 16**d
        # Parseval for the complement. Every omitted coordinate is >= 33.
        tail = (1-sum(8/(hi*i)**2 for i in odd)**d)/(33*lo)**2
        lower = (8*d)*8**d*z/hi**(2*d+2)
        upper = (8*d)*(8**d*z/lo**(2*d+2)+tail)
        assert lower < upper
        a, b = (483,485) if d == 3 else (423,424)
        assert a < lower*1000 < upper*1000 < b
        result[d] = lower, upper
        cnt[f"budget_{d}d_floor_ppm"] = int(lower*10**6)
        cnt[f"budget_{d}d_ceiling_ppm"] = int(upper*10**6)+1
    assert result[4][1]/result[3][0] < Q(88,100)
    assert result[4][0] > 4*Q(1000,9443)
    assert -1+Q(1,5000)+1+Q(1,2000)-Q(3,320)<-Q(1,125)


def skew(v):
    x,y,z = v
    return np.array([[0,-z,y],[z,0,-x],[-y,x,0]])


def multiply(q,r):
    return np.r_[q[0]*r[0]-q[1:]@r[1:],
                 q[0]*r[1:]+r[0]*q[1:]+np.cross(q[1:],r[1:])]


def quat(v):
    a = np.linalg.norm(v)
    return np.r_[np.cos(a),np.sinc(a/np.pi)*v]


def rot(q):
    # Imaginary adjoint of a unit quaternion.
    k = skew(q[1:])
    return np.eye(3)+2*(q[0]*k+k@k)


def faces(cnt,rng):
    for angle in np.linspace(0,np.pi,257):
        c,s = np.cos(angle), np.sin(angle)
        y = rng.normal(size=3)
        y /= np.linalg.norm(y)
        entry = c*np.eye(3)-s*skew(y)
        upper = np.triu(np.ones((4,4)),1)
        off = np.kron(upper,entry)
        off += off.T.copy()
        d = 2*np.sin(angle/2)
        expected = sorted([3*c,-c,-c,-c]+2*[1-2*np.cos(angle/2),
                                           1+2*np.cos(angle/2),-1-d,-1+d])
        assert np.max(abs(np.linalg.eigvalsh(off)-expected)) < 1e-11
        assert abs(min(expected)+1+d) < 1e-12
        cnt["signed_face_spectra"] += 1

    # Independent mixed derivatives by multiplying the full quaternions.
    for _ in range(80):
        q = [quat(rng.normal(size=3)) for _ in range(4)]
        v = rng.normal(size=(4,3))
        p = np.array([1.,0,0,0])
        u = []
        for a,b in zip(q,v):
            u.append(rot(p)@b)
            p = multiply(p,a)
        def action(i,j,r,t):
            z = np.array([1.,0,0,0])
            for k in range(4):
                if k in [i,j]:
                    z = multiply(z,quat(v[k]*(r if k==i else t)))
                z = multiply(z,q[k])
            return 1-z[0]

        eps = 0.0001
        for i in range(4):
            for j in range(i+1,4):
                diff = sum(r*t*action(i,j,eps*r,eps*t)
                           for r,t in product([-1,1], repeat=2))/(4*eps**2)
                exact = p[0]*(u[i]@u[j])+p[1:]@np.cross(u[i],u[j])
                assert abs(diff-exact)<2e-6
                cnt["quaternion_mixed_derivatives"] += 1


def spin(cnt):
    # Gegenbauer polynomials of the second kind on the S^3 axial marginal.
    n = 360
    x = np.pi*np.arange(1,n+1)/(n+1)
    t = np.cos(x)
    s = np.sin(x)
    j = np.arange(1,11)
    p = np.sin(x[:,None]*j)/s[:,None]
    dp = (t[:,None]*p-np.cos(x[:,None]*j)*j)/(s[:,None]**2)
    for r in [0,0.01,1,2.5,3,6,10,20,50,100,500]:
        w = s**2*np.exp(r*(t-1))
        w /= sum(w)
        for radial in [True,False]:
            # Scale the variable with the tilt to avoid Gram ill conditioning.
            if r>10:
                y = (1-t)*r
                k = np.arange(8)
                p0 = y[:,None]**k
                d0 = -r*p0*k/y[:,None]
            else:
                p0,d0 = p,dp
            if radial:
                f,g = (p0-w@p0)[:,1:],d0[:,1:]
            else:
                f = s[:,None]*p0
                g = s[:,None]*d0-t[:,None]*p0/s[:,None]
            gram = f.T@(w[:,None]*f)
            stiffness = g.T@((s*s*w)[:,None]*g)
            if not radial:
                stiffness += 2*f.T@((w/(s*s))[:,None]*f)
            chol = np.linalg.cholesky(gram)
            a = np.linalg.solve(chol,stiffness)
            a = np.linalg.solve(chol,a.T)
            first = np.linalg.eigvalsh((a+a.T)/2)[0]
            assert first > max(3,r+0.5)-1e-7
            if not radial and r>=50:
                assert first < r+0.5+3/r
            cnt["tilted_spin_ritz_spaces"] += 1


def response(cnt,rng):
    # Free links touching {1,2}^4, with zero tangential variations.
    vertices = list(product([1,2],repeat=4))
    index = {x:i for i,x in enumerate(vertices)}
    edges = []
    for x in product(range(3),repeat=4):
        for j in range(4):
            y = tuple(u+int(i==j) for i,u in enumerate(x))
            if x in index or y in index:
                edges.append((x,y))
    n,m = len(vertices),len(edges)
    assert (n,m)==(16,96)
    d = np.zeros((m,n))
    for i,(x,y) in enumerate(edges):
        if x in index:
            d[i,index[x]] = -1
        if y in index:
            d[i,index[y]] = 1
    d = np.kron(d,np.eye(3))
    lap = d.T@d
    for _ in range(12):
        x = rng.normal(size=3*m)
        x -= d@np.linalg.solve(lap,d.T@x)
        a = rng.normal(size=3*m)
        a -= d@np.linalg.solve(lap,d.T@a)
        v = rng.normal(size=3*m)
        for h in [0.1,0.05,0.01]:
            t = np.zeros_like(d)
            lin = np.zeros((m,3,3))
            for i,(p,q) in enumerate(edges):
                u = h*x[3*i:3*i+3]
                k = skew(2*u)
                r = np.linalg.norm(2*u)
                lin[i] = np.eye(3)+(1-np.cos(r))/r**2*k+(r-np.sin(r))/r**3*(k@k)
                for j,z in [(p,-np.eye(3)),(q,rot(quat(u)))]:
                    if j in index:
                        c = 3*index[j]
                        t[3*i:3*i+3,c:c+3] = np.linalg.solve(lin[i],z)
            xi = np.linalg.solve(lin,v.reshape(-1,3,1)).reshape(-1)
            vel = xi-t@np.linalg.solve(d.T@t,d.T@xi)
            y = d@np.linalg.solve(t.T@d,t.T@a)
            assert np.linalg.norm(d.T@vel)<1e-9
            assert abs(a@vel-(a-y)@xi)<1e-9
            assert np.linalg.norm(y-d@np.linalg.solve(lap,(t-d).T@(a-y)))<1e-9
            cnt["adjoint_gauge_responses"] += 1


def gaussian(cnt):
    for n in [1,2,3,4]:
        eye = np.eye(n)
        k = 2*eye-np.eye(n,k=1)-np.eye(n,k=-1)
        lap = sum(np.kron(np.eye(n**i),np.kron(k,np.eye(n**(3-i)))) for i in range(4))
        for t in [0,0.03,1,4,20]:
            q = lap+(t/(n+1))**2*np.eye(n**4)
            g = np.linalg.inv(q)
            v = g.sum(axis=1)
            assert np.min(g)>0
            assert np.linalg.eigvalsh(np.diag(v)-g)[0] > -1e-11
            assert np.linalg.norm((np.diag(v)-g).sum(axis=1)) < 1e-10
            assert np.linalg.eigvalsh(q-np.diag(1/v))[0]>-1e-10
            cnt["dirichlet_inverse_controls"] += 1
    for n in [2,3,4]:
        for t in [0,0.1,1,10]:
            q = (2+t*t)*np.eye(n)-np.eye(n,k=1)-np.eye(n,k=-1)
            g = np.linalg.inv(q)
            v = g.sum(axis=1)
            chol = np.linalg.cholesky(q)
            omit = [np.eye(n)-np.outer(r,r)/(2+t*t) for r in chol]
            for k in [1,2,3,4]:
                cost = np.zeros((n**k,n**k))
                for j,p in enumerate(omit):
                    tensor = p
                    for _ in range(k-1):
                        tensor = np.kron(tensor,p)
                    cost += (2+t*t)*v[j]*(np.eye(n**k)-tensor)
                eig = np.linalg.eigvalsh(cost)
                assert eig[0] > 1-1e-10
                if k==1:
                    assert eig[0] < 1+1e-10
                cnt["tensor_projection_controls"] += 1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(271828)
    budgets(cnt)
    faces(cnt,rng)
    spin(cnt)
    response(cnt,rng)
    gaussian(cnt)
    s=json.dumps({"counts":cnt, "scope":"Rational budgets and finite controls. No physical Wilson estimate."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

