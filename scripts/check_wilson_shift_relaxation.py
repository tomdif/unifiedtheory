"""Audit of the fixed-anchor resampling bound. No continuum claims."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import argparse
import json
import math
import os

import numpy as np

if not __debug__:
    raise RuntimeError("Checks require assertions")

count = Counter()


def mat(a):
    return np.array(a, dtype=object)


def tr(a):
    return sum(a.diagonal())


def exact(q, r, tail, kap, n, flip=None):
    # q is indexed in pairs exchanged by the involution.
    m = len(q)
    j = np.arange(m)^1 if flip is None else flip
    Q = [np.eye(m, dtype=int).astype(object)*F(1)]
    for i in range(2*n):
        Q.append(Q[-1]@q)
    assert np.array_equal(q,q.T) and np.array_equal(q,q[j][:,j])
    g = [(a+a[j])*F(1,2) for a in Q]
    W = [None]+[(Q[i]-g[i])/g[i] for i in range(1,n+1)]
    z = tr(Q[-1])
    A = tr(g[-1])
    p = z/A
    rho = p-1
    assert 0 < rho < 1
    xi = [F(1)]+[sum((W[i]**2*g[i]*g[2*n-i]).flat)/A
                for i in range(1,n+1)]
    assert xi[-1]==rho
    # Weight both neighbor increments by the square of the midpoint score.
    end = g[n]*W[n]**2
    omega = [rho]+[tr((g[i]*W[i]**2)@Q[n-i]@end)/A for i in range(1,n+1)]
    assert 0 <= omega[-1] and all(x>=y for x,y in zip(omega,omega[1:]))
    d = [xi[i]-xi[i+1] for i in range(n)]
    assert all(x>0 for x in d)
    k = n-tail
    assert 1 <= k < n
    c = [0]+[(r-1)*r**(i-1) for i in range(1,k+1)] + [kap*(r-1)*r**(k-1)]*tail
    h = r*r/(1+r*r)
    l = 1-h
    lam = (r-1)**2/(1+r*r)
    # Products on the ordinary law by summation over the two queried cuts.
    Z2 = F(0)
    raw_seconds = {}
    for i in range(1,n+1):
        for t in range(i,n+1):
            C = tr((Q[i]*W[i])@Q[t-i]@(Q[2*n-t]*W[t]))/z
            assert 7*xi[t] <= 8*p*C and p*C <= 2*xi[t]
            if i==t:
                raw_seconds[i] = p*C
            Z2 += (1 if t==i else 2)*p*c[i]*c[t]*C
            count["ordinary_pairs"] += 1
    # Recompute exact redraw variance by summing two adjacent kernels.
    # The previous node coincides with the anchor for i=1.
    def redraw(i,h):
        energy = F(0)
        for y in range(m):
            obs = W[i][:,y]
            moment1 = (Q[h] * obs) @ Q[h]
            moment2 = (Q[h] * (obs**2)) @ Q[h]
            num = moment2-moment1**2/Q[2*h]
            energy += Q[i-h][y] @ num @ Q[2*n-i-h][:,y]
            count["conditional_redraws"] += 1
        return energy/A
    energies={i:redraw(i,1) for i in range(1,n+1)}
    energy=sum(c[i]**2 * energies[i] for i in range(1,n+1))
    assert energy >= 0
    for gap in range(1,n//2+1):
        survival = F(1)
        loss_sum = optimum_sum = wt_sum = tilt_sum = F(0)
        for i in range(gap,n-gap+1):
            cost=energies[i] if gap==1 else redraw(i,gap)
            q_i=cost/raw_seconds[i]
            x=xi[i]
            pre,post=xi[i-gap]-x,x-xi[i+gap]
            opt=pre*post/(x*(pre+post))
            b=(omega[i-gap]-omega[i+gap])/rho
            u=rho/x
            assert (1-raw_seconds[i]/x)**2 <= u
            assert max(0,cost/x-opt)**2 <= opt*b
            assert 7*q_i <= 16*opt and 7*q_i*u <= 16*(rho/xi[i+gap]-u)
            loss_sum+=q_i
            optimum_sum+=opt
            wt_sum+=b
            tilt_sum+=q_i*u
            lost=F(7,16)*q_i
            t=(1-lost)/(1+lost)
            assert 1>=t>=0 and t*t >= xi[i+gap]/xi[i-gap]
            survival *= t*t
            count["neighbor_comparisons"] += 1
        assert survival >= rho**(2*gap)
        count["window_products"] += 1
        assert wt_sum <= 2*gap and 7*tilt_sum <= 16*gap
        assert 7*max(0,loss_sum-optimum_sum)**2 <= 30*gap*(loss_sum+optimum_sum)
        count["aggregate_comparisons"] += 1
    G2 = sum(r**(2*j)*d[j] for j in range(k)) + r**(2*k)*xi[k]
    cost = sum(c[i]**2*(l*l*d[i-1]+h*h*d[i]) for i in range(1,k+1))
    assert cost == lam*(G2-h*d[0]-r**(2*k)*(l*xi[k]+h*xi[k+1]))
    Zt2 = r**(2*k)*rho
    # No floating point square roots in these bounds.
    assert 8*Z2 >= 7*(sum(c))**2*rho
    assert energy <= lam*((1+4*kap**2)*G2) or (
        energy-lam*(1+4*kap**2)*G2)**2 <= lam**2*G2*Zt2
    count["exact_profiles"] += 1
    return Z2, energy, rho


def spin_transfer(t):
    # A 2 x 1 x 1 spatial Z/2 Wilson lattice, time length 16.
    # At each of two sites there are two one-link spectator loops.
    # Temporal links cancel from their plaquettes. The x-link holonomy
    # factor is fixed by translation and cancels from the scores and law.
    # Order the four spins by site and direction. Fixed states
    # are kept, so equivariance need not be a free action on the slice.
    spins = list(product([-1,1],repeat=4))
    flip = np.array([spins.index(x[2:]+x[:2]) for x in spins])
    def weight(x,y):
        return t**(8+x[0]*x[2]+x[1]*x[3]+y[0]*y[2]+y[1]*y[3]
                   +sum(a*b for a,b in zip(x,y)))
    q = mat([[weight(x,y) for y in spins] for x in spins])
    # Rebuild transfer by the full face products rather than the spin formula.
    for i,j in product(range(len(q)),repeat=2):
        x,y=spins[i],spins[j]
        links=0
        for a,b in product(range(2),repeat=2):
            links += x[2*a+b]*x[2*(1-a)+b] + y[2*a+b]*y[2*(1-a)+b]
            links += 2*x[2*a+b]*y[2*a+b]
        assert 16+links >= 0 and q[i,j]**2 == t**(16+links)
        count["spatial_factor_entries"] += 1
    return q,flip


def paths():
    # Enumerate the halves of two-state rings without matrix conditioning.
    for v in [2,3,9]:
        n=5
        Q = mat([[F(v),F(1)],[F(1),F(v)]])
        r = F(5,4)
        k = 3
        cap=F(3,7)
        zz, ee, rho = exact(Q,r,n-k,cap,n)
        a = [0]+[(r-1)*r**i for i in range(k)]+[cap*(r-1)*r**(k-1)]*(n-k)
        q = F(v-1,v+1)
        un = F(0)
        z = F(0)
        redraw = F(0)
        for path in product(range(2),repeat=2*n):
            y=path[0]
            wt=F(v**sum(t==path[i-1] for i,t in enumerate(path)))
            val=sum(a[i]*q**i*(1 if path[i]==y else -1) for i in range(1,n+1))
            z+=wt
            un+=wt*val**2
            for i in range(1,n+1):
                t=path[i]
                stay=Q[path[i-1],t]*Q[t,path[i+1]]
                move=Q[path[i-1],1-t]*Q[1-t,path[i+1]]
                redraw+=wt*move/(stay+move)*(2*a[i]*q**i)**2/2
            count["complete_paths"]+=1
        assert un/z*(1+rho)==zz and redraw/z*(1+rho)==ee



def slice_derivatives():
    # Coefficients of (21) on one link, p=x_0, f=x_0 or x_1,
    # with unnormalized weight exp(beta*p) on the unit 3-sphere.
    def moment(k):
        if k % 2:
            return F(0)
        return F(math.prod(range(1,k,2)), math.prod(range(4,k+4,2)))
    for parallel in (False,True):
        def second(k):
            if parallel:
                return moment(k+2)
            return (moment(k)-moment(k+2))/3
        for k in range(25):
            # Multiply the coefficient of beta^k by k!.
            lhs = 9*second(k)
            rhs = 2*moment(k)+second(k)
            if k:
                lhs -= 6*k*(int(parallel)*moment(k)-second(k))
                rhs += k*(moment(k)-second(k))
            if k>=2:
                lhs += k*(k-1)*(int(parallel)*(moment(k-2)-2*moment(k))+second(k))
            assert lhs == rhs
            count["one_link_identity_coefficients"] += 1

    # (22) at a fixed endpoint. Each path has a positive weight
    # at this point and one unit trace coordinate per varying link.
    rng = np.random.default_rng(727)
    def coord():
        v = [int(t) for t in rng.integers(-5,6,3)]
        h = sum(t*t for t in v)
        return [F(1-h,1+h)]+[F(2*t,1+h) for t in v]
    for size,beta in product((1,3,7),(F(2,3),F(11,4),F(19))):
        for _ in range(6):
            arms = []
            for arm in range(2):
                kernels = []
                for _path in range(3+arm):
                    wt = F(int(rng.integers(1,13)))
                    faces = [coord() for _link in range(size)]
                    grad = [beta*u for p,*tangent in faces for u in tangent]
                    sec = [beta*beta*u*u-beta*p for p,*tangent in faces for u in tangent]
                    lap = sum(beta*beta*(1-z[0]**2)-3*beta*z[0] for z in faces)
                    kernels.append((wt,grad,sec,lap))
                value = sum(t[0] for t in kernels)
                fst,snd = [[sum(t[0]*t[j][k] for t in kernels) for k in range(3*size)]
                           for j in (1,2)]
                c = sum(t[0]*t[3] for t in kernels)/value
                arms.append((value,fst,snd,c))
            (x,g,h,c),(y,r,s,d) = arms
            w = (x-y)/(x+y)
            direct = extra = F(0)
            for j in range(3*size):
                drift = F(int(rng.integers(-8,9)),7)
                dw = 2*(y*g[j]-x*r[j])/(x+y)**2
                ddw = 2*(y*h[j]-x*s[j])/(x+y)**2-2*(g[j]+r[j])*dw/(x+y)
                direct += ddw+drift*dw
                predicted = (1-w*w)*(g[j]/x-r[j]/y)/2
                b = ((1+w)*g[j]/x+(1-w)*r[j]/y)/2
                assert predicted == dw
                extra += (drift-2*b)*predicted
                count["slab_gradient_components"] += 1
            assert direct == (1-w*w)*(c-d)/2+extra
            count["slab_generator_identities"] += 1


def main():
    pr=argparse.ArgumentParser()
    pr.add_argument("--lean",action="store_true")
    args=pr.parse_args()
    slice_derivatives()
    paths()
    rng=np.random.default_rng(1731)
    for m,n in product([4,6],[4,5,6]):
        for rep in range(4):
            B=rng.integers(1,12,(m,m))
            j=np.arange(m)^1
            q=B@B.T
            q+=q[j][:,j]+np.eye(m,dtype=int)*(10+rep*100)
            exact(q.astype(object)*F(1), F(8+rep,7), 1+rep%(n-1), F(3,5), n)
    examples=[]
    for t in [F(6,5),F(2)]:
        Q,flip=spin_transfer(t)
        r=F(9,8)
        X,E,rho=exact(Q,r,4,F(1,2),8,flip)
        examples.append({"exp_beta":str(t),"mass_parameter":"log(9/8)",
                         "odds_at_midpoint":str(rho),"scaled_quotient_floor_1e12":(10**12*E)//X})
    print(json.dumps({"scope":"Exact transfers, SU(2) derivative identities and degenerate Z/2 Wilson examples. No continuum estimate.",
                      "counts":dict(count),"spin_examples":examples},indent=2,sort_keys=True))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS=("ShiftRelaxation",)
        replay.verify_lean(os.environ.copy())


if __name__=="__main__":
    main()
