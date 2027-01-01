"""Finite checks for the path, graph and critical-cycle calculations."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from collections import defaultdict
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_sum_chain_checks.json"

def twin(j,k,r):
    """Squared mean transmission by normalized weight probabilities."""
    l=j+k-2*r
    f={(a,r-a):(-1)**a*comb(r,a) for a in range(r+1)}
    pm=defaultdict(Q)
    for i in range(l+1):
        assert f and all(a+b==i+r for a,b in f)
        v={z:Q(c*c,comb(j,z[0])*comb(k,z[1])) for z,c in f.items()}
        norm=sum(v.values())
        if i:
            assert norm==old*i*(l+1-i)
        assert norm>0
        old=norm
        for (a,b),w in v.items():
            pm[j-k+2*(b-a)]+=w/norm/(l+1)
        g=defaultdict(int)
        for (a,b),w in f.items():
            if a<j:g[a+1,b]+=w*(j-a)
            if b<k:g[a,b+1]+=w*(k-b)
        f={z:w for z,w in g.items() if w}
    assert not f and sum(pm.values())==1
    assert all(x==pm.get(-m) for m,x in pm.items())
    rho=sum(x*(x-pm.get(m+4,0)) for m,x in pm.items())
    assert 0<=rho<=min(Q(l+1,(j+1)*(k+1)),Q(k+1,l+1))
    assert rho*rho*(j+1)<=1
    return rho


def fourier_table(cnt):
    subsums={m:Q(0) for m in (44,64)}
    for j in range(1,23):
        best=Q(0)
        for k in range(j+1):
            dim=0
            for r in range(k+1):
                l=j+k-2*r
                dim+=l+1
                a=twin(j,k,r)
                if j==1:
                    assert a=={(0,1):Q(1,2), (1,2):Q(17,36), (1,0):Q(1,4)}[k,l]
                else:
                    assert a<=Q(7,24)
                best=max(a,best)
                mult=(j+1)*(k+1)*(l+1)*(1 if k==j else 2)
                for m in subsums:
                    subsums[m]+=mult*(2*a)**(m//2)
                cnt['rational_projection_traces_up_to_interchange']+=1
            assert dim==(j+1)*(k+1)
        if j==2:
            assert best==Q(7,24)==twin(2,1,0)
    assert 12*7**2>24**2
    for m,part in subsums.items():
        upper=part+2*24**5*(1+Q(24,m//4-6))*Q(1,6)**(m//4)
        assert upper<({44:11669,64:9927}[m])/Q(1000)
        cnt[f'normalized_sum_at_{m}_ceiling_millionths']=-((-upper*10**6)//1)


def graphs(cnt):
    # A tetrahedron and a cube. Distinct edge sets are orthogonal after centering.
    for n,edges,g in [
        (4,list(combinations(range(4),2)),3),
        (8,[(i,j) for i,j in combinations(range(8),2) if i^j in (1,2,4)],4),
    ]:
        connected=Counter()
        good=Counter()
        cycles=[]
        for mask in range(1,1<<len(edges)):
            F={e for i,e in enumerate(edges) if mask>>i&1}
            count=Counter(v for edge in F for v in edge)
            if min(count.values())==1:
                continue
            good[len(F)]+=1
            assert len(F)>=g
            reached={min(count)}
            for _ in range(n):
                reached.update(v for e in F if reached.intersection(e) for v in e)
            if len(reached)==len(count):
                connected[len(F)]+=1
            if len(F)==g:
                assert set(count.values())=={2} and len(reached)==g
                cycles.append(F)
        assert len(cycles)=={3:4,4:6}[g]
        assert all(num<=n*3**(2*s) for s,num in connected.items())
        # Polynomial majorant obtained by allowing any subset of connected components.
        poly=[1]+[0]*len(edges)
        for s,a in connected.items():
            for _ in range(a):
                for i in reversed(range(s,len(poly))):
                    poly[i]+=poly[i-s]
        assert all(poly[s]>=num for s,num in good.items())
        for C,D in combinations(cycles,2):
            assert C.symmetric_difference(D)
            assert len(C&D)<g
            cnt['distinct_shortest_cycle_pairs']+=1
        cnt['edge_subsets_tested']+=(1<<len(edges))-1


def quaternion_checks(cnt):
    # +/- the four coordinate units have the first two Haar moments.
    def mul(u,v):
        a,b,c,d=u
        e,f,g,h=v
        return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
                a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)

    def inv(u):
        a,b,c,d=u
        return (a,-b,-c,-d)

    def pair(t):
        x,y=(1,0,0,0),t
        return tuple(a+b for a,b in zip(x,y))

    def ordered(values):
        u=(1,0,0,0)
        for v in values:
            u=mul(u,v)
        return u

    group=[tuple(s*int(j==k) for k in range(4)) for j in range(4) for s in (-1,1)]
    assert set(mul(u,v) for u in group for v in group)==set(group)
    def sq(u):
        return sum(x*x for x in u)

    for i in range(4):
        for j in range(4):
            assert sum(x[i]*x[j] for x in group)==2*(i==j)
    assert sum(sq(pair(u)) for u in group)==8*2
    assert sum(sq(pair(u))**2 for u in group)==8*5
    for a,b in product(range(3),repeat=2):
        paths=(group[3],group[5],group[7-2*a])
        seen=(pair(group[7]),pair(group[3]),pair(group[7-2*b]))
        total=0
        for G in product(group,repeat=3):
            z=1
            for i in range(3):
                h=mul(mul(G[i],paths[i]),inv(G[(i+1)%3]))
                z*=4*mul(inv(h),seen[i])[0]
            total+=z
        assert total==8**3*4*ordered(paths)[0]*ordered(seen)[0]
        cnt['noncommutative_triangle_integrals']+=1
    # Independent Haar bridges on a two-edge circuit.
    for x,y in product(group,repeat=2):
        total=0
        second=0
        for u,v in product(group,repeat=2):
            a=tuple(q+r for q,r in zip(u,v))
            b=tuple(q+r for q,r in zip(mul(inv(u),x),mul(inv(v),y)))
            reading=Q(mul(a,b)[0],4)
            total+=reading
            second+=reading**2
        assert total/64==Q(x[0]+y[0],4)
        assert second/64<=Q(1,2)
        cnt['forced_bridge_signals']+=1


def digital_loads(cnt):
    def leg(points,a,b):
        u=list(a)
        for i in range(3):
            while u[i]!=b[i]:
                u[i]+=1 if b[i]>u[i] else -1
                points.append(tuple(u))

    def digital(v,r):
        path=[(0,0,0)]
        for j in range(1,r+1):
            leg(path,path[-1],tuple(j*x//r for x in v))
        return path

    for r in (1,2,4,8,16):
        for x in ((r,r,-r),(r,0,0),(0,0,0)):
            loads=Counter()
            for v in product(range(r+1),repeat=3):
                part=digital(v,r)
                path=part[:]
                far=[tuple(a+b for a,b in zip(point,x)) for point in reversed(part)]
                leg(path,v,far[0])
                path.extend(far[1:])
                assert len(path)<=9*r+1 and path[-1]==x
                seen=Counter(tuple(sorted((a,b))) for a,b in zip(path,path[1:]))
                assert not seen or max(seen.values())<=3
                loads.update(seen)
                cnt['transverse_paths']+=1
            energy=sum(Q(n,(r+1)**3)**2 for n in loads.values())
            assert energy<12
            cnt['load_profiles']+=1


def prediction(cnt):
    # Enumerate a weak binary channel on a prior with an extra shared bit.
    for n in (2,3,4,5):
        labels=np.array(list(product((-1.,1.),repeat=n)))
        extra=np.prod(labels,axis=1)
        for z in (1/10,1/16,1/32):
            theta=2*labels+extra[:,None]
            weight=(1+extra*.4)/len(labels)
            target=(labels[:,0]+.3*labels[:,1]+extra)/2.3
            def details(j):
                paths=np.array(list(product((-1.,1.),repeat=j)))
                prob=np.prod(.5*(1+z*theta[None,:,:j]*paths[:,None,:]),axis=2)
                cond=prob*weight
                mass=cond.sum(axis=1)
                return mass,cond/mass[:,None]
            var=0
            for i in range(n):
                mass,post=details(i)
                cov=post@(target*theta[:,i])-(post@target)*(post@theta[:,i])
                m=post@theta[:,i]
                inc=mass@(z*z*cov**2/(1-z*z*m**2))
                assert inc<=2*z*z*(mass@cov**2)+1e-15
                var+=inc
                cnt['predictive_increments']+=1
            mass,post=details(n)
            truth=mass@((post@target-weight@target)**2)
            assert abs(truth-var)<1e-14
            cnt['martingale_telescopes']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    fourier_table(cnt)
    graphs(cnt)
    quaternion_checks(cnt)
    digital_loads(cnt)
    prediction(cnt)
    s=json.dumps({"counts":cnt, "scope":"rational transmissions, finite graphs, Fourier, path-load and prediction controls only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

