"""Exact combinatorial and rational checks for WILSON_STAPLE_CURVATURE."""
import argparse
import itertools
import json
from collections import Counter
from fractions import Fraction as R
from pathlib import Path

PATTERNS = [('*000','*111'),('0*10','1*01'),('11*0','00*1'),('010*','101*')]


def direction(x):
    choices = [i for i,row in enumerate(PATTERNS) if any(
        all(b=='*' or int(b)==(a%2) for a,b in zip(x,p)) for p in row)]
    assert len(choices)==1
    return choices[0]


def torus(lengths):
    axes = range(4)
    sites = list(itertools.product(*(range(n) for n in lengths)))
    miss = {x:direction(x) for x in sites}
    survivors = {(x,i) for x in sites for i in axes if i!=miss[x]}
    def shift(x,i,l=1):
        return x[:i]+((x[i]+l)%lengths[i],)+x[i+1:]
    def U(x,i):
        return (-1)**(x[i]*(sum(x)-x[i]))
    def X(x,i):
        return (-1)**(sum(x)-x[i])
    def corner(t,a,b):
        return t,tuple(sorted((a,b)))
    ends, mid, corners = Counter(), Counter(), Counter()
    faces, total = set(), 0
    grad = Counter()
    for x in sites:
        i = miss[x]
        z = shift(x,i)
        assert miss[z]==i
        h = hp = 0
        row = Counter()
        for j in axes:
            if j==i:
                continue
            y,b = shift(x,j),shift(x,j,-1)
            a = shift(z,j,-1)
            pos = ((x,j,1),(y,i,1),(z,j,-1))
            neg = ((b,j,-1),(b,i,1),(a,j,1))
            for sign,chain in [(1,pos),(-1,neg)]:
                base = x if sign==1 else b
                face = (base,min(i,j),max(i,j))
                assert face not in faces
                faces.add(face)
                dir1 = (j,-sign)
                c1,c2 = (y,shift(z,j)) if sign==1 else (b,a)
                corners[corner(c1,dir1,(i,1))] += 1
                corners[corner(c2,dir1,(i,-1))] += 1
                val, vel = 1, 0
                for slot,(t,k,ori) in enumerate(chain):
                    assert (t,k) in survivors
                    (mid if slot==1 else ends)[t,k] += 1
                    val *= U(t,k)
                    vel += ori*X(t,k)
                assert val==U(x,i)*sign*(-1)**(x[i]+x[j])
                for t,k,ori in chain:
                    row[t,k] += ori*val
                h += val
                hp += val*vel
        assert h==0 and hp==12*U(x,i)*X(x,i)
        for e,v in row.items():
            grad[e] += hp*v
        total += hp*hp
    assert set(grad)==survivors
    assert all(grad[e]==48*X(*e) for e in survivors)
    assert total==48*len(survivors)
    assert all(ends[e]==4 and mid[e]==2 for e in survivors)
    want = {corner(t,(i,u),(j,v)) for t in sites
            for i,j in itertools.combinations(axes,2) if miss[t] not in (i,j)
            for u,v in itertools.product((-1,1),repeat=2)}
    assert Counter(want)==corners
    assert len(faces)==6*len(sites)
    return dict(lengths=lengths, stars=len(sites), faces=len(faces),
                corners=len(corners), links=len(survivors), energy=total,
                eigenvalue=total//len(survivors))


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    if not __debug__:
        raise RuntimeError('enable assertions')
    args=parser.parse_args()
    q,v=R(7,20),R(8,9)
    A,B,eta=6+q*q*v,6+v,6-q*v
    c=v*(q+R(1,2))**2
    margin=A*v*(1+q)**2-(c+R(5,2))**2
    cost=8*A+2*B+4*eta
    assert margin==R(37,1620)
    assert cost==R(19216,225)
    assert R('0.3060587199')**2 < 8/cost < R('0.3060587200')**2
    assert R('0.4082482904')**2 < R(1,6) < R('0.4082482905')**2
    result=dict(margin=str(margin), cost=str(cost), boxes=[
        torus(t) for t in [(4,4,4,4),(4,6,8,10),(6,6,6,6)]])
    target=Path(__file__).resolve().parents[1]/'data/wilson_staple_curvature.json'
    out=json.dumps(result,indent=2,sort_keys=True)+'\n'
    if args.write:
        target.write_text(out)
    else:
        assert target.read_text()==out
    print(out.strip())


if __name__=="__main__":
    main()
