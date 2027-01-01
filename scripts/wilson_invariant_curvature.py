"""Rational checks for Wilson curvature on invariant gradients.

No large-volume simulation.  The 3^4 check uses real-space inverse
matrices as well as the mode sum.  The infinite-volume check only
uses rational walk counts and an analytic Gaussian tail bound.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
from flint import fmpq_mat
import json

OUT = Path(__file__).resolve().parents[1] / "data/wilson_invariant_curvature.json"
if not __debug__:
    raise RuntimeError("Enable assertions")


def quaternion(x, y):
    a,b,c,d = x
    e,f,g,h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def dagger(x):
    return (x[0], -x[1], -x[2], -x[3])


def path():
    checked = 0
    for t in [F(i,20) for i in range(9)]:
        c,s = (1-t*t)/(1+t*t),2*t/(1+t*t)
        a,b = (0,c,-s,0),(0,-s,c,0)
        ab = quaternion(a,b)
        u = quaternion(ab,ab)
        c4,s4 = 1-8*c*c*s*s,4*c*s*(c*c-s*s)
        assert u==(-c4,0,0,s4)
        for p,q,sign in [(a,b,1),(b,a,-1),(a,a,0),(b,b,0)]:
            for k in range(1,4):
                # Variation on a single one of the four occurrences.
                dp = quaternion(p, tuple(int(i==k) for i in range(4)))
                def face(x,y):
                    return -quaternion(quaternion(quaternion(x,q),dagger(y)),dagger(q))[0]
                assert face(dp,p)==face(p,dp)==(-sign*s4 if k==3 else 0)
                checked += 2
    return checked


def trace(a):
    return F(str(sum(a[i,i] for i in range(a.nrows()))))


def space():
    pts = list(product(range(3), repeat=4))
    index = {v:i for i,v in enumerate(pts)}
    n = len(pts)
    c = [1,1,-1,-1]
    def maps(sign):
        d,m = fmpq_mat(4*n,n),fmpq_mat(4*n,n)
        for i,v in enumerate(pts):
            for j,r in enumerate(c):
                y = list(v)
                y[j] = (y[j]+1)%3
                d[4*i+j,i] = m[4*i+j,i] = sign*r
                m[4*i+j,index[tuple(y)]] = 1
                d[4*i+j,index[tuple(y)]] = -1
        return d,m,(d.transpose()*d).inv()
    d,m,a = maps(1)
    e,l,b = maps(-1)
    assert trace(a)==trace(b)
    w = (trace(m.transpose()*m*a)+trace(l.transpose()*l*b))/(4*n)
    def signs(x):
        y = fmpq_mat(x)
        for i in range(y.nrows()):
            if c[i%4]<0:
                for j in range(y.ncols()):
                    y[i,j] = -y[i,j]
        return y
    y = e.transpose()*signs(m)
    z = d.transpose()*signs(l)
    assert y==-z.transpose()
    t = (trace(b*y*a*y.transpose())+trace(a*z*b*z.transpose()))/(4*n)
    return trace(a)/n,w,t


def three():
    g = t = F(0)
    for p,q,r,s in product([F(1),F(-1,2),F(-1,2)], repeat=4):
        d = 8-2*(p+q-r-s)
        g += 1/d
        t += 2*(p+q+r+s)**2/(d*(16-d))
    g /= 81
    t /= 81
    w = 8*g-F(1,2)
    assert space()==(g,w,t)
    b = (2+2*w-t)/16
    assert b==F(23,110)
    return dict(G=str(g),W=str(w),vertical=str(t),threshold=str(b))


def infinity(limit=512):
    central = [comb(2*j,j) for j in range(limit+1)]
    p_sum = F(1)
    weighted = F(0)
    for j in range(1,limit+1):
        # Split four axes into two pairs and count each pair exactly.
        row = 1
        s = 0
        for r in range(j+1):
            s += row*row*central[r]*central[j-r]
            row = (row*(j-r))//(r+1)
        p = F(central[j]*s,64**j)
        if j==1:
            assert p==F(1,8)
        p_sum += p
        weighted += p/(2*j-1)
    tail = F(32,121*limit)+8*F(4,5)**limit
    gl,gu = p_sum/8,(p_sum+tail)/8
    tl,tu = (1-4*(weighted+tail/(2*limit+1)))/6,(1-4*weighted)/6
    bl,bu = F(1,16)+gl-tu/16,F(1,16)+gu-tl/16
    assert F(213,1000)<bl<bu<F(2132,10000)
    def sides(lo,hi):
        return [(lo*10**8)//1, -((-hi*10**8)//1)]
    return dict(moments=limit,G_e8=sides(gl,gu),vertical_e8=sides(tl,tu),
                threshold_e8=sides(bl,bu))


if __name__=="__main__":
    ap = ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args = ap.parse_args()
    obj = dict(face_derivatives=path(),three=three(),infinity=infinity())
    record = json.dumps(obj,indent=2,sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(record)
    else:
        assert OUT.read_text()==record
    print(record,end="")

