#!/usr/bin/env python3
"""Independent exact quaternion jet projections for the two curvature tests.
No derivative phase rules enter the direct evaluation. Compares integer/rational
derivatives through two powers of both the background and fine variations.
"""
from wilson_alternating_curvature import *
from math import comb
from random import Random
from functools import lru_cache
from wilson_sym27_beta import all_paths
ID=(1,0,0,0)
Q0=(0,0,0,0)
ONE=(1,)+(0,)*8
# t^i s^j in position 3i+j, storing partial derivatives at zero
terms=[[(3*u+v,3*(i-u)+j-v,comb(i,u)*comb(j,v))
        for u in range(i+1) for v in range(j+1)] for i in range(3) for j in range(3)]
def mul(a,b):
    return tuple(sum(m*a[u]*b[v] for u,v,m in t) for t in terms)
def add(a,b,r=1):
    return tuple(x+r*y for x,y in zip(a,b))
def power(a,r):
    assert a[0]==1
    b=add(a,ONE,-1)
    c,y=ONE,ONE
    w=Fr(1)
    for k in range(1,5):
        c=mul(c,b)
        w*=Fr(r-k+1,k)
        y=add(y,c,w)
    return y
def ham(p,q):
    a,b,c,d=p
    w,x,y,z=q
    return (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y+c*w+d*x-b*z,a*z+d*w+b*y-c*x)
def qm(a,b):
    def part(t):
        w=x=y=z=0
        for i,j,m in t:
            p,q,r,s=ham(a[i],b[j])
            w+=m*p;x+=m*q;y+=m*r;z+=m*s
        return w,x,y,z
    return tuple(part(t) for t in terms)
def dot(a,b):
    out=(0,)*9
    for x,y in zip(zip(*a),zip(*b)): out=add(out,mul(x,y))
    return out
def edge(tangent,angle):
    u=(0,*tangent)
    v=(0,angle,0,0)
    return tuple(ham(x,y) for y in [ID,v,ham(v,v)] for x in [ID,u,ham(u,u)])
def inverse(a):
    return tuple((w,-x,-y,-z) for w,x,y,z in a)
def direct(mode,A,field,v=None,B=None,shift=0):
    free=basis(OPT)
    @lru_cache(None)
    def link(x,i):
        j=4*sum((a&1)<<b for b,a in enumerate(x))+i
        coarse=[a//2 for a in x]
        sign=(-1 if sum(a*b for a,b in zip(mode,coarse))%2 else 1)
        X=(0,0,0)
        if j in free:
            X=A[free[j]]
            if B is not None:
                X=add(X,B[free[j]],(-1 if coarse[0]%2 else 1))
            r=shift*coarse[0]
            X=tuple(sign*(2-2*r+r*r)*z//2 for z in X)
        return edge(X,field(x[0]) if i==1 else 0)
    def follow(x,path):
        x=list(x)
        out=(ID,)+(Q0,)*8
        for i,s in path:
            if s<0:x[i]-=1
            e=link(tuple(x),i)
            out=qm(out,e if s>0 else inverse(e))
            if s>0:x[i]+=1
        return out
    action=(0,)*9
    for x in product((0,1),repeat=4):
        for i,j in combinations(D,2):
            q=follow(x,[(i,1),(j,1),(i,-1),(j,-1)])
            action=add(action,tuple(a[0] for a in q),-1)
    for i in D:
        wq=[(round(w*384),follow([0]*4,p)) for w,p in all_paths(i)]
        assert sum(w for w,_ in wq)==384
        M=tuple(tuple(Fr(sum(w*q[l][j] for w,q in wq),384) for j in D) for l in range(9))
        S=dot(M,M)
        if v is None:
            M0=tuple(z if k%3==0 else Q0 for k,z in enumerate(M))
            u=mul(dot(M,M0),power(dot(M0,M0),Fr(-1,2)))
        else:
            u=dot(M,edge((0,0,0),v if i==1 else 0))
        Dinv=power(add(ONE,add(S,ONE,-1),Fr(400,401)),Fr(-1,2))
        action=add(action,mul(add(power(S,Fr(1,2)),u,-1),Dinv),12)
    return action
def bilinear(a,b):
    n,x,y=a
    m,u,v=b
    return n*m,x*u+y*v,y*u-x*v
def projection(data,mode,A,B=None):
    den,rows=data
    h=t0=t1=t2=c=n=0
    for (d,i,j),r in rows.items():
        s=(-1 if sum(x*y for x,y in zip(d,mode))%2 else 1)
        neutral,charge,odd=bilinear(A[i],A[j])
        h+=s*r[0]*(charge+neutral)
        if B is not None:
            t0+=2*s*r[1]*bilinear(B[i],A[j])[2]
        else:
            t0+=s*r[1]*odd
            t1+=s*r[2]*odd
            t2+=s*r[3]*odd
        c+=s*r[-2]*charge
        n+=s*r[-1]*neutral
    return [Fr(x,den) for x in [h,t0,t1,t2,c+n]]
def taylor(values):
    # Integer interpolation at -3,...,3. Product degree at most 6.
    out=[Fr(0)]*7
    for j,u in enumerate(range(-3,4)):
        p=[values[j]]
        for v in range(-3,4):
            if v==u: continue
            p=[(a-b*v)*Fr(1,u-v) for a,b in zip([0]+p,p+[0])]
        out=add(out,p)
    return out
def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    rng=Random(45703)
    data=coefficients()
    out=[]
    def draw():return [tuple(2*rng.randint(-3,3) for j in range(3)) for i in range(49)]
    for mode in [(0,0,0,0),(1,0,1,1),(0,1,1,0)]:
        A,B=draw(),draw()
        H,T0,T1,T2,M=projection(data,mode,A)
        vals=[direct(mode,A,lambda h:2+2*z*h+z*z*h*h,shift=z)[5] for z in range(-3,4)]
        p=taylor(vals)
        assert p[:3]==(2*T0,2*T1,T2),(p[:3],T0,T1,T2)
        a=direct(mode,A,lambda h:h)
        b=direct(mode,A,lambda h:1+h*h)
        c=direct(mode,A,lambda h:1-h*h)
        assert a[2]==b[2]==c[2]==H
        assert a[8]-(b[8]-c[8])*Fr(1,4)==M
        checks=[]
        for extra in [0,4,-4]:
            v=3+extra
            al=(L,raw(OPT,extra,12))
            h,t,_,_,m=projection(al,mode,A,B)
            def alt(x):return (3,0,-3,0)[x%4]
            a=direct(mode,A,alt,v)
            b=direct(mode,A,alt,v,B)
            c=direct(mode,A,alt,v,[tuple(-z for z in r) for r in B])
            assert h==H==a[2] and a[8]==m
            assert (b[5]-c[5])*Fr(1,2)==t
            if extra==4 and mode==(0,0,0,0):
                assert b[4]-c[4]==0
                assert b[6]==c[6]==a[6]==336
            checks.append([v,str(t),str(m)])
        rec=dict(mode=mode,flux=list(map(str,[H,T0,T1,T2,M])),alternate=checks)
        print(rec,flush=True)
        out.append(rec)
    if args.write:
        (ROOT/'data/wilson_alternating_vertices.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    main()
