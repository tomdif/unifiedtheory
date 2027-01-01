"""Integer tests of the six-cut identity and of the endpoint obstruction."""
import argparse
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json

RECORD = Path(__file__).resolve().parents[1]/'data/wilson_mesh_transfer.json'


def kernel(p):
    a,b = p.numerator,p.denominator
    w,u,v,z = b**4, a*b**3, a**3*b, a**4
    row = [w+2*u+2*v+z,w+u-v-z,w-u-v+z,w-2*u+2*v-z,w-u-v+z,w+u-v-z]
    # Six real Fourier multipliers. Twice each cosine is integral.
    twice = [2,1,-1,-2,-1,1]
    assert min(row) > 0 and sum(row)==6*w
    for i,l in enumerate([w,u,v,z,v,u]):
        assert sum(x*twice[(i*j)%6] for j,x in enumerate(row))==12*l
    return [[row[(i-j)%6] for j in range(6)] for i in range(6)]


def moments(a,b,k,f,g):
    n = range(len(k))
    z = xy = xx = yy = x = y = 0
    for i,j in product(n,repeat=2):
        w = k[a][i]*k[i][j]*k[j][b]
        u,v = f(a,b,i), g(b,a,j)
        z += w
        xy += w*u*v
        xx += w*u*u
        yy += w*v*v
        x += w*u
        y += w*v
    return z, xy, xx, yy, x, y


def check(k,f,g):
    n = range(len(k))
    m = [0]*4
    for a,b in product(n,repeat=2):
        z,xy,xx,yy,x,y = moments(a,b,k,f,g)
        for j,t in enumerate([z*z,2*(z*xy-x*y),2*(z*xx-x*x),2*(z*yy-y*y)]):
            m[j] += t
    m2 = [0]*4
    for a,i,j,b,l,h in product(n,repeat=6):
        w = k[a][i]*k[i][j]*k[j][b]*k[b][l]*k[l][h]*k[h][a]
        u,v = f(a,b,i)-f(a,b,h),g(b,a,j)-g(b,a,l)
        m2[0] += w
        m2[1] += w*u*v
        m2[2] += w*u*u
        m2[3] += w*v*v
    assert m==m2
    assert m[1]**2 <= m[2]*m[3]
    return m


def walk():
    p = Q(2,3)
    k = kernel(p)
    assert k[0] == [253,95,19,5,19,95]
    h = [0,1,1,0,-1,-1]
    def test(a,b,i):
        return h[i] if {a,b}=={0,3} else 0
    def no_end(a,b,i):
        return h[i]
    z,xy,xx,yy,x,y = moments(0,3,k,test,test)
    assert (z,xy,xx,yy,x,y)==(8642340,3378960,5761560,5761560,0,0)
    den,num,var,_ = check(k,test,test)
    assert Q(num,var) == Q(xy,xx)==Q(78,133)>Q(1,2)
    _,x0,d0,_ = check(k,no_end,no_end)
    assert Q(x0,d0)<=p/(1+p**2)==Q(6,13)<Q(1,2)
    exps = [0,1,3,4]
    assert max(p**(a+b)/(p**(2*a)+p**(2*b)) for a,b in product(exps,repeat=2)
               if a!=b) == Q(6,13)
    return dict(total=den,endpoint_numerator=num,endpoint_square=var,
                ratio=str(Q(num,var)),no_endpoint=str(Q(x0,d0)),single_cut_bound='6/13')


def ising(p):
    a,b = p.numerator,p.denominator
    k = [[b+a,b-a],[b-a,b+a]]
    def f(x,y,i):
        return 2*i-1
    _,xy,xx,yy = check(k,f,f)
    assert xx==yy and Q(xy,xx)==p/(1+p**2)
    return str(Q(xy,xx))


def reflection():
    vals = []
    for q in (Q(1,4),Q(1,2),Q(4,5),Q(9,10)):
        k = kernel(q)
        def f(a,b,i):
            return ((a+5)*(b+7)*(i+1)+3*a+b)%19 - i
        def g(a,b,i):
            return (3*i+7*a+b*b)%13 - a
        v = check(k,f,g)
        w = check(k,g,f)
        assert v == w[:2]+w[3:1:-1]
        vals.append(dict(p=str(q),mixed=v[1]))
    return vals


def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--write',action='store_true')
    o = cli.parse_args()
    data = dict(walk=walk(),ising=[ising(Q(i,20)) for i in range(1,20)],
                cross=reflection(),enumerated=10*6**6+19*2**6)
    val=json.dumps(data,sort_keys=True,indent=2)+'\n'
    if o.write:
        RECORD.write_text(val)
    assert RECORD.read_text()==val
    print(data['walk'])
    print('raw six-cut lists',data['enumerated'])


if __name__=='__main__':
    main()
