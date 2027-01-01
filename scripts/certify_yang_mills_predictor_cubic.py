#!/usr/bin/env python3
"""Exact Q(sqrt(3),i) certificate for a nonzero predictor mixed coefficient.

Evaluates the original finite roll/patch first response on a period-12
two-coordinate triad. The analytical Taylor bridge remains as scoped in
the README. Exact coefficient arithmetic is not a Yang--Mills law bound.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class K:
    """a+b sqrt(3)+i(c+d sqrt(3)), with exact rational coefficients."""
    __slots__ = ('v',)

    def __init__(self, a=0, b=0, c=0, d=0):
        self.v = tuple(F(x) for x in (a,b,c,d))

    def __add__(self, other):
        other = other if isinstance(other, K) else K(other)
        return K(*(x+y for x,y in zip(self.v, other.v)))
    __radd__ = __add__

    def __neg__(self):
        return K(*(-x for x in self.v))

    def __sub__(self, other):
        return self+(-other if isinstance(other,K) else -F(other))

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        if not isinstance(other,K):
            return K(*(x*F(other) for x in self.v))
        out = [F(0)]*4
        for j,x in enumerate(self.v):
            for k,y in enumerate(other.v):
                if x and y:
                    out[j^k] += x*y*(3 if j&k&1 else 1)*(-1 if j&k&2 else 1)
        return K(*out)
    __rmul__ = __mul__

    def conjugate(self):
        a,b,c,d = self.v
        return K(a,b,-c,-d)

    def inverse(self):
        den = self*self.conjugate()
        a,b,c,d = den.v
        assert c == d == 0
        norm = a*a-3*b*b
        assert norm != 0
        return self.conjugate()*K(a,-b)/norm

    def __truediv__(self, other):
        if isinstance(other,K):
            return self*other.inverse()
        return K(*(x/F(other) for x in self.v))

    def __eq__(self, other):
        other = other if isinstance(other,K) else K(other)
        return self.v == other.v

    def approximate(self):
        a,b,c,d = self.v
        return complex(float(a)+float(b)*math.sqrt(3), float(c)+float(d)*math.sqrt(3))

    def certificate(self):
        scale = 10**60
        lower_int = math.isqrt(3*scale*scale)
        lo,hi = F(lower_int,scale),F(lower_int+1,scale)
        assert lo*lo < 3 < hi*hi
        a,b,_,_ = self.v
        lower,upper = (a+b*lo,a+b*hi) if b>=0 else (a+b*hi,a+b*lo)
        return dict(coefficients_1_sqrt3_i_i_sqrt3=list(map(str,self.v)),
                    real_lower=str(lower),real_upper=str(upper),
                    real_interval_float=[float(lower),float(upper)],
                    real_strictly_negative=upper<0,real_strictly_positive=lower>0)


ONE, I = K(1), K(0,0,1)
Z = K(0,F(1,2),F(1,2))
POWERS = [ONE]
for _ in range(12):
    POWERS.append(POWERS[-1]*Z)
assert POWERS[12] == ONE and Z.conjugate()*Z == ONE
assert Z/Z == ONE and K(0,1)*K(0,1) == K(3) and I*I == -ONE


def power(n):
    return POWERS[n % 12]


def phase(n, x):
    return power(n[0]*x[0]+n[1]*x[1])


def segment(n, length):
    assert length >= 0
    return sum((power(n*a) for a in range(length)), K())


RADIUS, LENGTH = 21, 3
ROLL = dict(zip(range(-4,5),[F(n,81) for n in [1,4,10,16,19,16,10,4,1]]))
assert sum(ROLL.values()) == 1
TILES = {}
for x,w in ROLL.items():
    for j in range(3):
        TILES[x+j] = TILES.get(x+j,F(0))+w
assert sum(TILES.values()) == 3
SAMPLES = [(x,y,wx*wy) for x,wx in ROLL.items() for y,wy in ROLL.items()]
TILE_SAMPLES = [(x,y,wx*wy) for x,wx in TILES.items() for y,wy in TILES.items()]
BOX = {n:sum((power(n*x) for x in range(-RADIUS,RADIUS+1)),K())/(2*RADIUS+1) for n in range(12)}
CHAR = {n:sum((w*power(n*x) for x,w in ROLL.items()),K()) for n in range(12)}


def characteristic(n):
    return CHAR[n[0]%12]*CHAR[n[1]%12]


def phi(n, v, x, y):
    point=(x,y)
    out=K()
    for axis in range(2):
        k=n[axis]%12
        h=K(-point[axis]) if k==0 else (BOX[k]-power(k*point[axis]))/(power(k)-1)
        other=1-axis
        out += v[axis]*h*(BOX[n[other]%12]+power(n[other]*point[other]))/2
    return out


def eta_values(n,v):
    values=[phi(n,v,x,y) for x,y,_ in SAMPLES]
    mean=sum((w*z for z,(_,_,w) in zip(values,SAMPLES)),K())
    return [mean-z for z in values]


def area(n,m,length):
    return sum((power(n*a+m*b)-power(m*a+n*b)
                for a in range(length) for b in range(a+1,length)),K())


def raw(n,v,m,w,length=3,rolled=True):
    lp=[v[i]*segment(n[i],length)*(characteristic(n) if rolled else ONE) for i in range(2)]
    lq=[w[i]*segment(m[i],length)*(characteristic(m) if rolled else ONE) for i in range(2)]
    p,q=[power(length*x) for x in n],[power(length*x) for x in m]
    xp=[lp[0],p[0]*lp[1],-p[1]*lp[0],-lp[1]]
    xq=[lq[0],q[0]*lq[1],-q[1]*lq[0],-lq[1]]
    out=sum((xp[a]*xq[b]-xp[b]*xq[a] for a in range(4) for b in range(a+1,4)),K())
    k=[n[i]+m[i] for i in range(2)]
    wk=characteristic(k) if rolled else ONE
    out += wk*((power(length*k[0])-1)*v[1]*w[1]*area(n[1],m[1],length)
               -(power(length*k[1])-1)*v[0]*w[0]*area(n[0],m[0],length))
    return out


def frame(n,v,m,w,eta_p,eta_q):
    p,q=[power(3*x) for x in n],[power(3*x) for x in m]
    bonds=[]
    for axis in range(2):
        out=K()
        for (x,y,weight),ep,eq in zip(SAMPLES,eta_p,eta_q):
            sp=v[axis]*segment(n[axis],3)*phase(n,(x,y))
            sq=w[axis]*segment(m[axis],3)*phase(m,(x,y))
            out += weight*((1+p[axis])*ep*sq-(1+q[axis])*eq*sp+(p[axis]-q[axis])*ep*eq)
        bonds.append(out)
    return (power(3*(n[0]+m[0]))-1)*bonds[1]-(power(3*(n[1]+m[1]))-1)*bonds[0]


def fine_first(n,v):
    return (power(n[0])-1)*v[1]-(power(n[1])-1)*v[0]


def leading(n,v):
    return characteristic(n)*((power(3*n[0])-1)*segment(n[1],3)*v[1]
                              -(power(3*n[1])-1)*segment(n[0],3)*v[0])


def tree(n,v,x,y):
    def value(a,b):
        return (v[0]*phase(n,(-RADIUS,-RADIUS))*segment(n[0],a+RADIUS)
                +v[1]*phase(n,(a,-RADIUS))*segment(n[1],b+RADIUS))
    return value(x,y)-value(0,0)


def calculate(modes,polarizations):
    eta=[eta_values(n,v) for n,v in zip(modes,polarizations)]
    trees=[[tree(n,v,x,y) for x,y,_ in TILE_SAMPLES] for n,v in zip(modes,polarizations)]
    fs=[[fine_first(n,v)*phase(n,(x,y)) for x,y,_ in TILE_SAMPLES] for n,v in zip(modes,polarizations)]
    totals={key:K() for key in ['output','raw_output','frame','common_remainder','tree_remainder']}
    for a in range(3):
        b,c=(a+1)%3,(a+2)%3
        n,m=modes[b],modes[c];v,w=polarizations[b],polarizations[c]
        k=[n[i]+m[i] for i in range(2)]
        f=leading(modes[a],polarizations[a])
        raw_value=raw(n,v,m,w)
        frame_value=frame(n,v,m,w,eta[b],eta[c])
        transport=characteristic(k)*segment(k[0],3)*segment(k[1],3)*raw(n,v,m,w,1,False)
        correction=2*sum((weight*(tp*fq-tq*fp)
                          for (_,_,weight),tp,tq,fp,fq in zip(TILE_SAMPLES,trees[b],trees[c],fs[b],fs[c])),K())
        totals['output'] += f*(raw_value+frame_value)/4
        totals['raw_output'] += f*raw_value/4
        totals['frame'] += f*frame_value/4
        totals['common_remainder'] += f*(raw_value+frame_value-transport)/4
        totals['tree_remainder'] += f*(raw_value+frame_value-transport-correction)/4
    return totals


def main():
    modes=[(1,0),(0,1),(-1,-1)]
    polarizations=[(-(power(n[1])-1).conjugate(),(power(n[0])-1).conjugate()) for n in modes]
    numerical_path=ROOT/'data/yang_mills_predictor_cubic_diagnostic.json'
    numerical=json.loads(numerical_path.read_text())
    rows=[];all_values=[]
    for permutation in [(0,1),(1,0)]:
        for signs in itertools.product([-1,1],repeat=2):
            nn=[tuple(signs[i]*n[permutation[i]] for i in range(2)) for n in modes]
            vv=[tuple(signs[i]*v[permutation[i]]*power(-n[permutation[i]] if signs[i]<0 else 0)
                      for i in range(2)) for n,v in zip(modes,polarizations)]
            values=calculate(nn,vv)
            reference=next(r['cubic'] for r in numerical['signed_coordinate_variants']
                           if r['permutation']==list(permutation) and r['signs']==list(signs))
            for key,value in values.items():
                assert abs(value.approximate().real-reference[key]['real'])<3e-10
                assert abs(value.approximate().imag-reference[key]['imaginary'])<3e-10
            all_values.append(values)
            rows.append(dict(permutation=list(permutation),signs=list(signs),
                             values={key:value.certificate() for key,value in values.items()}))
    average={key:sum((v[key] for v in all_values),K())/8 for key in all_values[0]}
    assert all(v['output'].v[:2]==all_values[0]['output'].v[:2] for v in all_values)
    assert average['output'].certificate()['real_strictly_negative']
    assert average['tree_remainder'].certificate()['real_strictly_negative']
    repeated_fine = 3060
    repeated_coarse = repeated_fine//3
    assert repeated_fine % 12 == 0 and repeated_coarse % 4 == 0
    assert 2*RADIUS+3 < repeated_fine and 100*(RADIUS+1) <= repeated_fine
    assert repeated_fine % (2*3*(2*4+7)) == 0
    assert repeated_fine % (2*3*(2*4+9)) == 0
    assert 3*(repeated_fine//12) < repeated_coarse
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    sources=['scripts/certify_yang_mills_predictor_cubic.py','scripts/probe_yang_mills_predictor_cubic.py']
    report=dict(status='exact_predictor_cubic_certificate_passed',
                number_field='Q(sqrt(3),i)',block_length=3,rolls=4,fine_period=12,coarse_period=4,
                periodic_repetition=dict(fine_period=repeated_fine,coarse_period=repeated_coarse,
                                         face_box_embeds=True,patch_size_lower_bound_checked=True,
                                         both_chessboard_divisibilities_checked=True,
                                         no_extra_cubic_aliases=True,full_history_fits_verified=False),
                mode_indices=modes,variants=rows,
                signed_coordinate_average={key:value.certificate() for key,value in average.items()},
                square_root_enclosure_verified_by_integer_squares=True,
                source_sha256={p:sha(ROOT/p) for p in sources},
                numerical_comparison_record_sha256=sha(numerical_path),
                exact_nonzero_certificate=True,new_argument_lean_verified=False,
                actual_wilson_law=False,mass_gap_proved=False,
                limitations=[
                    'This certifies finite coefficient sums, with the analytical selected-frame Taylor application scoped in the README.',
                    'The common-gauge and face-tree-gauge remainders are distinguished explicitly.',
                    'Nonzero mixed coefficients do not determine their expectations under the Wilson or evolved laws.',
                    'No independent Lean proof of this number-field computation or mass gap is claimed.'])
    (ROOT/'data/yang_mills_predictor_cubic_certificate.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(status=report['status'],
                          exact_output=report['signed_coordinate_average']['output'],
                          exact_tree_remainder=report['signed_coordinate_average']['tree_remainder'],
                          mass_gap_proved=False)))


if __name__=='__main__':
    main()
