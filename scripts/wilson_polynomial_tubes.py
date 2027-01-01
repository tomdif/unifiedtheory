#!/usr/bin/env python3
"""Integer and rational checks of WILSON_POLYNOMIAL_TUBES clock inequalities."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json

REC=Path(__file__).resolve().parents[1]/'data/wilson_polynomial_tubes.json'
if not __debug__:
    raise RuntimeError('Run without -O.')


def ceil(x):
    return -((-x.numerator)//x.denominator)


def schedule(k,choice):
    # Q=2^(3k). The log bound follows from log 2 > 2/3.
    Q=2**(3*k)
    B=2**(17*k)
    scale=2**(13*k)
    L=1+2*k
    P=(1, Q, Q**2, Q**4//L**5)[choice]
    tmax=ceil(F(scale,L*L))
    R=P*(1+20*k)
    a=B+10**8*R*scale
    A=32*Q*B*scale
    assert 1<=P<=Q**4//L**5
    assert tmax*L**2<=2*scale and L>2
    assert Q*B>=10**14*R
    assert Q*B**2>=10**14*P*R*scale
    assert A==32*Q**11
    assert a<=A
    for b in (a,2*a,A,2*A):
        assert 90*P<=8*b*Q
    w0=min(F(1,16),F(B,64*P*scale))
    for w in (w0,2*w0):
        assert w<=F(1,8) and w*64*P*Q*B>=1
        assert (1-2*w)/scale-w*P/B>=F(1,2*scale)
        assert 8*R-F(4*a-B,4)/(2*scale)<=-10**7*R
        assert F(2*a*P,B)+8*R-F(B*Q,40)<=-10**7*R
        for i in range(5):
            s=B*(1-w+F(i,4)*w)
            assert s>=F(7*B,8) and s<=B
        assert (1+F(3,4)*w)*(1-F(3,4)*w)<=1
    assert F(1,2)-F(1,2*10**8)>=F(1,3)
    assert 8*R-F(4*A-B,4)/(3*scale)<=-Q*B
    assert F(2*A,10**8*scale)+8*R-F(B*Q,80)<=-F(Q*B,200)
    return [k,choice,P.bit_length(),B.bit_length(),a.bit_length(),A.bit_length(),
            (Q*B//R).bit_length(),(Q*B**2//(P*R*scale)).bit_length()]


def main():
    cli=ArgumentParser()
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    rows=[schedule(k,j) for k,j in product((64,100,128,192,256,512,1024),range(4))]
    body=json.dumps({'clock_profiles':rows},indent=2)+'\n'
    if args.write:
        REC.write_text(body)
    assert REC.read_text()==body
    print(len(rows),'clock profiles',rows[3],rows[-1])


if __name__=='__main__':
    main()
