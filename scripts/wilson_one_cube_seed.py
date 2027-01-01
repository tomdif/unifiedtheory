#!/usr/bin/env python3
"""Outward-rounded scalar bounds in WILSON_ONE_CUBE_SEED.md.
No evaluation of the small-dependence hypothesis is attempted here.
"""
import argparse
import json
from pathlib import Path
from flint import arb as A, ctx

PATH = Path(__file__).resolve().parents[1]/'data'/'wilson_one_cube_seed.json'
if not __debug__:
    raise RuntimeError('Assertions must be enabled')


def fixed(x):
    a = 10**12 * x
    i = int(a.floor().unique_fmpz())
    assert i <= a < i+1
    return i


def check(bits):
    ctx.prec = bits
    L, m, r = A(1000), A('1.00001'), A('3.01')
    a, b = A('.0049'), A('.0009')
    eps, j = A('1.9e-6'), A('.065')
    purity = -A('.9369').log()
    assert j < purity
    # n>=200L and ceiling in Delta
    assert 3*200+2 == 301*2
    assert eps.exp() < m and a/L**3 < eps
    assert 2*A('.0024')/(1-A('.0024')/L**3) < a
    # Each log numerator in (u or v)/L grows at rate <=3/L, is >3.
    u = 3*L.log()-a.log()
    v = 3*(1+L).log()-b.log()
    assert u > 3 and v > 3 and b/(1+L)**3 < eps
    assert b/3**3 > eps
    z = r*(1+u/L)
    zz = r*(1+v/L)
    assert z < A('3.09') and zz < A('3.10')
    one = A(4)/3*(A(2)/3+1/L)**2 * a*m*A('3.09').exp()
    first = 2*b*m*A('3.10').exp()
    # h/Delta<=10, b/s<=2 in (7).
    recur = 2*10*11**2*(eps.expm1()**3*(j+eps).expm1()).root(4)
    assert one < j and first < j and recur < j
    return {name+'_floor_e12':fixed(val) for name,val in (
        ('purity_threshold',purity),('single_exponent',z),
        ('list_exponent',zz),('single_J_ceiling',one),
        ('first_list_J_ceiling',first),('next_list_J_ceiling',recur))}


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args = p.parse_args()
    out = check(160)
    assert out == check(256)
    data = dict(bits=[160,256], purpose='scalar bounds only', **out)
    txt = json.dumps(data, indent=2, sort_keys=True)+'\n'
    if args.write:
        PATH.write_text(txt)
    assert PATH.read_text() == txt
    print(txt,end='')


if __name__ == '__main__':
    main()
