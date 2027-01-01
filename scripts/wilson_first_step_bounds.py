#!/usr/bin/env python3
"""Rational budget for WILSON_FIRST_STEP_QUADRATURE.md.
Run both companion checks first. The saved arrays are summaries, not
witnesses of the underlying matrix operations.
"""
from wilson_first_step_checks import Fr,weighted,ROOT,json,ceil
from argparse import ArgumentParser
def bound(x,cap):
    assert x<Fr(str(cap)),(float(x),cap)
    return float(x)
def budget():
    result={}
    j=json.loads((ROOT/'data/wilson_first_step_checks.json').read_text())
    rho=Fr(9,2)
    b,r,y,z,t=weighted(j['sums_of_ceil_norms'],rho)
    for v,w in zip([b,r,y,z,t],[60,'.270',210,211,517]):bound(v,w)
    d=Fr(1,10**6)
    e=Fr('.270')+60*d*rho*19
    g=60/(1-e)
    u=(211+60*d*rho*10)/(1-e)
    x=(517+60*d*rho*29)/(1-e)
    result['strip']=[bound(v,a) for v,a in zip([e,g,u,x],['.276',83,293,715])]
    # All operands use the rounded-up bounds on the strip.
    h=83
    a=715
    v=293
    w=h*36*rho+v*a
    f=h*52*rho/2+v*w+v*a/2
    # |tr GC| <= ||G||_F ||C||_F
    M=(2*a*f+w*w+h*rho*(61+Fr(29,2)))/16
    result['integrand']=bound(M,11*10**9)
    strip=8*11*10**9/(rho**26-1)
    result['quadrature_error']=bound(strip,'0.000001')
    # Node caps and directed perturbations.
    U=Fr(1,2**53)
    gamma=lambda m: m*U/(1-m*U)
    assert (1+gamma(83))*(1+3*U)*(1+10*U)<1+Fr('1.3e-14')
    assert 61*Fr('1.3e-14')<Fr('1e-12')
    assert Fr('1.415')*gamma(51)<Fr('2e-14')
    assert 10*gamma(5000)<Fr('1e-10')
    h=Fr('1e-12')
    m=Fr('2e-14')
    # Tiny allowances also cover additive underflow allowances.
    E=Fr('2.001e-12')+m*14*54+14*h
    result['E']=bound(E,'3.2e-11')
    E=Fr('3.2e-11')
    result['G']=bound(14/(1-E),'14.1')
    result['Y']=bound((20+m*14*12+14*h)/(1-E),21)
    dx=(E*54+m*14*36+14*h)/(1-E)
    result['dX']=bound(dx,'1.8e-9')
    dx=Fr('1.8e-9')
    p=m*12*54+Fr('1e-12')+55*h
    assert 12*54+36+p<685
    dy=21*dx+(E*54+m*14*685+14*p)/(1-E)
    result['dY']=bound(dy,'4.1e-8')
    dy=Fr('4.1e-8')
    j=Fr('1.5')*m*12*54+Fr('1e-12')+82*h
    assert 12*54*Fr(3,2)+Fr(45,2)+j<996
    dz=21*dy+85*dx+(E*45+m*14*996+14*j)/(1-E)
    result['dZ']=bound(dz,'1.1e-6')
    dz=Fr('1.1e-6')
    dg=14*E/(1-E)
    trace=(2*(45*dx+55*dz)+109*dy+64*dg+22*h)
    node=(trace+Fr('1e-7')+Fr(3,2**27))/16
    result['node_error']=bound(node,'0.000009')
    j=json.loads((ROOT/'data/wilson_first_step_quadrature.json').read_text())
    assert j['q']==26 and j['denominator']==16*26**4*(1<<26)
    assert sorted(j['results'])==['alpha_12','alpha_12_015_soft']
    for k,r in j['results'].items():
        val=Fr(sum(r['sums']),j['denominator'])-Fr(3,3208)
        assert Fr('.829023')<val<Fr('.829025')
        assert Fr('.829013')<val-node-strip<val+node+strip<Fr('.829035')
        result[k]=[float(val-node-strip),float(val+node+strip)]
    return result
def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    out=budget()
    print(json.dumps(out,indent=2))
    if args.write:
        (ROOT/'data/wilson_first_step_bounds.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    main()
