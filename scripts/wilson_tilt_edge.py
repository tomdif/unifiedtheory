#!/usr/bin/env python3
"""Check a cap on the actual neutral spectrum before the cubic estimate."""
import json
from argparse import ArgumentParser
from fractions import Fraction as Fr
from pathlib import Path

from flint import arb as A, ctx
from wilson_adjoint_detours import gains, RATES
from wilson_bessel_field_score import upper, lower

HOME=Path(__file__).resolve().parents[1]
DATA=HOME/'data'
RECORD=DATA/'wilson_tilt_edge.json'
SW=HOME/'mass_gap_swarm_20261221'
RA=SW/'route_a_pressure'
P=10**6
if not __debug__:
    raise RuntimeError('Run without -O to retain assertions.')


def read(path):
    return json.loads(path.read_text(),parse_float=Fr)


def inputs():
    parallel=read(DATA/'wilson_parallel_contacts.json')['budget']['full_e15']
    flux=[16607,4325,1332,542]
    assert len(parallel)==4 and all(t<u*10**9 for t,u in zip(parallel,flux))
    base={k:tuple(v[:3]) for k,v in RATES.items()}
    assert len(base)==9
    # The following inputs are only for the two alternative comparisons.
    p=read(DATA/'wilson_polygon_insertions.json')
    delta=p['limits_e12'][0]-p['six_eight_e12']['(0, 0)']
    assert delta==4405296018
    n=read(RA/'mech1j_result.json')['block1_thm_MH1J_1_fused_235_budgets']['part1a_extra_D3sq_on_233']
    j=read(SW/'route_d_rg_bridge/verify_mechanism_hunt4j.json')
    cap=j['certified_256bit']['thm_mh4j_1A']
    a=read(RA/'mech1h_result.json')['block1_thm_MH1H_1_budget_and_Y68']['Y68_cert']
    mod=base.copy()
    del mod['J']
    assert cap['k0_orb0_diag_cap_e10']<=9284*10000
    mod['K']=(9284,*mod['K'][1:])
    for key,i,row in (('J4',4,(1843,4007,1308)),('J8',8,(11311,30851,6481))):
        assert all(cap[u]<=1000*v for u,v in zip(
            [f'd{i}_cap_e9',f'TrJ{i}_e9',f'MkJ{i}_e9'],row))
        mod[key]=row
    ys=['cap_Y68_0_1root_B68','Tr_Y68_bare_Row45_lam','Tr_Y68_plus_lam']
    assert all(Fr(a[k])*P<v for k,v in zip(ys,(6900,4461,716)))
    mod['Y68']=(6900,4461,716)
    d2=(36820-7968)*P+delta-n['extra_simp_neut_e12']
    y2=5565*P-n['extra_simp_odd_e12']
    assert 0<d2<32591*P and 0<y2<5543*P
    d3=d2-n['extra_br_neut_e12']
    y3=y2-n['extra_br_odd_e12']
    assert 0<d3<32121*P and 0<y3<5531*P
    return flux,dict(original=(base,36820,5565),tier2=(mod,32591,5543),tier3=(mod,32121,5531))


# seed in units of 1e-8. H, p, M and the family prices in units of 1e-6.
CASES={
    'original':(970600,308980,674,125182,dict(K=1789,four=2969,theta=3734,chain=4093,
                  J=6781,polygon=10640,Y=13122,leaf=15677,bridge=17046)),
    'tier2':(888500,302140,670,120409,dict(K=1598,four=2624,J8=4208,theta=5998,chain=6448,
                  J4=6767,polygon=8276,Y=10484,leaf=12696,Y68=14681,bridge=16989)),
    'tier3':(878700,301248,621,119830,dict(K=1681,four=2624,J8=4254,theta=5998,chain=6448,
                  J4=7419,polygon=8278,Y=10484,leaf=12696,Y68=14990,bridge=16989)),
}


def verify(bits):
    ctx.prec=bits
    flux,table=inputs()
    b0,b1,b2,b3=[A(u)/P for u in flux]
    v=A('.191773')
    x=A('.001015')
    g=gains(bits)
    f=[0]+[i*2**(i-1) for i in range(1,649)]
    assert all(g[i]*f[i+1]>g[i+1]*f[i] for i in range(1,648))
    lam=g[9]/f[9]
    caps=[A(i)/P for i in (0,12791,753,880,772,543,318,161,71)]
    sq=sum((g[j]-lam*f[j])*caps[j] for j in range(1,9))
    records={}
    for mode,(seed,hi,pi,mi,prices) in CASES.items():
        tb,D0,y0=table[mode]
        assert set(tb)==set(prices)
        H,p,m,D,y=[A(i)/P for i in (hi,pi,mi,D0,y0)]
        const=D+b0+sum(A(r[2])/P for r in tb.values())+v*lam
        linear=sq+sum(A(r[0])/P for r in tb.values())
        assert H**2>const+H*linear and 2*H>linear>0 and const>0,mode
        assert 2*(x+y+b1)+A('.000454')<m and b1>b2>b3>0
        s=A('.18')
        assert H**2<m<s and p*f[8]/g[8]<s<p*f[9]/g[9]
        path=[(p*f[i]/g[i],g[i]*caps[i],p*f[i]*caps[i],str(i)) for i in range(1,9)]
        neutral=p*v+m*(D+b0)
        for name,r in tb.items():
            d,T,U,a=[A(i)/P for i in (*r,prices[name])]
            assert 0<d and 0<U<T and 0<a<m
            path.append((a,d,d*a,name))
            neutral+=a*T+(m-a)*U
        path.sort(key=lambda row:row[0])
        X=Y=last=A(0)
        points=[]
        for a,dx,dy,k in path+[(s,None,None,'end')]:
            assert last<a
            last=a
            if dx is None:
                assert X<H
                Y+=s*(H-X)
                X=H
            else:
                X+=dx
                Y+=dy
            assert Y>X**3 and Y+m*(H-X)>H**3,(mode,k,Y-X**3,Y+m*(H-X)-H**3)
            points.append([k,upper(X,10**11),lower(Y,10**11)])
        extra=3*(x+b1)**2+2*y*(x+b1)+y**2+3*b2**2+b3**2
        total=neutral+extra
        assert total<A(seed)/10**8,(mode,total)
        records[mode]=dict(seed_e8=seed,H_e6=hi,p_e6=pi,m_e6=mi,d_e6=D0,y_e6=y0,
            rates_e6={k:[*tb[k],a] for k,a in prices.items()},points_e11=points,
            constant_e11=upper(const,10**11),linear_e11=upper(linear,10**11),
            neutral_e12=upper(neutral,10**12),extra_e12=upper(extra,10**12),
            total_e12=upper(total,10**12))
    return dict(sectors_e6=flux,lambda_e12=upper(lam,10**12),records=records)


def main():
    cli=ArgumentParser()
    cli.add_argument('--write',action='store_true')
    opt=cli.parse_args()
    result=verify(160)
    assert result==verify(256)
    for key,r in result['records'].items():
        print(key,{k:v for k,v in r.items() if type(v) is int})
    body=json.dumps(result,indent=2,sort_keys=True)+'\n'
    if opt.write:
        RECORD.write_text(body)
    assert RECORD.read_text()==body


if __name__=='__main__':
    main()
