#!/usr/bin/env python3
"""Replay just the Route B heat kernel star calculation with the sharp path bound."""
import argparse
from fractions import Fraction as F
import hashlib
import inspect
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'mass_gap_swarm_20261221/route_b_affinity'
OUT=ROOT/'data/wilson_staple_replay.json'
if not __debug__:
    raise RuntimeError('Enable assertions')
sys.dont_write_bytecode=True
for name,expected in [
    ('verify_mechanism_hunt2s.py','5a8c08f3f89195ff94d03a0ec3e874f8409821786d8ec9139f200f4879cacbf9'),
    ('verify_wave26.py','608f9ef43b06df3618a965b1dea903511f7f54110037f8f55b6aa959b67141cc'),
    ('verify_mechanism_hunt2r.py','010ea35be5879ad01707ce32c561e05865f5d78fa555d8d37ddace5d8f73e70e')]:
    assert hashlib.sha256((SOURCE/name).read_bytes()).hexdigest()==expected
sys.path.insert(0,str(SOURCE))
import verify_mechanism_hunt2s as g

# In memory only, run the same function with ONE scalar change. Its author's
# command-line code, Lean invocations and result-writing entry point are unused.
def sharp_engine():
    name="certify_coupled_hk_mh2s_arf"
    original=getattr(g,name)
    assert Path(inspect.getsourcefile(original)).resolve()==SOURCE/'verify_mechanism_hunt2s.py'
    src=inspect.getsource(original)
    old="HPp_ub = arb(10 * (m - 1))"
    assert src.count(old)==1
    env=vars(g).copy()
    exec(compile(src.replace(old,"HPp_ub = arb(6*m - 2)"),'MH2S sharp path bound','exec'),env)
    return env[name]


def evaluate(prec):
    g.ctx.prec=prec
    sharp=sharp_engine()
    w6,_,_=g.w26.compute_4d_perpair_K6(6,F(2))
    assert w6==F(3072382868258,1868391247803)
    w4=g.w26.compute_3d_asym_K4(6)
    curves={}
    for m,grid in [
        (6,[0,40000,52000,60000,63800,64600,64850,64980,65010,65028,65036,65040,65100,65105,65106,65107]),
        (4,[0,50000,70000,77000,79200,79800,79960,80010,80020,80025,80030,80100,80120,80130,80134,80135,80136])]:
        rows=[]
        for i,j in zip(grid,grid[1:]):
            a,b=F(i,100000),F(j,100000)
            if m==6:
                opts=dict(M_th=72,N_R1=50,N_R=72,N_u=36) if j<=64600 else {}
                args=(a,b,m,w6)
            else:
                opts=dict(M_th=72,N_R1=48,N_R=72,N_u=36) if j<=79200 else dict(N_R=200,N_u=56)
                args=(a,b,m,*w4,F(10,9),F(58,5),F(25,4))
            result=sharp(*args,**opts)
            gap=g.to_lo_dec(result[0],7)
            assert F(str(gap))>0
            assert result[0]>=g.a_frac(F(str(gap)))
            rows.append([i,j,str(gap)])
        curves[str(m)]=rows
    return curves

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    data=evaluate(200)
    assert data==evaluate(256)
    payload={'HPp_ub':{'4':22,'6':34},'precisions':[200,256],
             'gap_rem_Lge6_lower_by_m_grid_units_1e-5':data}
    body=json.dumps(payload,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    for m,rows in data.items():
        print(m,len(rows),min(F(x[-1]) for x in rows),rows[-1])


if __name__=='__main__':
    main()
