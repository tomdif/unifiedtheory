#!/usr/bin/env python3
"""Propagate each of the three seeds in Wilson Tilt Edge."""
from argparse import ArgumentParser
import json
from pathlib import Path

from wilson_tilt_edge import verify as seed
from wilson_pressure_program import verify
from wilson_pressure_growth import trace

RECORD=Path(__file__).resolve().parents[1]/'data/wilson_capped_pressure.json'
if not __debug__:
    raise RuntimeError('Run without -O to retain assertions.')


def main():
    parser=ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    table=seed(160)
    assert table==seed(256)
    settings={970600:(155,68,76,2600),888500:(147,43,76,1900),878700:(147,43,76,1900)}
    result={}
    for key,r in table['records'].items():
        u=r['seed_e8']
        a=verify(u,160)
        assert a==verify(u,256)
        print(key,u,a['bound_e10'],flush=True)
        v=trace(a,*settings[u],160)
        assert v==trace(a,*settings[u],256)
        g=min(v['direct_e8'],v['rate_e8'])
        print(key,v['direct_e8'],v['rate_e8'],flush=True)
        result[key]=dict(pressure=a,growth=v,gap_e8=g)
    body=json.dumps(result,indent=2,sort_keys=True)+'\n'
    if args.write:
        RECORD.write_text(body)
    assert RECORD.read_text()==body


if __name__=='__main__':
    main()
