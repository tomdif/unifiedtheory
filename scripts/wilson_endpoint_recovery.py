#!/usr/bin/env python3
"""Check the rescaling argument in WILSON_ENDPOINT_RECOVERY.md.

--replay uses the corrected Route E 172 worker on one coupling, with the
same class-II input as that audit. C++ intermediates live in a temp folder.
No Route C or Route E files are edited. The rescaling check uses integers.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
import inspect
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SWARM = ROOT/'mass_gap_swarm_20261221'
C = SWARM/'route_c_crossover'
E = SWARM/'route_e_redteam'
RECORD = ROOT/'data'/'wilson_endpoint_recovery.json'
if not __debug__:
    raise RuntimeError('Run without -O to retain all interval checks.')


def check():
    record = json.loads((E/'audit_wave172.json').read_text(),parse_float=F)
    row = record['block3c_mh3x_patch_1ca']['couplings']['b_HK_968']
    proof = row['closures_fixed']['U_lt_001030']
    assert proof['status']=='BELOW_THRESHOLD'
    a = F(103,10000)
    b = F(1043,100000)
    r = F(1036262,10**8)
    assert a == proof['U_target'] < proof['rhs_ub'] < r
    assert r**2 < a*b
    growth = json.loads((ROOT/'data'/'wilson_pressure_growth.json').read_text())
    dest = next(q for q in growth if q['seed_e8']==int(b*10**8))
    assert min(dest['direct_e8'],dest['rate_e8']) > 2370000
    print('Rescaled numerator',r**2,'<',a*b,'with surplus',a*b-r**2)


def replay():
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(E),str(C)]
    import verify_audit_wave172 as audit

    # Reuse the audit's C++ compilation, integer histogram loading and
    # corrected stage 1 verbatim. End before the four-coupling process pool.
    src = inspect.getsource(audit.audit_mh3x_patch_1ca)
    assert src.count('        specs = [')==1
    src = src.split('        specs = [')[0].replace('max_workers=6','max_workers=2')
    src += """
        targets = [('old',1030,100000),('new',1043,100000),('wide',1050,100000)]
        return _worker_patch_m3x_1ca((
            968, (387,10000), (857,100000), (139,10000), 14,
            bins, pairs_rows_data, hist_low, fw_raw_ser,
            tail_max_ser, c2_json['14'], targets, False))
"""
    namespace = dict(vars(audit), ROOT=str(ROOT), SWARM=str(SWARM), ROUTE_C=str(C), ROUTE_E=str(E))
    # Use the same worker function with the repository's current root.
    worker = inspect.getsource(audit._worker_patch_m3x_1ca)
    exec(compile(worker+'\n'+src,'<local-audit-replay>','exec'),namespace)
    bn, result = namespace['audit_mh3x_patch_1ca']()
    assert bn==968
    a = result['closures']
    assert a['old']['status']=='BELOW_THRESHOLD'
    assert a['new']['status']==a['wide']['status']=='PROVED_UNCONDITIONAL'
    assert a['old']['rhs_ub'] < .01036262
    print('Raw cubic comparisons, using the patched endpoint')
    for k,v in a.items():
        print(k,v['U_target'],v['rhs_ub'],v['status'])
    return result


def main():
    p = ArgumentParser()
    p.add_argument('--replay', action='store_true')
    p.add_argument('--write',action='store_true')
    o = p.parse_args()
    check()
    if o.replay:
        r = replay()
        data = json.dumps(r,indent=2,sort_keys=True)+'\n'
        if o.write:
            RECORD.write_text(data)
        assert RECORD.read_text()==data


if __name__=='__main__':
    main()
