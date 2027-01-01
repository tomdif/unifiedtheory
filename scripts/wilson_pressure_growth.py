#!/usr/bin/env python3
"""Carry verified dual results into the integer-clock infinite induction."""

from argparse import ArgumentParser
import json
from pathlib import Path

from wilson_swarm_bridge import A, ctx, lower, plain, inverse, change, round_ratio
from wilson_pressure_program import verify

DATA = Path(__file__).resolve().parents[1] / 'data'
RECORD = DATA / 'wilson_pressure_growth.json'
if not __debug__:
    raise RuntimeError('Run without -O to retain all interval checks.')


def partial(t,s,k,z):
    """Worst plain parameter with at least one non-full side."""
    vals = [plain(t,s,z,[k,k])]
    if k>s+1:
        for i in range(3):
            args = [k]*3
            args[i] -= 1
            vals.append(plain(t,s,z,args))
    return min(vals)


def trace(row,ratio,off,stop,terminal,precision):
    ctx.prec = precision
    units = row['seed_e8']
    assert verify(units,precision)==row
    seed = A(units)/10**8

    def start(k):
        z1 = inverse(A(6)/4,A(k)/4*seed.log1p())
        return plain(4,6,z1,[k,k])

    history = {m:(4,start(m)) for m in range(7,9)}
    history[6] = (4,inverse(A(6)/4,A(6)/4*seed.log1p()))
    prefix = {5:9, 6:11, 7:13, 8:14, 9:16}
    t,s,z = 5,8,(history[8][1]*5/4).lower()
    full = (inverse(A(16)/9,A(16)/9*(A(row['bound_e10'])/10**10))*10/9).lower()
    direct = A(1)
    clipped = None
    checkpoint = []
    while t<terminal:
        k = prefix.get(t,min(max(s+1,round_ratio(ratio*(t+1))),t+1+off))
        if t+1==terminal:
            k = 2*terminal
        if 200<=t+1<terminal:
            direct = min(direct,(plain(t,s,z,[2*(t+1)]*3)/t).lower())
        assert t+1<=s<k
        if 6<=t<stop:
            if t==10:
                assert s==16 and clipped is not None and z==full
            current = z
            for sides in ((s,s),(k,s),(k,k)):
                current = change(t,s,k,current,sides,history)
            cut = partial(t,s,k,z)
            assert cut>current
            if t==9:
                assert s==14 and k==16
                clipped = (cut*10/9).lower()
            if t==10:
                # At least one target below 16 is already frozen.
                assert plain(t,s,clipped,[k,k])>current
        else:
            current = plain(t,s,z,[k]*3)
        if s<stop:
            for m in range(s+1,k+1):
                history[m] = (t,current if m==k else plain(t,s,z,[m]*3))
        if t in (9,10,11,20,50,100,200,terminal-1):
            checkpoint.append([t,s,k,lower(z),lower(current)])
        t,s,z = t+1,k,(current*(t+1)/t).lower()
        if t==10:
            # Only the full 16-cube branch receives the extra estimate.
            assert full>z
            z = full
    assert s==2*t and t>=120
    rate = (z/t-A(3003)/1000/(t-1)).lower()
    assert t*rate>15 and z>15 and t>=120
    return dict(seed_e8=units, bound_e10=row['bound_e10'], ratio=ratio, offset=off,
                stop=stop, terminal=terminal, full_e8=lower(full), clipped_e8=lower(clipped),
                rate_e8=lower(rate), direct_e8=lower(direct), clocks_e8=checkpoint)


def main():
    parser=ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    inputs = json.loads((DATA/'wilson_pressure_program.json').read_text())
    settings = {1050000:(163,10000,130,2100),1043000:(161,10000,130,1350),
                1020000:(157,100,90,900),923402:(153,44,56,600)}
    answers = []
    assert [q['seed_e8'] for q in inputs]==list(settings)
    for row in inputs:
        pars = settings[row['seed_e8']]
        a = trace(row,*pars,160)
        assert a==trace(row,*pars,256)
        print(a['seed_e8'],a['direct_e8'],a['rate_e8'],flush=True)
        answers.append(a)
    s=json.dumps(answers,indent=2,sort_keys=True)+'\n'
    if args.write:
        RECORD.write_text(s)
    assert s==RECORD.read_text()


if __name__=='__main__':
    main()
