"""Small Wilson pressure tests, the three-face character integral, and time-column errors."""
import argparse
from math import factorial
import json
import sys
sys.dont_write_bytecode=True
if not __debug__:
    raise RuntimeError('Enable assertions')
from wilson_visit_bound import A, ctx, up, ROOT, DEN, character
import wilson_swarm_bridge as br

SCALE=10**12


def ceil(x):
    return up(x,SCALE)


def floor(x):
    return -ceil(-x)


def pillow(b,lam):
    # Absolute value of the normalized three-loop integral with no trivial faces.
    v=[(j+1)**2*character(j,b)**2*character(j,lam) for j in range(1,13)]
    assert 0<lam<b<1
    # After j=12 the factorial majorant ratio is bounded by 1/2.
    assert (A(15)/14)**2*(b/30)**2*lam/30< A(1)/2
    tail=2*14**2*((b/2)**13/factorial(14))**2*((lam/2)**13/factorial(14))
    signed=sum((-1)**(i+1)*z for i,z in enumerate(v))
    assert signed+tail<0
    fixed=int((lam*SCALE).unique_fmpz())
    return dict(lam=fixed,u_plaquette=ceil(character(1,b)),
                u_rectangle=ceil(character(1,lam)),first=ceil(v[0]),
                absolute=ceil(sum(v)+tail),signed=[floor(signed-tail),ceil(signed+tail)])


def error(T,n,h,lam):
    j=6*lam
    q=j*(1+j*j/4)/4
    assert 0<q<1 and 1<=h<T
    # Same local rule at both periods, T and 2T.
    colors=3 if n%3==0 else 4
    assert n%colors==0
    count=n**3//colors
    wrap=count*4*j*(2*q**(T-1)+q**(2*T-1))
    local=count*4*T*j*q**(h-1)
    return dict(columns=count,h=h,q_upper=ceil(q),wrap=ceil(wrap),
                memory=ceil(local),total=ceil(wrap+local))


def references(upper):
    seed=A(upper)/DEN
    z=br.initial(seed,7)
    s=7
    result={}
    for t in range(4,41):
        n=2*t
        if t==4:
            out=br.initial(seed,n)
        else:
            out=br.plain(t,s,z,[n]*3)
        result[t]=br.h(A(2),out).upper()
        k=(8,9,11,12,14,16,17,19)[t-4] if t<12 else br.round_ratio(155*(t+1))
        assert t<t+1<=s<k
        z=(br.plain(t,s,z,[k]*3)*(t+1)/t).lower()
        s=k
    return result


def main(bits):
    ctx.prec=bits
    b=A(82)/100
    lam=b*3/16
    scaled=lam*2/5
    src=json.loads((ROOT/'data/wilson_marked_pairs.json').read_text())
    assert src['denominator']==DEN
    inputs=[src['at_endpoint']['upper'],src['below_endpoint']['upper'],src['clocks'][2]['upper']]
    assert inputs==[208739,229026,262381]
    tiny=A(307274)/DEN
    assert src['clocks'][-1]['upper']==307274
    cap=br.h(A(2),-tiny.log())
    c0=2*(A(inputs[1])/DEN).log1p()
    direct=dict(cap=floor(cap),reference=ceil(c0),margin=floor(cap)-ceil(c0))
    cap=br.h(A(2),A(6785)/2000)
    assert cap<A(1)/10
    levels=[references(x) for x in inputs]
    targets=[]
    for t in (4,5,6,8,10,12,16,20,40):
        refs=[ceil(v[t]) for v in levels]
        slack=[floor(cap)-z for z in refs]
        assert min(slack)>0
        record=dict(t=t,n=2*t,H_upper=refs,cap=floor(cap),margin=slack)
        if t in (8,16,20,40):
            h={8:7,16:8,20:8,40:10}[t]
            record['scaled']=error(t,2*t,h,scaled)
            assert record['scaled']['total']<slack[1]
        if t in (16,20,40):
            h={16:15,20:16,40:18}[t]
            record['raw']=error(t,2*t,h,lam)
            assert record['raw']['total']<slack[1]
        targets.append(record)
    return dict(scale=SCALE,direct=direct,reference_inputs=inputs,targets=targets,
                raw=pillow(b,lam),scaled=pillow(b,scaled))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--bits',type=int,choices=(160,256),default=160)
    args=parser.parse_args()
    rec=json.dumps(main(args.bits),sort_keys=True,indent=2,allow_nan=False)+'\n'
    if args.write:
        (ROOT/'data/wilson_small_exit.json').write_text(rec)
    print(rec,end='')

