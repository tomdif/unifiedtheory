"""Rational Wilson period corrections and averaged-rate checks."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from scipy.special import ive
from wilson_clock_flow_checks import expup

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_periodic_clock_checks.json"


ROWS=[[0.404,0.202,1000,29,1.232,1.872224],[0.4183,0.286,2000,43,0.651,1.239873],[0.425,0.355,5000,47,0.404,0.806639],[0.43,0.455,100000,32,0.163,0.242553],[0.4305,0.47,200000,45,0.088,0.161182]]


def cert(cnt,row,rec):
    d,m,b,k,g,g0=map(lambda z:F(str(z)),row)
    assert d==F(rec["d"]) and m==F(rec["mass"])
    x=2*d/3
    a=F(161,208)
    y=a*x*x
    c=1-2*(x+y)
    assert all(F(rec[key])==z for key,z in [('x',x),('y',y),('alpha',c)])
    assert F(rec["slack_lower"])>0 and c>0
    S=6*(x+y+c*m)
    Z0=4*d+S*S/6
    Z1=4*d/(1-S/3)
    r=k*(3-S)/100
    H=F(1,2)+1/(2*b)
    alpha=F(1,2)-5/(8*b*b)
    w=S+12*d/b
    u=w+r
    assert 0<S<w<u<3 and 0<alpha<H
    G=(Z1+3*Z0)/(8*b)+Z0*S/b+12*d*H/b
    J=5*u**3/(24*b)+2/b**2*(expup(u)-1-u-u**2/2-u**3/6)
    slope=H*u/3+5*u**2/(8*b)+2/b**2*(expup(u)-1-u-u**2/2)
    slack=alpha*r-G-H*(u*u-S*S)/6-J
    delta=alpha-slope
    eta=x*(1-(a+12/b)/(1-1/b))
    assert slack>F(1,10**6) and delta>0 and eta>0
    assert min(18*delta,12*delta+24*alpha*eta)>g>0
    ep=c*(F(1,2)-m)
    value=min(18*ep,12*ep+12*(1-a)*x)
    assert value==F(rec["gap"]) and g0==F(rec["gap_floor_millionths"],10**6)
    assert g0<value<g0+F(1,10**6)
    cnt['exact_hamiltonian_input_rows']+=1
    cnt['exact_finite_step_rows']+=1


def rates(cnt):
    for b in (6,10,100,1000,5000,100000,200000):
        n=np.arange(61)
        C=n*(n+2)
        w=2*C/(n+1)
        A=-b*np.log(ive(n+1,b)/ive(1,b))
        error=A-C/2
        assert np.all(abs(error)<(n+3)*C/(8*b)+1.e-8)
        assert np.all(A>=(.5-.625/b**2)*w-1.e-8)
        assert np.all(A<=(.5+.5/b)*C+1.e-8)
        cnt["averaged_rates"]+=len(n)
        for i in range(1,31):
            for j in range(1,31):
                k=np.arange(abs(i-j),i+j+1,2)
                p=(k+1)/((i+1)*(j+1))
                assert p@abs(error[i]+error[j]-error[k])<(C[i]*w[j]+w[i]*C[j])/b+1.e-8
                cnt["averaged_fusion_differences"]+=1


def log_period(cnt):
    j=np.arange(24)
    theta=np.arange(1,len(j)+1)*np.pi/(len(j)+1)
    O=np.sqrt(2/(len(j)+1))*np.sin(np.outer(theta,j+1))
    x=np.cos(theta)
    for d,_,b,_,g,_ in ROWS:
        s=d/b
        h=np.exp(s*x/2)
        A=-4*b*np.log(ive(1+j,b)/ive(1,b))
        T=(h[:,None]*O*np.exp(-A/b))@O.T*h[None,:]
        ev,Q=np.linalg.eigh(T)
        v=h[:,None]*Q[:,-2:]/O[:,0,None]
        v[:,1]*=np.sign(v[0,1])
        assert v[:,1].min()>0
        q=O.T@(O[:,0,None]*v)
        step=lambda t:(O@(np.exp(-t*A[:,None])*q))/O[:,0,None]
        l0=step(0)
        lm=step(1/b)
        assert np.max(abs(np.log(lm[:,1])-np.log(l0[:,1])+s*x-np.log(ev[-1])))<3.e-10
        assert np.max(abs(lm[:,0]/lm[:,1]-ev[-2]/ev[-1]*l0[:,0]/l0[:,1]))<3.e-9
        assert -b*np.log(ev[-2]/ev[-1])>g
        cnt["isolated_square_period_endpoints"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    records=json.loads(OUT.with_name("wilson_spin_resolvent.json").read_text())
    assert len(ROWS)==len(records)
    for row,rec in zip(ROWS,records):
        cert(cnt,row,rec)
    rates(cnt)
    log_period(cnt)
    s=json.dumps({"counts":cnt, "scope":"exact scalar transfer criteria and finite diagnostics, no continuum assertion"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

