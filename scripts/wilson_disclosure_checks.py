"""Finite checks for balanced couplings, transported deficits and Gaussian patches."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_disclosure_checks.json"

def balanced(cnt,rng):
    """Construct the selected subcouplings and a finite independent tape model."""
    for n in (3,5,10,21):
        for _ in range(8):
            rows=rng.uniform(0.01,1,(n+1,n))
            rows/=rows.sum(axis=1,keepdims=True)
            prior=rng.dirichlet(np.ones(n+1))
            ideal=rows.T@(prior[:,None]*rows)
            mu=prior@rows
            noise=mu[:,None]*rng.dirichlet(np.ones(n),size=n)
            assert np.max(abs(ideal.sum(axis=1)-mu))<1e-14
            a=np.ones(n)
            selected=np.zeros((n,n))
            for j in range(1,257):
                delta=1/(100*(j+1)**2)
                proposal=(1-delta)*ideal+delta*noise
                meet=np.minimum(proposal,proposal.T)
                assert 1-meet.sum()<=2*delta+1e-14
                layer=a[:,None]*a*meet
                r=mu@a
                assert layer.sum()>=r*r-5*delta-1e-14
                new=a-layer.sum(axis=1)/mu
                assert np.min(new)>-1e-13
                assert mu@new<=2/(j+1)+1e-14
                assert np.all(layer<=proposal+1e-14)
                selected+=layer
                assert np.max(abs(selected.sum(axis=0)+mu*new-mu))<1e-13
                assert np.max(abs(selected-selected.T))<1e-14
                a=new
                cnt["subcouplings"]+=1
            # Complete this finite simulation by the identity on its residual.
            # This completion is only a marginal check, not the infinite code.
            full=selected+np.diag(mu*a)
            assert np.max(abs(full.sum(axis=1)-mu))<1e-13
            cnt["completed_marginals"]+=1


def entropy_checks(cnt,rng):
    for n,t,m in product((2,4,9),(3,7),(2,5)):
        for _ in range(8):
            x=rng.dirichlet(np.ones(n))
            # Tape u = (attempt, random coordinate, message). Selected law
            # per attempt and message is dominated by mu times uniform tape.
            table=rng.random((n,7,t,m))
            table/=table.sum(axis=(1,2,3),keepdims=True)
            assert np.max(table)<=1/t
            prob=x[:,None,None,None]*table
            weights=1/(np.arange(1,8)*np.arange(2,9))
            q=weights[:,None,None]/(m*t)
            cost=np.sum(prob*np.log(table/q))
            marginal=prob.sum(axis=0)
            info=np.sum(prob*np.log(table/marginal))
            bound=np.sum(prob*np.log(m/weights[:,None,None]))
            assert -1e-13<=info<=cost+1e-13 and cost<=bound+1e-13
            cnt["entropy_charges"]+=1


def deficits(cnt,rng):
    for n in (5,9,21):
        for _ in range(40):
            pins=rng.dirichlet(np.ones(n))
            other=rng.dirichlet(np.ones(n))
            # The two geometries have identical kernels at fixed pins.
            corr=rng.uniform(.90,1,n)
            signs=np.array(list(product((-1,1),repeat=2)))
            law=(1+corr[:,None]*signs.prod(axis=1))/4
            h=rng.uniform(-1,1,(n,4))
            h[:n//2]=signs.sum(axis=1)/2

            def evaluate(f):
                residual=2*f
                for bits in signs.T:
                    same=bits[:,None]==bits
                    residual=residual-2*(law*f)@same
                return (law*(f*residual/16-residual**2)).sum(axis=1)

            values=evaluate(h)
            positive=evaluate(h*(values>0)[:,None])
            assert np.max(abs(positive-np.maximum(values,0)))<1e-14
            transported=other@values
            assert transported<=np.max(other/pins)*(pins@positive)+1e-13
            # Absolute continuity test with exponent 1/16 by Holder.
            holder=(np.sum(pins*(other/pins)**(16/15)))**(15/16)
            cap=4/16
            assert np.max(positive)<=cap
            assert transported<=cap*holder*(pins@positive/cap)**(1/16)+1e-12
            cnt["pin_truncations"]+=1
            if pins@values<0<np.max(positive):
                cnt["signed_average_hides_bad_pins"]+=1
    assert cnt["signed_average_hides_bad_pins"]>0


def gaussian(cnt):
    pi2lo=Q(98,10)
    zero=16*Q(8,132)**2/(1-Q(10,12*8**2))
    small=16*(Q(40,130**2)+Q(7,200)**2)/(
        4*pi2lo/Q(62,10)**2*(1-Q(10,12*62**2)))
    assert max(zero,small)<Q(3,50)
    assert Q(1,16)-Q(3,50)==Q(1,400)
    assert 2+4*132**2//16==4358
    assert 2*2**2<3**2  # 1 + 2 sqrt(2) < 4
    s=Q(1,2**16)
    floor=s*s*(1-s*s)/4358/400-2**40*15*s**6/36
    assert floor==Q(2465415577,19293818561574294226206720)>Q(1,10**16)
    cnt["gaussian_rational_controls"]+=6
    for d in range(1,41):
        # Integer partition weights with denominator 2d, one coordinate.
        x=np.arange(-3*d,127*d+1)
        j=np.arange(32)[:,None]*4*d
        w=np.clip(3*d-np.abs(x-j),0,2*d)
        w[0,x<0]=2*d
        w[-1,x>124*d]=2*d
        assert np.all(w.sum(axis=0)==2*d)
        assert np.all((w*w).sum(axis=0)<=(2*d)**2)
        assert np.max((np.diff(w,axis=1)**2).sum(axis=0))==2
        assert np.all(w[np.abs(x-j)>3*d]==0)
        cnt["line_partitions"]+=1
        if d<10:
            masses=(0,)
        else:
            masses=(0,.035)
        for mass in masses:
            def ev(length):
                return 16*np.sin(np.pi/(2*(length*d+2)))**2+(mass/d)**2
            assert 16*ev(130)/ev(6)<.06
            cnt["sine_quotients"]+=1
    # Smaller linear problems. Verify projections, the assembled operator,
    # and the lower bound by energy splitting without any large 4D arrays.
    for dim,n,d,mass in product((1,2),(2,3),(1,2),(0,.5,1)):
        width=(4*(n-1)+6)*d+1
        if width**dim>300:
            continue
        points=np.asarray(list(product(range(width),repeat=dim)))
        size=len(points)
        near=np.abs(points[:,None]-points).sum(axis=-1)==1
        prec=(2*dim+(mass/d)**2)*np.eye(size)-near
        root=np.linalg.cholesky(prec)
        total=np.zeros_like(prec)
        for c in product(range(n),repeat=dim):
            center=np.asarray(c)*4*d+3*d
            idx=np.max(np.abs(points-center),axis=1)<=3*d
            local=prec[np.ix_(idx,idx)]
            proj=root[idx].T@np.linalg.solve(local,root[idx])
            assert np.max(abs(proj@proj-proj))<1e-10
            total+=proj
            cnt["local_linear_projections"]+=1
        eig=np.linalg.eigvalsh(total)
        assert min(eig)>=1/4358 and max(eig)<=n**dim+1e-9
        if mass>=.5:
            assert min(eig)>1/16
        cnt["assembled_linear_generators"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(20261228)
    balanced(cnt,rng)
    entropy_checks(cnt,rng)
    deficits(cnt,rng)
    gaussian(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite controls and rational comparisons only, no SU(2) mass bound"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

