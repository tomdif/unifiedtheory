"""Exact transfer comparisons and numerical S^3 tests for WILSON_SHIFT_FORCE.md.
The examples test identities, not the uniform infrared estimate.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
import json
import math
import os
import numpy as np
from scipy.special import ive
from scipy.integrate import quad

if not __debug__:
    raise RuntimeError("Assertions are required")

counts = Counter()


def ring(m,n,t,order):
    # A spectator row of the degenerate periodic Z/2 model, t=exp(beta/2).
    states=list(product((-1,1),repeat=m))
    size=len(states)
    h=[states.index(w[m//2:]+w[:m//2]) for w in states]
    v=[t**sum(i*j for i,j in zip(w,w[1:]+w[:1])) for w in states]
    k=[[t**2,t**-2],[t**-2,t**2]]
    q=np.array([[v[i]*v[j]*t**(2*sum(a*b for a,b in zip(x,y)))
                 for j,y in enumerate(states)] for i,x in enumerate(states)],dtype=object)
    Q=[np.eye(size,dtype=int).astype(object)*F(1)]
    for _ in range(2*n):
        Q.append(Q[-1]@q)
    ordinary=sum(Q[-1].diagonal())
    mixed=sum((Q[-1][j,j]+Q[-1][h[j],j])/2 for j in range(size))
    rho=ordinary/mixed-1
    p=1+rho
    assert 0<rho<1
    # Dynamic programming on hybrid cuts. Bit 0 is the old spin -1.
    def propagate(arm,mask):
        return [a*k[0][0]+arm[j^mask]*k[0][1] for j,a in enumerate(arm)]
    masks=[1<<(m-1-e) for e in order]
    previous=None
    wt_end=None
    weighted=normalized=ordinary_loss=F(0)
    for i in range(1,n):
        rows=[defaultdict(F) for _ in range(m)]
        for anchor in range(size):
            a=[v[r]*Q[i][anchor,r] for r in range(size)]
            b=[v[r]*Q[i][h[anchor],r] for r in range(size)]
            # D,E,T carry mass, terminal W, terminal W^2.
            def terminal(j):
                x,y=Q[n][anchor,j],Q[n][h[anchor],j]
                return [(x+y)/2,(x-y)/2,(x-y)**2/(2*(x+y))]
            d,e,g=(Q[n-i-1] @ np.array([terminal(j) for j in range(size)],
                                      dtype=object)).T
            tails=[([x*y for x,y in zip(v,d)],
                    [x*y for x,y in zip(v,e)],
                    [x*y for x,y in zip(v,g)])]
            for mask in reversed(masks):
                tails.append(tuple(propagate(arm,mask) for arm in tails[-1]))
            for j,mask in enumerate(masks):
                out=rows[j]
                d,e,g=tails[m-1-j]
                c=propagate(a,mask)
                f=propagate(b,mask)
                for w in range(size):
                    new=(c[w]-f[w])/(c[w]+f[w])
                    y=1 if w&mask else -1
                    mu=(c[w]+f[w])/2
                    m0=mu*d[w]
                    m1=mu*e[w]
                    m2=mu*g[w]
                    r0=c[w]*(d[w]+e[w])
                    av=charge=delta=variance=plus=minus=F(0)
                    overlap=signed=tv=absdiff=F(0)
                    for xidx in (w,w^mask):
                        x=1 if xidx&mask else -1
                        z=k[0][int(w!=xidx)]
                        wt=(a[xidx]+b[xidx])*z/(2*mu)
                        old=(a[xidx]-b[xidx])/(a[xidx]+b[xidx])
                        pp=a[xidx]*z/c[w]
                        pm=b[xidx]*z/f[w]
                        assert (b[xidx]/a[xidx])*(pp/pm)==f[w]/c[w]
                        overlap+=pp*pm/wt
                        signed+=pp*old
                        tv+=abs(pp-pm)/2
                        absdiff+=wt*abs(old-new)
                        av+=wt*old
                        charge+=wt*(x-y)**2
                        delta+=wt*(old-new)*(x-y)
                        variance+=wt*(old-new)**2
                        plus+=a[xidx]*z*x/c[w]
                        minus+=b[xidx]*z*x/f[w]
                        out['v']+=a[xidx]*z*(d[w]+e[w])*old**2
                        out['correction']+=m1*wt*old**3
                        out['R']+=a[xidx]*z*(d[w]+e[w])*(x-y)**2
                    assert av==new
                    assert variance==(1-new**2)*(1-overlap)
                    assert absdiff==(1-new**2)*tv
                    assert signed-new==(1-new)*(1-overlap)
                    assert 0<=overlap<=1
                    out['signed']+=r0*signed
                    out['affinity_loss']+=r0*(1-new)*(1-overlap)
                    counts["overlap_identities"]+=1
                    counts["likelihood_ratios"]+=2
                    assert delta==(1-new**2)*(plus-minus)/2
                    assert delta**2<=charge*variance and charge>0
                    gain=delta**2/charge
                    out['xi']+=m0*(variance+new**2)
                    out['next']+=m0*new**2
                    out['weighted']+=m2*(variance+new**2)
                    out['wnext']+=m2*new**2
                    out['loss']+=m0*variance
                    out['b']+=m2*variance
                    out['base']+=m0*gain
                    out['cross']+=m1*new*gain
                    out['raw']+=r0*gain
                    out['K']+=r0*charge
                    counts['conditional_means']+=1
                a,b=c,f
        for row in rows:
            r={t:a/mixed for t,a in row.items()}
            assert r['xi']==r['loss']+r['next']
            assert r['signed']==r['xi']+rho
            assert r['affinity_loss']==r['loss']
            assert r['weighted']==r['b']+r['wnext']
            assert r['raw']==r['base']+r['cross']
            assert r['base']<=r['loss'] and r['cross']**2<=r['loss']*r['b']
            assert r['v']==r['xi']+r['correction']
            assert 7*r['xi']<=8*r['v'] and r['correction']**2<=r['xi']*rho
            assert (r['K']-r['R'])**2<=16*r['loss']
            if previous is not None:
                assert r['xi']==previous and r['weighted']==wt_end
            previous=r['next']
            wt_end=r['wnext']
            weighted+=r['b']
            normalized+=r['loss']/r['xi']
            ordinary_loss+=r['raw']/r['v']
            counts["hybrid_steps"]+=1
    assert previous==rho and weighted<=rho
    assert ordinary_loss<=normalized+4
    assert float(normalized)<=-math.log(float(rho))+1e-14
    counts["exact_rings"]+=1
    return dict(links=m,ticks=2*n,t=str(t),order=order,
                ordinary_floor_1e7=int(10**7*ordinary_loss),
                decrement_floor_1e7=int(10**7*normalized))


def su2_checks():
    # Check the tilted one-face order by the character coefficients.
    for beta in (.5,1.,4.,16.,64.,128.):
        for u in (.01,.1,.5,.8):
            b=beta*(1-u)
            ratio=(beta/b)*ive(1,b)/ive(1,beta)
            assert ratio<=(1-u)**(-1.5)*(1+1e-12)
            for j in range(1,21):
                assert ive(j+1,b)/ive(1,b)<=ive(j+1,beta)/ive(1,beta)+1e-12
                counts["coefficient_checks"]+=1
        def haar(g):
            return quad(lambda x: math.exp(-2*beta*math.sin(x/2)**2)*math.sin(x)**2*g(x),
                        0.,math.pi,epsabs=1e-14,epsrel=1e-11)[0]
        assert 2*beta*haar(lambda x:1-math.cos(x))/haar(lambda x:1.)<=3.
        counts["haar_means"]+=1

    # Test the uniform single-link relative Taylor bound and its propagation.
    for L in (8,10,64,512,10**8,10**20):
        for beta in (.001,.1,1,2.5,10,20,100.,1000.,10**5):
            k=math.ceil(64*(1+beta+math.log(L)))
            r=k*(k+1)*(2*k+1)//6
            logerr=math.log1p(math.sqrt(r))+12*beta+k*math.log(6*beta)-math.lgamma(k+1)
            assert logerr<=-k/2<=-32*math.log(L)
            assert (L//2)*(3*L**3)*4<=6*L**4
            counts["moment_bounds"]+=1

    # Arbitrary atomic incoming measures on S^3 test the four-vector derivative.
    rng=np.random.default_rng(7302)
    def sphere(n):
        x=rng.normal(size=(n,4))
        return x/np.linalg.norm(x,axis=1,keepdims=True)
    for beta in (.2,1.,4.,11.):
        for _ in range(40):
            u=sphere(9)
            w=sphere(1)[0]
            a,b=rng.uniform(.2,2.,size=(2,9))
            def values(z):
                kernel=np.exp(beta*(u@z))
                return a*kernel,b*kernel
            def score(z):
                aa,bb=values(z)
                return (aa.sum()-bb.sum())/(aa.sum()+bb.sum())
            aa,bb=values(w)
            p=(aa+bb)/(aa.sum()+bb.sum())
            prior=(a-b)/(a+b)
            post=score(w)
            gain=.5*(1-post*post)*((aa@u)/aa.sum()-(bb@u)/bb.sum())
            assert np.allclose(gain,(p*(prior-post))@(u-w),atol=1e-13,rtol=1e-13)
            assert gain@gain<=(p@((prior-post)**2))*(p@np.sum((u-w)**2,axis=1))+1e-13
            f=aa/aa.sum()
            g=bb/bb.sum()
            h=f@(g/p)
            assert abs(p@((prior-post)**2)-(1-post*post)*(1-h))<2e-14
            assert abs(f@prior-post-(1-post)*(1-h))<2e-14
            assert abs(-2*beta*gain@w-beta*(p*(prior-post))@np.sum((u-w)**2,axis=1))<1e-12
            counts["atomic_overlap_and_trace"]+=1
            for e in np.eye(4):
                diff=(score(w+1e-5*e)-score(w-1e-5*e))/2e-5
                assert abs(diff-beta*gain@e)<1e-7
                counts["response_components"]+=1


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--lean",action="store_true")
    args=ap.parse_args()
    su2_checks()
    rows=[]
    for m,n in ((2,4),(2,7),(4,3)):
        for t in (F(13,12),F(5,4)):
            order=list(range(m))
            rows.append(ring(m,n,t,order))
            if m==4:
                rows.append(ring(m,n,t,[0,2,3,1]))
    print(json.dumps({"scope":"Exact spectator rings and numerical SU(2) local checks only.",
                      "counts":dict(counts),"rings":rows},indent=2,sort_keys=True))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS=("ShiftForce",)
        replay.verify_lean(os.environ.copy())


if __name__=="__main__":
    main()
