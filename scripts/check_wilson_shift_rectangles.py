"""Checks for WILSON_SHIFT_RECTANGLES.md. No four-dimensional mass estimate."""
from collections import Counter
from itertools import combinations_with_replacement
import json
import math
import numpy as np
from scipy.integrate import quad
from scipy.special import ive

if not __debug__:
    raise RuntimeError("Assertions are required")

counts=Counter()


def regression_tests():
    rng=np.random.default_rng(91022)

    def sphere(n):
        u=rng.normal(size=(n,4))
        return u/np.linalg.norm(u,axis=1)[:,None]

    for n in (11,23):
        for beta in (.35,1.,3.,5.):
            for _ in range(8):
                x=sphere(n)
                a=sphere(4)
                while np.linalg.cond(a)>15:
                    a=sphere(4)
                tr=x@a.T
                tau=rng.uniform(.01,1.,size=(2,n))
                w=(tau[0]-tau[1])/tau.sum(axis=0)
                f=tau*np.exp(beta*tr[:,0])
                mass=f.sum(axis=1)
                pp,pm=f/mass[:,None]
                prob=f.sum(axis=0)/mass.sum()
                new=(mass[0]-mass[1])/mass.sum()
                delta=prob@(w-new)**2
                assert abs(prob@w-new)<1e-13
                g=(beta/2)*(1-new**2)*((pp-pm)@x)
                test=(w-new)*np.sqrt(prob)
                for h in range(1,5):
                    cost=beta*np.linalg.norm(x-a[h-1],axis=1)**2
                    prices=[beta*np.linalg.norm(x-a[0],axis=1)**2]
                    for i in range(1,h):
                        prices.append(beta*np.linalg.norm(a[i]-a[i-1])**2)
                    assert np.all(cost<=h*sum(prices)+1e-13)
                    assert abs((prob*(w-new))@cost+2*a[h-1]@g)<1e-12
                    assert 4*(a[h-1]@g)**2<=delta*(prob@cost**2)+1.e-12
                    counts['rectangle_costs']+=1

                def projected(features,d):
                    basis=np.stack([np.prod(features[:,c],axis=1)
                                    for k in range(1,d+1)
                                    for c in combinations_with_replacement(range(4),k)],axis=1)
                    centered=basis-prob@basis
                    design=np.sqrt(prob)[:,None]*centered
                    pred=design@np.linalg.lstsq(design,test,rcond=1e-12)[0]
                    cov=.5*(1-new**2)*((pp-pm)@basis)
                    assert np.max(np.abs(design.T@test-cov))<2e-12
                    return pred@pred

                previous=0.
                for degree in (1,2,3):
                    fit=projected(tr,degree)
                    assert abs(fit-projected(x,degree))<1e-9
                    assert previous-1.e-10<=fit<=delta+1.e-10
                    if degree==1:
                        c=x-prob@x
                        cov=(c.T*prob)@c
                        assert abs(fit-g@np.linalg.solve(cov,g)/beta**2)<1e-10
                    previous=fit
                    counts["projection_spaces"]+=1
                assert abs(previous-delta)<1e-9
                s=np.linalg.svd(a,compute_uv=False)[-1]
                dist=1/np.linalg.norm(np.linalg.inv(a),axis=0)
                assert dist.min()<=2*s+1.e-12
                counts["four_row_tests"]+=1


def degree_and_budget():
    for L in (8,16,1000,10**6):
        for beta in (.001,1.,10.,500.,10**5):
            r=1/(48*(1+beta))
            d=math.ceil(2/r*(12*math.log(L)+4*math.log(8/r)+math.log(2)))
            assert 12*beta*math.sinh(r)<.5
            assert 1/math.tanh(r/4)<8/r
            assert math.log(2)+4*math.log(8/r)-r*d/2<=-12*math.log(L)+1e-10
            assert 3*(L//2-1)*L**3<=1.5*L**4
            counts["degree_bounds"]+=1
    rng=np.random.default_rng(1541)
    for _ in range(100):
        terms=rng.uniform(0,1,size=40)**4
        x=terms.sum()
        y=x
        error=0.
        for term in terms[:-1]:
            lost=term*rng.uniform()
            y*=1-(term-lost)/x
            x-=term
            error+=lost
            assert x-1.e-12<=y<=x+error+1.e-12
            counts["budget_steps"]+=1

def integrate(f):
    return quad(f,0.,14.,epsabs=1.e-12,epsrel=1.e-12,limit=150)[0]


def cylinder(d):
    # S=D, b=theta=1. Small-angle rescaling in the pole integrals.
    beta=float(d*d)
    q=ive(2,beta)/ive(1,beta)
    def chord(x):
        return 2*beta*math.sin(x/(2*d))**2
    def wt(x):
        return beta*math.sin(x/d)**2*math.exp(-chord(x))
    norm=integrate(wt)
    def mean(g):
        return integrate(lambda x: wt(x)*g(x))/norm
    m=mean(chord)
    assert abs(1-m/beta-q)<2.e-13
    # Variance along w and variance in one perpendicular coordinate.
    par=mean(lambda x:(chord(x)-m)**2)/beta**2
    perp=mean(lambda x: math.sin(x/d)**2)/3
    assert abs(perp-q/beta)<1.e-12
    assert abs(par+3*perp-(1-q*q))<1.e-12
    def lin2(x):
        v=math.sin(x/d)**2
        return (par**2*(1-v)+perp**2*v)/(par*(1-v)+perp*v)
    single=beta*mean(lin2)/2
    joints=[beta*(par+k*perp)/2 for k in range(4)]
    assert joints[0]<single<joints[1]
    sigma=np.diag([par,perp,perp,perp])
    rng=np.random.default_rng(707+d)
    for h in range(1,5):
        for _ in range(8):
            extra=rng.normal(size=(h-1,4))
            a=np.vstack([np.eye(4)[0],extra])
            u,_,_=np.linalg.svd(np.sqrt(sigma)@a.T,full_matrices=False)
            assert abs(beta*np.trace(u.T@sigma@u)/2-joints[h-1])<1.e-10
            counts["linear_subspaces"]+=1
    energy=-beta*math.log(q)
    assert energy>joints[-1] and abs(energy-1.5)<1./beta
    return dict(D=d,S=d,energy=round(energy,8),linear_h2=round(single,8),
                linear_prefix=[round(x,8) for x in joints])


def main():
    regression_tests()
    degree_and_budget()
    rows=[cylinder(d) for d in (8,16,32,64,128,256)]
    single=integrate(lambda x: math.sqrt(2/math.pi)*x**4*math.exp(-x*x/2)/(x*x+1.5))/2
    assert abs(single-rows[-1]["linear_h2"])<5e-5
    for i,val in enumerate(rows[-1]["linear_prefix"]):
        assert abs(val-i/2)<5e-5
    print(json.dumps(dict(scope="Finite conditional regressions and two-cylinder reference integrals only.",
                          counts=dict(counts),prefix_heights=[1,2,3,4],cylinders=rows,
                          linear_h2_limit=round(single,8)),sort_keys=True,indent=2))


if __name__=="__main__":
    main()
