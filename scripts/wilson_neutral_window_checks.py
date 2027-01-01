"""Check the compact smoothing identity, off-site Gaussian pairings, and both spectral densities."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import combinations, product
import sympy as sp

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_neutral_window_checks.json"

def smoothing(cnt):
    # Exact Fourier projector on a small periodic lattice.  The compact
    # potentials are arbitrary here. No approximation of Green's function
    # is required for the support test.
    rng=np.random.default_rng(9063)
    l=12
    shape=(l,)*4
    orient=list(combinations(range(4),2))
    d=np.exp(2j*np.pi*np.indices(shape)/l)-1
    lap=(np.abs(d)**2).sum(axis=0)
    div=lap.copy()
    div[(0,)*4]=1
    origins=((0,0,0,0),(6,0,0,0),(3,6,0,0))
    rows=[]
    for x in origins:
        e=np.zeros(shape)
        e[x]=1
        h=np.zeros_like(e)
        for z in product((-1,0,1),repeat=4):
            h[tuple((a+b)%l for a,b in zip(x,z))]=rng.uniform(-.03,.03)
        ell=np.fft.fftn(e)
        smooth=ell-lap*np.fft.fftn(h)
        rows.append((ell,smooth))
    changed=False
    for i,(a,b) in enumerate(orient):
        v=np.zeros_like(d)
        z=np.fft.fftn(h)
        v[b]=d[a].conjugate()*z
        v[a]=-d[b].conjugate()*z
        assert np.max(np.abs((d.conjugate()*v).sum(axis=0)))<2e-14
        cnt['transverse_curl_rows']+=1
        for j,(c,f) in enumerate(orient):
            P=((b==f)*d[a]*d[c].conjugate()-(b==c)*d[a]*d[f].conjugate()
               -(a==f)*d[b]*d[c].conjugate()+(a==c)*d[b]*d[f].conjugate())/div
            for k,m in combinations(range(3),2):
                raw=(rows[k][0].conjugate()*P*rows[m][0]).mean()
                new=(rows[k][1].conjugate()*P*rows[m][1]).mean()
                assert abs(raw-new)<1e-14
                cnt['disjoint_orientation_pairs']+=1
            diff=(P*(abs(rows[0][0])**2-abs(rows[0][1])**2)).mean()
            changed |= i==j and abs(diff)>1e-3
    assert changed
    cnt['overlap_negative_control']+=1


def pairings(slots):
    if not slots:
        yield ()
        return
    for j in range(1,len(slots)):
        for rest in pairings(slots[1:j]+slots[j+1:]):
            yield ((slots[0],slots[j]),)+rest


def gaussian(cnt):
    # One color. Summation over slots in the centered products,
    # including the subtractions as separate choices.
    rng=np.random.default_rng(936)
    for k in range(2,6):
        z=rng.integers(-4,4,size=(k,k)).astype(object)
        cov=z@z.T
        fixed=None
        for bump in range(3):
            C=cov+np.eye(k,dtype=object)*bump
            ex=0
            for mask in product((False,True),repeat=k):
                slots=[]
                scale=1
                for i,keep in enumerate(mask):
                    if keep:
                        slots.extend([i,i])
                    else:
                        scale*=-C[i,i]
                for pairs in pairings(slots):
                    term=scale
                    for i,j in pairs:
                        term*=C[i,j]
                    ex+=term
            if fixed is None:
                fixed=ex
            assert fixed==ex
            if k==2:
                assert ex==2*C[0,1]**2
            cnt['integer_centered_wick_products']+=1
def spectral(cnt):
    t,x,y,z=sp.symbols('t x y z',real=True)
    r=t*t+x*x+y*y+z*z
    w=x*x+y*y
    def D(u):
        return sum(sp.diff(u,v,2) for v in (t,x,y,z))
    def H(u):
        return -(sp.diff(u,x,2)+sp.diff(u,y,2))
    base=8*sp.pi/r**2
    assert sp.cancel(3*D(D(base))/(512*sp.pi**5)-9/(sp.pi**4*r**4))==0
    a=D(D(base))+H(D(base))+H(H(base))
    assert sp.cancel(a/(2560*sp.pi**5)-3*(1-2*w/r)**2/(2*sp.pi**4*r**4))==0
    cnt['exact_cone_transforms']+=2
    # Independently integrate the energy marginals in polar coordinates.
    s=1-x*x
    h=x*x*(1-y*y)
    for q,den,c in [(3*s*s,512,9),(s*s+s*h+h*h,2560,sp.Rational(3,2))]:
        v=2*sp.integrate(x*x*q,(y,-1,1),(x,0,1))/den
        assert v*sp.factorial(7)==c
        cnt['exact_energy_marginals']+=1
    rng=np.random.default_rng(198)
    for _ in range(25):
        x=rng.normal(size=4)
        i=np.eye(4)-2*np.outer(x,x)/(x@x)
        pairs=list(combinations(range(4),2))
        p=np.array([[i[a,c]*i[b,d]-i[a,d]*i[b,c] for c,d in pairs] for a,b in pairs])
        assert np.max(np.abs(p@p.T-np.eye(6)))<2e-14
        cnt['orthogonal_two_form_blocks']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    smoothing(cnt)
    gaussian(cnt)
    spectral(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite lattice identities, centered Gaussian tests and analytic constants only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

