"""Independent one-dimensional quadratures for WILSON_SHIFT_LOOPS.md.
This is a two-loop control only. No four-dimensional gauge field is simulated.
"""
import json
import math

from scipy.integrate import quad
from scipy.special import ive

if not __debug__:
    raise RuntimeError("Assertions are required.")


def reduced_partition(b):
    return 1. if b==0 else 2*ive(1,b)/b


def first(b):
    return 0. if b==0 else ive(2,b)/ive(1,b)


def integral(f, upper):
    return quad(f,0.,upper,epsabs=2.e-11,epsrel=2.e-11,limit=160)[0]


def redraw(b):
    # theta is the separation of u and v. w(s)=exp(s) reduced_partition(s).
    def angle(theta, observable):
        s=2*b*math.cos(theta/2)
        density=(2/math.pi*math.sin(theta)**2*math.exp(s-2*b)*
                 reduced_partition(s)/reduced_partition(b)**2)
        return density*observable(s)
    norm=integral(lambda t:angle(t,lambda s:1.), math.pi)
    assert abs(norm-1)<2e-9
    return integral(lambda t:angle(t,lambda s:2*b*(1-first(s)**2)), math.pi)


def profile(d):
    b=float(d)
    r=first(b)
    for j in range(1,9):
        q=ive(j+1,b)/ive(1,b)
        ang=integral(lambda t: math.exp(-2*b*math.sin(t/2)**2)*math.sin((j+1)*t)*math.sin(t),math.pi)
        assert abs(2*ang/(math.pi*(j+1)*reduced_partition(b))-q)<5e-10
        assert 0<q<=r**j*(1+1e-12)
    p=12
    l=p*d
    eig=[(ive(j+1,b)/ive(1,b))**l for j in range(1,16)]
    assert r**(16*l)/(1-r**l)<1e-100
    s=sum(eig)
    deficit=(2*s+s*s-sum(y*y for y in eig))/(1+s)**2
    val=redraw(b)
    energy=-d*math.log(r)
    assert abs(-math.log(deficit)/p+math.log(2)/p-energy)<1.e-7
    # Diagnostics only. This uses the full squared chord, not the clipped score.
    return {"D":d,"energy":round(energy,6),"shift_rate_P12":round(-math.log(deficit)/p,6),
            "scaled_mean_square_chord":round(val,6)}


rows=[profile(d) for d in (8,16,32,64,128,256,512)]
assert abs(rows[-1]["energy"]-1.5)<.002
assert abs(rows[-1]["scaled_mean_square_chord"]-3.)<.006
print(json.dumps({"scope":"Two independent one-link spatial loops only. beta=D. Rounded diagnostics.",
                  "profiles":rows},indent=2,sort_keys=True))
