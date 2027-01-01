"""Vacuum law of an integrated longitudinal metric change on adjacent intervals.

Use normalized circle measure, nonzero Fourier modes, hbar=1 and outgoing
Hankel normal ordering. Both physical endpoints are at positive areal time.
"""

import numpy as np
from scipy.integrate import quad_vec
from scipy.linalg import eigh
from scipy.special import hankel2


def primitives(n, time):
    x = n*time
    h0, h1 = hankel2(0,x), hankel2(1,x)
    scale = np.pi/2
    pair = scale * (x*x*(h0*h0+h1*h1)-x*h0*h1)
    diagonal = scale * (x*x*(abs(h0)**2+abs(h1)**2)-x*(h0*np.conj(h1)).real)
    return diagonal, pair


def bands(n, start, end):
    ds, bs = primitives(n, start)
    de, be = primitives(n, end)
    d, b = de-ds, be-bs
    gap = np.sqrt((d-abs(b))*(d+abs(b)))
    z = -np.conj(b)/(d+gap)
    loss = abs(b)**2/(d+gap)
    return d,b,gap,z,loss


def check_integral(n, start, end):
    def currents(t):
        u = np.sqrt(np.pi)*hankel2(0,n*t)/2
        du = -n*np.sqrt(np.pi)*hankel2(1,n*t)/2
        return 2*t*np.array([abs(du)**2+n*n*abs(u)**2, du**2+n*n*u**2])
    measured = quad_vec(currents,start,end,epsabs=1e-12)[0]
    d,b,g,z,loss = bands(n,start,end)
    np.testing.assert_allclose(measured,[d,b],rtol=1e-10,atol=1e-12)
    # Diagonalize the actual Hamiltonian restricted to equal occupations.
    k = np.arange(24)
    matrix = np.diag(2*d*k)+np.diag(b*k[1:],1)+np.diag(np.conj(b)*k[1:],-1)
    vals, vectors = eigh(matrix)
    np.testing.assert_allclose([vals[0], vals[1]-vals[0]],[-loss,2*g],rtol=2e-11,atol=3e-12)
    np.testing.assert_allclose(vectors[1,0]/vectors[0,0],z,atol=2e-12)


def main():
    a,b,c = 1.,1+np.pi,1+2*np.pi
    for n in (1,3,11):
        check_integral(n,a,b)
    n = np.arange(1,16385,dtype=float)
    di,bi,gi,zi,loss = bands(n,a,b)
    dj,bj,gj,zj,_ = bands(n,b,c)
    assert min(gi)>0 and max(abs(zi))<1
    variance = abs(bi)@abs(bi)
    # Outgoing-vacuum expectation of exp(-L/4), compared to operator norm.
    s = .25
    z2 = abs(zi)**2
    log_mean = np.sum(s*loss+np.log1p(-z2)-np.log1p(-z2*np.exp(-2*s*gi)))
    print(f"first interval, vacuum variance {variance:.9f}, negative exponential "
          f"mean {np.exp(log_mean):.9f}, norm {np.exp(s*np.sum(loss)):.9f}")
    assert 0 < log_mean < s*np.sum(loss)
    saddle = (1/(a*b)-1/(b*c))/8
    mismatch = abs(zi-zj)/abs(1-np.conj(zi)*zj)
    for k in (100,1000,10000):
        measured = k*k*mismatch[k-1]
        print(f"n={k:5d}: n² ground distance {measured:.9f}, limit {saddle:.9f}")
    np.testing.assert_allclose(measured,saddle,rtol=3e-5)
    # Lower bound on the sum of two positive, ground-shifted cubic moments.
    # 1-|overlap| computed without subtracting two nearly equal probabilities.
    one_minus = mismatch**2/(1+np.sqrt(1-mismatch**2))
    cost = np.minimum(gi,gj)**3*one_minus
    predicted = (2*np.pi)**3*saddle**2/2
    for k in (128,1024,8192):
        block = np.sum(cost[k:2*k])/np.log(2)
        print(f"third-moment lower bound per log cutoff at N={k}: {block:.9f}")
    np.testing.assert_allclose(block,predicted,rtol=.0002)
    for dt in (.1,.03,.01,.003):
        _,pair,_,_,_ = bands(n,1,1+dt)
        ratio = (abs(pair)@abs(pair))/(np.pi*dt/2)
        print(f"window {dt:g}, outgoing variance / short-time asymptote {ratio:.6f}")
    assert .98<ratio<1.01
    # Irrational unequal durations give an oscillatory mismatch; a nonzero
    # mean square is predicted by summing the three squared endpoint weights.
    a2,b2,c2 = .83,2.17,4.61
    _,_,_,z2,_ = bands(n,a2,b2)
    _,_,_,z3,_ = bands(n,b2,c2)
    phases = np.array([1/(a2*(b2-a2)), -(1/(b2-a2)+1/(c2-b2))/b2,
                       1/(c2*(c2-b2))])/8
    average = np.mean((n[1000:]**2*abs(z2[1000:]-z3[1000:]))**2)
    np.testing.assert_allclose(average,phases@phases,rtol=.0005)
    print(f"unequal windows: scaled square mismatch {average:.9f}, "
          f"predicted mean {phases@phases:.9f}")


if __name__ == "__main__":
    main()
