"""Check the finite identities and constants for growing Wilson bands."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from math import cosh, factorial, log1p, pi, sinh, sqrt
from numpy.polynomial.legendre import leggauss


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_band_information_checks.json"

def constants(c):
    q = Q(1759, 200)
    assert Q(17321, 10000)**2 > 3
    # pi > 3.1415 by the alternating Machin series.
    def partial(x, length):
        return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(length))
    assert 16*partial(Q(1, 5), 6) - 4*partial(Q(1, 239), 3) > Q(31415, 10000)
    assert 128*Q(31415, 3*17321) > q**2
    t = Q(96, 25)
    assert (Q(7, 16)-Q(1, 4096))*(q-q*q/8192) > t
    assert sum(t**(2*i)/factorial(2*i) for i in range(6)) > Q(93, 4)
    assert Q(1, 10000)+Q(4, 93)**2 < Q(2, 1025)
    c["rational_constant_chains"] += 1
    x, w = leggauss(52)
    u = (x+1)/4
    k = 3*sqrt(3)/pi
    weight = k/(1+12*u**2)
    assert abs(w@weight/2-1) < 1e-13
    assert abs(w@((1+12*u**2)*weight**2)/2-k) < 1e-13
    c["weight_integrals"] += 2


def binary_experiments(c, rng):
    for m in range(2, 10):
        for _ in range(18):
            prob = rng.integers(1, 50, m).tolist()
            prob = [Q(j, sum(prob)) for j in prob]
            raw = rng.integers(1, 110, m).tolist()
            mean = sum(p*r for p, r in zip(prob, raw))
            laws = list(zip(prob, [x/mean for x in raw]))
            t = sum(p*max(0, r-1) for p, r in laws)
            pos = sum(p for p, r in laws if r > 1)
            den = sum(p*q*(r+s) for p,r in laws for q,s in laws if r>1>=s)
            assert den == 2*pos*(1-pos)+(1-2*pos)*t <= (1+t*t)/2
            v = sum(p*q*(r-s)**2/(2*(r+s)) for p,r in laws for q,s in laws)
            assert v >= 2*t*t/(1+t*t)
            a = Q(1,32)
            assert v >= Q(2,1025)+4*a*(t-a)/(1+a*a)**2
            c["rational_two_candidate_rows"] += 1
    for i in range(1, 100):
        t = Q(i,100)
        p = (1-t)/2
        r, s = 1+t/p, 1-t/(1-p)
        assert p*r+(1-p)*s == 1 and r>1>=s>0
        assert p*(1-p)*(r-s)**2/(r+s) == 2*t*t/(1+t*t)
        c["sharp_rational_rows"] += 1


def posterior_bridge(c):
    # Fixed incoming endpoint, two unit endpoints +/-1 on a quaternion axis.
    # Prior log odds 2b includes the Wilson crossing factor.
    z, w = leggauss(720)
    z *= 12
    w *= (12/sqrt(2*pi))*np.exp(-z*z/2)
    for beta in (0.125, 0.75, 2., 4.):
        for u in (0.06, 0.17, 0.31, 0.49):
            snr = beta*u/(1-u)
            r = sqrt(snr)
            for b in (-0.74, 0., 0.31):
                der = cost = 0.
                for h in (-1,1):
                    prob = (1+h*np.tanh(b))/2
                    M = np.tanh(b+snr*h+r*z)
                    du = (h+z/(2*r))*beta/(1-u)**2
                    der += prob*(w@(2*M*(1-M*M)*du))
                    cost += prob*(w@((1-M*M)*beta/(1-u))**2)/beta
                assert abs(der-cost)<2e-11
                c["bridge_derivatives_quadrature"] += 1


def quat(a, b):
    a, b = np.broadcast_arrays(a, b)
    x,y = a[..., :1], b[..., :1]
    u,v = a[..., 1:], b[..., 1:]
    return np.concatenate([x*y-(u*v).sum(axis=-1,keepdims=True),
                           x*v+y*u+np.cross(u,v)],axis=-1)


def unit(rng, m):
    x = rng.normal(size=(m,4))
    return x/np.linalg.norm(x,axis=1,keepdims=True)


def check_geometry(c, rng):
    # Three spatial directions, 3^3 torus. Each column is a vertex rotation.
    labels = np.arange(27).reshape((3,3,3))
    src = np.tile(labels.ravel(),3)
    dst = np.concatenate([np.roll(labels,-1,d).ravel() for d in range(3)])
    rows = np.arange(81)
    def incidence(X):
        result = np.zeros((81,4,27,3))
        for l,basis in enumerate(np.eye(4)[1:]):
            result[rows,:,src,l] = quat(basis,X)
            result[rows,:,dst,l] = -quat(X,basis)
        return result.reshape(324,81)
    conj = np.array([1,-1,-1,-1])
    for _ in range(10):
        X,Y,D = unit(rng,81),unit(rng,81),unit(rng,27)
        R = quat(quat(D[src],Y),conj*D[dst])
        ix,ir = incidence(X),incidence(R)
        x,w = leggauss(12)
        cost, energy, factor = np.zeros(81),0.,0.
        for point, mass in zip(x,w):
            u = (point+1)/2
            Z = (1-u)*X+u*R
            iz = incidence(Z)
            Q0,_ = np.linalg.qr(iz)
            G = rng.normal(size=324)
            G -= Q0@(Q0.T@G)
            d = u*ir.T@G
            assert np.linalg.norm(d+(1-u)*ix.T@G)<1e-10
            b = min(u,1-u)
            assert d@d <= 12*b*b*(G@G)+1e-11
            # Compare the actual temporal derivative with the ambient rotation.
            omega = rng.normal(size=(27,3))
            a = np.linalg.norm(omega,axis=1,keepdims=True)
            def moved(s):
                rot = np.hstack((np.cos(s*a),np.sin(s*a)*omega/a))
                V = quat(rot,D)
                return quat(quat(V[src],Y),conj*V[dst])
            numerical = u*G@((moved(1e-6)-moved(-1e-6)).ravel())/2e-6
            assert abs(numerical-d@omega.ravel())<1e-7
            wt = 3*sqrt(3)/pi/(1+12*b*b)
            cost += mass/2*wt*d
            energy += mass/2*(G@G)
            factor += mass/2*12*b*b*wt*wt
            c["quaternion_rotations_and_ward_identities"] += 1
        assert cost@cost <= energy*factor
        c["temporal_integral_bounds"] += 1


def profiles(c, rng):
    # Projection lower form for a general sequence of martingale variances.
    # Set the energy coefficient to its sharp generalized eigenvalue.
    for k in (1,2,4,7,13,23):
        for _ in range(55):
            a = np.exp(rng.uniform(-7,4,k+2))
            a /= a.sum()
            theta = rng.random(k)
            U = np.zeros((k+2,k))
            U[0] = 1
            U[1:-1] = np.triu(np.ones((k,k)),1)+np.diag(theta)
            T = U/np.sqrt(a[1:-1])
            for mode in (0,1):
                S = T.T@(a[:,None]*T)
                mu = a@T
                if mode:
                    S -= np.outer(mu,mu)
                K = sqrt(np.linalg.eigvalsh(S)[-1])
                step = log1p(1/K)
                A,B = a[0],a[-1]
                if mode:
                    assert A*B*sinh(k*step)**2<=1-A-B+1.e-9
                    # Find the zero-mean hyperbolic profile via endpoint interpolation.
                    v = np.arange(k+1)*step
                    M = np.zeros((k+2,k+1))
                    M[0,0] = M[-1,-1] = 1
                    M[1:-1,:-1] = np.diag(theta)
                    M[1:-1,1:] += np.diag(1-theta)
                    r = 0.5*np.log((a@(M@np.exp(v)))/(a@(M@np.exp(-v))))
                    f = np.sinh(r-v)
                    g = M@f
                    assert abs(a@g)<1.e-8
                    assert np.max((K*np.diff(f))**2-g[1:-1]**2)<=1+1e-7
                    assert A*f[0]**2+B*f[-1]**2<=1-A-B+1e-8
                    c["within_hypothesis_projection_tests"] += 1
                else:
                    f = 0.
                    for i in range(k):
                        f += sqrt(1+f*f)/K
                    assert f+1e-8>=sinh(k*step)
                    assert A*(1+f*f)<=1-B+1.e-8
                    c["mixed_hypothesis_projection_tests"] += 1


def discrete_martingales(c, rng):
    # Each discrete layer produces an intermediate binary signal using
    # a noisy channel on the new physical bit. Sum all histories explicitly.
    for k in (2,3,5,7):
        path = ((np.arange(2**(k+1))[:,None]>>np.arange(k+1))&1)
        for _ in range(25):
            p = rng.uniform(.01,.99,(2,k+1))
            P = np.stack([np.prod(np.where(path,b,1-b),axis=1) for b in p])
            prob = P.mean(axis=0)
            def post(L):
                return (L[1]-L[0])/(L[1]+L[0])
            M = []
            for n in range(k+1):
                L = np.stack([np.prod(np.where(path[:,:n+1],b[:n+1],1-b[:n+1]),axis=1)
                              for b in p])
                M.append(post(L))
                if n == k:
                    break
                eta = rng.uniform(.001,.5)
                bit = p[:,n+1]
                one = eta+(1-2*eta)*bit
                m1 = post(L*one[:,None])
                m0 = post(L*(1-one)[:,None])
                h = eta+(1-2*eta)*path[:,n+1]
                G = h*m1+(1-h)*m0
                if n == 0:
                    B = []
                    norms = []
                B.append(G)
                norms.append(prob@(h*m1**2+(1-h)*m0**2))
            M = np.array(M)
            V = (M*M)@prob
            assert np.min(np.diff(V))>=-1e-12
            for n in range(k):
                assert V[n]-1e-12<=norms[n]<=V[n+1]+1e-12
                actual = M@(prob*B[n])
                expected = np.r_[V[:n+1],np.full(k-n,norms[n])]
                assert np.max(np.abs(expected-actual))<1e-12
                c["posterior_projection_rows"] += 1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(281209)
    constants(cnt)
    binary_experiments(cnt,rng)
    posterior_bridge(cnt)
    check_geometry(cnt,rng)
    profiles(cnt,rng)
    discrete_martingales(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"Rational thresholds and finite diagnostics. No refining Wilson variance assumption is verified."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

