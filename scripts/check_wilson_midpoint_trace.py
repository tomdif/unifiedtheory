"""Exact thresholds, positive-transfer checks and a two-spin Gaussian computation."""
import argparse
from fractions import Fraction as F
import json
from math import factorial, isqrt
import os

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def thresholds():
    rows = []
    for cost, floor, cap in ((".374", ".68795", ".097382"), (".380", ".68380", ".10000")):
        g, r, u = map(F, (cost, floor, cap))
        # Odd partial sums underestimate exp(-g) for these arguments.
        low = sum((-g)**i / factorial(i) for i in range(8))
        t = F(".06")
        assert r < low and t < r < 1
        assert max((1-r)**2, t/(r-t)) < u
        rows.append(dict(cost=cost, floor=floor, trace=cap,
                         upper=str(max((1-r)**2, t/(r-t)))))
    return rows


def close(a, b, tol=2.e-10):
    assert np.allclose(a, b, atol=tol, rtol=tol), (a, b)


def feature(Q, T):
    vals, hs = np.linalg.eigh(Q)
    assert vals.min() > -2.e-14
    z = (np.maximum(vals, 0.)**T).sum()
    W = hs * (np.maximum(vals, 0.)**(T/2))
    v = np.sqrt(np.sum(W*W, axis=1)/z)
    phi = W / (np.sqrt(z)*v[:, None])
    return z, v, phi


def finite_transfer():
    rng = np.random.default_rng(5601)
    count = 0
    for n in range(2, 8):
        for i in range(12):
            R = rng.uniform(.01, .3, (n, n+2))
            R[:, :n] += np.eye(n)*rng.uniform(.1, 3)
            if i % 3 == 0:
                R[0] *= .015
            R /= np.linalg.norm(R, 2)
            Q = R@R.T
            for k in (3, 5, 9):
                T = 3*k
                z, v, phi = feature(Q, T)
                C = np.linalg.matrix_power(Q, (k-1)//2)@R
                Qt = np.linalg.matrix_power(Q, k)
                close(C@C.T, Qt)
                zN = np.trace(np.linalg.matrix_power(Q, k+T))
                a = v@Qt@v
                g = C.T@v
                joint = v[:, None]*C*g[None, :]/a
                p = joint.sum(axis=1)
                h = joint.sum(axis=0)
                close(h, g*g/a)
                pred = (joint.T@phi)/h[:, None]
                d0 = 1-np.sum((p@phi)**2)
                end = 1-h@np.sum(pred**2, axis=1)
                m = a*z
                assert 1+1.e-10 >= a and zN <= m+1.e-10
                close(m*(1-end), zN)
                assert m*(1-d0) <= 1+1.e-10
                close(np.sum(joint**2/np.outer(v*v,h)), np.trace(Qt)/a)
                info = np.sum(joint*np.log(joint/np.outer(p, h)))
                assert info <= np.log(np.trace(Qt)/a)+1.e-10
                for t in (.001, .06, .95):
                    rho = min(1., max(t,end)/max(d0,1.e-15))
                    assert (zN-1 <= (1-rho)*(z-1)+1.e-9 or
                            (rho-t)*(zN-1) <= t+1.e-9)
                count += 1
    return count



def lower_root(x):
    n = 10**12
    r = isqrt((x.numerator*n*n)//x.denominator)
    assert F(r, n)**2 <= x < F(r+1, n)**2
    return F(r, n)


def improved_rows():
    rows = []
    for cost, floor, cap, mean, ang, overlap in (
            (".374", ".68795", ".097382", ".07422", ".186", ".23529"),
            (".380", ".68380", ".10000", ".07597", ".18989", ".23997")):
        x = F(cap)
        lo = lower_root(x)
        hi = lo+F(1, 10**12)
        assert F(".312") < lo < hi < F(".317")
        assert lo*(1-hi)/(1+hi) > F(".163")
        assert 1-lo < F(floor)
        assert x/(1+hi) > F(mean)
        # sin of the difference between the two arcsines.
        s = (lower_root(lo*(1+x))-lower_root(hi*(1-lo))-F(1, 10**12))/(1+hi)
        y = F(ang)/2
        assert 0 < y < 1 and s > y-y**3/6+y**5/120
        a_min = lo/(1+hi)
        estimate = 2*lower_root(2*a_min)*(1-lower_root(1-lo)-F(1, 10**12))
        assert estimate > F(overlap)
        if cap == ".097382":
            assert F(overlap)**2 == F(".0553613841")
        rows.append(dict(trace=cap, tau=".163", cost=cost, mean=mean,
                         angle=ang, overlap=overlap))
    return rows


def directional_checks():
    rng = np.random.default_rng(5602)
    total = 0
    for n in range(2, 10):
        for k in range(1, 12):
            for _ in range(3):
                phi = rng.exponential(size=(n, n))
                phi /= np.linalg.norm(phi, axis=1)[:, None]
                prob = rng.dirichlet(np.full(n, .45))
                J = phi@phi.T
                Fm = phi-prob@phi
                cov = Fm.T@(prob[:, None]*Fm)
                d = np.trace(cov)
                raw = rng.normal(size=(n, k))
                P = raw-prob@raw
                K = P.T@(prob[:, None]*P)
                lam = np.maximum(np.linalg.eigvalsh(K)[::-1], 0.)
                gain = np.sum((Fm.T@(prob[:, None]*P))**2)
                close(np.sum(K*K), prob@((P@P.T)**2)@prob)
                close(np.sum(cov*cov), prob@(J**2)@prob-2*prob@(J@prob)**2+(prob@J@prob)**2)
                assert np.sum(cov*cov) <= d*(1-d)+1.e-10
                assert gain**2 <= d*(1-d)*np.sum(K*K)+1.e-10
                assert np.sum(cov*cov) <= d/2+1.e-10
                assert gain**2 <= d/2*np.sum(K*K)+1.e-10
                i = np.arange(1, k+1)
                for c in [0., .25*lam[0], .7*lam[0], lam[0]]:
                    sharp = np.sum(np.maximum(lam-c, 0.)/(i*(i+1)))
                    assert gain <= c*d+sharp+1.e-10
                    assert sharp <= min(lam[0]-c, .5*np.trace(K))+1.e-10
                total += 1
    return total


def profile(x, tau):
    r = np.sqrt(max(x, 0.))
    a = r/(1+r)

    def integral(z):
        return z/tau-1 if z <= tau else np.log(z/tau)
    return integral(a)-integral(a*(1-r)), 2*(np.arcsin(np.sqrt(a))-np.arcsin(np.sqrt(a*(1-r))))


def two_spins(b, c, k, npts=44):
    spins = np.array([-1., 1.])
    Z = (spins[:, None]+spins[None, :]).ravel()
    Q = np.exp(b*np.outer(spins, spins)+c*(spins[:, None]+spins[None, :]))
    Q /= np.linalg.eigvalsh(Q).max()
    power = lambda t: np.linalg.matrix_power(Q, t)
    T = 3*k
    z, v, phi = feature(Q, T)
    M = v@power(k)@v
    R = z*M
    zN = np.trace(power(T+k))
    d0 = 1-(v@power(T+2*k)@v)/(M*R)
    end = 1-zN/R
    L = power((k-1)//2)
    W = np.einsum("a,ai,ij,j->aij", v, L, Q, L@v).reshape(2, 4)/M
    close(W.sum(), 1.)
    prior = W.sum(axis=1)
    tau = .06
    step = .025
    grid = np.arange(-560, 561)[:, None]*step

    def obs(s):
        lik = np.exp(-.5*(grid-np.sqrt(s)*Z[None, :])**2)/np.sqrt(2*np.pi)
        p = lik@W.T
        dens = p.sum(axis=1)
        weights = dens*step
        close(weights.sum(), 1.)
        cond = p/dens[:, None]
        m = ((lik*Z)@W.T)/p
        res = m-(cond*m).sum(axis=1)[:, None]
        kappa = (cond*res**2).sum(axis=1)
        gain = (((cond*res)@phi)**2).sum(axis=1)
        d = 1-((cond@phi)**2).sum(axis=1)
        assert (gain <= kappa*d+1.e-10).all()
        assert (2*gain <= kappa+1.e-10).all()
        idx = np.argsort(-kappa)
        w = weights[idx]
        top = kappa[idx]@np.clip(tau-np.cumsum(w)+w, 0., w)/tau
        assert weights@kappa-1.e-10 <= top <= kappa.max()+1.e-10
        # Only one eigenvalue is active. The sharp cost at .163
        # is the ordinary upper mean at 2*.163.
        a = 2*.163
        sharp = kappa[idx]@np.clip(a-np.cumsum(w)+w, 0., w)/a
        ang = np.sqrt(weights@(kappa*kappa))
        info = np.sum(step*p*np.log(cond/prior[None, :]))
        return np.array([weights@d, weights@gain, weights@kappa, top, sharp, ang, info])

    close(obs(0.)[0], d0)
    last = obs(b)
    close(last[0], end)
    x, w = np.polynomial.legendre.leggauss(npts)
    integ = b/2*w@np.array([obs(b*(y+1)/2) for y in x])
    _, gain, mean, cost, sharp, ang, _ = integ
    info = last[-1]
    close(gain, d0-end, 1.e-7)
    close(mean, 2*info, 1.e-7)
    assert zN-1 <= R*gain+1.e-8 <= R*info+2.e-8
    assert cost <= 2*info/tau+1.e-7
    assert info <= np.log(np.trace(power(k))/M)+1.e-8
    r = np.exp(-cost)
    assert d0*r <= max(tau, end)+1.e-6
    half = np.trace(power(2*k))-1
    if r > tau:
        assert zN-1 <= max(half*(1-r)**2, tau/(r-tau))+1.e-6
    assert half <= 1+1.e-8
    target, angle = profile(zN-1, .163)
    assert target <= sharp+1.e-6 <= cost+2.e-6
    assert angle <= ang+1.e-6
    root = np.sqrt(max(zN-1, 0.))
    assert 2*np.sqrt(2*root/(1+root))*(1-np.sqrt(1-root)) <= ang+1.e-6
    assert profile(zN-1, 1.)[0] <= mean/2+1.e-6
    if sharp <= .374 or ang <= .23529 or mean/2 <= .07422:
        assert zN-1 < .097382
    return dict(b=b, c=c, k=k, U_N=round(float(zN-1), 6),
                G=round(float(cost), 6), sharp=round(float(sharp), 6),
                overlap=round(float(ang), 6), I=round(float(info), 6))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    runs = [two_spins(b, c, k) for b in (.3, .82, 1.6, 2.35)
            for c in (0., .17) for k in (3, 5, 9)]
    assert any(r["G"] < .374 for r in runs)
    assert any(r["U_N"] > .5 and r["G"] > .38 for r in runs)
    print(json.dumps(dict(thresholds=thresholds(), positive_models=finite_transfer(),
                          improvements=improved_rows(), direction_tests=directional_checks(),
                          gaussian_models=len(runs), sample=[runs[i] for i in (6, 8, 12, 18)],
                          scope="Finite diagnostics only. No Wilson response bound."),
                     sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations", "SeamEndpoints", "RepeatedSteps", "ShortBoxGaussian", "InteriorRingBound", "IntegratedRingResponse", "FixedSliceMarginals", "JointShiftMoments", "SliceMixtures", "SliceCovariance", "ReplicaMoments", "ContinuumAudit", "ReplicaBalance", "BalancedWeakStep", "PosteriorWindow", "MidpointTrace")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
