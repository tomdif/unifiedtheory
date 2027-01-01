"""Finite strip and periodic measure comparison, information continuity and noise scaling."""
import argparse
import json
import os

import numpy as np

from check_wilson_midpoint_trace import close, feature

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def discrete(n, k, rng):
    R = rng.exponential(size=(n, n+2))
    R[:, :n] += np.eye(n)*rng.uniform(.1, 12.)
    R[0, :] *= .07
    R /= np.linalg.norm(R, 2)
    Q = R@R.T
    power = lambda t: np.linalg.matrix_power(Q, t)
    z = lambda t: np.trace(power(t))
    l = (k-1)//2
    _, v, _ = feature(Q, 3*k)
    L = power(l)
    d = np.sqrt(np.diag(power(2*l)))
    chi = L/d[:, None]
    close(np.sum(chi*chi, axis=1), 1.)
    beta = chi@v
    u = L@v
    M = u@Q@u
    H = np.outer(d, d)*Q
    B = power(k)*Q
    assert (H >= B-1.e-13).all()
    close(B.sum(), z(k+1))
    diff = H.sum()-B.sum()
    assert -1.e-12 <= diff <= z(k-1)-z(k+1)+1.e-12
    assert M >= z(4*k)/z(3*k)-1.e-12
    row = np.einsum("xa,y->xya", chi, beta)
    close(np.einsum("xy,xya,a->", H, row, v), M)
    joint = np.einsum("xy,xya,a->axy", H, row, v)/M
    close(joint.sum(axis=0), np.outer(u, u)*Q/M)

    # The final readout h has likelihood R_xh R_yh/Q_xy.
    channel = np.einsum("xh,yh->xyh", R, R)/Q[:, :, None]
    Hxyh = H[:, :, None]*channel
    h = Hxyh.sum(axis=(0, 1))
    pred = np.einsum("xyh,xa->ha", Hxyh, chi)/h[:, None]
    close(H.sum()-h@np.sum(pred*pred, axis=1), H.sum()-z(k))
    for j in range(len(h)):
        p = Hxyh[:, :, j]/h[j]
        close(p, np.outer(p.sum(axis=1), p.sum(axis=0)))
    final = np.einsum("axy,xyh->ah", joint, channel)
    pah = final.sum(axis=0)
    pa = final.sum(axis=1)
    bound = z(k)/M
    close(np.sum(final**2/np.outer(v*v, pah)), bound)

    # Arbitrary independent degradation of this final readout.
    noise = rng.uniform(.001, 1., size=(len(h), n+1))
    noise /= noise.sum(axis=1)[:, None]
    noise = .92*noise+.08/(n+1)
    for blur in (noise, np.eye(len(h)), np.ones((len(h), 1))):
        obs = channel@blur
        phis = np.einsum("xy,xys,xya->sa", B, obs, row)
        weight = np.einsum("xy,xys->s", B, obs)
        means = phis/weight[:, None]
        var = weight@np.sum((means-phis.sum(axis=0)/B.sum())**2, axis=1)/B.sum()
        early = final@blur
        ps = early.sum(axis=0)
        delta = np.abs(early-np.outer(pa, ps)).sum()
        assert M*delta <= 2*(B.sum()*np.sqrt(var)+2*diff)+1.e-10
        assert np.sum(early**2/np.outer(v*v, ps)) <= bound+1.e-10
        info = np.sum(early*np.log(early/np.outer(pa, ps)))
        assert info**2 <= 12*(1+2*bound)*delta+1.e-10

        # Later interval. Compare the conditional laws given h and its degradation.
        forecast = np.einsum("xy,xys,xa->sa", H, obs, chi)
        wh = np.einsum("xy,xys->s", H, obs)
        forecast /= wh[:, None]
        risk = H.sum()-wh@np.sum(forecast*forecast, axis=1)
        deviation = final[:, :, None]*blur[None, :, :] - (
            (early/ps[None, :])[:, None, :]*(pah[:, None]*blur)[None, :, :])
        late = np.sum(np.abs(deviation))
        assert (late*M)**2 <= 16*H.sum()*risk+1.e-9
        remain = np.sum(final*np.log(final/np.outer(pa, pah)))-info
        assert remain >= -1.e-10 and remain**2 <= 12*(1+2*bound)*late+1.e-9


def gaussian():
    count = 0
    for t in (.1, .2, .47, .86, .93):
        p = 1/t
        close(-(1-1/p)+(p-1)*t**2, -(1-t)**2)
        for N in (64, 256, 1024, 4096):
            S = (2*N)**3
            d = t*np.sqrt(np.log(N)/(3*S))
            exact = (6*S/p)*(p*np.log1p(-d)-np.log1p(-p*d))
            assert abs(exact/np.log(N)-(p-1)*t**2) < .001
            count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rng = np.random.default_rng(5701)
    count = 0
    for n in range(2, 9):
        for k in (3, 5, 7, 9):
            for _ in range(9):
                discrete(n, k, rng)
                count += 1
    print(json.dumps(dict(transfers=count, observations=3*count,
                          gaussian_moments=gaussian(),
                          scope="Finite diagnostics. Uniform Wilson estimates remain analytic."),
                     sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations", "SeamEndpoints", "RepeatedSteps", "ShortBoxGaussian", "InteriorRingBound", "IntegratedRingResponse", "FixedSliceMarginals", "JointShiftMoments", "SliceMixtures", "SliceCovariance", "ReplicaMoments", "ContinuumAudit", "ReplicaBalance", "BalancedWeakStep", "PosteriorWindow", "MidpointTrace", "MidpointWindows")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
