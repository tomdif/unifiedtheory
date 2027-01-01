"""A finite example for WILSON_LATE_RECORD_BOUND.md, not a Wilson computation."""

import argparse
import json
import os
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import log, sqrt


def check_two_state(N, mass, lam, eps):
    # Reversible two-state transfer in the probability space pi.
    # Normalized transition density Q^k(i,j) = 1 + lam^k(delta_ij/pi_i - 1).
    L, m = N**2, N//2
    z = 1+lam**N
    pi = [mass, 1-mass]
    def kernel(h, i, j):
        return 1+lam**h*(Q(i == j)/pi[i]-1)
    def pair(period, i, j):
        return pi[i]*pi[j]*kernel(m,i,j)*kernel(period-m,i,j)/(1+lam**period)
    marg = [sum(pair(L,i,j) for j in range(2)) for i in range(2)]
    # Time 0: empty. Times 1,2: two noisy signs. Time 3: independent
    # erasure or exact cut on both sides. Time 4: both exact cuts.
    histories = [defaultdict(lambda: [Q(0)]*3) for _ in range(5)]
    for i,j,a,b,e,f in product(range(2), repeat=6):
        law = [pair(N,i,j), pair(L,i,j), marg[i]*marg[j]]
        weight = Q(3 if a == i else 1,4)*Q(3 if b == j else 1,4)
        weight *= (eps if e else 1-eps)*(eps if f else 1-eps)
        path = (a,b,(-1 if e else i, -1 if f else j),(i,j))
        for t, table in enumerate(histories):
            x = table[path[:t]]
            for k in range(3):
                x[k] += law[k]*weight
    for table in histories:
        assert all(sum(row[i] for row in table.values()) == 1 for i in range(3))
    scores = []
    for t, table in enumerate(histories):
        values = {}
        for h,(p,r,v) in table.items():
            s = r**2/(p*v)
            if t:
                pp,rr,vv = histories[t-1][h[:-1]]
                assert s == scores[-1][h[:-1]]*(r/rr)**2/((p/pp)*(v/vv))
            values[h] = s
        scores.append(values)

    error = 2*N/L*log(float(1+lam**(N//4)))
    delta = float(z*eps)+error/2
    def xval(t,h):
        return float(z/scores[t][h[:t]])**.25
    for d in (.001,.01,.05,.2,.4):
        stopped = defaultdict(lambda: [Q(0)]*3)
        early = late = loss = 0.
        for path, law in histories[-1].items():
            values = [xval(t,path) for t in range(5)]
            t = 3 if abs(values[3]-1) >= d else 4
            row = stopped[path[:t]]
            for k in range(3):
                row[k] += law[k]
            if min(values) <= 1-d:
                early += float(law[1])
            if max(abs(y-1) for y in values[3:]) >= d:
                late += float(law[1])
            loss += float(law[1])*(values[t]-1)**2
        aff = sum(sqrt(float(p*v)) for p,r,v in stopped.values())
        kl = sum(float(r)*log(float(r*r/(p*v))) for p,r,v in stopped.values())
        assert aff**2 <= 1/float(z)+2*float(eps)+1e-12
        assert kl <= log(float(z))+error+1e-12
        assert abs(loss-sum(float(r)*(float(z*p*v/r**2)**.25-1)**2
                            for p,r,v in stopped.values())) < 1e-12
        assert max(early*d*d, late*d*d, loss) <= delta+1e-12
    return sum(map(len, histories))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    cases = list(product((8,12,16), (Q(1,5),Q(1,3),Q(1,2)), (Q(1,2),Q(9,10)),
                         (Q(1,32),Q(1,4))))
    prefixes = sum(check_two_state(*case) for case in cases)
    assert Q(109738,100000)*(1+Q(4,10**7))**4 < Q(1097382,10**6)
    assert Q(109738,100000)*(1+Q(1,10**6))*(1+Q(1,10**7))**4 < Q(1097382,10**6)
    assert Q(109719,100000)*(1+Q(1,10**6))**5 < Q(109720,100000)
    print(json.dumps({"two_state_examples": len(cases), "prefix_ratios": prefixes,
                      "stopping_tests": 5*len(cases), "rational_thresholds": 3},
                     indent=2, sort_keys=True))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
