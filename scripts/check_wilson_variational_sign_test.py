"""Two-period and sign-tree checks for WILSON_VARIATIONAL_SIGN_TEST.md."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
import os

from flint import arb, ctx


def val(q):
    q = F(q)
    return arb(q.numerator)/q.denominator


def zero(x):
    assert x.contains(0) and abs(x) < arb("1e-34"), x


def kl(r, p):
    return sum(w*(w/v).log() for w, v in zip(r, p))


def independent(p):
    a = (p[0]+p[1], p[2]+p[3])
    b = (p[0]+p[2], p[1]+p[3])
    return [x*y for x in a for y in b]


def affinity(p, q):
    return sum((x*y).sqrt() for x, y in zip(p, q))


def tree(p, r, rho, n, alternate):
    # Look at each spin n times in blocks or alternating one trial per spin.
    # Three distinct path laws use the same coordinate queries.
    product_r = independent(r)
    stack = [(0, p, product_r, r, arb(1), arb(1), arb(0), arb(1))]
    a = b = c = cost = mass = check = arb(0)
    joint_leaves, thermal_leaves, product_leaves = [], [], []
    early = late = arb(0)
    leaves = 0
    while stack:
        j, ps, vs, rs, trial, acc, t, suffix = stack.pop()
        if j == 2*n:
            leaves += 1
            x, y, z = map(sum, (ps, vs, rs))
            thermal_leaves.append(x)
            product_leaves.append(y)
            joint_leaves.append(z)
            mass += trial
            a += (x*y).sqrt()
            b += trial*acc
            late += trial*suffix
            early += trial*acc/suffix
            c += trial*(-t/2).exp()
            cost += trial*t
            check += trial*(-t/(2-3*rho*rho)).exp()
            continue
        first = (j % 2 == 0) if alternate else (j < n)
        signs = (-1, -1, 1, 1) if first else (-1, 1, -1, 1)
        def response(law, s):
            return [v*(1+s*rho*w)/2 for v, w in zip(law, signs)]
        children = [(response(ps, s), response(vs, s), response(rs, s))
                    for s in (-1, 1)]
        roots = [(sum(x)/sum(ps)*sum(y)/sum(vs)).sqrt() for x, y, _ in children]
        step = (sum(children[1][0])/sum(ps)-sum(children[1][1])/sum(vs))**2
        for root, child in zip(roots, children):
            stack.append((j+1, *child, trial*root/sum(roots), acc*sum(roots), t+step,
                          suffix if j < 2 else suffix*sum(roots)))
    zero(mass-1)
    zero(a-b)
    assert 0 < late-b < 1-early
    joint_cost = kl(joint_leaves, thermal_leaves)+kl(joint_leaves, product_leaves)
    assert joint_cost < kl(r, p)+kl(r, product_r)
    assert (-joint_cost/2).exp() < a < c < a+3*rho**2/(2-3*rho**2)
    assert check < a
    assert 1-c < cost/2
    return leaves


def clocks():
    strips = leaves = trees = 0
    for N, lam, ground in product((32, 64, 96), (F(9, 10), F(63, 64)),
                                  ((F(3, 5), F(4, 5)), (F(5, 13), F(12, 13)))):
        L = N*N
        m = N//2
        # K_j is a symmetric two-state transfer in Perron units.
        def K(j, x, y):
            a = val(ground[x]*ground[y])
            return a+val(lam)**j*(int(x == y)-a)
        def Y(k):
            return (1+val(lam)**k).log()
        def pair(k, j):
            return [K(j, x, y)*K(k-j, x, y)/(1+val(lam)**k)
                    for x, y in product(range(2), repeat=2)]
        def H(j):
            return sum(w*K(j, x, y).log() for w, (x, y) in
                       zip(pair(L, j), product(range(2), repeat=2)))
        for h in range(1, N//32+1):
            strips += 1
            g, d = m-4*h, m-2*h
            p, r = pair(N, d), pair(L, d)
            zero(sum(p)-1)
            zero(sum(r)-1)
            # Compute the long-ring slab information by direct enumeration.
            info = arb(0)
            total = arb(0)
            for x, y, z, w in product(range(2), repeat=4):
                v = K(2*h, x, y)*K(g, y, z)*K(2*h, z, w)*K(L-m, w, x)/(1+val(lam)**L)
                px = K(2*h, x, y)*K(L-2*h, y, x)/(1+val(lam)**L)
                py = K(2*h, z, w)*K(L-2*h, w, z)/(1+val(lam)**L)
                total += v
                info += v*(v/px/py).log()
            zero(total-1)
            full = kl(pair(L, m), pair(N, m))+info
            correction = H(g)-H(m)+2*(H(L-m)-H(L-2*h))
            zero(full-Y(N)-correction)
            assert 0 < correction < (val(F(32*h, N))+val(F(2*N, L)))*Y(N//4)
            trial = kl(r, p)+kl(r, independent(r))
            assert Y(N) < trial < full
            assert (-trial/2).exp() < affinity(p, independent(r)) < (-Y(N)/2).exp()
            for rho, n in ((F(1, 2), 3), (F(1, 5), 4)):
                for alternate in (False, True):
                    leaves += tree(p, r, val(rho), n, alternate)
                    trees += 1
    return {"slab_geometries": strips, "geometric_sign_trees": trees,
            "complete_histories": leaves, "interval_tolerance": "1e-34"}


def targets():
    lim = F(4082, 100000)
    assert F(1, 30)+F(29, 30)/130 < lim
    assert (1-lim)**2*(1+F(8698, 100000)) > 1
    assert 1-val(F(-1, 24)).exp() < val(lim)
    assert F(1, 104)/(1-F(3, 8)) == F(1, 65)
    assert F(1, 16)/(1-F(1, 4)) == F(1, 12)
    return {"fixed_strength_cutoff": "1/104", "tail_limit": "1/30", "path_cutoff": "1/65",
            "loss_limit": "0.04082", "excited_trace_upper": "0.08698"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    ctx.prec = 256
    tests = (clocks, targets)
    print(json.dumps({f.__name__: f() for f in tests}, indent=2, sort_keys=True), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
