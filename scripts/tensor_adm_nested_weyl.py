"""Nested normal-constraint Weyl correction in six-component position-lattice ADM."""

from itertools import product

import numpy as np
import sympy as sp


SLOTS = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]


def exact_contractions():
    # Independent coordinates q_ii,q_ij (i<j); off-diagonal momentum matrices
    # carry 1/2, since the symplectic one-form is tr(P dq).
    eye = sp.eye(3)
    directions, dual = [], []
    for i, j in SLOTS:
        s = sp.zeros(3)
        s[i, j] = s[j, i] = 1
        directions.append(s)
        dual.append(s if i == j else s/2)

    def taylor(s):
        # Coefficients of t and t² in K(I+tS), excluding the common a^(-3).
        first, second = sp.zeros(6), sp.zeros(6)
        for b, p in enumerate(dual):
            u0 = 2*p-p.trace()*eye
            u1 = 2*(s*p+p*s)-p.trace()*s-(s*p).trace()*eye
            u2 = 2*s*p*s-(s*p).trace()*s
            k1 = u1 - s.trace()*u0/2
            k2 = u2 - s.trace()*u1/2 + (s.trace()**2 + 2*(s*s).trace())*u0/8
            for a, ij in enumerate(SLOTS):
                first[a, b], second[a, b] = k1[ij], k2[ij]
        return first, second

    # Compute the Christoffel-squared polynomial away from the one deformed
    # site at unit spacing, with W(0)=0. The linear term is D_z² W tr_perp S.
    comps = sp.symbols("s0:6")
    s = sum((value*v for value, v in zip(comps, directions)), start=sp.zeros(3))
    ch = [[[(int(i == 2)*s[k, j] + int(j == 2)*s[k, i] - int(k == 2)*s[i, j])/4
            for j in range(3)] for i in range(3)] for k in range(3)]
    quad = sum(ch[k][i][l]*ch[l][i][k]-ch[k][k][l]*ch[l][i][i]
               for k, i, l in product(range(3), repeat=3))
    assert sp.expand(quad-(comps[0]*comps[1]-comps[3]**2)/8) == 0
    lin_gradient = sp.Matrix([1, 1, 0, 0, 0, 0])/4
    quad_hessian = sp.hessian(quad, comps)
    tensors = [taylor(direction) for direction in directions]
    pair_tensors = {(a, b): taylor(directions[a]+directions[b])
                    for a in range(6) for b in range(a, 6)}

    def x2(s, k, linear):
        # X=K grad V. The order-two part contains no third onsite potential
        # derivative, because the antisymmetrized lapse W vanishes at this site.
        return k[1]*lin_gradient if linear else k[0]*quad_hessian*sp.Matrix([s[ij] for ij in SLOTS])

    coefficients = []
    for linear in (True, False):
        diagonal = [x2(s, k, linear) for s, k in zip(directions, tensors)]
        ans = 0
        for (a, b), k in pair_tensors.items():
            hess = x2(directions[a]+directions[b], k, linear)-diagonal[a]-diagonal[b]
            ans += (1 if a == b else 2)*sum(hess[c]*tensors[c][0][a, b] for c in range(6))
        coefficients.append(ans)
    assert coefficients == [sp.Rational(131, 16), -sp.Rational(31, 8)]
    print("six-component nested contact, coefficients at offsets two and one:", coefficients)
    return [float(v) for v in coefficients]


def d(value, axis):
    return (np.roll(value, -1, axis)-np.roll(value, 1, axis))/2


def curvature_energy(q, weight):
    # Independent raw three-dimensional centered Christoffel/Ricci computation.
    inverse = np.linalg.inv(q)
    dg = np.stack([d(q, axis) for axis in range(3)], axis=-1)
    ch = np.zeros((*weight.shape, 3, 3, 3))
    for k, i, j in product(range(3), repeat=3):
        ch[..., k, i, j] = sum(inverse[..., k, l]*(dg[..., l, j, i]+dg[..., i, l, j]
                                                   - dg[..., i, j, l])/2 for l in range(3))
    ric = np.zeros_like(q)
    for i, j, k in product(range(3), repeat=3):
        ric[..., i, j] += d(ch[..., k, i, j], k)-d(ch[..., k, i, k], j)
        for l in range(3):
            ric[..., i, j] += (ch[..., k, k, l]*ch[..., l, i, j]
                               -ch[..., k, j, l]*ch[..., l, i, k])
    return -np.sum(weight*np.sqrt(np.linalg.det(q))*np.einsum("...ij,...ij->...", inverse, ric))


def one_site_geometry():
    rng = np.random.default_rng(594)
    n = 7
    w = rng.normal(size=n)
    w -= w[0]
    weight = np.broadcast_to(w, (n, n, n))
    a2, a1 = w[2]+w[-2], w[1]+w[-1]
    errors = []
    for _ in range(4):
        s = rng.normal(size=(3, 3))*.09
        s += s.T
        q = np.broadcast_to(np.eye(3), (*weight.shape, 3, 3)).copy()
        q[0, 0, 0] += s
        assert np.linalg.eigvalsh(q[0, 0, 0])[0] > .3
        predicted = a2*(s[0, 0]+s[1, 1])/4 + a1*(s[0, 0]*s[1, 1]-s[0, 1]**2)/8
        actual = curvature_energy(q, weight)
        errors.append(abs(actual-predicted))
        assert abs(curvature_energy(1.7*q, weight)-np.sqrt(1.7)*actual) < 2e-15
    print("3D finite-amplitude centered Ricci vs onsite polynomial", max(errors))
    assert max(errors) < 2e-15


def direct_weyl_sign():
    # Independent composition of Weyl-ordered operators in a scalar canonical
    # chart to fix the nested sign and 1/8 coefficient.
    x, h = sp.symbols("x h", real=True)
    test = sp.exp(x)
    flow, metric = x**2, 1+x
    def transport(f):
        return -sp.I*h*(flow*sp.diff(f, x) + sp.diff(flow, x)*f/2)
    def kinetic(g, f):
        return -h**2/2*(g*sp.diff(f, x, 2) + sp.diff(g, x)*sp.diff(f, x)
                        + sp.diff(g, x, 2)*f/4)
    bracket = (transport(kinetic(metric, test))-kinetic(metric, transport(test)))/(sp.I*h)
    classical = kinetic(2*sp.diff(flow, x)*metric-flow*sp.diff(metric, x), test)
    assert sp.simplify(bracket-classical-h**2*sp.diff(flow, x, 2)*sp.diff(metric, x)*test/8) == 0


def smooth_lapses(c2, c1):
    # N=1, M=L=1+eta cos(kz). Contact per unit coordinate volume, hbar=1.
    eta = .25
    raw_limit = eta**2*(4*c2+c1)/16
    tuned_limit = 3*eta**2*c1/16
    for n in (16, 32, 64, 128, 256):
        a = 2*np.pi/n
        off2, off1 = 4*np.sin(a)**2, 4*np.sin(a/2)**2
        raw = eta**2*(c2*off2+c1*off1)/(16*a**8)
        # An onsite scalar counterterm changes only the coefficient of A.
        # Tune that coefficient exactly at k=1 and read k=2.
        difference = 4*(2*np.sin(a/2)**2)**2*(2*np.cos(a)+1)
        assert abs(difference - (4*np.sin(a)**2-4*np.cos(a)**2*off1)) < 2e-16
        tuned = eta**2*c1*difference/(16*a**8)
        print(f"grid {n:3d}, a^6 raw contact {a**6*raw:.9f}, a^4 tuned holdout {a**4*tuned:.9f}")
    assert abs(a**6*raw/raw_limit-1) < .001
    assert abs(a**4*tuned/tuned_limit-1) < .001

    # The individual nested contact survives, while the cyclic sum is zero
    # at each site for arbitrary lattice lapses.
    rng = np.random.default_rng(83)
    lapses = rng.normal(size=(3, 29))
    for r in (1, 2):
        cyclic = np.zeros(29)
        for i in range(3):
            n, m, l = (lapses[(j+i) % 3] for j in range(3))
            cyclic += l*(m*(np.roll(n, r)+np.roll(n, -r))
                         -n*(np.roll(m, r)+np.roll(m, -r)))
        assert max(abs(cyclic)) < 3e-14


if __name__ == "__main__":
    direct_weyl_sign()
    one_site_geometry()
    smooth_lapses(*exact_contractions())
