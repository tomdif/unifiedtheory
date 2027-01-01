"""Exact finite projection identities and finite-dimensional Wilson shell diagnostics."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path

import numpy as np


if not __debug__:
    raise RuntimeError("These checks require assertions")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_selected_shell_checks.json"


def conditional_models(cnt, rng):
    """Check (5),(6) directly with exact rational conditional expectations."""
    for dependent in (False, True):
        for trial in range(64):
            rows, cols = 2 + trial % 3, 2 + (trial // 3) % 3
            if dependent:
                w = rng.integers(1, 101, size=(rows, cols))
            else:
                w = np.outer(rng.integers(1, 13, rows), rng.integers(1, 13, cols))
            w = np.array([[Q(int(x), int(w.sum())) for x in row] for row in w])
            h, F, G = rng.integers(-12, 13, size=(3, rows, cols)).astype(object)
            # Large common translations stress the cancellations in the quadratic form.
            F, G = F + 10**trial, G + 10**trial

            def avg(x):
                return (w * x).sum()

            def pi(x):
                return (w * x).sum(axis=0, keepdims=True) / w.sum(axis=0, keepdims=True)

            def pj(x):
                return (w * x).sum(axis=1, keepdims=True) / w.sum(axis=1, keepdims=True)

            a, b = h - pi(h), h - pj(h)
            p, q = pi(F * a), pj(G * b)
            d = avg((F*a - p) * (G*b - q) -
                    ((F**2*a - pi(F**2*a))*b + (G**2*b - pj(G**2*b))*a)/2)
            near = avg(-(F-G)**2*a*b/2 + p*q
                       + (F-pi(F))**2*a*pi(b)/2 - p*(G-pi(F))*b
                       + (G-pj(G))**2*b*pj(a)/2 - q*(F-pj(G))*a)
            assert near == d
            cnt["cofacial_projection_identities"] += 1
            if not dependent:
                u, v = pj(a), pi(b)
                z = a - u
                assert (z == b - v).all()
                X, Y = F - pj(F), G - pi(G)
                l, k = u*X, v*Y
                far = avg(-(F-G)**2*z**2/2 + (G-F)*z*(l-k) + l*k
                          + z*(u*X**2 + v*Y**2)/2)
                left, right = F*z + l, G*z + k
                correction = avg(pi(left)*pi(right) + pj(left)*pj(right)
                                 - pi(pj(left))*pi(pj(right)))
                assert d == far - correction
                if correction != 0:
                    cnt["nonzero_projection_corrections"] += 1
                assert avg((F*a-p)*b) == avg(F*z*z + l*z)
                cnt["independent_projection_identities"] += 1


def geometry(cnt):
    """Enumerate every link near representative rectangular closure boxes."""
    for shape in ((0, 0, 0, 0), (1, 0, 1, 0), (1, 1, 1, 1), (1, 2, 3, 4)):
        def inside(x):
            return all(0 <= u <= r for u, r in zip(x, shape))

        def step(x, j, s=1):
            return x[:j] + (x[j]+s,) + x[j+1:]

        for x in product(*(range(-2, r+3) for r in shape)):
            for mu in range(4):
                y = step(x, mu)
                if inside(x) or inside(y):
                    continue
                faces = sum(inside(step(x, nu, sign)) or inside(step(y, nu, sign))
                            for nu in range(4) if nu != mu for sign in (-1, 1))
                assert faces <= 1
                cnt["outside_links_tested"] += 1
                cnt["outside_links_touching_one_face"] += faces


def cross_matrix(x):
    a, b, c = x
    return np.array([[0., -c, b], [c, 0., -a], [-b, a, 0.]])


def mult(p, q):
    w, x = p[0], p[1:]
    z, y = q[0], q[1:]
    return np.r_[w*z - x@y, w*y + z*x + np.cross(x, y)]


def conjugate(q):
    return np.r_[q[0], -q[1:]]


def expq(v):
    r = np.linalg.norm(v)
    return np.r_[np.cos(r), np.sinc(r/np.pi)*v]


def adj(q):
    return np.eye(3) + 2*q[0]*cross_matrix(q[1:]) + 2*cross_matrix(q[1:])@cross_matrix(q[1:])


def force(links):
    """Left derivatives of 1 - Re(U0 U1 U2^-1 U3^-1) on positive links."""
    signs = np.array([1, 1, -1, -1])
    word = [u if s == 1 else conjugate(u) for u, s in zip(links, signs)]
    prefix = np.array([1., 0., 0., 0.])
    frames = []
    for q, sign in zip(word, signs):
        if sign == 1:
            frames.append(adj(prefix).T)
        prefix = mult(prefix, q)
        if sign == -1:
            frames.append(-adj(prefix).T)
    return np.array(frames) @ prefix[1:]


def orientations(cnt, rng):
    signs = np.array([1., 1., -1., -1.])
    for _ in range(80):
        u = rng.normal(size=(4, 3))/5
        h = np.array([expq(x) for x in rng.normal(size=(4, 3))])
        C = np.array([adj(x) for x in h])
        e = rng.normal(size=3)
        v = 2*cross_matrix(e)
        head = [1, 2, 2, 3]
        tail = [0, 1, 3, 0]
        # Verify the Taylor sign and change of frame on a noncommuting face.
        for scale in (0.01, 0.0001):
            small = np.array([expq(scale*x) for x in u])
            raw = np.array([mult(mult(conjugate(h[y]), q), h[z])
                            for y, z, q in zip(tail, head, small)])
            j = force(raw)
            moved = np.einsum("ijk,ik->ij", C[tail], j)
            assert np.max(np.abs(moved - force(small))) < 2e-14
            assert np.linalg.norm(moved - scale*np.outer(signs, signs@u)) < 30*scale**2
            for y, z, q, w in zip(tail, head, raw, u):
                velocity = C[y] @ (C[y].T@e - adj(q)@C[z].T@e)
                assert np.linalg.norm(velocity - scale*v@w) < 30*scale**2
                cnt["gauge_velocity_signs"] += 1
            cnt["noncommuting_face_forces"] += 1
        n = 7
        data = rng.normal(size=(n, n))
        K = data + data.T
        w = rng.random(n)
        a = rng.normal(size=(n, 3, 3))
        a /= np.maximum(1., np.linalg.norm(a, axis=(1, 2)))[:, None, None]
        mat = np.block([[K[i,j]*(w[i]+w[j])/2*(a[i].T@v@a[j])
                         for j in range(n)] for i in range(n)])
        assert np.linalg.norm(mat + mat.T) < 1e-13
        df = rng.normal(size=(3*n, 3))
        exterior = 2*(df@v.T)@df.T
        direct = sum(mat[i,j] * (df[i]@v@df[j]) for i in range(3*n) for j in range(3*n))
        assert abs(direct - np.sum(mat*exterior.T)/2) < 1e-11
        cnt["skew_contractions"] += 1


def smooth_and_join(cnt, rng):
    for _ in range(96):
        a = rng.normal(size=(12, 9))
        lam = rng.uniform(0.01, 5, size=len(a))
        H = a@a.T
        combined = (a.sum(axis=0)) @ (lam**2@a)
        square = np.linalg.norm(lam@a)**2
        diff = (lam[:, None]-lam)**2
        assert abs(combined - square - (diff*H).sum()/2) < 1e-11
        cnt["weighted_divergence_splits"] += 1

        # Each level carries an arbitrary common change of coordinates.
        sites = 16
        C = np.array([adj(expq(x)) for x in rng.normal(size=(sites, 3))])
        old = C[:2].copy()
        for size in (4, 8, 16):
            new = adj(expq(rng.normal(size=3)))@C[:size]
            anchors = np.array([[new[z].T@new[x] for x in range(size)]
                                for z in range(size//2)])
            old = np.mean(old[:, None]@anchors, axis=0)
            assert np.max(np.abs(old - C[:size])) < 5e-14
            cnt["frame_doublings"] += 1


def exchange(cnt, rng):
    """Independent first modes, head transport, and the two-direction contraction bound."""
    for _ in range(64):
        # Two independent finite laws with exactly orthonormal centered triples.
        def law():
            p = rng.uniform(.1, 1., size=9)
            p /= p.sum()
            basis = np.linalg.qr(np.c_[np.sqrt(p), rng.normal(size=(9, 3))])[0]
            return p, basis[:, 1:]/np.sqrt(p)[:, None]

        p, a = law()
        q, b = law()
        h = rng.normal(size=(len(p), len(q)))
        c = (a*p[:, None]).T@h
        d = (b*q[:, None]).T@h.T
        Y = (c-(c@q)[:, None])@(b*q[:, None])
        Yt = (d-(d@p)[:, None])@(a*p[:, None])
        assert np.linalg.norm(Y-Yt.T) < 1e-14
        assert (Y**2).sum() <= p@(h*h)@q + 1e-14
        cnt["first_mode_exchange"] += 1

        # Independent large rotations at the two endpoints of each gauge link.
        ry, rz = [adj(expq(x)) for x in rng.normal(size=(2, 3))]
        small = adj(expq(.001*rng.normal(size=3)))
        U = ry.T@small@rz
        e = rng.normal(size=3)
        f, g = rng.uniform(size=2)
        velocity = f*ry.T@e - g*U@rz.T@e
        radial = (f-g)*U@rz.T@e
        assert np.linalg.norm(velocity-radial-f*ry.T@(np.eye(3)-small)@e) < 1e-13
        if np.linalg.norm(velocity-(f-g)*rz.T@e-f*ry.T@(np.eye(3)-small)@e) > 1e-6:
            cnt["detected_omitted_head_transport"] += 1
        cnt["transported_velocity_splits"] += 1

        pole = expq(rng.normal(size=3))
        D = pole[0]*np.eye(3) - cross_matrix(pole[1:])
        assert np.linalg.norm(D, 2) <= 1+1e-14
        assert np.linalg.norm(D@e - mult(np.r_[0., e], pole)[1:]) < 1e-14
        cnt["normalized_derivative_checks"] += 1

        # Each x,y gets an unrelated contraction, held fixed over all 16 directions.
        N = 7
        colors = rng.normal(size=(N, 4, 3))
        R = np.array([[-2*cross_matrix(x) for x in row] for row in colors])
        directions = np.r_[np.eye(4), -np.eye(4), np.array(list(product((-.5,.5), repeat=4)))]
        assert np.allclose(directions.T@directions, (len(directions)/4)*np.eye(4))
        A = rng.normal(size=(len(directions), N, 3, 3))
        A /= np.linalg.norm(A, ord=2, axis=(-2,-1))[:, :, None, None]
        K = np.einsum("hv,xmab,hxbc->hxmvac", directions, R, A)
        Kt = np.empty_like(K)
        for k, n in enumerate(directions):
            reverse = np.flatnonzero(np.all(directions == -n, axis=1))[0]
            shift = (k+1) if k<reverse else -(reverse+1)
            Kt[k] = np.roll(K[reverse], -shift, axis=0).transpose(0,2,1,4,3)
        budget = 8*np.sum(colors**2)*len(directions)
        sym = np.sum(((K+Kt)/2)**2)
        alt = np.sum(((K-Kt)/2)**2)
        assert abs(sym+alt-np.sum(K**2)) < 1e-10
        assert sym+alt <= budget+1e-10
        assert abs(np.sum(K*Kt)) <= budget/4 + 1e-10
        assert sym <= 5*budget/8 + 1e-10
        assert .9**2*(sym/.8+alt/1.8) <= 513*budget/640 + 1e-10
        cnt["angular_exchange_bounds"] += 1


def refined_powers():
    cap, s, e = Q(661,500), Q(661,2000), -Q(992,1000)
    assert -1+Q(1,128) < e
    costs = [2*s+e, 2*s+cap+2*e, 3*s+e, cap+e-s, cap-2+2*s]
    assert max(costs) == -Q(1,2000)
    tau = Q(9,10)
    factor = Q(5,8)*tau**2/(2*tau-1)+Q(3,8)*tau/2
    assert factor == Q(513,640)
    coeff = (2+(cap-1)/factor)/3
    assert coeff > Q(4,5) == Q(6,5)*Q(2,3)
    return {"dual_factor": str(factor), "largest_power_of_B": str(max(costs)),
            "coefficient_without_pi_squared": str(coeff), "rounded_down": "4/5"}


def iterated_norm(cnt, rng):
    """Check centering and the repeated square on finite rings of dependent spins."""
    # A single tilted mode of h is not assumed. All multipliers can see every spin.
    for trial in range(32):
        size = 6
        spins = np.array(list(product((-1., 1.), repeat=size)))
        interactions = rng.uniform(-.6, .6, size=size)
        logw = (spins*np.roll(spins, 1, axis=1))@interactions
        weights = np.exp(logw)
        weights /= weights.sum()
        partner = np.arange(len(spins))[:, None] ^ (1 << np.arange(size))

        def residual(f):
            shift = np.take_along_axis(f, partner, axis=0)
            return (f-shift)*(weights[partner]/(weights[:, None]+weights[partner]))

        h = rng.uniform(-1., 1., len(spins))
        a = residual(np.repeat(h[:, None], size, axis=1))
        Hh = a.sum(axis=1)
        scale = 2.**(trial % 8)
        F = scale*rng.uniform(-1, 1, a.shape)
        for _ in range(5):
            next_F = F**2/(2*scale)
            assert np.all(np.abs(next_F) <= scale)
            assert np.max(np.abs(next_F-np.roll(next_F,1,axis=1))
                          - np.abs(F-np.roll(F,1,axis=1))) < 1.e-13
            b = residual(F*a)
            nxt = residual(next_F*a)
            # Sum over both ordered slots, including the diagonal.
            D = b.T@(weights[:, None]*b) - scale*(
                a.T@(weights[:, None]*nxt)+nxt.T@(weights[:, None]*a))
            square = weights@(b.sum(axis=1)**2)
            pairing = 2*scale*(weights@(nxt.sum(axis=1)*Hh))
            assert abs(square-pairing-D.sum()) < 1.e-12*scale**2
            F = next_F
            cnt["iterated_product_norms"] += 1

    for num in range(1, 51):
        d0 = Q(num, 100)
        for factor in (Q(1,100), Q(1,2), Q(999,1000)):
            w = factor*d0
            eta = (d0-w)/4
            u = (w+2*eta+d0)/2
            assert 0 < eta < Q(1,2)-w and w+2*eta < u < d0 <= Q(1,2)
            cnt["polynomial_block_margins"] += 1


def powers():
    s, cap, error, start = Q(33,100), Q(132,100), Q(-991,1000), Q(1,2)
    exponents = {
        "force_replacement": 2*s+error,
        "matrix_replacement": 2*s+cap+2*error,
        "hat_variation": 3*s+error,
        "primitive": cap+error-s,
        "quadratic": cap+2*s+2*error,
        "divergence": cap-2+2*s,
        "cutoff": -1+2*s-start,
        "skew": -2+2*s-2*start,
        "inner_rotation": start+error,
    }
    assert max(exponents.values()) == Q(-1,1000)
    assert Q(-1) + Q(1,128) < error
    assert Q(998,1000) + Q(1,200000) < 1
    coeff = (2+2*(cap/2-Q(1,2)))/3
    assert coeff == Q(58,75) and coeff/Q(2,3) == Q(29,25)
    return {k: str(x) for k, x in exponents.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    counts = Counter()
    rng = np.random.default_rng(312671)
    conditional_models(counts, rng)
    geometry(counts)
    orientations(counts, rng)
    smooth_and_join(counts, rng)
    exchange(counts, rng)
    iterated_norm(counts, rng)
    data = {"counts": counts, "powers_of_B": powers(), "exchange": refined_powers(),
            "scope": "Finite projection, product norm, geometry, frame, velocity, exchange, and exponent checks only."}
    result = json.dumps(data, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUT.write_text(result)
    assert OUT.read_text() == result
    print(result, end="")


if __name__ == "__main__":
    main()
