#!/usr/bin/env python3
"""Independent original-word checks for conditional collar barriers and wall sums."""
import json
import math
from collections import Counter

import numpy as np
import sympy as sp
from scipy import integrate, linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_gauge_covariant_collar import geometry, shift, spatial_face, product
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ONE = np.array([1., 0., 0., 0.])
RNG = np.random.default_rng(20261116181)


def all_touching_factors(keys):
    """Every spatial plaquette and temporal bond touching the supplied keys."""
    spatial = {}; temporal = {}
    for t, x, mu in keys:
        for nu in range(3):
            if mu == nu:
                continue
            a, b = sorted((mu, nu))
            for base in (x, shift(x, nu, -1)):
                spatial[t, base, a, b] = [((t, z, d), s)
                    for (z, d), s in spatial_face(base, a, b)]
        for s in (t-1, t):
            temporal[s, x, mu] = [((s, x, mu), 1), ((s+1, x, mu), -1)]
    return list(spatial.values())+list(temporal.values())


def action(field, factors):
    return sum(1-product(field, word)[0] for word in factors)


def spatial_action(q, geo):
    field = {e: ONE for face in geo['faces'] for e, sign in face}
    field.update(zip(sorted(geo['free_spatial']), q))
    return action(field, geo['faces'])


def factorization_cases():
    rows = []
    for m, tmax in ((1, 1), (2, 1), (3, 2), (4, 3), (2, 8)):
        geo = geometry(m, tmax); collar = set(geo['collar'])
        factors = all_touching_factors(collar)
        keys = set(e for word in factors for e, sign in word)
        base = {}
        for t, x, mu in keys:
            edge = (x, mu)
            base[t, x, mu] = (-ONE if t == tmax+1 or
                (edge in geo['free_spatial'] and t in (-1, tmax+2)) else ONE).copy()
        base.update({e: qexp(RNG.normal(size=3)) for e in collar})
        classes = Counter()
        for word in factors:
            free = [e for e, sign in word if e in collar]
            sectors = {0 if e[0] == 0 else 2 if e[0] == tmax+1 else 1 for e in free}
            assert len(sectors) == 1
            classes[next(iter(sectors))] += 1
        baseline = action(base, factors)
        errors = []
        for _ in range(4):
            changed = {key: value.copy() for key, value in base.items()}
            q0 = np.array([base[(0,)+e] for e in sorted(geo['free_spatial'])])
            r0 = np.array([base[(tmax+1,)+e] for e in sorted(geo['free_spatial'])])
            q = qexp(RNG.normal(size=(3*m, 3))); r = qexp(RNG.normal(size=(3*m, 3)))
            for e, v, w in zip(sorted(geo['free_spatial']), q, r):
                changed[(0,)+e] = v; changed[(tmax+1,)+e] = w
            expected = spatial_action(q, geo)-spatial_action(q0, geo)
            expected += spatial_action(-r, geo)-spatial_action(-r0, geo)
            errors.append(abs(action(changed, factors)-baseline-expected))
        assert max(errors) < 5e-12
        rows.append(dict(length=m, times=tmax, all_touching_J_factors=len(factors),
                         sector_factor_counts=dict(classes), trials=4,
                         full_original_action_difference_error=max(errors)))
    return rows


def parity_barrier_cases():
    rows = []
    for m in (1, 2, 3, 5, 8):
        geo = geometry(m, 1); free = geo['free_spatial']
        counts = Counter(sum(e in free for e, sign in face) for face in geo['faces'])
        assert counts[1] == 4*m+2 and counts[3] == 2*(m-1)
        assert counts[1]+counts[3] == 6*m
        errors = []; margins = []
        for _ in range(12):
            q = qexp(2*RNG.normal(size=(3*m, 3)))
            field = {e: ONE for face in geo['faces'] for e, s in face}
            field.update(zip(sorted(free), q))
            even = [face for face in geo['faces'] if sum(e in free for e, s in face) % 2 == 0]
            expected = 12*m+2*action(field, even)
            errors.append(abs(spatial_action(q, geo)+spatial_action(-q, geo)-expected))
            eps = .025
            bumps = qexp(.5*eps*RNG.normal(size=(3*m, 3)))
            r = np.array([qmul(x, y) for x, y in zip(q, bumps)])
            delta = float(np.max(np.linalg.norm(q-r, axis=1)))
            margins.append(spatial_action(q, geo)+spatial_action(-r, geo)-(12*m-12*m*delta))
        assert max(errors) < 2e-12 and min(margins) > -1e-12
        minimizer = spatial_action(np.tile(ONE, (3*m, 1)), geo)
        minimizer += spatial_action(np.tile(-ONE, (3*m, 1)), geo)
        assert abs(minimizer-12*m) < 1e-12
        rows.append(dict(length=m, original_face_counts=dict(counts), trials=12,
                         parity_error=max(errors), Lipschitz_barrier_margin=min(margins),
                         exact_coherent_minimum=minimizer))
    return rows


def certificate_cases():
    p = 5*sp.eye(3)-sp.ones(3); b = sp.Matrix([[0,1,1],[0,-1,0],[0,0,-1]])
    h = p.row_join(b).col_join(b.T.row_join(p))
    k = p.row_join(2*b).col_join((2*b.T).row_join(p))
    _, d = (k-sp.eye(6)/20).LDLdecomposition(hermitian=False)
    pivots = [d[i,i] for i in range(6)]
    expected = list(map(sp.Rational, ['79/20','5841/1580','3861/1180','79/20',
                                    '325459/156420','8307613/214802940']))
    assert pivots == expected and all(v > 0 for v in pivots)
    eigen = p.inv()*b*p.inv()*b.T
    assert eigen.eigenvals() == {sp.Rational(0): 1, sp.Rational(1,25): 1, sp.Rational(6,25): 1}
    geo = geometry(2, 1); errors = []
    for _ in range(30):
        q, r = qexp(2*RNG.normal(size=(2, 3, 3)))
        v = np.concatenate((q-ONE, np.array([qmul(q[0], x-ONE) for x in r])))
        actual = spatial_action(np.concatenate((q, r)), geo)
        comp = 2*actual-spatial_action(np.concatenate((q, np.tile(ONE,(3,1)))),geo)
        comp -= spatial_action(np.concatenate((np.tile(ONE,(3,1)),r)),geo)
        calc = .5*np.einsum('ia,ij,ja->', v, np.array(h,float), v)
        calcj = .5*np.einsum('ia,ij,ja->', v, np.array(k,float), v)
        errors.append(max(abs(actual-calc), abs(comp-calcj)))
        assert comp >= np.sum(1-np.concatenate((q,r))[:,0])/20-1e-12
    assert max(errors) < 2e-12
    return [dict(scope='Exact rational six-link original chord certificate',
                 LDL_pivots=[str(v) for v in pivots], cross_squares=['0','1/25','6/25'],
                 original_nonlinear_trials=30, max_original_word_error=max(errors),
                 full_gaussian_centered_angle=math.sqrt(6)/5)]


def wall_sum_cases():
    rows = []
    for scale in (0., .001, .02, .1):
        geo = geometry(2, 1); fields = {}; sums = []
        q = qexp(2*RNG.normal(size=(6, 3)))
        lower = qexp(3*RNG.normal(size=(6, 3)))
        upper = np.array([-qmul(w, qexp(scale*RNG.normal(size=3))) for w in lower])
        for e, u, low, up in zip(sorted(geo['free_spatial']), q, lower, upper):
            fields[(1,)+e] = u; fields[(0,)+e] = low; fields[(2,)+e] = up
        for key in geo['collar']:
            fields.setdefault(key, ONE)
        total = action(fields, geo['factors'])
        expected = spatial_action(q, geo)+12-np.sum(q*(lower+upper))
        assert abs(total-expected) < 5e-13
        gauge = {x: qexp(2*RNG.normal(size=3)) for x in geo['vertices']}
        moved = {key: qmul(qmul(gauge[key[1]],value),qinv(gauge[shift(key[1],key[2])] ))
                 for key,value in fields.items()}
        gauge_error = abs(action(moved,geo['factors'])-total)
        sump = max(np.linalg.norm(lower+upper,axis=1))
        moved_sum = max(np.linalg.norm(moved[(0,)+e]+moved[(2,)+e]) for e in sorted(geo['free_spatial']))
        assert gauge_error < 2e-12 and abs(sump-moved_sum) < 2e-13
        if scale == 0:
            assert abs(total-spatial_action(q,geo)-12) < 2e-13
        rows.append(dict(wall_perturbation_scale=scale, wall_sum_radius=float(sump),
                         separate_lower_wall_radius=float(max(np.linalg.norm(lower-ONE,axis=1))),
                         temporal_sum_formula_error=abs(total-expected),
                         original_static_gauge_error=gauge_error,
                         gauge_covariant_sum_radius_error=abs(sump-moved_sum)))
    return rows


def correlated_perturbation_cases():
    rows = []; geo = geometry(2, 1); edges = sorted(geo['free_spatial'])
    for amplitude in (.0001, .001, .01, .03):
        field = {key: qexp(amplitude*RNG.normal(size=3)) for key in geo['collar']}
        lower = qexp(2*RNG.normal(size=(6, 3)))
        upper = np.array([-qmul(w, qexp(amplitude*RNG.normal(size=3))) for w in lower])
        for e, lo, up in zip(edges, lower, upper):
            field[(0,)+e] = lo; field[(2,)+e] = up
        eta_c = max(np.linalg.norm(field[key]-ONE) for key in geo['collar'] if key[0] == 1)
        eta_w = max(np.linalg.norm(lower+upper,axis=1)); eta = max(eta_c,eta_w)
        def actual(q):
            ff = dict(field); ff.update({(1,)+e:u for e,u in zip(edges,q)})
            return action(ff,geo['factors'])
        eye = np.tile(ONE,(6,1)); base = actual(eye); margins = []; margins_j = []
        for _ in range(15):
            q = qexp(2*RNG.normal(size=(6,3)))
            ql = q.copy(); ql[3:] = ONE
            qr = q.copy(); qr[:3] = ONE
            sb = actual(q)-base
            jb = 2*actual(q)-actual(ql)-actual(qr)
            s0 = spatial_action(q,geo)
            j0 = 2*s0-spatial_action(ql,geo)-spatial_action(qr,geo)
            budget = 14*eta*np.sum(np.linalg.norm(q-ONE,axis=1))
            assert abs(sb-s0) <= budget+1e-12 and abs(jb-j0) <= budget+1e-12
            aa = np.sum(1-q[:,0])
            margins.append(sb-aa/2+1176*eta**2)
            margins_j.append(jb-aa/40+23520*eta**2)
        assert min(margins)>-1e-12 and min(margins_j)>-1e-12
        rows.append(dict(spatial_collar_radius=float(eta_c),wall_sum_radius=float(eta_w),
                         nonlinear_trials=15,action_lower_margin=min(margins),
                         doubled_cross_lower_margin=min(margins_j)))
    return rows


def fixed_open_family_cases():
    eta=sp.Rational(1,10**12); rr=sp.Rational(1,10**5); f=sp.Rational(1,20)
    # Rational pi enclosure makes every displayed constant independently checkable.
    pi_upper=sp.Rational(22,7)
    assert 35*pi_upper**2/2 < 175
    assert 35*eta/rr <= f/pi_upper**2
    assert 175*eta <= rr/2
    assert 4*f/(9*pi_upper**2) > sp.Rational(1,500)
    assert 4/(9*pi_upper**2) > sp.Rational(1,25)
    assert sp.Rational(81,4200) > sp.Rational(1,500)
    assert 18*eta+72*175*eta == 12618*eta
    assert 3*12618*eta <= f/2
    rows=[dict(scope='Exact rational fixed-open constant margins',
               eta=str(eta), global_regret_coefficient='1/500',
               global_action_coefficient='1/25', limiting_angle_ceiling='839/1680')]
    p=5*np.eye(3)-np.ones((3,3)); b=np.array([[0,1,1],[0,-1,0],[0,0,-1]],float)
    geo=geometry(2,1); edges=sorted(geo['free_spatial'])
    for index in range(4):
        ss=2*RNG.random(6)
        if index==0: ss[:]=0
        if index==1: ss[:]=2
        axis=RNG.normal(size=(6,3)); axis/=np.linalg.norm(axis,axis=1)[:,None]
        lower=np.column_stack((ss/2,np.sqrt(1-ss**2/4)[:,None]*axis))
        upper=lower.copy(); upper[:,1:]*=-1
        field={key:ONE for key in geo['collar']}
        for e,lo,up in zip(edges,lower,upper):
            field[(0,)+e]=lo; field[(2,)+e]=up
        q=qexp(RNG.normal(size=(6,3))); eye=np.tile(ONE,(6,1))
        def actual(qq):
            ff=dict(field); ff.update({(1,)+e:u for e,u in zip(edges,qq)})
            return action(ff,geo['factors'])
        original=actual(q)-actual(eye)
        expected=spatial_action(q,geo)+np.dot(ss,1-q[:,0])
        assert abs(original-expected)<5e-13
        px=p+np.diag(ss[:3]); pz=p+np.diag(ss[3:])
        lx=linalg.sqrtm(linalg.inv(px)); lz=linalg.sqrtm(linalg.inv(pz))
        sig=float(linalg.svdvals(lx@b@lz)[0])
        assert sig<=math.sqrt(6)/5+1e-13
        rows.append(dict(scope='Original conjugate-wall nonnegative pin interpolation',
                         wall_sum_pins=ss.tolist(), action_identity_error=abs(original-expected),
                         full_gaussian_angle=sig))
    return rows


def cap_scale_cases():
    rows = []
    for beta in (1., 10., 100., 10000.):
        theta = beta**-.5
        exact = integrate.quad(lambda a:2*math.sin(a)**2/math.pi,0,theta,epsabs=1e-19)[0]
        lower = beta**-1.5/12
        assert exact >= lower
        rows.append(dict(beta=beta, angular_cap=exact, exact_rigorous_lower=lower))
    c = 11/(3*math.pi**2)
    assert 6*c-1 > 0
    rows.append(dict(scope='Pinned normalized-trace SU2 physical scale',
                     Casimir=8, beta_over_log_inverse_a=c,
                     minimal_old_family_physical_exponent=6*c-1,
                     coherent_barrier_per_root=12))
    return rows


def main():
    with threadpool_limits(limits=1):
        groups = dict(complete_original_conditional_factorization=factorization_cases(),
                      original_face_parity_and_barrier=parity_barrier_cases(),
                      exact_chord_certificate=certificate_cases(),
                      correlated_temporal_walls=wall_sum_cases(),
                      full_correlated_collar_perturbations=correlated_perturbation_cases(),
                      fixed_open_interpolation=fixed_open_family_cases(),
                      cap_and_scale=cap_scale_cases())
    result = dict(status='PASS', cases=sum(map(len,groups.values())), groups=groups,
                  limitations='Algebra and finite diagnostics; continuous conditional bounds and normalized kernel theorem proved in note. No gap claim.')
    path = ROOT/'tmp/ym-collar-cost-reduction-diagnostic.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], cases=result['cases'], diagnostic=str(path))))


if __name__ == '__main__':
    main()
