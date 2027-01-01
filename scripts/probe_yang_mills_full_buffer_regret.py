#!/usr/bin/env python3
"""Original full-buffer inventory, exact negative jet and conditional wells.

The positive conditional Hessian certificates use exact integer arithmetic.
Gaussian diagnostics and sampled nonlinear checks do not certify global
normalized-kernel tails or the open five-chain conditional inequality.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
from itertools import product
from fractions import Fraction
from pathlib import Path
import hashlib
import json
import numpy as np
from scipy import linalg
from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv

ROOT = Path(__file__).resolve().parents[1]
ONE = np.array([1., 0., 0., 0.])
RNG = np.random.default_rng(2026111618)


def rectangle(shape):
    period = max(5, max(shape)+2)
    sites, edges, faces, _, _ = lattice(period)
    coords = [(x, mu) for x in product(*[range(s) for s in shape]) for mu in range(3)]
    free = np.array([edges[key] for key in coords])
    lookup = {int(e): j for j, e in enumerate(free)}
    touching = faces[np.any(np.isin(faces, free), axis=1)]
    incidence = np.zeros((len(touching), len(free)), dtype=int)
    for k, face in enumerate(touching):
        for e, sign in zip(face, (1, 1, -1, -1)):
            if int(e) in lookup: incidence[k, lookup[int(e)]] += sign
    return dict(shape=shape, period=period, coords=coords, count=len(edges),
                all_edges=edges, free=free, lookup=lookup, faces=touching,
                incidence=incidence, h=incidence.T@incidence)


def invsqrt(a):
    d, u = linalg.eigh(a)
    assert d[0] > 0
    return (u/np.sqrt(d))@u.T


def spatial_action(q, geo):
    field = np.tile(ONE, (geo['count'], 1)); field[geo['free']] = q
    u = field[geo['faces']]
    hol = qmul(qmul(qmul(u[:, 0], u[:, 1]), qinv(u[:, 2])), qinv(u[:, 3]))
    return float(np.sum(1-hol[:, 0]))


def action(q, geo, signs=None):
    if signs is None: signs = np.ones(q.shape[1])
    value = sum(spatial_action(qt, geo) for qt in q)
    value += np.sum(1-np.sum(q[:-1]*q[1:], axis=-1))
    value += np.sum(signs*(2-q[0, :, 0]-q[-1, :, 0]))
    return float(value)


def full_precision(geo, times):
    lt = 2*np.eye(times, dtype=int)-np.eye(times, k=1, dtype=int)-np.eye(times, k=-1, dtype=int)
    return np.kron(np.eye(times, dtype=int), geo['h'])+np.kron(lt, np.eye(len(geo['free']), dtype=int))


def star(geo, vertex=(2, 1, 1)):
    result = []
    for source, mu in geo['coords']:
        target = tuple(source[j]+int(j == mu) for j in range(3))
        result.append(int(source == vertex)-int(target == vertex))
    return np.array(result, dtype=int)


def buffer_checks():
    old = rectangle((3, 2, 1)); reverse = {value: key for key, value in old['all_edges'].items()}
    all_touching = set(int(e) for face in old['faces'] for e in face)
    spatial = []
    for e in all_touching:
        root, mu = reverse[e]
        # The lattice period exceeds every old side by at least two.
        spatial.append(tuple(-1 if c == old['period']-1 else c for c in root))
    minimum = np.min(spatial, axis=0); maximum = np.max(spatial, axis=0)
    assert minimum.tolist() == [-1, -1, -1]
    assert maximum.tolist() == [3, 2, 1]
    geo = rectangle((5, 4, 3))
    assert len(geo['free']) == 180 and len(geo['faces']) == 274
    assert max(np.sum(geo['incidence'] != 0, axis=1)) == 4
    assert np.all(np.sum(geo['incidence'] != 0, axis=0) == 4)
    return [dict(kind='actual_one_step_full_buffer_inventory', old_shape=[3, 2, 1, 2],
                 spatial_minimum=minimum.tolist(), spatial_maximum=maximum.tolist(),
                 actual_time_range=[0, 3], complete_buffer=[5, 4, 3, 4],
                 free_SU2_links=720, spatial_faces=1096, temporal_bonds=900,
                 retained_four_letter_spatial_faces=True)], geo


def exact_negative_jet(geo):
    g = star(geo); h = geo['h']; n = len(g)
    left = np.array([x[0] < 2 for x, mu in geo['coords']]); right = ~left
    x, z = g*left, g*right
    assert np.dot(g, g) == 6 and np.all(geo['incidence']@g == 0)
    assert (x@h@x, z@h@z, x@h@z) == (4, 4, -4)
    full = full_precision(geo, 4); mask = np.tile(left, 4)
    doubled = full.copy(); doubled[np.ix_(mask, ~mask)] *= 2; doubled[np.ix_(~mask, mask)] *= 2
    constant = np.tile(g, 4)
    assert int(constant@doubled@constant) == -20
    return [dict(kind='exact_original_integer_negative_doubled_cut_jet', cut=2,
                 star_norm_squared=6, exact_spatial_curl='zero',
                 spatial_self_values=[4, 4], spatial_cross_value=-4,
                 four_time_spatial_value=-32, four_time_temporal_value=12,
                 exact_total_quadratic_value=-20,
                 conclusion='rejects J>=0, does not reject true regret')]


def gaussian_checks(geo):
    rows = []; n = len(geo['free']); identity = np.eye(n)
    left = np.array([x[0] < 2 for x, mu in geo['coords']]); right = ~left
    lfringe = np.array([x[0] == 0 for x, mu in geo['coords']])
    rfringe = np.array([x[0] == 4 for x, mu in geo['coords']])
    maxima = []
    for mode in range(1, 5):
        tau = 2-2*np.cos(mode*np.pi/5); h = geo['h']+tau*identity
        a, d, b = h[np.ix_(left, left)], h[np.ix_(right, right)], h[np.ix_(left, right)]
        singular = linalg.svdvals(invsqrt(a)@b@invsqrt(d))
        jf = np.block([[a+ b@linalg.solve(d, b.T), 2*b],
                       [2*b.T, d+b.T@linalg.solve(a,b)]])
        j = np.block([[a, 2*b], [2*b.T, d]])
        fmin = float(linalg.eigvalsh(jf, subset_by_index=[0, 0])[0])
        assert fmin >= tau*tau/20-2e-12
        assert singular[0]**2 >= 16/((4+tau)*(4+5*tau))-2e-12
        covariance = linalg.inv(h)
        cx, cz, cxz = covariance[np.ix_(lfringe, lfringe)], covariance[np.ix_(rfringe, rfringe)], covariance[np.ix_(lfringe, rfringe)]
        fringe = linalg.svdvals(invsqrt(cx)@cxz@invsqrt(cz))
        maxima.append(float(fringe[0]))
        # Independent Schur-complement route to the same marginal law.
        kept = lfringe | rfringe; middle = ~kept
        schur = h[np.ix_(kept, kept)]-h[np.ix_(kept, middle)]@linalg.solve(h[np.ix_(middle, middle)],h[np.ix_(middle, kept)])
        assert np.max(np.abs(linalg.inv(schur)-covariance[np.ix_(kept, kept)])) < 3e-13
        rows.append(dict(kind='full_buffer_true_regret_and_genuine_fringe_Gaussian',
                         temporal_mode=mode, tau=float(tau),
                         adjacent_canonical_correlation=float(singular[0]),
                         doubled_cut_minimum=float(linalg.eigvalsh(j, subset_by_index=[0,0])[0]),
                         actual_regret_precision_minimum=fmin,
                         proved_regret_precision_lower=float(tau*tau/20),
                         genuine_three_column_overlap_fringe_correlation=float(fringe[0]),
                         genuine_GI_quadratic_test_correlation=float(fringe[0]**2),
                         marginal_Schur_identity_verified=True))
    assert abs(max(maxima)-.0277995886435752) < 2e-13
    for times in (8, 16, 32):
        tau = 2-2*np.cos(np.pi/(times+1)); h = geo['h']+tau*identity
        a,d,b=h[np.ix_(left,left)],h[np.ix_(right,right)],h[np.ix_(left,right)]
        sigma=float(linalg.svdvals(invsqrt(a)@b@invsqrt(d))[0])
        lower=16/((4+tau)*(4+5*tau))
        assert sigma*sigma >= lower-2e-12
        rows.append(dict(kind='adjacent_only_time_thickness_channel', times=times,
                         actual_Gaussian_canonical_correlation=sigma,
                         rigorous_actual_GI_norm_liminf_lower=float(lower),
                         is_genuine_buffered_fringe_obstruction=False))
    return rows


def bareiss_positive(matrix):
    """Exact leading minors of a symmetric integer matrix, no float decision."""
    a = [[int(v) for v in row] for row in matrix]
    previous = 1; determinants = []; ratios = []
    for k in range(len(a)):
        pivot = a[k][k]
        assert pivot > 0
        determinants.append(pivot); ratios.append(Fraction(pivot, previous))
        for i in range(k+1, len(a)):
            for j in range(i, len(a)):
                numerator = pivot*a[i][j]-a[i][k]*a[k][j]
                quotient, remainder = divmod(numerator, previous)
                assert remainder == 0
                a[i][j] = a[j][i] = quotient
        previous = pivot
    return dict(exact_positive_leading_minors=len(determinants),
                minimum_LDL_pivot_of_unscaled_integer_matrix=str(min(ratios)),
                largest_leading_minor_bits=max(v.bit_length() for v in determinants),
                exact_leading_minors_sha256=hashlib.sha256(','.join(map(str,determinants)).encode()).hexdigest())


def exact_conditional_well_checks(geo):
    rows=[]; g=star(geo); n=len(g)
    for which in ('X', 'Z'):
        mask=np.array([(x[0]<2)==(which=='X') for x,mu in geo['coords']])
        h=geo['h'][np.ix_(mask,mask)]; m=len(h); p=np.diag((g[mask]!=0).astype(int))
        even=np.block([[h+2*np.eye(m,dtype=int)-2*p,-np.eye(m,dtype=int)],
                       [-np.eye(m,dtype=int),h+np.eye(m,dtype=int)]])
        integer=100*even-np.eye(2*m,dtype=int)
        receipt=bareiss_positive(integer)
        minimum=float(linalg.eigvalsh(even,subset_by_index=[0,0])[0])
        assert minimum>.01
        rows.append(dict(kind='exact_full_original_conditional_Hessian_certificate',
                         block=which, free_SU2_links=4*m,
                         negative_wall_chains=int(np.trace(p)),
                         time_even_matrix_dimension=2*m,
                         rational_spectral_shift='1/100',
                         numerical_original_Hessian_minimum=minimum,
                         odd_block_dominates_even=True,
                         global_minimum_claim=(which=='X'), **receipt))
        print('exact conditional Hessian',which,'PASS',flush=True)
    return rows


def nonlinear_certificate_checks(geo):
    rows=[]; n=len(geo['free']);g=star(geo)
    left=np.array([x[0]<2 for x,mu in geo['coords']]); edge=int(np.flatnonzero(left&(g!=0))[0])
    incident=np.flatnonzero(geo['incidence'][:,edge]); assert len(incident)==4
    other=[]
    for face in geo['faces'][incident]:
        members=[geo['lookup'][int(e)] for e in face if int(e) in geo['lookup'] and left[geo['lookup'][int(e)]]]
        assert len(members)==3 and edge in members
        other.extend(e for e in members if e!=edge)
    assert len(other)==len(set(other))==8
    delta,delta0=Fraction(3,8),Fraction(187,500)
    assert delta-delta0==Fraction(1,1000)
    assert delta0+4*delta0/(delta0+2)-1==Fraction(2469,593500)
    # Rational certificates for the exact chain minima, without sqrt floats.
    l=2*np.eye(4,dtype=int)-np.eye(4,k=1,dtype=int)-np.eye(4,k=-1,dtype=int)
    signed=l.copy();signed[0,0]-=2;signed[-1,-1]-=2
    ordinary_receipt=bareiss_positive(8*l-3*np.eye(4,dtype=int))
    signed_receipt=bareiss_positive(8*signed+5*np.eye(4,dtype=int))
    rows.append(dict(kind='exact_global_nonlinear_X_certificate_inventory',
                     incident_original_faces=4, other_free_links=8,
                     all_other_links_distinct=True, delta=str(delta),delta0=str(delta0),
                     exact_reserved_margin='1/1000', exact_extra_star_margin='2469/593500',
                     ordinary_chain_receipt=ordinary_receipt,signed_chain_receipt=signed_receipt,
                     statement='D_X>=A_X/1000 for every configuration'))
    signs=np.ones(n);signs[g!=0]=-1
    for trial in range(4):
        q=np.tile(ONE,(4,n,1))
        if trial==0:
            raw=RNG.normal(size=(4,int(left.sum()),4));raw/=np.linalg.norm(raw,axis=-1,keepdims=True)
        else:
            vectors=RNG.normal(size=(4,int(left.sum()),3));vectors*= [.02,.2,2.][trial-1]
            raw=qexp(vectors)
        q[:,left]=raw
        value=action(q,geo,signs);deficit=float(np.sum(1-q[:,:,0]))
        assert value>=deficit/1000-5e-12
        rows.append(dict(kind='supplementary_full_original_X_nonlinear_check',trial=trial,
                         action_difference=value, total_deficit=deficit,
                         certified_global_lower=deficit/1000,
                         no_subset_of_free_links_frozen_inside_X=True))
    return rows


def original_star_checks(geo):
    rows=[];g=star(geo);n=len(g)
    for epsilon in (0.,.03,.4):
        vectors=np.zeros((4,n,3));vectors[:,:,0]=(np.pi-epsilon)*g
        q=qexp(vectors);value=action(q,geo)
        exact=12*(1+np.cos(epsilon))
        spatial=sum(spatial_action(qt,geo) for qt in q)
        assert abs(value-exact)<2e-12 and abs(spatial)<2e-12
        rows.append(dict(kind='exact_original_joint_center_saddle_path',epsilon=epsilon,
                         actual_action=value, exact_action=exact,
                         original_spatial_action=spatial,
                         identity_original_collar=True))
    return rows


def local_regret_checks(geo):
    """Direct original action descent competitors, not global minimizer solves."""
    n=len(geo['free']); tau=2-2*np.cos(np.pi/5)
    h=full_precision(geo,4)
    mask=np.tile(np.array([x[0]<2 for x,mu in geo['coords']]),4)
    # Three colored directions retain all original noncommuting words.
    for trial in range(2):
        y=RNG.normal(size=(4,n,3));y*=tau/(400*np.linalg.norm(y))
        q=qexp(y);value=action(q,geo)
        # Use the central conditional predictors as explicit competitors.
        flat=y.reshape(4*n,3); xp=flat.copy();zp=flat.copy()
        xp[mask]=-linalg.solve(h[np.ix_(mask,mask)],h[np.ix_(mask,~mask)]@flat[~mask])
        zp[~mask]=-linalg.solve(h[np.ix_(~mask,~mask)],h[np.ix_(~mask,mask)]@flat[mask])
        lower=2*value-action(qexp(xp.reshape(4,n,3)),geo)-action(qexp(zp.reshape(4,n,3)),geo)
        target=tau*tau*np.sum(y*y)/160
        assert lower>=target-3e-12
        yield dict(kind='actual_local_regret_explicit_conditional_competitors',trial=trial,
                   logarithm_norm=float(np.linalg.norm(y)),
                   actual_action_regret_lower_from_competitors=lower,
                   rigorous_neighborhood_target=float(target),
                   conditional_global_minimum_not_replaced_by_local_solver=True)


def relaxed_Z_network_check():
    import sympy as sp
    l=sp.Matrix([[2,-1,0,0],[-1,2,-1,0],[0,-1,2,-1],[0,0,-1,2]])
    lm=l-2*sp.diag(1,0,0,1); kb=lm+sp.eye(4)
    k=(sp.eye(4)+kb.inv()+2*l.inv()).inv()
    expected=sp.Matrix([[31,-13,-2,-1],[-13,39,-14,-2],
                        [-2,-14,39,-13],[-1,-2,-13,31]])/105
    assert k==expected
    root=sp.Matrix([41,33,33,41]);d=k*root;b=kb.inv()*d;r=l.inv()*d
    assert list(d)==[7,2,2,7] and list(b)==[16,9,9,16] and list(r)==[9,11,11,9]
    assert root==d+b+2*r
    assert (root.T*(lm+4*k)*root)[0]==-410
    even=sp.Matrix([[sp.Rational(8,7),-sp.Rational(11,7)],[-sp.Rational(11,7),sp.Rational(41,21)]])
    assert even.det()==-sp.Rational(5,21)
    return [dict(kind='exact_failure_of_reduced_time_vector_chord_network',
                 root_profile=[41,33,33,41], face_slack=[7,2,2,7],
                 transverse_profile=[16,9,9,16], each_other_profile=[9,11,11,9],
                 effective_even_determinant='-5/21', precision_value=-410,
                 is_original_SU2_counterexample=False,
                 shows_additional_original_spatial_faces_cannot_be_dropped=True)]


def main():
    rows,geo=buffer_checks()
    rows+=exact_negative_jet(geo)
    rows+=gaussian_checks(geo)
    rows+=exact_conditional_well_checks(geo)
    rows+=nonlinear_certificate_checks(geo)
    rows+=original_star_checks(geo)
    rows+=list(local_regret_checks(geo))
    rows+=relaxed_Z_network_check()
    output=dict(status='PASS', high_level_cases=len(rows),
                exact_integer_conditional_Hessian_certificates=2,
                actual_complete_buffer=[5,4,3,4], all_original_four_letter_faces_retained=True,
                global_X_rare_well_coercivity_proved=True,
                global_Z_rare_well_coercivity_proved=False,
                genuine_buffered_overlap_upper_bound_proved=False,
                actual_physical_mass_gap_proved=False, cases=rows)
    path=ROOT/'tmp/ym-full-buffer-regret-diagnostic.json'
    path.write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',high_level_cases=len(rows),diagnostic=str(path))))


if __name__=='__main__': main()
