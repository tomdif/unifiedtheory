#!/usr/bin/env python3
"""Exact original-word SOS verification and jointly thick Wilson checks.

No optimizer, saved SDP constraint matrix, or numerical positivity test
is used to verify the certificate. Finite cubatures test identities only.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
from collections import defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path
import hashlib
import json
import numpy as np
import sympy as sp
from scipy import linalg, special
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_thick_overlap_mechanism import rectangle, action, spatial_action, full_precision, invsqrt

ROOT = Path(__file__).resolve().parents[1]
CERT_PATH = ROOT/'external/yang_mills/SwarmJointThicknessCertificate.json'
ONE = np.array([1., 0., 0., 0.])
GEO = rectangle(3, 2)
assert len(GEO['free']) == 18 and len(GEO['faces']) == 40
RNG = np.random.default_rng(2026111617)


def canonical(word):
    stack = []
    for letter in word:
        if stack and stack[-1] == -letter: stack.pop()
        else: stack.append(letter)
    while len(stack) > 1 and stack[0] == -stack[-1]: stack = stack[1:-1]
    if not stack: return ()
    w = tuple(stack); inverse = tuple(-x for x in w[::-1])
    return min([w[i:]+w[:i] for i in range(len(w))]
               +[inverse[i:]+inverse[:i] for i in range(len(w))])


def original_polynomial(cut):
    result = defaultdict(Fraction)
    masks = [set(range(1, 19)), set(range(1, 6*cut+1)), set(range(6*cut+1, 19))]
    for mask, weight in zip(masks, (2, -1, -1)):
        for face in GEO['faces']:
            raw = []
            for e, sign in zip(face, (1, 1, -1, -1)):
                index = GEO['lookup'].get(int(e), -1)+1
                if index in mask: raw.append(sign*index)
            key = canonical(raw)
            if key:
                result[()] += weight
                result[key] -= weight
    for index in range(1, 19):
        result[()] += Fraction(9, 10)
        result[canonical((index,))] -= Fraction(9, 10)
    return result


def decode(case):
    assert case['length'] == 3 and case['width'] == 2 and case['cut'] in (1, 2)
    assert case['dimension'] == 32 and case['denominator'] == 100
    assert (case['shift_numerator'], case['shift_denominator']) == (9, 10)
    basis = [tuple(w) for w in case['basis']]
    expected_pairs = [(1,8),(1,9),(2,4),(2,6),(4,11),(4,12),(7,14),
                      (7,15),(8,10),(8,12),(10,17),(10,18),(14,16),(14,18)]
    assert basis == [(i,) for i in range(1, 19)]+expected_pairs
    matrix = sp.zeros(32); seen = set()
    for i, j, numerator in case['gram_upper_nonzero']:
        assert 0 <= i <= j < 32 and (i, j) not in seen
        seen.add((i, j))
        matrix[i, j] = matrix[j, i] = sp.Rational(numerator, 100)
    assert len(seen) == 96
    return basis, matrix


def exact_certificate_checks():
    certificate = json.loads(CERT_PATH.read_text())
    assert certificate['format'] == 'yang-mills-original-word-sos-v1'
    assert sorted(c['cut'] for c in certificate['certificates']) == [1, 2]
    rows, data = [], {}
    for case in certificate['certificates']:
        basis, matrix = decode(case)
        actual = defaultdict(Fraction)
        for i, u in enumerate(basis):
            for j in range(i, len(basis)):
                v = basis[j]
                value = Fraction(int(matrix[i,j].p), int(matrix[i,j].q))*(1 if i == j else 2)
                # Keep all generated classes even when their final coefficient is0.
                actual[canonical(tuple(-x for x in u[::-1])+v)] += value
                actual[canonical(u)] -= value
                actual[canonical(v)] -= value
                actual[()] += value
        expected = original_polynomial(case['cut'])
        classes = set(actual)|set(expected)
        assert len(classes) == 492
        assert all(actual[key] == expected[key] for key in classes)
        shifted = matrix-sp.eye(32)/50
        lower, diagonal = shifted.LDLdecomposition(hermitian=False)
        assert lower*diagonal*lower.T == shifted
        assert all(pivot > sp.Rational(1, 20) for pivot in diagonal.diagonal())
        # One original wall touches each link at each of the two free times.
        # For J use j exterior letters on noncrossing factors and3j on crossing ones.
        incidence = np.ones(18, dtype=int)
        cut = case['cut']
        for face in GEO['faces']:
            free = [GEO['lookup'][int(e)] for e in face if int(e) in GEO['lookup']]
            exterior = 4-len(free)
            crossing = any(e<6*cut for e in free) and any(e>=6*cut for e in free)
            if crossing: assert len(free) in (3,4)
            for e in free: incidence[e] += exterior*(3 if crossing else 1)
        expected_incidence = ([10,8,11,10,12,10,8,5,9,6,10,8,10,6,8,9,9,7]
                              if cut==1 else [8,8,9,6,10,8,10,5,9,10,10,8,10,6,10,9,11,9])
        assert incidence.tolist() == expected_incidence and incidence.max() <= 14
        rows.append(dict(kind='exact_original_word_and_rational_PSD_certificate', cut=case['cut'],
                         original_spatial_faces=40, free_spatial_links=18,
                         word_basis_dimension=32, exact_trace_word_classes=len(classes),
                         coefficient_residual='exact zero in every class',
                         rational_denominator=100, upper_nonzero_entries=96,
                         exact_shifted_minimum_LDL_pivot=str(min(diagonal.diagonal())),
                         minimum_pivot_decimal=float(min(diagonal.diagonal())),
                         exact_LDL_reconstruction=True,
                         all_shifted_pivots_greater_than_one_over_20=True,
                         original_comparison_collar_incidences=incidence.tolist(),
                         maximum_comparison_collar_incidence=int(incidence.max()),
                         proof_does_not_use_numerical_optimizer=True))
        data[case['cut']] = (basis, np.array(matrix).astype(float))
    return rows, data


def haar(shape):
    q = RNG.normal(size=tuple(shape)+(4,))
    return q/np.linalg.norm(q, axis=-1, keepdims=True)


def cap(shape, radius):
    a = RNG.normal(size=tuple(shape)+(3,)); a /= np.linalg.norm(a, axis=-1, keepdims=True)
    return qexp(a*radius*RNG.random(tuple(shape)+(1,)))


def word_value(q, word):
    value = ONE.copy()
    for i in word: value = qmul(value, q[i-1])
    return value


def nonlinear_word_checks(data):
    rows = []
    for trial in range(4):
        if trial == 0: q = haar((3, 2, 3))
        elif trial == 1: q = cap((3, 2, 3), .05)
        elif trial == 2:
            a = np.zeros((3, 2, 3, 3)); a[..., 0] = RNG.uniform(-np.pi, np.pi, size=(3,2,3)); q = qexp(a)
        else: q = -cap((3, 2, 3), .3)
        deficit = np.sum(1-q[..., 0]); errors, margins = [], []
        for cut in (1, 2):
            left, right = q.copy(), q.copy(); left[cut:] = ONE; right[:cut] = ONE
            j = 2*spatial_action(q, GEO)-spatial_action(left, GEO)-spatial_action(right, GEO)
            basis, matrix = data[cut]
            vectors = np.array([word_value(q.reshape(18,4), w)-ONE for w in basis])
            gram = np.sum(vectors*(matrix@vectors))
            errors.append(abs(j+.9*deficit-gram))
            margins.append(j+(43/50)*deficit)
        assert max(errors) < 2e-12 and min(margins) >= -2e-12
        rows.append(dict(kind='supplementary_original_nonlinear_word_identity', trial=trial,
                         configurations=['general_noncommuting','near_identity','commuting_large_angle','near_all_minus'][trial],
                         maximum_exact_word_identity_error=max(errors),
                         minimum_global_spatial_comparison_margin=min(margins),
                         four_letter_original_faces_retained=True))
    return rows


def joint_original_checks():
    rows = []
    for trial in range(4):
        q = haar((2,3,2,3)) if trial % 2 == 0 else cap((2,3,2,3), .02)
        deficit = np.sum(1-q[..., 0])
        temporal = action(q, GEO)-sum(spatial_action(q[t], GEO) for t in range(2))
        assert temporal >= deficit-2e-12
        eta = .002
        exterior = cap((2, GEO['count']), eta); walls = cap((2,3,2,3), eta)
        margins, near_margins = [], []
        for cut in (1,2):
            left, right = q.copy(), q.copy(); left[:,cut:] = ONE; right[:,:cut] = ONE
            j0 = 2*action(q,GEO)-action(left,GEO)-action(right,GEO)
            jb = (2*action(q,GEO,exterior,walls)-action(left,GEO,exterior,walls)
                  -action(right,GEO,exterior,walls))
            margins.append(j0-(7/50)*deficit)
            near_margins.append(jb-(7/100)*deficit+50400*eta**2)
        assert min(margins+near_margins) >= -2e-12
        rows.append(dict(kind='complete_joint_width2_time2_original_action', trial=trial,
                         free_SU2_links=36, original_spatial_faces=80, original_temporal_bonds=54,
                         exact_temporal_Dirichlet_margin=float(temporal-deficit),
                         minimum_global_normalized_regret_comparison_margin=min(margins),
                         minimum_nearflat_global_regret_margin=min(near_margins)))
    return rows


def gaussian_checks():
    h = full_precision(GEO,2); rows = []
    assert linalg.eigvalsh(h)[0] >= 1 and linalg.eigvalsh(h)[-1] <= 20
    for cut in (1,2):
        x = np.array([t*18+6*i+3*y+mu for t in range(2) for i in range(cut)
                      for y in range(2) for mu in range(3)])
        xset = set(x); z = np.array([i for i in range(36) if i not in xset])
        a,b,cross = h[np.ix_(x,x)],h[np.ix_(z,z)],h[np.ix_(x,z)]
        j = np.block([[a,2*cross],[2*cross.T,b]])
        minimum = float(linalg.eigvalsh(j)[0]); assert minimum >= 7/50-1e-12
        singular = linalg.svdvals(invsqrt(a)@cross@invsqrt(b))
        assert singular[0] <= 993/2000+1e-12
        rank = int(np.sum(singular>1e-10)); assert rank <= 8
        hs = float(np.exp(-1.5*np.sum(np.log1p(-singular**2))))
        assert hs <= (4/3)**12
        rows.append(dict(kind='complete_joint_gaussian_channel', cut=cut,
                         minimum_doubled_cross_precision_eigenvalue=minimum,
                         actual_canonical_correlation=float(singular[0]),
                         proved_uniform_upper=993/2000, full_color_cross_rank=3*rank,
                         full_gaussian_HS_norm=hs, full_HS_upper=(4/3)**12))
    return rows


def actual_markov_checks():
    rows = []
    nodes = cap((4,2,2,3),.7); nodes[0] = ONE
    base = np.tile(ONE,(2,3,2,3,1)); site = np.zeros((3,4)); pair = np.zeros((2,4,4))
    for i in range(3):
        for u in range(4):
            q = base.copy(); q[:,i] = nodes[u]; site[i,u] = action(q,GEO)
    for i in range(2):
        for u,v in product(range(4),repeat=2):
            q = base.copy();q[:,i]=nodes[u];q[:,i+1]=nodes[v]
            pair[i,u,v] = action(q,GEO)-site[i,u]-site[i+1,v]
    for beta in (.5,2.,10.):
        joint = np.empty((4,4,4)); errors=[]
        for indices in product(range(4),repeat=3):
            q=base.copy()
            for i,u in enumerate(indices):q[:,i]=nodes[u]
            energy=sum(site[i,u] for i,u in enumerate(indices))+sum(pair[i,indices[i],indices[i+1]] for i in range(2))
            errors.append(abs(action(q,GEO)-energy));joint[indices]=np.exp(-beta*energy)
        joint/=joint.sum();fringe=joint.sum(axis=1)
        px,pz=fringe.sum(axis=1),fringe.sum(axis=0)
        operator=fringe/np.sqrt(px[:,None]*pz[None,:]);actual=float(linalg.svdvals(operator)[1])
        product_bound=1.;isometry_errors=[]
        for cut in (1,2):
            adjacent=joint.sum(axis=2 if cut==1 else 0)
            a,b=adjacent.sum(axis=1),adjacent.sum(axis=0)
            c=adjacent/np.sqrt(a[:,None]*b[None,:]);product_bound*=linalg.svdvals(c)[1]
            whole=joint.reshape(4**cut,4**(3-cut));a,b=whole.sum(axis=1),whole.sum(axis=0)
            cwhole=whole/np.sqrt(a[:,None]*b[None,:])
            isometry_errors.append(abs(linalg.svdvals(cwhole)[1]-linalg.svdvals(c)[1]))
        assert max(errors)<2e-12 and max(isometry_errors)<1e-12 and actual<=product_bound+1e-12
        rows.append(dict(kind='original_joint_thick_Markov_overlap_identity',beta=beta,
                         all_free_links_retained=36, finite_states_per_complete_column=4,
                         original_energy_factorization_error=max(errors),
                         maximum_whole_cut_to_edge_singular_error=max(isometry_errors),
                         actual_centered_fringe_norm=actual, edge_norm_product_bound=float(product_bound),
                         cubature_is_not_the_continuous_upper_bound=True))
    return rows


def error_budget_checks():
    rows=[]
    for m0,logbeta in ((0.,5000.),(.1,10000.),(1.,200000.)):
        c=1/np.pi**2;b=7/(50*np.pi**2);v=84*m0;r2=logbeta/b
        u2=(14112*m0*m0+108*np.log(40/c)+20*r2+2*v*np.sqrt(r2)+4*logbeta)/c
        logt=special.logsumexp([np.log(9*m0*u2+12*u2**1.5)-logbeta/2,np.log(u2)-logbeta])
        assert logt<-20 and np.log(u2)<=logbeta
        lognu=special.logsumexp([logt-np.log1p(-np.exp(logt)),np.log(2)-2*logbeta])
        logB=18*np.log(12*np.exp(10)/(2*np.pi**2))+25200*m0*m0+27*np.log(2*np.pi/b)
        logerr=special.logsumexp([np.log(2)+12*np.log(4/3)+lognu-np.log1p(-np.exp(lognu)),
                                 np.log(2)+logB-logbeta/4])
        assert logerr<np.log(1/6)
        rows.append(dict(kind='explicit_continuous_normalized_kernel_budget',nearflat_coefficient=m0,
                         log_beta=logbeta,log_operator_error_upper=float(logerr),
                         log_global_normalized_tail_prefactor=float(logB),
                         proved_genuine_overlap_upper=4/9))
    return rows


def static_gauge_checks():
    period=5;sites,edges,_,targets,_=lattice(period)
    assert len(edges)==GEO['count']
    source=np.repeat(np.arange(len(sites)),3)
    rows=[]
    for trial in range(2):
        q=haar((2,3,2,3));gauge=haar((len(sites),))
        pure=qmul(gauge[source],qinv(gauge[targets]))
        transformed=[]
        for t in range(2):
            field=np.tile(ONE,(len(edges),1));field[GEO['free']]=q[t].reshape(-1,4)
            changed=qmul(qmul(gauge[source],field),qinv(gauge[targets]))
            transformed.append(changed[GEO['free']].reshape(3,2,3,4))
        walls=np.tile(pure[GEO['free']].reshape(1,3,2,3,4),(2,1,1,1,1))
        exterior=np.tile(pure[None,:,:],(2,1,1))
        error=abs(action(np.array(transformed),GEO,exterior,walls)-action(q,GEO))
        assert error<2e-12
        rows.append(dict(kind='one_static_gauge_preserves_full_original_joint_slab',trial=trial,
                         original_action_error=error, same_gauge_on_both_times_and_walls=True))
    return rows


def main():
    exact,data=exact_certificate_checks()
    rows=(exact+nonlinear_word_checks(data)+joint_original_checks()+gaussian_checks()
          +actual_markov_checks()+error_budget_checks()+static_gauge_checks())
    assert len(rows)==20
    out=ROOT/'tmp/ym-joint-thickness-overlap-diagnostic.json'
    result=dict(status='PASS',high_level_checks=20,checks=rows,
                certificate_sha256=hashlib.sha256(CERT_PATH.read_bytes()).hexdigest(),
                exact_word_certificate_requires_no_SDP_solver=True,
                arbitrary_spatial_length_claimed=False,physical_continuum_mass_gap_proved=False)
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',high_level_checks=20,output=str(out))))


if __name__=='__main__': main()
