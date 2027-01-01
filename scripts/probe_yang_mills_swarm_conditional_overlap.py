#!/usr/bin/env python3
"""Actual conditional overlap algebra and finite cutoff diagnostics.

Cubatures and finite matrices check exact structural claims, not a
continuous weak-coupling gap or a successful large-scale certificate.
"""
import itertools
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_swarm_local_innovation_sweep import conditional_projection, sphere_nodes


def fiber_gap(H, indices, block):
    outside = [j for j in range(indices.shape[1]) if j not in block]
    _, labels = np.unique(indices[:, outside], axis=0, return_inverse=True)
    gap = math.inf
    for label in range(labels.max()+1):
        ix = np.where(labels == label)[0]
        gap = min(gap, float(linalg.eigvalsh(H[np.ix_(ix, ix)])[1]))
    return gap


def finite_path_checks():
    # Exact positive center cubature of original temporal Wilson words;
    # the spatial staples give fields0 or4, realized in the preceding
    # weighted-collar original-word diagnostic. Two exterior time links I
    # produce the endpoint terms. Continuous pair constants are not used.
    length = 6
    indices = np.array(list(itertools.product(range(2), repeat=length)))
    spins = 2*indices-1; I = np.eye(len(indices))
    rows = []
    for beta in (.1, .7, 2.):
        for field in (0., 4.):
            score = (field*spins.sum(axis=1)+(spins[:, :-1]*spins[:, 1:]).sum(axis=1)
                     +spins[:, 0]+spins[:, -1])
            mass = np.exp(beta*(score-score.max())); mass /= mass.sum()
            omega = np.sqrt(mass); EY = np.outer(omega, omega)
            Q = [conditional_projection(indices, mass, (j,)) for j in range(length)]
            P = [I-q for q in Q]
            H = sum(P, start=np.zeros_like(I))
            gap = float(linalg.eigvalsh(H)[1])
            R = I.copy()
            for parity in (0, 1):
                for j in range(parity, length, 2):
                    R = Q[j]@R
            S = R.T@R; b = 4/(4+gap)
            assert linalg.eigvalsh(b*(I-EY)-(S-EY))[0] > -2e-12
            A = tuple(range(length-1)); B = tuple(range(1, length))
            EA = conditional_projection(indices, mass, A)
            EB = conditional_projection(indices, mass, B)
            argument = 2*S/b-I
            endpoint = 2/b-1
            polynomial = (2*argument@argument-I)/(2*endpoint*endpoint-1)
            mono_error = float(np.max(abs(EA@S@S@EB-EA@EB)))
            poly_error = float(np.max(abs(EA@polynomial@EB-EA@EB)))
            assert max(mono_error, poly_error) < 3e-13
            angle = float(linalg.svdvals(EA@EB-EY)[0])
            theta = 2*math.asinh(math.sqrt(gap)/2)
            assert angle <= 1/math.cosh(2*theta)+2e-12
            assert angle <= math.tanh(beta)**(length-1)+2e-12
            # Two genuinely disjoint overlaps: {1,2} and {3,4}.
            pairs = [(tuple(range(3)), tuple(range(1, length))),
                     (tuple(range(5)), tuple(range(3, length)))]
            child_gap = math.inf; delta = 0.
            sum_children = np.zeros_like(I)
            for left, right in pairs:
                ea = conditional_projection(indices, mass, left)
                eb = conditional_projection(indices, mass, right)
                delta = max(delta, float(linalg.svdvals(ea@eb-EY)[0]))
                ha = sum((P[j] for j in left), start=np.zeros_like(I))
                hb = sum((P[j] for j in right), start=np.zeros_like(I))
                child_gap = min(child_gap, fiber_gap(ha, indices, left),
                                fiber_gap(hb, indices, right))
                sum_children += ha+hb
                assert linalg.eigvalsh(2*I-ea-eb-(1-float(linalg.svdvals(ea@eb-EY)[0]))*(I-EY))[0] > -3e-12
            assert linalg.eigvalsh(3*H-sum_children)[0] > -3e-12
            lower = child_gap*(1-delta)/1.5
            assert gap >= lower-3e-12
            rows.append(dict(beta=beta, spatial_staple_field=field, states=len(indices),
                             exact_parent_gap=gap, exact_uniform_child_gap=child_gap,
                             overlap_angle=angle, maximum_two_cover_angle=delta,
                             recursion_lower_bound=lower, monomial_smuggling_error=mono_error,
                             polynomial_smuggling_error=poly_error, polynomial_degree=2,
                             original_column_angle_bound=math.tanh(beta)**(length-1)))
    return rows


def anisotropic_graph(shape):
    keys = [(x, mu) for x in itertools.product(*(range(n) for n in shape))
            for mu in range(3)]
    edge = {key: i for i, key in enumerate(keys)}
    neighbors = [set() for _ in keys]
    def shift(x, axis):
        y = list(x); y[axis] = (y[axis]+1) % shape[axis]
        return tuple(y)
    for x in itertools.product(*(range(n) for n in shape)):
        for mu in range(3):
            factors = [[edge[x, mu], edge[shift(x, 3), mu]]]
            for nu in range(mu+1, 3):
                factors.append([edge[x, mu], edge[shift(x, mu), nu],
                                edge[shift(x, nu), mu], edge[x, nu]])
            for factor in factors:
                for i in factor:
                    neighbors[i].update(j for j in factor if j != i)
    colors = [4*mu+2*(sum(x[a] for a in range(3) if a != mu) % 2)+x[3] % 2
              for x, mu in keys]
    assert {len(n) for n in neighbors} == {14}
    assert all(colors[i] != colors[j] for i, ns in enumerate(neighbors) for j in ns)
    return keys, neighbors, colors


def original_graph_pruning_checks():
    rows = []
    for axis in (0, 3):
        shape = [4]*4; shape[axis] = 128
        keys, neighbors, colors = anisotropic_graph(shape)
        Y = {i for i, (x, mu) in enumerate(keys) if 1 <= x[axis] <= 126}
        A = {i for i in Y if keys[i][0][axis] <= 88}
        B = {i for i in Y if keys[i][0][axis] >= 40}
        fringe_distance = 50
        k = 24
        assert 2*k < fringe_distance
        # Refine by cut-coordinate parity, then form the exact palindrome.
        sweep = [(parity, color) for parity in (0, 1) for color in range(12)]
        layer_order = sweep+list(reversed(sweep))
        kept = set()
        for _ in range(k):
            for parity, color in layer_order:
                active = [i for i in Y if colors[i] == color and keys[i][0][axis] % 2 == parity]
                new = {i for i in active if i not in A or bool(neighbors[i] & kept)}
                kept |= new
        assert kept <= B
        rows.append(dict(long_axis=axis, shape=shape, original_variables=len(keys),
                         updated_variables=len(Y), degree=14, refined_colors_at_most=24,
                         polynomial_degree=k, exact_fringe_distance=fringe_distance,
                         kept_centers=len(kept), kept_outside_B=len(kept-B)))
    return rows


def threshold_checks():
    rows = []
    for s, epsilon, k in ((1, .1, 100), (1, .5, 100), (4, .1, 100),
                          (4, .5, 100), (16, .2, 300), (25, .8, 300)):
        a = 1+1/s
        required = 197*a*math.acosh(1/epsilon)**2/(4*k*k*(1-epsilon))
        gamma = 1.1*required
        assert 0 < gamma <= 1
        m = (1-epsilon)*gamma/a
        trial = m*np.array([.001, .01, .1, .5, .9, .999])
        rhs = gamma/a*(1-1/np.cosh(2*k*np.sqrt(trial)/math.sqrt(197)))
        margin = float(np.min((rhs-trial)/trial))
        assert margin > 0
        ratios = (1-1/np.cosh(np.linspace(.01, 8, 1000)))/np.linspace(.01, 8, 1000)**2
        assert np.max(np.diff(ratios)) < 0
        rows.append(dict(overlap_count=s, epsilon=epsilon, degree=k, required_child_gap=required,
                         supplied_child_gap=gamma, certified_parent_gap=m,
                         minimum_relative_contradiction_margin=margin))
    return rows


def kernel_certificate_checks():
    q, weights = sphere_nodes(); gram = q@q.T
    rootw = np.sqrt(weights)
    low = np.column_stack([rootw, 2*rootw[:, None]*q])
    assert np.max(abs(low.T@low-np.eye(5))) < 2e-13
    I = np.eye(len(q)); F0 = np.outer(rootw, rootw); F1 = low@low.T
    rows = []
    for beta in (.05, .2, .8):
        A = beta*np.array([2., .3, -.2, .1]); B = beta*np.array([-1., .2, .1, .3])
        def kernel(Afield):
            log = beta*gram+(q@Afield)[:, None]+(q@B)[None, :]
            joint = weights[:, None]*weights[None, :]*np.exp(log-log.max())
            joint /= joint.sum()
            left = joint.sum(axis=1); right = joint.sum(axis=0)
            return joint/np.sqrt(left[:, None]*right[None, :]), joint, left, right
        C, joint, left, right = kernel(A)
        assert abs(linalg.svdvals(C)[0]-1) < 2e-13
        mean = joint@q/left[:, None]
        # Derivative multiplier in the actual normalized conditional norm.
        v = .5*A[None, None, :]+beta*q[None, :, :]-.5*beta*mean[:, None, :]
        v -= np.einsum('ijk,ik->ij', v, q)[:, :, None]*q[:, None, :]
        derivative_gram = np.zeros_like(C)
        for axis in range(4):
            DC = C*v[:, :, axis]
            derivative_gram += DC.T@DC
        energy_norm = float(linalg.eigvalsh(derivative_gram)[-1])
        assert energy_norm <= 81*beta*beta+1e-11
        tails = []
        for cutoff, F in ((2., F0), (3.5, F1)):
            tail = float(linalg.svdvals((I-F)@C)[0])
            ceiling = 9*beta/math.sqrt(cutoff)
            assert tail <= ceiling+2e-11
            approx = F@C@F
            true_angle = float(linalg.svdvals(C)[1])
            certified = float(linalg.svdvals(approx)[1])+2*ceiling
            assert true_angle <= certified+2e-11
            tails.append(dict(casimir_cutoff=cutoff, rank=int(round(np.trace(F))),
                              measured_tail=tail, proven_tail_ceiling=ceiling,
                              second_singular_value=true_angle, certified_upper=certified))
        chord = .01
        Cp, _, _, _ = kernel(A+beta*chord*np.array([0., 1., 0., 0.]))
        difference = float(linalg.svdvals(Cp-C)[0])
        ceiling = math.expm1(2*beta*chord)
        assert difference <= ceiling+2e-11
        rows.append(dict(beta=beta, quadrature_nodes=len(q), derivative_energy_norm=energy_norm,
                         proven_energy_ceiling=81*beta*beta, cutoff_cases=tails,
                         normalized_kernel_difference=difference, continuity_ceiling=ceiling))
    return rows


def seed_constant_check():
    vals = []
    product = 1.
    for j in range(1, 501):
        s = (j+1)**2; r = (j-1)//4; eps = 1/(2*s); a = 1+1/s
        growth = math.exp(r*math.log(1.5))
        product *= (1-eps)/a
        vals.append((64*s/growth,
                     math.exp(2)*197*a*(32*s)**2*math.acosh(1/eps)**2/(4*(1-eps)*growth*growth)))
    analytic = 8*71*32**2*24*(75/8)**5
    assert max(x[0] for x in vals) < 10000
    assert max(x[1] for x in vals) < analytic < 1e13
    assert product > math.exp(-2)
    return [dict(checked_stages=500, largest_size_requirement=max(x[0] for x in vals),
                 largest_sampled_seed_constant=max(x[1] for x in vals),
                 analytic_all_stage_ceiling=analytic, stipulated_seed_constant=1e13,
                 partial_gap_product=product, rigorous_lower_product=math.exp(-2))]


def main():
    with threadpool_limits(limits=1):
        out = dict(status='PASS', date='2026-11-16',
                   scope='Exact projection and original conditional diagnostics; no weak-coupling certificate.',
                   finite_path=finite_path_checks(), original_pruning=original_graph_pruning_checks(),
                   threshold=threshold_checks(), kernel_certificate=kernel_certificate_checks(),
                   seed_constants=seed_constant_check())
    out['high_level_cases'] = sum(len(out[key]) for key in
        ('finite_path', 'original_pruning', 'threshold', 'kernel_certificate', 'seed_constants'))
    target = ROOT/'tmp/ym-swarm-conditional-overlap-diagnostic.json'
    target.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps(dict(status=out['status'], cases=out['high_level_cases'], diagnostic=str(target))))


if __name__ == '__main__':
    main()
