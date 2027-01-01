#!/usr/bin/env python3
"""Check the actual blocking-noise concentration and fiber-center reduction.

Universal statements are analytic, not Lean. Full-lattice configurations below
are algebra probes, not samples of an evolved Yang--Mills history. Independent
sphere quadrature checks conditional formulas, including singular fiber matrices.
"""
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import ive

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_localized_fiber import sphere_minimum, sphere_rule
from probe_yang_mills_quantitative_fiber import fit

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])


def unit(rng, shape):
    x = rng.normal(size=shape+(4,))
    return x/np.linalg.norm(x, axis=-1)[..., None]


def full_lattice_checks():
    rng = np.random.default_rng(2026111374)
    f, axis = 4, 1
    grid = np.indices((f,)*4)
    singleton = np.all(grid == 0, axis=0).astype(int)
    cube = np.all(grid < 2, axis=0).astype(int)
    parity = 1-2*(grid.sum(axis=0) % 2)
    profiles = dict(singleton=singleton,cube=cube,signed_cube=cube*parity,
                    full=np.ones_like(cube),signed_full=parity)
    predictions = dict(flat=np.broadcast_to(ONE,(f,)*4+(4,4)).copy(),
                       rough=unit(rng,(f,)*4+(4,)))
    gauge = unit(rng,(f,)*4)
    pure = np.empty_like(predictions['flat'])
    for i in range(4):
        pure[..., i, :] = qmul(gauge,qinv(np.roll(gauge,-1,axis=i)))
    predictions['pure_gauge'] = pure
    rows = []
    for name, predicted in predictions.items():
        for amplitude in [0., .05, .5, 2.]:
            noise = qexp(amplitude*rng.normal(size=(f,)*4+(4,3)))
            output = qmul(noise,predicted)
            for profile_name, profile in profiles.items():
                active = profile != 0
                n = int(active.sum())
                current = output[0,0,0,0,axis]
                def powers(q):
                    return np.where((profile>0)[...,None],q,
                                    np.where((profile<0)[...,None],qinv(q),ONE))
                residual = output.copy()
                residual[...,axis,:] = qmul(output[...,axis,:],qinv(powers(current)))
                assert np.linalg.norm(residual[0,0,0,0,axis]-ONE) < 1e-13
                positive = qmul(qinv(residual[...,axis,:]),predicted[...,axis,:])
                negative = qmul(qinv(predicted[...,axis,:]),residual[...,axis,:])
                coefficients = np.where((profile>0)[...,None],positive,negative)[active]
                alpha = 16.
                b = alpha*coefficients.sum(axis=0)
                rho = float(np.linalg.norm(b))
                noise_real_sum = float(noise[...,axis,0][active].sum())
                identity_error = abs(float(b@current)-alpha*noise_real_sum)
                assert identity_error < 2e-10
                assert rho+2e-10 >= alpha*noise_real_sum
                masks, n1, n2 = {}, 0, 0
                for i,j in itertools.combinations(range(4),2):
                    if axis in (i,j):
                        transverse = j if i == axis else i
                        multiplicity = active.astype(int)+np.roll(active,-1,axis=transverse).astype(int)
                        masks[i,j] = multiplicity > 0
                        n1 += int(np.sum(multiplicity == 1))
                        n2 += int(np.sum(multiplicity == 2))
                nf = n1+n2
                assert nf <= 6*n
                def varied(q):
                    result = residual.copy()
                    result[...,axis,:] = qmul(residual[...,axis,:],powers(q))
                    return result
                def energy(q):
                    v = varied(q)
                    total = 0.
                    for (i,j),mask in masks.items():
                        p = qmul(qmul(qmul(v[...,i,:],np.roll(v[...,j,:],-1,axis=i)),
                                      qinv(np.roll(v[...,i,:],-1,axis=j))),qinv(v[...,j,:]))
                        total += float(np.sum(1-p[...,0][mask]))
                    return total
                a, ell = fit(energy)
                z, h, minimum, hard = sphere_minimum(a,ell)
                center = b/rho if rho else ONE
                ar = float(ive(2,rho)/ive(1,rho)) if rho else 0.
                c = ar/rho if rho else .25
                d = 1-4*c
                center_excess = energy(center)-minimum
                exact_mean = float(c*np.trace(h)+d*(center@h@center)-2*ar*(z@h@center)+z@h@z)
                upper = ar*center_excess+8*nf*c
                assert exact_mean >= -2e-9 and exact_mean <= upper+2e-9
                assert np.trace(h)+4*z@h@z <= 8*nf+1e-8
                fit_error, penalty_error, excess_error = 0., 0., 0.
                for q in unit(rng,(5,)):
                    v = varied(q)
                    noise_active = qmul(v[...,axis,:],qinv(predicted[...,axis,:]))[active]
                    penalty = alpha*float(np.sum(1-noise_active[:,0]))
                    penalty_error = max(penalty_error,abs(penalty-(alpha*n-b@q)))
                    fit_error = max(fit_error,abs(energy(q)-(q@a@q-ell@q)))
                    excess_error = max(excess_error,abs(energy(q)-minimum-(q-z)@h@(q-z)))
                assert max(fit_error,penalty_error,excess_error) < 2e-8
                rows.append(dict(prediction=name,noise_amplitude=amplitude,profile=profile_name,
                                 active_links=n,touched_faces=nf,one_active_faces=n1,
                                 concentration=rho,concentration_threshold=alpha*n/2,
                                 hard_case=bool(hard),shifted_rank=int(np.sum(np.linalg.eigvalsh(h)>1e-8)),
                                 resultant_identity_error=identity_error,penalty_fit_error=penalty_error,
                                 action_fit_error=fit_error,excess_identity_error=excess_error,
                                 exact_conditional_mean=exact_mean,weighted_center_excess=ar*center_excess,
                                 conditional_mean_bound=upper))
    return rows


def scalar_budget_checks():
    assert 16 >= 12*math.log(2)
    assert Fraction(2048,503) < 5  # 4 exp(9/512) <= 4/(1-9/512).
    assert Fraction(8,3)**2 > 6  # e^2>6, so 16/e^2<8/3.
    rows = []
    for alpha,n in itertools.product([16.,24.,64.,256.,10000.],[1,2,16,81,256,4096]):
        x = alpha*n
        chernoff = n*(1.5*math.log(2)-alpha/4)
        tail = -x/8
        assert chernoff <= tail
        assert x*math.exp(-x/8) <= 16/math.exp(2)+1e-14
        c_bound = 2/x+.25*math.exp(-x/8)
        # Worst permitted incidence Nf=6n.
        mean_noise_bound = 8*(6*n)*c_bound
        assert mean_noise_bound < 128/alpha
        t = alpha/384
        relative_covariance = 2*t*(2/x)*(8*6*n)
        bias = 18*t*(6*n)/(alpha*alpha*n*n)
        assert relative_covariance <= .5+1e-14 and bias <= 9/512+1e-14
        assert 4*math.exp(bias) < 5
        bad_mgf_log = 2*t*(6*n)+tail
        assert abs(bad_mgf_log+3*x/32) < 1e-8
        rows.append(dict(alpha=alpha,active_links=n,chernoff_log=chernoff,
                         simplified_tail_log=tail,conditional_c_bound=c_bound,
                         noise_mean_bound=mean_noise_bound,noise_mean_ceiling=128/alpha,
                         mgf_good_prefactor=4*math.exp(bias),bad_mgf_log=bad_mgf_log))
    return rows


def component_mgf_checks():
    rng = np.random.default_rng(2026111375)
    rules = {order:sphere_rule(order) for order in [40,56]}
    rows = []
    for rho,rank in itertools.product([8.,16.,32.,64.],range(5)):
        frame, _ = np.linalg.qr(rng.normal(size=(4,4)))
        center = frame[:,0]
        z = unit(rng,())
        rotation, _ = np.linalg.qr(rng.normal(size=(4,4)))
        spectrum = np.zeros(4)
        spectrum[:rank] = np.linspace(.3,3.,rank) if rank else []
        h = (rotation*spectrum)@rotation.T
        ar = float(ive(2,rho)/ive(1,rho)); c = ar/rho
        alpha, n, nf, t = 16., 1, 6, 16/384
        assert rho >= alpha*n/2 and 4*np.linalg.norm(h,ord=2) <= 2*nf+1e-12
        center_cost = ar*float((center-z)@h@(center-z))
        dmat = np.eye(4)-2*t*c*h
        bias = ar*center-z
        determinant_bound = float(np.linalg.det(dmat)**(-.5)*
                                  np.exp(t*bias@h@np.linalg.solve(dmat,bias)))
        simplified = 5*math.exp(4*t*center_cost)
        values = []
        for order,(u,w) in rules.items():
            q = u@frame.T
            mass = w*np.exp(rho*(u[:,0]-1)); mass /= mass.sum()
            diff = q-z
            excess = np.einsum('ni,ij,nj->n',diff,h,diff)
            values.append(float(mass@np.exp(t*excess)))
        assert abs(values[1]-values[0]) < 2e-9
        assert values[1] <= determinant_bound+2e-9 and determinant_bound <= simplified+1e-12
        rows.append(dict(rho=rho,rank=rank,conditional_mgf=values[1],
                         quadrature_difference=abs(values[1]-values[0]),
                         determinant_bound=determinant_bound,center_source_bound=simplified))
    return rows


def flat_hoeffding_checks():
    """Coefficient cancellation, not Monte Carlo estimation of variances."""
    rng = np.random.default_rng(2026111376)
    rows = []
    for mean in [.5,.9,.99]:
        noise = unit(rng,(4,))
        centered = noise-mean*ONE
        for left,right in [(1,0),(0,1),(1,1)]:
            coefficient_sum = np.zeros((4,4))
            linear_sum = np.zeros(4)
            max_first_order = 0.
            max_coefficient_excess = 0.
            for mask in range(16):
                subset = [i for i in range(4) if mask & (1<<i)]
                factors = np.array([centered[i] if i in subset else mean*ONE for i in range(4)])
                def term(q):
                    u0 = qmul(factors[0],q) if left else factors[0]
                    u2 = qmul(factors[2],q) if right else factors[2]
                    holonomy = qmul(qmul(qmul(u0,factors[1]),qinv(u2)),qinv(factors[3]))
                    return -float(holonomy[0])
                a, ell = fit(term)
                coefficient_sum += a; linear_sum += ell
                trace_free = a-np.trace(a)*np.eye(4)/4
                bound = float(np.prod(np.linalg.norm(factors,axis=1)))
                if left != right:
                    assert np.linalg.norm(a) < 2e-13
                    excess = np.linalg.norm(ell)-bound
                else:
                    assert np.linalg.norm(ell) < 2e-13
                    excess = np.linalg.norm(trace_free,ord='fro')-2*bound
                    if len(subset) <= 1:
                        max_first_order = max(max_first_order,float(np.linalg.norm(trace_free)))
                        assert np.linalg.norm(trace_free) < 2e-13
                max_coefficient_excess = max(max_coefficient_excess,float(excess))
                assert excess < 2e-13
            direct_error = 0.
            for q in unit(rng,(8,)):
                u0 = qmul(noise[0],q) if left else noise[0]
                u2 = qmul(noise[2],q) if right else noise[2]
                holonomy = qmul(qmul(qmul(u0,noise[1]),qinv(u2)),qinv(noise[3]))
                direct_error = max(direct_error,abs(-holonomy[0]-(q@coefficient_sum@q-linear_sum@q)))
            assert direct_error < 2e-12
            rows.append(dict(mean_parameter=mean,active_occurrences=left+right,
                             first_order_interior_error=max_first_order,
                             coefficient_norm_bound_error=max_coefficient_excess,
                             full_expansion_error=direct_error))
    # On periods at least four, distinct elementary faces share at most one edge.
    geometries = []
    for period in [4,5]:
        incidence = {}
        edge_pair_owner = {}
        for x in itertools.product(range(period),repeat=4):
            for i,j in itertools.combinations(range(4),2):
                xi=list(x); xi[i]=(xi[i]+1)%period
                xj=list(x); xj[j]=(xj[j]+1)%period
                edges=[(x,i),(tuple(xi),j),(tuple(xj),i),(x,j)]
                assert len(set(edges)) == 4
                face=(x,i,j)
                for edge in edges:
                    incidence[edge]=incidence.get(edge,0)+1
                for pair in itertools.combinations(sorted(edges),2):
                    assert pair not in edge_pair_owner
                    edge_pair_owner[pair]=face
        assert max(incidence.values()) == 6
        geometries.append(dict(period=period,maximum_edge_incidence=6,
                               unique_face_edge_pairs=len(edge_pair_owner)))
    budgets = []
    assert 2*32**4 < 3*29**4
    assert 6+4*Fraction(3,16)+Fraction(3,16)**2 < 7
    for alpha,r in itertools.product([16.,32.,128.,1024.],[1,2,3,8,32,128]):
        ar=float(ive(2,alpha)/ive(1,alpha)); v=1-ar*ar; a=ar**4
        b=6*ar**4*v*v+4*ar*ar*v**3+v**4
        n1,n2=6*r**3,3*(r-1)*r**3
        linear_variance=24*n1*ar**6*v+n1*b
        quadratic_variance=4*n2*b
        exact_budget=(8*quadratic_variance+2*linear_variance)/(2*a*n1)
        simplified=72/alpha+756*r/(alpha*alpha)
        assert exact_budget <= simplified
        budgets.append(dict(alpha=alpha,cube_side=r,hoeffding_mean_budget=exact_budget,
                            simplified_mean_budget=simplified,
                            center_mean_budget=simplified+512/alpha))
    return dict(coefficient_expansions=rows,incidence_geometries=geometries,variance_budgets=budgets)


def general_prediction_coefficients():
    rng = np.random.default_rng(2026111377)
    rows = []
    for mean,left,right in itertools.product([.5,.9,.99],[0,1],[0,1]):
        if not (left or right):
            continue
        predicted,noise=unit(rng,(4,)),unit(rng,(4,))
        centered=noise-mean*ONE
        def holonomy(factors,q):
            u0=qmul(factors[0],q) if left else factors[0]
            u2=qmul(factors[2],q) if right else factors[2]
            return qmul(qmul(qmul(u0,factors[1]),qinv(u2)),qinv(factors[3]))
        matrix_sum,linear_sum=np.zeros((4,4)),np.zeros(4)
        first_order_quadratic=[]
        for mask in range(16):
            subset=[i for i in range(4) if mask & (1<<i)]
            factors=np.array([centered[i] if i in subset else mean*ONE for i in range(4)])
            bound=float(np.prod(np.linalg.norm(factors,axis=1)))
            factors=qmul(factors,predicted)
            a,ell=fit(lambda q:-float(holonomy(factors,q)[0]))
            matrix_sum+=a; linear_sum+=ell
            trace_free=a-np.trace(a)*np.eye(4)/4
            if left != right:
                assert np.linalg.norm(a)<2e-13 and np.linalg.norm(ell)<=bound+2e-13
            else:
                assert np.linalg.norm(ell)<2e-13
                assert np.linalg.norm(trace_free,ord='fro')<=2*bound+2e-13
                if len(subset)==1:
                    first_order_quadratic.append(float(np.linalg.norm(trace_free)))
        error=0.
        for q in unit(rng,(8,)):
            direct=-float(holonomy(qmul(noise,predicted),q)[0])
            error=max(error,abs(direct-(q@matrix_sum@q-linear_sum@q)))
            expected=1-float(holonomy(mean*predicted,q)[0])
            baseline=1-float(holonomy(predicted,q)[0])
            assert abs(expected-(mean**4*baseline+1-mean**4))<2e-13
        assert error<2e-12
        rows.append(dict(mean_parameter=mean,active_occurrences=left+right,
                         expansion_error=error,
                         first_order_quadratic_norms=first_order_quadratic))
    budgets=[]
    for alpha,r in itertools.product([16.,32.,128.,1024.],[1,2,3,8,32,128]):
        ar=float(ive(2,alpha)/ive(1,alpha)); v=1-ar*ar; a=ar**4
        b=6*ar**4*v*v+4*ar*ar*v**3+v**4
        n1,n2=6*r**3,3*(r-1)*r**3
        lam=7*n1/16
        linear_variance=n1*(24*ar**6*v+b)
        quadratic_variance=4*n2*(24*ar**6*v+b)
        exact=(8*quadratic_variance+2*linear_variance)/(4*a*lam)
        simplified=131*(1+16*n2/n1)/alpha
        assert exact<=simplified and simplified<=1048*r/alpha
        budgets.append(dict(alpha=alpha,cube_side=r,variance_error_budget=exact,
                            simplified_error_budget=simplified))
    return dict(coefficient_expansions=rows,near_flat_variance_budgets=budgets)


def main():
    result = dict(status='posterior_concentration_and_center_reduction_checks_passed',
                  full_lattice_fibers=full_lattice_checks(),scalar_budgets=scalar_budget_checks(),
                  component_mgf=component_mgf_checks(),
                  flat_prediction_hoeffding=flat_hoeffding_checks(),
                  general_prediction_hoeffding=general_prediction_coefficients(),
                  actual_kernel_concentration_budget_analytic=True,
                  all_fiber_center_reduction_analytic=True,
                  good_wilson_fiber_event_required_for_new_reduction=False,
                  actual_posterior_center_cost_bounded=False,
                  identity_prediction_localized_center_mean_bound_analytic=True,
                  near_flat_prediction_mean_transfer_analytic=True,
                  actual_evolved_uniform_moment_proved=False,
                  universal_statements_lean_verified=False,
                  actual_wilson_or_evolved_measure_sampled=False,mass_gap_proved=False)
    paths = ['scripts/probe_yang_mills_posterior_concentration.py',
             'scripts/probe_yang_mills_fiber_measure_transfer.py',
             'data/yang_mills_fiber_measure_transfer_diagnostic.json',
             'scripts/probe_yang_mills_localized_fiber.py',
             'scripts/probe_yang_mills_quantitative_fiber.py',
             'scripts/probe_yang_mills_linearized_blocking.py']
    result['source_sha256'] = {p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}
    upstream = ['YM/RG/Block.lean','YM/RG/History.lean','YM/RG/Patch.lean',
                'YM/Lattice/Scale.lean','YM/Gauge/MatrixGroup.lean','YM/Gauge/Casimir.lean']
    result['upstream_source_sha256'] = {p:hashlib.sha256((PIN/p).read_bytes()).hexdigest() for p in upstream}
    (ROOT/'data/yang_mills_posterior_concentration_diagnostic.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],lattice_fibers=len(result['full_lattice_fibers']),
                         singular_fibers=sum(x['shifted_rank']<4 for x in result['full_lattice_fibers']),
                         scalar_budgets=len(result['scalar_budgets']),
                         conditional_mgfs=len(result['component_mgf']),mass_gap_proved=False)))


if __name__ == '__main__':
    main()
