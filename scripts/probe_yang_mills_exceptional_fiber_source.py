#!/usr/bin/env python3
"""Audit an energy-weighted exceptional term and a uniform bare Wilson source.

The universal estimates are analytic, not Lean. These checks cover exact
one-link tilt formulas, shared-edge loads, scalar tail inequalities and onset
budgets. They do not sample a Yang--Mills law or establish actual RG closure.
"""
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import logsumexp

from probe_yang_mills_blocking_energy import log_z
from probe_yang_mills_covariant_fiber_source import geometry

ROOT=Path(__file__).resolve().parents[1]
PIN=ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
SOURCE=Fraction(1,2**39)


def tilt_checks():
    rows=[]
    grid=np.indices((4,)*4)
    profiles=dict(singleton=np.all(grid==0,axis=0),cube=np.all(grid<2,axis=0),
                  slab=grid[0]<2,full=np.ones((4,)*4,dtype=bool))
    for name,profile in profiles.items():
        _,incidence,_,n1,n2,_=geometry(profile)
        nf=n1+n2
        loads=np.bincount(incidence.ravel())
        assert loads.sum()==4*nf and loads.max()<=6
        for alpha,s in itertools.product([.01,1.,16.,256.,1e6],[float(SOURCE),1e-5,.001,1/96]):
            log_ratio=float(sum(log_z(alpha*(1-8*s*int(load)))-log_z(alpha) for load in loads))
            log_power=float(-1.5*np.log1p(-8*s*loads).sum())
            log_budget=96*s*nf
            assert log_ratio<=log_power+2e-10
            assert log_power<=log_budget+2e-12
            rows.append(dict(profile=name,touched_faces=nf,noise_alpha=alpha,
                             source_over_alpha=s,maximum_edge_load=int(loads.max()),
                             log_exact_noise_ratio=log_ratio,log_power_bound=log_power,
                             log_budget=log_budget))
    return rows


def restricted_tilt_checks():
    rng=np.random.default_rng(2026111380)
    rows=[]
    for case in range(48):
        log_weights=rng.uniform(-8,0,size=31)
        log_weights-=logsumexp(log_weights)
        energy=rng.uniform(0,12,size=31)
        threshold=float(rng.uniform(1,10))
        lam=float(rng.uniform(.01,.2)); source=lam+float(rng.uniform(.01,.4))
        bad=energy>threshold
        assert np.any(bad)
        direct=float(logsumexp(log_weights[bad]+lam*energy[bad]))
        moment=float(logsumexp(log_weights+source*energy))
        upper=moment-(source-lam)*threshold
        assert direct<=upper+1e-13
        rows.append(dict(case=case,restricted_log_moment=direct,tilted_tail_log_bound=upper,
                         threshold=threshold,output_source=lam,energy_source=source))
    return rows


def wilson_budget_checks():
    assert Fraction(128,63)**9<25**2
    assert 96*SOURCE<1
    assert 183/(1-384*SOURCE)+1<185
    # Uniform arithmetic behind the all-r argument, separate from samples.
    # Nf <= 6 r^4, delta >= r^2/192, beta0 = 2^23 r^2.
    bare_coefficient=Fraction(2**23,192*128)-6*41
    benchmark_coefficient=Fraction(2**23,192*128)-6*42
    assert bare_coefficient==Fraction(286,3)
    assert benchmark_coefficient==Fraction(268,3)
    assert min(bare_coefficient,benchmark_coefficient)>Fraction(23,2)
    assert Fraction(2**23,192)>64  # negativity of the beta derivative
    # f(r)=(23/2)log 2+log r-c r^4 has f(1)<0 and f'(r)<0
    # for r>=1, since log 2<1 and 4c>1.
    assert 4*min(bare_coefficient,benchmark_coefficient)>1
    good=float(Fraction(128,63))**4.5
    rows=[]
    for r in [*range(1,65),1600,10000,1000000]:
        nf=3*(r+1)*r**3
        delta=Fraction(r**3,96*(2*r-1))
        beta=2**23*r*r
        bare_bad=41*nf+.5*math.log(beta)-beta*float(delta)/128
        coarse=(23/2)*math.log(2)+math.log(r)-(286/3)*r**4
        assert bare_bad<=coarse+1e-6 and bare_bad<0
        benchmark_bad=42*nf+.5*math.log(beta)-beta*float(delta)/128
        coarse_benchmark=(23/2)*math.log(2)+math.log(r)-(268/3)*r**4
        assert benchmark_bad<=coarse_benchmark+1e-6 and benchmark_bad<0
        assert beta*float(delta)>64
        rows.append(dict(cube_side=r,beta_onset=beta,touched_faces=nf,threshold=str(delta),
                         bare_good_mgf_bound=good,bare_bad_log_bound=bare_bad,
                         benchmark_bad_log_bound=benchmark_bad))
    return dict(bare_uniform_source='1/64',bare_mgf_ceiling=26,bare_mean_ceiling=14,
                universal_budget_coefficients=dict(bare=str(bare_coefficient),
                                                   convolution=str(benchmark_coefficient)),
                noise_smoothed_output_ceiling=183,noise_smoothed_center_ceiling=185,
                cube_budgets=rows)


def convolution_checks():
    rows=[]
    for kappa,r in itertools.product([1e-9,.01,1.,4.,1e6,1e12],[1,2,16,1600,1000000]):
        nf=3*(r+1)*r**3
        n1=6*r**3
        delta=r**3/(96*(2*r-1))
        beta=max(2**23*r*r,16/kappa,(r+1)/(2*kappa))
        alpha=kappa*beta
        tau=min(kappa*float(SOURCE),1/128)
        lam=tau*beta
        s=lam/alpha
        assert alpha>=16*(1-1e-14) and alpha*n1>=nf*(1-1e-14)
        assert s<=float(SOURCE)*(1+1e-14) and 2*lam<=beta/64*(1+1e-14)
        u=beta/64
        assert u-lam>=beta/128*(1-1e-14)
        improved=(41+96*s)*nf+.5*math.log(beta)-(u-lam)*delta
        old=41*nf+.5*math.log(beta)-u*delta+2*lam*nf
        assert improved<0
        rows.append(dict(kappa=kappa,cube_side=r,beta=beta,alpha=alpha,
                         output_source_over_beta=tau,output_source_over_alpha=s,
                         improved_exception_log_bound=improved,old_exception_log_bound=old,
                         old_bound_exceeds_one=old>0,output_mgf_ceiling=183,center_mgf_ceiling=185))
    assert any(row['old_bound_exceeds_one'] for row in rows)
    return rows


def main():
    result=dict(status='exceptional_fiber_source_checks_passed',noise_tilts=tilt_checks(),
                restricted_energy_tilts=restricted_tilt_checks(),wilson_budgets=wilson_budget_checks(),
                wilson_noise_convolution=convolution_checks(),
                uniform_bare_wilson_fiber_source_analytic=True,
                energy_weighted_exceptional_transfer_analytic=True,
                wilson_prediction_noise_convolution_moment_analytic=True,
                benchmark_identified_with_actual_rg_prediction_law=False,
                actual_predictor_source_moment_bounded=False,
                actual_predictor_energy_moment_bounded=False,
                uniform_scale_iteration_proved=False,universal_statements_lean_verified=False,
                actual_yang_mills_measure_sampled=False,mass_gap_proved=False)
    paths=['scripts/probe_yang_mills_exceptional_fiber_source.py',
           'scripts/probe_yang_mills_blocking_energy.py',
           'external/yang_mills/BlockingEnergyMoment.lean',
           'scripts/probe_yang_mills_covariant_fiber_source.py',
           'data/yang_mills_covariant_fiber_source_diagnostic.json',
           'scripts/probe_yang_mills_quantitative_fiber.py',
           'data/yang_mills_quantitative_fiber_diagnostic.json']
    result['source_sha256']={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}
    upstream=['YM/RG/Block.lean','YM/RG/History.lean','YM/Lattice/Scale.lean',
              'YM/Gauge/MatrixGroup.lean','YM/Cells/Chess.lean']
    result['upstream_source_sha256']={p:hashlib.sha256((PIN/p).read_bytes()).hexdigest() for p in upstream}
    (ROOT/'data/yang_mills_exceptional_fiber_source_diagnostic.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],noise_tilts=len(result['noise_tilts']),
                         restricted_tilts=len(result['restricted_energy_tilts']),
                         cube_budgets=len(result['wilson_budgets']['cube_budgets']),
                         convolution_cases=len(result['wilson_noise_convolution']),mass_gap_proved=False)))


if __name__=='__main__':
    main()
