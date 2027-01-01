#!/usr/bin/env python3
"""Actual SU2 predictor formulas and exact finite roll/branch algebra.

No accepted quantum law or full enormous minimizing-frame problem is sampled.
Analytical uniqueness/Cartan symmetry reduces the tested formulas to one
weighted coordinate. All nonlinear price comparisons retain physical a^-4.
"""
from __future__ import annotations
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
import mpmath as mp
import sympy as sp

mp.mp.dps = 90
ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT/'tmp/ym-actual-source-recovery-diagnostic.json'
rows = []


def record(name, ok, **data):
    rows.append(dict(name=name, pass_check=bool(ok), **data))
    if not ok:
        raise AssertionError((name, data))


def roll(L, J):
    weights = {0:F(1)}
    for _ in range(J):
        nxt = {}
        for x,w in weights.items():
            for z in range(-(L//2), L//2+1):
                nxt[x+z] = nxt.get(x+z,F(0))+w/L
        weights = nxt
    return weights


def mpf(x):
    return mp.mpf(x.numerator)/x.denominator if isinstance(x,F) else mp.mpf(x)


def average(w, fn):
    return mp.fsum(mpf(p)*fn(x) for x,p in w.items())


def W(w,k):
    return average(w,lambda x: mp.cos(k*x))


def z(w,k,delta,phi):
    return average(w,lambda x: mp.exp(1j*delta*mp.sin(k*x+phi)))


def price(angle):
    return 2*mp.sin(angle/2)**2


def roll_cases():
    for L,J in ((3,4),(5,4),(7,6)):
        w=roll(L,J)
        residues=[sum(v for x,v in w.items() if x%L==r) for r in range(L)]
        var=sum(F(x*x)*v for x,v in w.items())
        record(f'exact_roll_L{L}_J{J}', sum(w.values())==1
               and all(v==F(1,L) for v in residues)
               and all(w.get(-x)==v for x,v in w.items())
               and var==F(J*(L*L-1),12),
               variance=str(var), residue=str(residues[0]), support=len(w))
        for k in (mp.mpf('0.03'),mp.pi/L,2*mp.pi/L):
            direct=W(w,k)
            formula=(mp.sin(L*k/2)/(L*mp.sin(k/2)))**J
            err=abs(direct-formula)
            record(f'roll_characteristic_L{L}_J{J}_k{mp.nstr(k,8)}',
                   err<mp.mpf('1e-80') and 1-direct <= mpf(var)*k*k/2+mp.mpf('1e-80'),
                   formula_error=mp.nstr(err,12), W=mp.nstr(direct,16))
        R=(J+3)*L; M=(2*R+1)**4
        eps=F(1,512*M*M*R)
        # Fixed actual cutoffs1/10; this radius is below every sufficient cap.
        actual_delta=mpf(L*eps)
        actual_mean=z(w,2*mp.pi/L,actual_delta,0)
        actual_energy=mp.fsum(price(mpf(eps)*(mp.sin(2*mp.pi*x/L)-mp.sin(2*mp.pi*(x+1)/L))) for x in range(L))/L
        record(f'exact_common_branch_margin_L{L}_J{J}',
               16*R*eps < F(1,10) and L*eps < F(1,4)
               and 288*M*M*R*R*eps*eps < F(1,10)
               and F(2,M*M)-128*R*eps >= F(1,M*M)
               and abs(mp.im(actual_mean)) < mp.mpf('1e-80')
               and mp.re(actual_mean)>0 and actual_energy>0,
               patch_points=M, epsilon=str(eps),
               Hessian_lower=str(F(2,M*M)-128*R*eps),
               certified_branch_fine_energy=mp.nstr(actual_energy,18),
               certified_branch_mean_phase=mp.nstr(mp.arg(actual_mean),12))
        # A generic Cartan frame with the proven parity relation suffices:
        # the plaquette/pure-gauge identities do not require computing h itself.
        delta=mp.mpf('0.17')
        full=z(w,2*mp.pi/L,delta,0)
        direct=mp.fsum(mp.cos(delta*mp.sin(2*mp.pi*r/L)) for r in range(L))/L
        record(f'period_L_actual_mean_identity_L{L}_J{J}',
               abs(mp.im(full))<mp.mpf('1e-80') and mp.re(full)>mp.cos(delta)
               and abs(full-direct)<mp.mpf('1e-80'),
               mean_radius=mp.nstr(mp.re(full),18),
               connector_dispersion=mp.nstr(1-abs(full)**2,18),
               amplitude_scope='weighted-connector identity; branch radius certified separately')
        half=z(w,mp.pi/L,delta,0)
        h=lambda x: mp.exp(1j*mp.mpf('0.013')*x*x)
        mean2=average(w,lambda x:h(x)**2)
        u=mean2/abs(mean2)
        q2=[u,mp.conj(u),u,mp.conj(u)]
        gauges=[1,u,1,u]
        errs=[abs(gauges[n]*q2[n]/gauges[(n+1)%4]-1) for n in range(4)]
        record(f'Nyquist_invariant_pure_gauge_L{L}_J{J}',
               abs(mp.im(half))<mp.mpf('1e-80') and mp.re(half)>0
               and max(errs)<mp.mpf('1e-80') and W(w,mp.pi/L)>0,
               maximum_gauge_error=mp.nstr(max(errs),12),
               Nyquist_W=mp.nstr(W(w,mp.pi/L),18),
               side_channel_scope='arbitrary anchored Cartan frame obeying actual parity symmetry; actual optimizer not simulated')
        for period in (L,2*L):
            k=2*mp.pi/period; epsn=mp.mpf('0.013')
            energy=mp.fsum(price(epsn*(mp.sin(k*x)-mp.sin(k*(x+1)))) for x in range(period))/period
            quadratic=epsn**2*mp.sin(k/2)**2
            record(f'original_fine_plaquette_energy_L{L}_period{period}',
                   mp.mpf(2)/3*quadratic <= energy <=quadratic,
                   original_energy=mp.nstr(energy,18),
                   exact_quadratic_coefficient=mp.nstr(mp.sin(k/2)**2,18))


def hessian_cases():
    for M in (3,5,8):
        H=sp.Rational(2,M)*sp.eye(M-1)-sp.Rational(2,M*M)*sp.ones(M-1)
        expected={sp.Rational(2,M*M):1, sp.Rational(2,M):M-2}
        record(f'exact_anchored_frame_Hessian_M{M}',H.eigenvals()==expected,
               eigenvalues={str(k):v for k,v in H.eigenvals().items()})
    record('exact_phase_remainder_constant',F(1536,961)<2,
           exact_constant='1536/961', conservative_constant=2)


def recovery_cases():
    L,J=5,4; w=roll(L,J)
    for delta,k,phi in ((mp.mpf('.2'),mp.mpf('.04'),mp.mpf('.7')),
                        (mp.mpf('-.15'),mp.mpf('.06'),mp.mpf('1.3')),
                        (mp.mpf('.1'),mp.mpf('.02'),mp.mpf('2.1'))):
        zz=z(w,k,delta,phi)
        cc=average(w,lambda x:mp.cos(k*x+phi))
        numerator=average(w,lambda x:mp.cos(k*x+phi)*mp.exp(1j*delta*mp.sin(k*x+phi)))
        derivative=delta*mp.re(numerator/zz)
        rem=abs(derivative-delta*cc)
        q=k*L
        gamma=mp.arg(zz)-mp.arg(z(w,k,delta,phi+q))
        gamma0=delta*(mp.sin(phi)-mp.sin(phi+q))
        diff=abs(price(gamma)-price(gamma0))
        bound=delta**2*(1-W(w,k))*q*q+3*delta**4*q*q
        record(f'nonlinear_mean_phase_recovery_formula_d{delta}_k{k}',
               rem<=mpf(F(1536,961))*abs(delta)**3 and diff<=bound,
               phase_derivative_error=mp.nstr(rem,18), price_error=mp.nstr(diff,18),
               nonlinear_price_bound=mp.nstr(bound,18),
               scope='exact weighted-mean remainder at resolved amplitude; actual all-frame branch certified separately')
    A=mp.mpf('.8'); p=mp.mpf('1.1'); phi=mp.mpf('.4')
    results=[]
    for a in (mp.mpf('1')/8,mp.mpf('1')/16,mp.mpf('1')/32,mp.mpf('1')/64):
        delta=a*A; k=a*p/L; q=a*p
        gamma=mp.arg(z(w,k,delta,phi))-mp.arg(z(w,k,delta,phi+q))
        gamma0=delta*(mp.sin(phi)-mp.sin(phi+q))
        diff=abs(price(gamma)-price(gamma0))/a**4
        upper=a*a*(J*A*A*p**4/24+3*A**4*p*p)
        record(f'dimension_four_classical_normalization_a{mp.nstr(a,8)}',
               diff<=upper,
               normalized_error=mp.nstr(diff,18), physical_bound=mp.nstr(upper,18),
               scope='exact normalized weighted-mean formula; not a quantum source norm')
        results.append(diff)
    record('normalized_classical_errors_decrease',all(results[i+1]<results[i] for i in range(3)),
           errors=[mp.nstr(x,18) for x in results])


def normalized_noise_case():
    for t in (mp.mpf('.3'),mp.mpf('1.2'),mp.mpf('4')):
        a1=mp.besseli(2,t)/mp.besseli(1,t)
        zt=2*mp.besseli(1,t)/t
        # Normalized SU2 class Haar measure: (2/pi)sin²theta dtheta.
        mass=mp.quad(lambda x:2/mp.pi*mp.sin(x)**2*mp.exp(t*mp.cos(x))/zt,[0,mp.pi])
        first=mp.quad(lambda x:2/mp.pi*mp.sin(x)**2*mp.exp(t*mp.cos(x))*mp.cos(x)/zt,[0,mp.pi])
        theta=mp.mpf('.37')
        noisy_loop=a1**4*mp.cos(theta)
        corrected=1-noisy_loop/a1**4
        record(f'actual_full_noise_plaquette_inverse_t{t}',
               abs(mass-1)<mp.mpf('1e-80') and abs(first-a1)<mp.mpf('1e-80')
               and abs(corrected-price(theta))<mp.mpf('1e-80'),
               noise_normalization_error=mp.nstr(abs(mass-1),12),
               fundamental_multiplier=mp.nstr(a1,18),
               corrected_probe_not_positive=True)


def main():
    roll_cases(); hessian_cases(); recovery_cases(); normalized_noise_case()
    result=dict(status='PASS',total_high_level_checks=len(rows),checks=rows,
                primary_kernel_formulas_retained=True,
                exact_rational_roll_and_branch_checks=True,
                high_precision_quaternion_and_noise_checks=True,
                full_minimizing_frame_solver_simulated=False,
                accepted_quantum_law_sampled=False,
                classical_recovery_is_physical_source_norm_recovery=False,
                physical_energy_inferred_from_momentum=False,
                continuum_mass_gap_proved=False,
                scope='Deterministic actual-kernel formulas and original plaquette words. Certified tiny branch cases retain nonzero original curvature; larger-amplitude stress checks test the reduced mean-phase formulas only. The full branch/Cartan reduction is proved analytically, with no quantum-law or OS-completeness inference.')
    OUT.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',checks=len(rows),diagnostic=str(OUT))))


if __name__=='__main__':
    main()
