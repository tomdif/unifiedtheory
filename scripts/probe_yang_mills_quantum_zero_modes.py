#!/usr/bin/env python3
"""Check quantum confinement of the retained constant-mode reference model.

No comparison of its vacuum with the full Wilson vacuum is asserted.
Ritz values below are upper approximations, not certified spectral gaps.
"""
import itertools
import json
import math

import numpy as np
from scipy import integrate, linalg, sparse, special
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_holonomy_chamber import background, real_operators, exact_FP


def occupations(dimension, degree):
    if dimension == 1:
        return [(k,) for k in range(degree+1)]
    result = []
    for k in range(degree+1):
        result.extend((k,)+tail for tail in occupations(dimension-1, degree-k))
    return result


def linear_map(source, target, index, omega, derivative=False):
    lookup = {state:i for i, state in enumerate(target)}
    row = []; col = []; value = []
    coefficient = math.sqrt(omega/2) if derivative else 1/math.sqrt(2*omega)
    for j, state in enumerate(source):
        for change in (-1, 1):
            if state[index]+change < 0:
                continue
            dest = list(state); dest[index] += change; dest = tuple(dest)
            if dest not in lookup:
                continue
            amount = coefficient*math.sqrt(state[index]+(change == 1))
            if derivative and change == 1:
                amount = -amount
            row.append(lookup[dest]); col.append(j); value.append(amount)
    return sparse.csr_matrix((value, (row, col)), shape=(len(target), len(source)))


def radius_block(states, omega):
    """Exact analytic Gaussian moments of r times Hermite polynomials in R3."""
    maximum = max(max(s) for s in states)
    polynomials = [np.array(special.hermite(k).c[::-1], float)/math.sqrt(2**k*math.factorial(k))
                   for k in range(maximum+1)]
    products = {(a,b):np.convolve(polynomials[a], polynomials[b])
                for a in range(maximum+1) for b in range(maximum+1)}
    matrix = np.zeros((len(states), len(states)))
    for i, u in enumerate(states):
        for j, v in enumerate(states[:i+1]):
            if any((a+b) % 2 for a,b in zip(u,v)):
                continue
            coeff = [products[a,b] for a,b in zip(u,v)]
            value = 0.
            for powers in itertools.product(*[range(0,len(c),2) for c in coeff]):
                a = [p//2 for p in powers]; total = sum(a)
                radial_ratio = special.gamma(total+2)/special.gamma(total+1.5)
                ordinary = math.prod(special.gamma(t+.5)/math.sqrt(math.pi) for t in a)
                value += math.prod(c[p] for c,p in zip(coeff,powers))*ordinary*radial_ratio
            matrix[i,j] = matrix[j,i] = value/math.sqrt(omega)
    return matrix


def ritz_check(degree):
    omega = 2.; base = occupations(9,degree)
    middle = occupations(9,degree+1); extended = occupations(9,degree+2)
    x1 = [linear_map(base,middle,j,omega) for j in range(9)]
    x2 = [linear_map(middle,extended,j,omega) for j in range(9)]
    derivatives = [linear_map(base,middle,j,omega,True) for j in range(9)]
    kinetic = sum((d.T@d/2 for d in derivatives), sparse.csr_matrix((len(base),len(base))))
    potential = sparse.csr_matrix(kinetic.shape)
    for mu,nu in itertools.combinations(range(3),2):
        for a,b in itertools.combinations(range(3),2):
            determinant = x2[3*mu+a]@x1[3*nu+b]-x2[3*mu+b]@x1[3*nu+a]
            potential += 2*(determinant.T@determinant)
    H = (kinetic+potential).toarray(); radius = np.zeros_like(H)
    for mu in range(3):
        groups = {}
        for index, state in enumerate(base):
            other = state[:3*mu]+state[3*mu+3:]
            groups.setdefault(other,[]).append(index)
        for indices in groups.values():
            triples = [base[i][3*mu:3*mu+3] for i in indices]
            radius[np.ix_(indices,indices)] += radius_block(triples,omega)
    floor_error = float(linalg.eigvalsh(H-2*radius,subset_by_index=[0,0])[0])
    compact_floor = float(linalg.eigvalsh(H-.5*kinetic.toarray()-radius,subset_by_index=[0,0])[0])
    assert floor_error >= -2e-10 and compact_floor >= -2e-10
    zero = base.index((0,)*9)
    assert abs(H[zero,zero]-27/4) < 2e-13
    eigen, vectors = linalg.eigh(H,subset_by_index=[0,min(5,len(base)-1)])
    state = vectors[:,0]
    # Constant gauge rotations are retained as a singlet condition,
    # rather than divided out using singular coordinates.
    global_rotation_energy = 0.
    for a,b in itertools.combinations(range(3),2):
        generator = sum((x2[3*mu+a]@derivatives[3*mu+b]-x2[3*mu+b]@derivatives[3*mu+a]
                         for mu in range(3)), sparse.csr_matrix((len(extended),len(base))))
        global_rotation_energy += float(np.linalg.norm(generator@state)**2)
    assert global_rotation_energy < 2e-19
    return dict(total_degree_cutoff=degree,dimension=len(base),Ritz_energies=eigen.tolist(),
                lowest_projected_H_minus_2_sum_radius=floor_error,
                lowest_projected_H_minus_half_T_minus_sum_radius=compact_floor,
                Gaussian_trial_energy=float(H[zero,zero]),
                ground_Ritz_global_rotation_energy=global_rotation_energy)


def exact_constant_action_checks():
    rng = np.random.default_rng(2026111622); rows = []
    for n in (2,3,7):
        for trial in range(8):
            y = rng.normal(size=(3,3)); y *= .3/max(1.,np.linalg.norm(y))
            q = qexp(y); b = q[:,1:]
            exact = 0.; quartic_b = 0.; quartic_y = 0.
            for mu,nu in itertools.combinations(range(3),2):
                commutator = qmul(qmul(qmul(q[mu],q[nu]),qinv(q[mu])),qinv(q[nu]))
                exact += n**3*(1-commutator[0])
                quartic_b += 2*n**3*np.linalg.norm(np.cross(b[mu],b[nu]))**2
                quartic_y += 2*n**3*np.linalg.norm(np.cross(y[mu],y[nu]))**2
            error = abs(exact-quartic_b)
            assert error < 4e-12 and quartic_b <= quartic_y+4e-12
            # The commuting directions have no positive classical wall.
            rows.append(dict(side=n,trial=trial,exact_action=exact,
                             exact_quartic_coordinate_error=error,
                             logarithmic_quartic_remainder=abs(exact-quartic_y)))
    return rows


def all_constant_chamber_checks():
    rng = np.random.default_rng(2026111623); rows = []
    for n in (2,3):
        data = background(n,[0.,0.,0.]); D,H,G,Gh,Q = real_operators(data)
        for trial in range(6):
            y = rng.normal(size=(3,3)); y *= (1/(2*math.sqrt(3)*n))/np.max(np.linalg.norm(y,axis=1))
            Y = np.tile(y,(data['N'],1))
            from check_yang_mills_transverse_jacobian import cross
            R = -Gh@D.T@linalg.block_diag(*[cross(z) for z in Y])@H@Gh
            norm = float(np.max(abs(linalg.eigvalsh(Q.T@R@Q))))
            bound = math.sqrt(3)*n*np.max(np.linalg.norm(y,axis=1))/2
            assert norm <= bound+3e-13 and bound <= .25+3e-13
            F = exact_FP(Y,D,H)
            actual = float(linalg.eigvalsh(Q.T@Gh@F@Gh@Q)[0])
            lower = 1-bound-np.max(np.linalg.norm(y,axis=1))**2/2
            assert actual >= lower-2e-12
            rows.append(dict(side=n,trial=trial,retained_linear_norm=norm,
                             analytic_bound=bound,exact_relative_FP_minimum=actual,
                             deterministic_lower=float(lower)))
    return rows


def tail_and_scaling_checks():
    rows = []; R0 = 27/8
    for beta in (4096.,1e4,1e5,1e6):
        threshold = beta**(1/3)/(2*math.sqrt(3))
        assert threshold >= R0+1
        log_tail = math.log(9/2)-(4/3)*(threshold-R0)**1.5
        for n in (2,8,64):
            kappa = beta*n**3; scale = kappa**(-1/3)
            radius = 1/(2*math.sqrt(3)*n)
            assert abs(radius/scale-threshold) < 3e-12
            kinetic = 1/(2*kappa*scale**2)
            potential = 2*kappa*scale**4
            assert abs(kinetic/(scale/2)-1)<3e-14 and abs(potential/(2*scale)-1)<3e-14
            harmonic = sum(1/j for j in range(1,n//2+1))
            log_gaussian = float(np.logaddexp(math.log(3*n**3)-beta/(52*harmonic),
                                             math.log(6*math.sqrt(2)*n**3)-3*beta/104))
            log_total = min(0.,float(np.logaddexp(log_tail,log_gaussian)))
            rows.append(dict(beta=beta,side=n,soft_energy_unit=scale,
                dimensionless_tube_radius=threshold,log_soft_tail_bound=log_tail,
                log_joint_reference_failure_bound=log_total,
                joint_bound=math.exp(log_total) if log_total > -700 else None))
    return rows


def charged_vacuum_shift(n, alpha, include_zero):
    p = 2*math.pi*np.indices((n,n,n))/n
    lam0 = 4*np.sum(np.sin(p/2)**2,axis=0)
    shifted = 4*np.sum(np.sin((p+2*np.asarray(alpha)[:,None,None,None]/n)/2)**2,axis=0)
    difference = 2*(np.arcsinh(np.sqrt(shifted)/2)-np.arcsinh(np.sqrt(lam0)/2))
    if not include_zero:
        difference[0,0,0] = 0.
    return 2*float(difference.sum()),lam0,shifted


def hard_vacuum_checks():
    curvature = []; positivity = []
    for n in (2,3,4,8,16,32,64):
        p = 2*math.pi*np.indices((n,n,n))/n
        lam = 4*np.sum(np.sin(p/2)**2,axis=0); mask = lam>0
        first = np.zeros_like(lam); second = np.zeros_like(lam)
        first[mask] = 1/np.sqrt(lam[mask]*(lam[mask]+4))
        second[mask] = -(lam[mask]+2)/(lam[mask]*(lam[mask]+4))**1.5
        value = 16/n**2*float(np.sum(np.cos(p[0])*first+2*np.sin(p[0])**2*second))
        error = None
        if n <= 8:
            def finite(t):
                return (charged_vacuum_shift(n,[t,0.,0.],False)[0]+
                        charged_vacuum_shift(n,[-t,0.,0.],False)[0])/t**2
            extrapolated = (4*finite(.0005)-finite(.001))/3
            error = abs(value-extrapolated); assert error < 1e-5
        if n == 3:
            exact = (16/9)*(16/(7*math.sqrt(21))-4/(5*math.sqrt(15))-200/(117*math.sqrt(13)))
            assert abs(value-exact) < 3e-15 and exact < 0
        curvature.append(dict(side=n,hard_vacuum_Hessian=value,
                              size_times_Hessian=n*value,finite_difference_error=error))
    for n in (2,3,4):
        for alpha in ([.4,0.,0.],[.3,-.5,.2],[math.pi/2]*3):
            value,lam0,shifted = charged_vacuum_shift(n,alpha,True)
            def integrand(t):
                bessel = special.ive(0,2*t) if t < 1e6 else (1+1/(16*t))/math.sqrt(4*math.pi*t)
                if t < 1:
                    trace = np.sum(np.exp(-lam0*t)*(-np.expm1(-(shifted-lam0)*t)))
                else:
                    trace = np.sum(np.exp(-lam0*t))-np.sum(np.exp(-shifted*t))
                return 2*bessel*trace/t
            integral,error_estimate = integrate.quad(integrand,0,np.inf,epsabs=2e-10,epsrel=2e-10,limit=300)
            error = abs(value-integral)
            assert value > 0 and error < 1e-8
            positivity.append(dict(side=n,holonomy=alpha,complete_charged_vacuum_shift=value,
                                   heat_integral=integral,representation_error=error,
                                   quadrature_error_estimate=error_estimate))
    # Explicit Gaussian states down a commuting valley show that a
    # negative quadratic Taylor correction is not a global small perturbation.
    valley = []
    epsilon = .1
    for R in (10.,100.,1000.):
        energy = 11*R/2+.75+6/R+3/R**2
        radius_squared = R**2+1.5+3/R
        valley.append(dict(valley_radius=R,unperturbed_trial_energy=energy,
                           radius_squared_expectation=radius_squared,
                           negative_quadratic_coefficient=epsilon,
                           corrected_trial_energy=energy-epsilon*radius_squared))
    assert valley[-1]['corrected_trial_energy'] < -90000
    return dict(curvature=curvature,positive_full_potential=positivity,negative_quadratic_valley=valley)


def main():
    with threadpool_limits(limits=1):
        ritz = [ritz_check(degree) for degree in (0,2,4)]
        action = exact_constant_action_checks(); chamber = all_constant_chamber_checks()
        scaling = tail_and_scaling_checks()
        hard = hard_vacuum_checks()
    out = dict(status='PASS',Ritz_checks=ritz,constant_Wilson_action_checks=action,
               constant_chamber_checks=chamber,tail_scaling_checks=scaling,hard_vacuum_checks=hard,
               physical_vacuum_comparison_proved=False,physical_mass_gap_proved=False,
               limitations=['Analytical spectral and tail bounds concern the specified constant-mode quantum model.',
                            'Ritz energies are upper approximations; differences are not certified gaps.',
                            'The joint Gaussian/quartic reference vacuum is not identified with the Wilson vacuum.'])
    path = ROOT/'tmp/ym-quantum-zero-modes-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',path=str(path),counts=[len(ritz),len(action),len(chamber),len(scaling),
                                                           len(hard['curvature']),len(hard['positive_full_potential']),
                                                           len(hard['negative_quadratic_valley'])],Ritz=ritz)))


if __name__ == '__main__':
    main()
