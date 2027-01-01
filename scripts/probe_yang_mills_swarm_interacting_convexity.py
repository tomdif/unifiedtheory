#!/usr/bin/env python3
"""Original Wilson nonconvexity inside the augmented positive hard chart.

This tests classical action/weight convexity, not the unknown Yang--Mills
ground-state density. Includes an analytic small-radius convexity regime.
"""
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_flat_quotient_geometry import constant_symbols, hard_project
from probe_yang_mills_swarm_nonflat_measure import model, augmented, haar_log


def fields(n, a):
    z = np.indices((n, n, n))[2]
    staggered = (-1.)**z
    low = np.cos(2*math.pi*z/n)
    A = np.zeros((n, n, n, 3, 3)); V = np.zeros_like(A)
    A[..., 0, 0] = a*staggered; A[..., 1, 1] = a*staggered
    V[..., 0, 0] = low; V[..., 1, 1] = -low
    return A, V


def action(X):
    U = qexp(X); value = 0.
    for mu, nu in ((0, 1), (0, 2), (1, 2)):
        word = qmul(qmul(qmul(U[..., mu, :], np.roll(U[..., nu, :], -1, axis=mu)),
                        qinv(np.roll(U[..., mu, :], -1, axis=nu))), qinv(U[..., nu, :]))
        delta = word.copy(); delta[..., 0] -= 1
        value += .5*float(np.sum(delta*delta))
    return value


def hessian_action(A, V, step=.01):
    base = action(A)
    def second(h):
        return (action(A+h*V)+action(A-h*V)-2*base)/h**2
    coarse = second(step); fine = second(step/2)
    return (4*fine-coarse)/3


def divergence(X):
    return sum(X[..., mu, :]-np.roll(X[..., mu, :], 1, axis=mu) for mu in range(3))


def quadratic_energy(V):
    total = 0.
    for mu, nu in ((0, 1), (0, 2), (1, 2)):
        curl = (np.roll(V[..., nu, :], -1, axis=mu)-V[..., nu, :]
                -np.roll(V[..., mu, :], -1, axis=nu)+V[..., mu, :])
        total += float(np.sum(curl*curl))
    return total


def action_counterexamples():
    rows = []
    for n, a in ((4, .25), (12, .25), (16, .25), (32, .125), (64, .0625)):
        A, V = fields(n, a); norm = float(np.sum(V*V))
        lam = 4*math.sin(math.pi/n)**2
        expected = math.cos(2*a)*lam-4*math.sin(a)**2
        finite = hessian_action(A, V)/norm
        error = abs(finite-expected)
        assert error < 3e-8
        assert np.max(abs(divergence(A))) < 2e-13
        assert np.max(abs(divergence(V))) < 2e-13
        assert np.max(abs(np.mean(A, axis=(0, 1, 2)))) < 2e-13
        assert np.max(abs(np.mean(V, axis=(0, 1, 2)))) < 2e-13
        U = qexp(A); pure = np.concatenate((np.zeros(V.shape[:-1]+(1,)), V), axis=-1)
        rotated = qmul(qmul(U, pure), qinv(U))[..., 1:]
        physical_divergence = sum(rotated[..., mu, :]-np.roll(V[..., mu, :], 1, axis=mu)
                                  for mu in range(3))
        horizontal = float(np.max(abs(physical_divergence)))
        geodesic_error = float(np.max(abs(qexp(A+.013*V)-qmul(U, qexp(.013*V)))))
        assert max(horizontal, geodesic_error) < 3e-13
        lower = 1-a*a/2-math.sqrt(2)*a
        assert lower > 3/8 and -math.sqrt(2)*a > -.5
        if n >= 4/a:
            assert expected <= -a*a
        rows.append(dict(side=n, amplitude=a, exact_physical_Hessian_quotient=expected,
            original_quaternion_Hessian_quotient=finite, finite_difference_error=error,
            central_quadratic_quotient=lam,
            exact_nonlinear_remainder_quotient=expected-lam,
            certified_augmented_metric_floor=lower,
            exact_augmented_linear_minimum=-math.sqrt(2)*a,
            physical_horizontal_error=horizontal, exact_geodesic_identity_error=geodesic_error,
            negative_curvature_proved=(n >= 4/a)))
    return rows


def radial_derivatives(a):
    csc2 = 1/math.sin(a)**2
    b1 = 1/math.tan(a)-a*csc2
    b2 = 2*csc2*(a/math.tan(a)-1)
    h2 = 2*(1/a**2-csc2)
    return b1, b2, h2


def dense_chamber_checks():
    rows = []
    for n in (2, 4, 6):
        data = model(n, [0., 0., 0.])
        for a in (.125, .25):
            A, V = fields(n, a); flatA = A.reshape(n**3, 3, 3); flatV = V.reshape(n**3, 3, 3)
            out = augmented(data, flatA); R, M = out['R'], out['M']
            rmin = float(linalg.eigvalsh(R)[0]); mmin = float(linalg.eigvalsh(M)[0])
            expected = -math.sqrt(2)*a
            assert abs(rmin-expected) < 3e-11
            assert mmin >= 1-a*a/2-math.sqrt(2)*a-2e-12
            norm = float(np.sum(V*V)); b1, b2, h2 = radial_derivatives(a)
            first = []; second = []
            for x, v in zip(flatA.reshape(-1, 3), flatV.reshape(-1, 3)):
                if np.linalg.norm(x) == 0:
                    first.append(np.zeros((3, 3))); second.append(np.zeros((3, 3))); continue
                axis = x/np.linalg.norm(x)
                rate = float(axis@v)
                perp = np.eye(3)-np.outer(axis, axis)
                first.append(b1*rate*perp); second.append(b2*rate*rate*perp)
            dM = data['V'].T@linalg.block_diag(*first)@data['V']+augmented(data, flatV)['R']
            ddM = data['V'].T@linalg.block_diag(*second)@data['V']
            inverse_first = linalg.solve(M, dM, assume_a='pos')
            log_second = h2*norm+float(np.trace(linalg.solve(M, ddM, assume_a='pos'))-
                                      np.trace(inverse_first@inverse_first))
            geometric = -log_second/norm
            assert geometric <= 300
            def logj(t):
                field = flatA+t*flatV
                mat = augmented(data, field)['M']
                assert linalg.eigvalsh(mat)[0] > 3/8
                return haar_log(field)+np.linalg.slogdet(mat)[1]
            base = logj(0)
            def finite(h):
                return -(logj(h)+logj(-h)-2*base)/(h*h*norm)
            observed = (4*finite(.002)-finite(.004))/3
            error = abs(observed-geometric)
            assert error < 2e-6
            rows.append(dict(side=n, amplitude=a, actual_augmented_linear_minimum=rmin,
                exact_formula_linear_minimum=expected, actual_augmented_metric_minimum=mmin,
                geometric_negative_log_Hessian_quotient=geometric,
                direct_density_Hessian_quotient=observed, density_derivative_error=error,
                uniform_geometric_Hessian_ceiling=300))
    return rows


def moving_soft_normal_checks():
    rows=[]
    for n in (2, 4):
        A, V = fields(n, .25); A=A.reshape(n**3, 3, 3); V=V.reshape(n**3, 3, 3)
        U=qexp(A); dt=2e-6; maximum=0.
        for j in range(9):
            tangent=np.eye(9)[j].reshape(3,3)
            def moved(t):
                data=constant_symbols(n,t*tangent)
                field=hard_project(data,A)
                return qmul(qexp(t*tangent)[None],qexp(field))
            derivative=(moved(dt)-moved(-dt))/(2*dt)
            right=qmul(qinv(U),derivative)[...,1:]
            inner=float(np.sum(V*right))/math.sqrt(float(np.sum(V*V)))
            maximum=max(maximum,abs(inner))
        assert maximum<2e-9
        rows.append(dict(side=n, physical_hard_vs_moving_soft_inner_product_error=maximum))
    return rows


def Fourier_chamber_checks():
    rows=[]
    for n in (2,4,8,16,32,64):
        p=2*math.pi*np.indices((n,n,n))/n
        u=4*(np.sin(p[0]/2)**2+np.sin(p[1]/2)**2)
        z=4*np.sin(p[2]/2)**2
        left=u+z;right=u+4-z
        numerator=2*np.sqrt(np.sin(p[0])**2+np.sin(p[1])**2)
        ratio=np.zeros_like(u)
        keep=(left>1e-12)&(right>1e-12)
        ratio[keep]=numerator[keep]/np.sqrt(left[keep]*right[keep])
        maximum=float(ratio.max())
        assert maximum<=1+2e-12
        rows.append(dict(side=n,gauge_block_norm_per_amplitude=maximum,
            soft_cross_block_norm_per_amplitude=math.sqrt(2),
            exact_full_linear_norm_per_amplitude=math.sqrt(2)))
    return rows


def cubic_hessian(A,V):
    total=0.
    for mu,nu in ((0,1),(0,2),(1,2)):
        aa=[A[...,mu,:],np.roll(A[...,nu,:],-1,axis=mu),
            -np.roll(A[...,mu,:],-1,axis=nu),-A[...,nu,:]]
        vv=[V[...,mu,:],np.roll(V[...,nu,:],-1,axis=mu),
            -np.roll(V[...,mu,:],-1,axis=nu),-V[...,nu,:]]
        B=sum(np.cross(vv[r],vv[s]) for r in range(4) for s in range(r+1,4))
        cross=sum(np.cross(aa[r],vv[s])+np.cross(vv[r],aa[s])
                  for r in range(4) for s in range(r+1,4))
        total+=2*float(np.sum(sum(aa)*B)+np.sum(sum(vv)*cross))
    return total


def small_radius_checks():
    rows=[];rng=np.random.default_rng(2026111660)
    for n in (2,3,4):
        data=constant_symbols(n,np.zeros((3,3)))
        lam=4*math.sin(math.pi/n)**2
        for trial in range(3):
            A=hard_project(data,rng.normal(size=(n**3,3,3))).reshape(n,n,n,3,3)
            A*=math.sqrt(lam)/(256*np.max(np.linalg.norm(A,axis=-1)))
            V=hard_project(data,rng.normal(size=(n**3,3,3))).reshape(A.shape)
            V/=np.linalg.norm(V)
            a=float(np.max(np.linalg.norm(A,axis=-1)))
            E=quadratic_energy(V);third=cubic_hessian(A,V)
            exact=hessian_action(A,V)
            remainder=abs(exact-E-third)
            assert abs(third)<=72*a*math.sqrt(E)+2e-10
            assert remainder<=128*a*a+2e-8
            floor=(1-72*a/math.sqrt(lam)-128*a*a/lam)*E
            assert floor>=.5*E and exact>=floor-2e-8
            # Differentiate the original action Hessian with respect to A.
            def odd(s):
                return (hessian_action(s*A,V)-hessian_action(-s*A,V))/(2*s)
            finite_third=(4*odd(.01)-odd(.02))/3
            third_error=abs(finite_third-third)
            assert third_error<3e-8
            rows.append(dict(side=n,trial=trial,max_link=a,central_quadratic_energy=E,
                original_Wilson_Hessian=exact,uniform_relative_floor=floor,
                exact_cubic_Hessian=third,original_action_cubic_error=third_error,
                fourth_order_remainder=remainder,certified_remainder_ceiling=128*a*a))
    return rows


def scaling_checks():
    rows=[]
    for beta in (256.,4096.,65536.):
        a=1/math.sqrt(beta);n=2*math.ceil(2/a)
        lam=4*math.sin(math.pi/n)**2
        quotient=math.cos(2*a)*lam-4*math.sin(a)**2
        assert quotient<=-a*a
        rows.append(dict(beta=beta,amplitude=a,even_side=n,
            beta_times_negative_action_Hessian=beta*quotient,
            exact_Gaussian_coherent_mode_log_density_ratio=-4*math.sqrt(2)*beta*n**3*a*a,
            small_convex_tube_radius=1/(64*n),
            Gaussian_tube_probability_upper_from_one_coordinate=min(1.,math.sqrt(48*beta/math.pi)/(64*n)),
            small_tube_union_bound=min(1.,6*math.sqrt(2)*n**3*math.exp(-3*beta/(26624*n*n)))))
    return rows


def main():
    with threadpool_limits(limits=1):
        counter=action_counterexamples();chamber=dense_chamber_checks()
        normal=moving_soft_normal_checks();fourier=Fourier_chamber_checks()
        small=small_radius_checks();scaling=scaling_checks()
    out=dict(status='PASS',original_action_counterexamples=counter,
        dense_augmented_chamber_and_density_checks=chamber,moving_soft_normal_checks=normal,
        Fourier_chamber_checks=fourier,small_radius_convexity_checks=small,scaling_checks=scaling,
        uniform_classical_convexity_on_audited_chamber=False,
        nonlinear_action_remainder_log_concave=False,
        geometric_classical_weight_log_concave_for_all_beta=False,
        actual_Wilson_ground_state_log_concavity_disproved=False,
        physical_mass_gap_disproved=False,physical_mass_gap_proved=False)
    path=ROOT/'tmp/ym-swarm-interacting-convexity-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',path=str(path),
        counts=[len(counter),len(chamber),len(normal),len(fourier),len(small),len(scaling)])))


if __name__=='__main__':
    main()
