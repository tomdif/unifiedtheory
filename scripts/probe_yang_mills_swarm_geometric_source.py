#!/usr/bin/env python3
"""A specified reversible Haar-tilted operator and source-resolvent diagnostics.

The single-coordinate flux example and Gaussian counterexample are operator
models, not substitutes for the full Wilson vacuum or its Jacobian source.
"""
import json
import math

import numpy as np
from scipy import integrate, linalg, special
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_swarm_nonflat_measure import model, augmented, haar_log
from probe_yang_mills_flat_quotient_geometry import hard_project


def curvature_cases():
    rows=[];rng=np.random.default_rng(2026111711)
    for n in (2,3):
        for alpha in ([0.,0.,0.],[.3,-.4,.2],[math.pi/2]*3):
            data=model(n,alpha)
            for trial in range(3):
                X=hard_project(data,rng.normal(size=(n**3,3,3)))
                X*=.3/np.max(np.linalg.norm(X,axis=-1))
                direction=hard_project(data,rng.normal(size=X.shape))
                direction/=np.linalg.norm(direction)
                def potential(t):
                    A=X+t*direction;M=augmented(data,A)['M']
                    assert linalg.eigvalsh(M)[0]>0
                    return -haar_log(A)-np.linalg.slogdet(M)[1]
                middle=potential(0.)
                def difference(h):
                    return (potential(h)+potential(-h)-2*middle)/h**2
                coarse=difference(.002);fine=difference(.001)
                second=(4*fine-coarse)/3
                assert second>=2/3-2e-7
                rows.append(dict(side=n,holonomy=alpha,trial=trial,
                    unit_direction_Haar_potential_curvature=float(second),
                    uniform_curvature_floor=2/3,
                    Richardson_change=abs(second-fine)))
    return rows


def mehler_cases():
    rows=[]
    z,weight=np.polynomial.hermite_e.hermegauss(60)
    weight/=math.sqrt(2*math.pi)
    degree=np.arange(6)
    phi=np.array([special.eval_hermitenorm(int(k),z)/math.sqrt(math.factorial(int(k))) for k in degree])
    for beta in (1.,10.,100.):
        for f in (.01,.1,1.):
            omega=math.sinh(f);B=f/(2*beta*omega)
            derivative=np.array([np.zeros_like(z) if k==0 else
                math.sqrt(2*beta*omega)*k*special.eval_hermitenorm(int(k-1),z)/math.sqrt(math.factorial(int(k)))
                for k in degree])
            gram=(phi*weight)@phi.T
            stiffness=B*(derivative*weight)@derivative.T
            error=float(np.max(abs(stiffness-np.diag(f*degree))))
            gram_error=float(np.max(abs(gram-np.eye(6))))
            assert max(error,gram_error)<2e-13
            rows.append(dict(beta=beta,excitation_frequency=f,Gaussian_precision=omega,
                diffusion=B,Gaussian_Hermite_stiffness_error=error,
                Gaussian_Gram_error=gram_error))
    return rows


def score(x):
    if abs(x)<1e-3:
        return -2*x/3-2*x**3/45-4*x**5/945-2*x**7/4725
    return 2*(1/math.tan(x)-1/x)


def one_coordinate_flux_cases():
    rows=[];a=.8
    for beta in (1.,10.,100.):
        for f in (.01,.1,1.):
            omega=math.sinh(f);B=f/(2*beta*omega)
            def unnormalized(x):
                return float(np.sinc(x/math.pi)**2)*math.exp(-beta*omega*x*x)
            Z=2*integrate.quad(unnormalized,0,a,epsabs=1e-13,epsrel=1e-13)[0]
            def rho(x):
                return unnormalized(x)/Z
            def flux(x):
                return -integrate.quad(lambda t:rho(t)*score(t),x,a,epsabs=1e-13,epsrel=1e-12)[0]
            def integrand(x):
                return flux(x)**2/(B*rho(x))
            resolvent,error=integrate.quad(integrand,0,a,epsabs=2e-12,epsrel=2e-11)
            resolvent*=2;error*=2
            variance=2*integrate.quad(lambda x:rho(x)*score(x)**2,0,a,epsabs=1e-13,epsrel=1e-12)[0]
            gap=f+2*B/3
            assert resolvent<=variance/gap+3e-10
            # A variational check uses four odd polynomial test functions.
            points,weights=np.polynomial.legendre.leggauss(160)
            x=a*points;weights=a*weights*np.array([rho(t) for t in x])
            scale=max(math.sqrt(1/(2*beta*omega)),.01)
            powers=np.array([1,3,5,7])
            basis=np.array([(x/scale)**p for p in powers])
            derivative=np.array([p/scale*(x/scale)**(p-1) for p in powers])
            K=B*(derivative*weights)@derivative.T
            rhs=(basis*weights)@np.array([score(t) for t in x])
            coefficients=linalg.solve(K,rhs,assume_a='pos')
            ritz=float(rhs@coefficients)
            assert ritz<=resolvent+3e-10
            assert abs(ritz-resolvent)<3e-5
            rows.append(dict(beta=beta,frequency=f,fixed_interval=[-a,a],
                exact_flux_resolvent=resolvent,quadrature_error_estimate=error,
                four_polynomial_variational_lower=ritz,score_variance=variance,
                proved_curvature_gap=gap,variance_over_gap_upper=variance/gap,
                vacuum_half_score_resolvent=resolvent/4,
                scope='One-coordinate fixed-domain Haar factor only.'))
    return rows


def inverse_square_counterexamples():
    rows=[]
    for epsilon in (.5,.1,.01,.001,.0001):
        F=np.diag([epsilon,1.])
        Q=np.array([[epsilon,math.sqrt(epsilon)],[math.sqrt(epsilon),1.]])
        A=F+Q;b=np.array([0.,1.])
        solution=linalg.solve(A,b,assume_a='pos')
        resolvent=float(solution@solution)
        formula=1/(9*epsilon)+4/9
        variance=float(b@solution)
        assert linalg.eigvalsh(Q)[0]>-1e-13
        assert abs(resolvent-formula)<1e-9 and abs(variance-2/3)<1e-13
        strongly_convex_A=A+epsilon*np.eye(2)
        strong_solution=linalg.solve(strongly_convex_A,b,assume_a='pos')
        strong_resolvent=float(strong_solution@strong_solution)
        strong_formula=(1/epsilon+9)/(5+3*epsilon)**2
        assert abs(strong_resolvent-strong_formula)<1e-9
        rows.append(dict(epsilon=epsilon,reference_source_resolvent=1.,
            convex_tilt_source_resolvent=resolvent,closed_form=formula,
            reference_score_variance=1.,convex_tilt_score_variance=variance,
            added_strong_curvature=epsilon,
            strongly_convex_tilt_source_resolvent=strong_resolvent,
            strongly_convex_closed_form=strong_formula,
            actual_reversible_gap=float(linalg.eigvalsh(A)[0]),
            inverse_square_order_holds_for_this_source=(resolvent<=1+1e-12)))
    return rows


def weighted_projection_endpoint_cases():
    """A moving-domain model with non-L2 source and valid form-dual completion."""
    rows=[];sigma=.5;R=1/6
    for s in (.7,1.,2.3):
        h=math.sqrt(2)/s
        def rho(x):
            return 2*(s-x)/s**2
        def u(x):
            return math.sin(s)+math.exp(.2*s)*x+s*s*x*x
        def du(x):
            return math.cos(s)+.2*math.exp(.2*s)*x+2*s*x*x
        mean=math.sin(s)+math.exp(.2*s)*s/3+s**4/6
        mean_prime=math.cos(s)+math.exp(.2*s)*(1+.2*s)/3+2*s**3/3
        phi=s*mean/math.sqrt(2)
        phi_prime=(mean+s*mean_prime)/math.sqrt(2)
        projected_derivative=integrate.quad(lambda x:(s-x)*h*du(x),0,s,epsabs=1e-13)[0]
        source=integrate.quad(lambda x:h*(1-2*(s-x)/s)*u(x),0,s,epsabs=1e-13)[0]
        identity_error=abs(projected_derivative-(phi_prime-phi/s-source))
        energy=integrate.quad(lambda x:(s-x)*du(x)**2,0,s,epsabs=1e-13)[0]
        hard=integrate.quad(lambda x:(s-x)*(math.exp(.2*s)+2*s*s*x)**2,0,s,epsabs=1e-13)[0]
        poisson_energy=integrate.quad(lambda x:rho(x)*(x/s)**2,0,s,epsabs=1e-13)[0]
        assert identity_error<3e-13 and abs(poisson_energy-R)<2e-14
        for a in (.2,1.,7.):
            z=phi_prime-phi/s
            lower=a*z*z/(1+a*R/sigma)
            actual=a*energy+sigma*hard
            coefficient=(a/sigma)*z/(1+a*R/sigma)
            minimized=a*(z-coefficient*R)**2+sigma*coefficient**2*R
            assert actual>=lower-3e-12 and abs(minimized-lower)<3e-12
            fisher=[]
            for relative_cutoff in (1e-3,1e-6,1e-9):
                # Exact truncated Fisher integral of the full density score.
                fisher.append(2/s**2*(math.log(1/relative_cutoff)-2+
                                      4*relative_cutoff-2*relative_cutoff**2))
            assert fisher[2]>fisher[1]>fisher[0]
            rows.append(dict(endpoint=s,soft_coefficient=a,hard_allocation=sigma,
                weak_projection_identity_error=identity_error,
                full_score_generalized_resolvent=poisson_energy,
                physical_weighted_energy=actual,projected_lower=lower,
                Schur_minimizer_error=abs(minimized-lower),
                truncated_full_score_Fisher_norms=fisher,
                combined_covariant_vacuum_derivative_norm_squared=1/s**2))
    return rows


def main():
    with threadpool_limits(limits=1):
        curvature=curvature_cases();mehler=mehler_cases()
        flux=one_coordinate_flux_cases();counterexamples=inverse_square_counterexamples()
        endpoint=weighted_projection_endpoint_cases()
    out=dict(status='PASS',strong_geometric_curvature_cases=curvature,
             exact_Mehler_normalization_cases=mehler,fixed_domain_Haar_flux_cases=flux,
             inverse_square_counterexamples=counterexamples,
             weighted_projection_endpoint_cases=endpoint,
             full_Yang_Mills_log_J_source_resolvent_bounded=False,
             moving_domain_differentiability_proved=False,physical_mass_gap_proved=False)
    path=ROOT/'tmp/ym-swarm-geometric-source-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',path=str(path),counts=[len(curvature),len(mehler),len(flux),len(counterexamples),len(endpoint)])))


if __name__=='__main__':
    main()
