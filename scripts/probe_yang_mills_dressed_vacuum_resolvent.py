#!/usr/bin/env python3
"""Transported Gaussian vacuum derivatives and their exact excitation resolvent.

Checks a canonical Gaussian transverse bundle, not the interacting Wilson
kinetic connection or an interacting physical spectral gap.
"""
import json
import math

import numpy as np
from scipy import integrate, linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT


def mode_data(n, alpha):
    p = 2*math.pi*np.indices((n,n,n))/n
    shifted = p+2*np.asarray(alpha)[:,None,None,None]/n
    lam = (4*np.sum(np.sin(shifted/2)**2,axis=0)).ravel()[1:]
    lam0 = (4*np.sum(np.sin(p/2)**2,axis=0)).ravel()[1:]
    f = 2*np.arcsinh(np.sqrt(lam)/2)
    omega = np.sqrt(lam+lam*lam/4)
    grad_lambda = (4/n*np.sin(shifted)).reshape(3,-1)[:,1:]
    u = grad_lambda*((lam+2)/(lam*(lam+4)))
    R = (u/f)@u.T/4
    metric = u@u.T/2
    S = float(np.sum(lam0**(-1.5))/n**3)
    harmonic = sum(1/j for j in range(1,n//2+1))
    assert np.min(lam/lam0)>=.25-2e-13
    assert np.min(f*np.sqrt(1/lam))>=.5-2e-13
    maximum = float(linalg.eigvalsh(R)[-1])
    assert maximum <=64*n*S+2e-12 and 64*n*S <=26*n*harmonic+2e-11
    # A two-quantum excitation in one real oscillator has energy2f.
    source = -np.repeat(u,4,axis=1)/(2*math.sqrt(2))
    excitation = np.repeat(2*f,4)
    independent = (source/excitation)@source.T
    error = float(np.max(abs(R-independent)))
    assert error<3e-12
    return dict(n=n,alpha=np.asarray(alpha),lam=lam,omega=omega,f=f,u=u,
                R=R,metric=metric,harmonic=harmonic,source=source,
                excitation=excitation,maximum=maximum,variance_sum=S,
                Hermite_resolvent_error=error)


def resolvent_cases():
    rows = []
    for n in (2,3,4,8,16,32,64):
        central_metric=mode_data(n,[0.,0.,0.])['metric']
        for alpha in ([0.,0.,0.],[.3,-.4,.2],[math.pi/2]*3):
            data = mode_data(n,alpha)
            metric_change=float(np.max(abs(linalg.eigvalsh(data['metric']-central_metric))))
            assert metric_change<=3000*np.dot(alpha,alpha)+2e-12
            assert linalg.eigvalsh(data['metric'])[-1]<=26*n+2e-12
            row = dict(side=n,holonomy=alpha,resolvent_eigenvalues=linalg.eigvalsh(data['R']).tolist(),
                frequency_metric_eigenvalues=linalg.eigvalsh(data['metric']).tolist(),
                vacuum_subtracted_metric_norm=metric_change,
                uniform_subtracted_metric_ceiling=float(3000*np.dot(alpha,alpha)),
                exact_Hermite_source_error=data['Hermite_resolvent_error'],
                uniform_ceiling=26*n*data['harmonic'],convolution_ceiling=64*n*data['variance_sum'])
            if alpha==[0.,0.,0.]:
                scalar = float(np.trace(data['R'])/3)
                row['central_asymptotic_remainder']=scalar/n-math.log(n)/(6*math.pi**2)
                # At n2 all sine derivatives vanish exactly. Preserve the
                # raw roundoff residual, rather than interpreting it as physics.
                if n==2:
                    row['exact_central_resolvent_zero']=True
            rows.append(row)
    return rows


def metric_hessian_cases():
    rows=[]; rng=np.random.default_rng(2026111626)
    for n in (2,3,8):
        for alpha in ([0.,0.,0.],[.3,-.4,.2]):
            direction=rng.normal(size=3); direction/=np.linalg.norm(direction)
            p=2*math.pi*np.indices((n,n,n))/n+2*np.asarray(alpha)[:,None,None,None]/n
            lam=(4*np.sum(np.sin(p/2)**2,axis=0)).ravel()[1:]
            sin=np.sin(p).reshape(3,-1)[:,1:]; cos=np.cos(p).reshape(3,-1)[:,1:]
            b=(4/n)*sin
            c=(8/n**2)*cos*direction[:,None]
            d=(-16/n**3)*sin*direction[:,None]**2
            first=direction@b; second=direction@c
            rho=.5/lam+.5/(lam+4)
            rho1=-.5/lam**2-.5/(lam+4)**2
            rho2=1/lam**3+1/(lam+4)**3
            u=rho*b
            u1=rho1*first*b+rho*c
            u2=rho2*first**2*b+rho1*second*b+2*rho1*first*c+rho*d
            Hessian=u1@u1.T+.5*(u2@u.T+u@u2.T)
            dt=2e-4
            plus=mode_data(n,np.asarray(alpha)+dt*direction)['metric']
            middle=mode_data(n,alpha)['metric']
            minus=mode_data(n,np.asarray(alpha)-dt*direction)['metric']
            finite=(plus-2*middle+minus)/(dt*dt)
            error=float(np.max(abs(finite-Hessian)))
            norm=float(np.max(abs(linalg.eigvalsh(Hessian))))
            ceiling=2240/n**4*float(np.sum(lam**(-2)))
            assert error<2e-6 and norm<=ceiling and ceiling<6000
            rows.append(dict(side=n,holonomy=alpha,unit_direction=direction.tolist(),
                exact_Hessian_norm=norm,direct_sum_ceiling=ceiling,
                uniform_ceiling=6000,finite_difference_error=error))
    return rows


def square_completion_cases():
    rng = np.random.default_rng(2026111625); rows=[]
    sigma=.5
    for n in (2,3,4):
        for alpha in ([0.,0.,0.],[.3,-.4,.2],[math.pi/2]*3):
            data=mode_data(n,alpha); A=data['source']; E=data['excitation']
            for beta in (.5,20.,500.):
                a=1/(2*beta*n); v=rng.normal(size=3)+1j*rng.normal(size=3)
                M=np.eye(3)+(a/sigma)*data['R']
                effective=linalg.solve(M,v,assume_a='pos')
                chi=(a/sigma)*(A.T@effective)/E
                exact=float((a*np.vdot(v-A@chi,v-A@chi)+sigma*np.vdot(chi,E*chi)).real)
                lower=float(a*np.vdot(v,effective).real)
                minimizer_error=abs(exact-lower)
                full=sigma*np.diag(E)+a*A.T@A
                direct=linalg.solve(full,a*A.T@v,assume_a='pos')
                direct_error=float(np.max(abs(direct-chi)))
                noise=rng.normal(size=len(E))+1j*rng.normal(size=len(E))
                noise/=np.linalg.norm(noise); trial=chi+noise
                energy=float((a*np.vdot(v-A@trial,v-A@trial)+sigma*np.vdot(trial,E*trial)).real)
                residual=float(np.vdot(noise,full@noise).real)
                identity_error=abs(energy-lower-residual)
                uniform=a/(1+26*data['harmonic']/beta)*float(np.vdot(v,v).real)
                assert lower>=uniform-2e-12
                assert max(minimizer_error,direct_error,identity_error)<3e-11
                rows.append(dict(side=n,holonomy=alpha,beta=beta,
                    minimizing_energy=exact,exact_projected_energy=lower,
                    uniform_projected_lower=uniform,minimizer_error=minimizer_error,
                    direct_inverse_error=direct_error,square_identity_error=identity_error))
    return rows


def projector(n,k,alpha,direction,charge=1):
    alpha=np.asarray(alpha); direction=np.asarray(direction)
    phase=np.exp(-2j*charge*alpha/n)
    d=phase-np.exp(2j*math.pi*np.asarray(k)/n)
    dd=(-2j*charge/n)*direction*phase
    lam=float(np.vdot(d,d).real); derivative=2*float(np.vdot(d,dd).real)
    v=d/math.sqrt(lam); dv=dd/math.sqrt(lam)-v*derivative/(2*lam)
    P=np.eye(3)-np.outer(v,v.conj())
    dP=-np.outer(dv,v.conj())-np.outer(v,dv.conj())
    K=dP@P-P@dP
    sigma=1/(2*math.sqrt(lam+lam*lam/4))
    u=derivative*(lam+2)/(lam*(lam+4))
    return P,dP,K,sigma,u


def kato_transport_cases():
    rows=[]
    for n in (2,3,8):
        for k in ([1,0,0],[1,1,0]):
            for endpoint in ([.3,-.4,.2],[math.pi/2]*3):
                direction=np.asarray(endpoint)
                def ode(t,raw):
                    K=projector(n,k,t*direction,direction)[2]
                    return (K@raw.reshape(3,3)).reshape(-1)
                solution=integrate.solve_ivp(ode,(0,1),np.eye(3,dtype=complex).reshape(-1),
                    rtol=2e-11,atol=2e-13,dense_output=True)
                assert solution.success
                U=solution.y[:,-1].reshape(3,3)
                P0,_,_,sigma0,_=projector(n,k,np.zeros(3),direction)
                P1,_,_,sigma1,_=projector(n,k,direction,direction)
                unitary=float(np.max(abs(U.conj().T@U-np.eye(3))))
                transport=float(np.max(abs(U@P0@U.conj().T-P1)))
                covariance=float(np.max(abs((sigma1/sigma0)*U@(sigma0*P0)@U.conj().T-sigma1*P1)))
                P,dP,K,sigma,u=projector(n,k,.5*direction,direction)
                generator_error=float(np.max(abs(dP-(K@P-P@K))))
                dt=1e-5
                plus=projector(n,k,(.5+dt)*direction,direction)
                minus=projector(n,k,(.5-dt)*direction,direction)
                derivative=(plus[3]*plus[0]-minus[3]*minus[0])/(2*dt)
                covariant_error=float(np.max(abs(derivative-(K@(sigma*P)-(sigma*P)@K)+u*sigma*P)))
                assert max(unitary,transport,covariance)<2e-10 and generator_error<2e-13 and covariant_error<2e-9
                rows.append(dict(side=n,momentum=k,holonomy_endpoint=endpoint,
                    unitary_error=unitary,projector_transport_error=transport,
                    covariance_transport_error=covariance,generator_error=generator_error,
                    covariant_covariance_derivative_error=covariant_error))
    return rows


def scalar_source_checks():
    rows=[]
    # Directly integrate the normalized Gaussian derivative against the
    # second Hermite state. This checks the source coefficient and sign.
    for omega,u in ((.2,.7),(1.,-.3),(4.,1.2)):
        def integrand(x):
            density=math.sqrt(omega/math.pi)*math.exp(-omega*x*x)
            h2=(4*omega*x*x-2)/math.sqrt(8)
            return density*h2*(u/4)*(1-2*omega*x*x)
        value,error=integrate.quad(integrand,-np.inf,np.inf,epsabs=2e-13,epsrel=2e-13)
        expected=-u/(2*math.sqrt(2))
        assert abs(value-expected)<3e-13
        rows.append(dict(omega=omega,log_width_derivative=u,integrated_source=value,
                         exact_source=expected,error=abs(value-expected),quadrature_error_estimate=error))
    return rows


def main():
    with threadpool_limits(limits=1):
        resolvent=resolvent_cases(); squares=square_completion_cases()
        transport=kato_transport_cases(); scalar=scalar_source_checks()
        metric_hessians=metric_hessian_cases()
    out=dict(status='PASS',resolvent_cases=resolvent,square_completion_cases=squares,
        Kato_transport_cases=transport,scalar_Hermite_source_checks=scalar,
        metric_Hessian_cases=metric_hessians,
        actual_Wilson_connection_identified=False,full_noncommuting_soft_coupling_controlled=False,
        physical_mass_gap_proved=False,
        limitations=['Canonical Gaussian transverse bundle and its exact projection-form comparison only.',
                     'No identification with the full Wilson kinetic connection, quotient measure or interacting hard law.',
                     'Retaining a positive slow kinetic coefficient does not establish a vacuum-subtracted spectral gap.'])
    path=ROOT/'tmp/ym-dressed-vacuum-resolvent-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',path=str(path),counts=[len(resolvent),len(squares),len(transport),len(scalar),len(metric_hessians)])))


if __name__=='__main__':
    main()
