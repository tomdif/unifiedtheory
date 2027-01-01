#!/usr/bin/env python3
"""Exact determinant algebra and separate numerical Wilson virial probes.

The mixed in-plane sign is probed numerically, not certified. No physical
mass gap, global coercivity, or eigenstate weight is computed here.
"""
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as s

from probe_yang_mills_soft_holonomy_confinement import plane_matrix

ROOT = Path(__file__).resolve().parents[1]


def derivative_bounds():
    old=json.loads((ROOT/'tmp/ym-full-toron-spectrum-diagnostic.json').read_text())
    sharp=json.loads((ROOT/'tmp/ym-toron-rho-margin-diagnostic.json').read_text())
    assert old['status']==sharp['status']=='PASS'
    assert len(old['exact_uniform_certificate']['exact_grid_records'])==256
    assert len(sharp['certificates'])==1024
    for row in old['exact_uniform_certificate']['exact_grid_records']:
        cert=row['certificates'][0]
        assert cert['shift']=='55/64' and cert['negative']==0
    for row in sharp['certificates']:
        cert=row['certificate']
        assert cert['shift']=='27/32' and cert['negative']==1
    pi_upper=Fraction(22,7)
    assert Fraction(56,5)+2*Fraction(28,5)**2/Fraction(71,80)<82
    lower=Fraction(27,32)-82*(pi_upper/256)**2/4
    upper=Fraction(55,64)+Fraction(56,5)*(pi_upper/128)**2/4
    gradient_squared=2*Fraction(64,5)*(upper-lower)
    assert lower>Fraction(21,25) and upper<Fraction(87,100)
    assert gradient_squared<Fraction(9,16)
    assert Fraction(15,47)>Fraction(9,16)**2
    return dict(interpolation_rho_lower=str(lower),interpolation_rho_upper=str(upper),
                gradient_squared_upper=str(gradient_squared),
                certified_gradient_norm_upper='3/4',coordinate_second_derivative_bounds=['-56/5','82'],
                directional_second_derivative_lower='-64/5',
                input_certificates_checked=1280)


def exact_determinant_certificate():
    A, p, q, X = s.symbols('A p q X', real=True)
    u, v, h = s.symbols('u v h', nonnegative=True)
    first = X**4-4*X**2+p**2*(4-p**2)
    second = (A-X)**4-4*(A-X)**2+q**2*(4-q**2)
    determinant = s.factor(s.resultant(first, second, X))
    divided_difference = s.cancel(-(s.diff(determinant,p)-s.diff(determinant,q))/(p-q))
    core = s.cancel(divided_difference/(16*(A*A-(p+q)**2)))
    assert s.denom(core) == 1
    shifted = s.Poly(s.expand(core.subs(A,p+q+h).subs({p:s.sqrt(2)+u,q:s.sqrt(2)+v})),u,v,h)
    records = []
    for powers, coefficient in shifted.terms():
        b = s.expand(coefficient).coeff(s.sqrt(2))
        a = s.simplify(coefficient-b*s.sqrt(2))
        assert a.is_Rational and b.is_Rational
        assert a >= 0 and b >= 0 and a+b > 0
        records.append(dict(powers=list(powers), rational=str(a), sqrt2_coefficient=str(b)))
    assert len(records) == 442
    # The constant coefficient vanishes at the boundary p=q=sqrt(2),
    # A=p+q. Strict positivity in the stable region uses h>0 instead.
    pure_h = [(powers,coefficient) for powers,coefficient in shifted.terms()
              if powers[0] == powers[1] == 0 and powers[2] > 0]
    assert pure_h and all(coefficient > 0 for _,coefficient in pure_h)
    return dict(determinant=str(determinant), identity_factor='16*(A^2-(p+q)^2)',
                substitution='p=sqrt(2)+u,q=sqrt(2)+v,A=p+q+h',
                positive_coefficient_records=records,
                positive_pure_h_powers=[powers[2] for powers,_ in pure_h])


def exact_local_algebra():
    t, z, beta = s.symbols('t z beta', real=True)
    b = 1+t*z+z*z
    potential = t*z*z/2+z**4/4
    divergence = s.diff(b,z)
    E = lambda f: s.expand(b*s.diff(f,z))
    multiplication = beta*E(potential)/2
    Q = lambda f: s.expand(E(f)+multiplication*f)
    Qstar = lambda f: s.expand(-E(f)-divergence*f+multiplication*f)
    expected = -beta*E(E(potential))+E(divergence)
    tests = [1+t+z, t*z+z*z, 1+t*t*z+z**3]
    for f in tests:
        assert s.expand(Qstar(Q(f))-Q(Qstar(f))-expected*f) == 0
    assert E(1+t*t) == 0  # A parameter cutoff has no vertical derivative.
    a, H, c, b0, v, r2, w = s.symbols('a H c b0 v r2 w', nonzero=True)
    action = a*r2/2+H*v*v/2+b0*v*r2+c*r2*r2
    transformed = s.expand(action.subs(v,w-b0*r2/H))
    assert s.expand(transformed-(a*r2/2+H*w*w/2+(c-b0*b0/(2*H))*r2*r2)) == 0
    q,b,c=s.symbols('q b c',positive=True)
    reduced_schur=(1+2/q)*(q*q+2*q*b-c)
    assert s.simplify(s.diff(reduced_schur,q)-(2*q+2*b+2+2*c/q**2))==0
    return dict(variable_field_commutators=len(tests), parameter_cutoff_commutes=True,
                nonzero_divergence_term_retained=True, hard_cubic_completion_exact=True,
                schur_monotonicity_identity_exact=True)


def reduced_with_derivatives(u0,u1):
    U,V=np.zeros((8,8),complex),np.zeros((8,8),complex)
    for x in range(2):
        for y in range(4):
            U[4*x+y,4*(1-x)+y]=np.exp(2j*u0)*(1 if x==0 else (-1j)**y)
            V[4*x+y,4*x+(y+1)%4]=np.exp(2j*u1+1j*math.pi*x/4)
    ep=np.exp(1j*math.pi/8); em=ep.conjugate(); a=em-1; b=1-ep
    ua,va=U.conj().T,V.conj().T; identity=np.eye(8)
    k00=2*(1+math.cos(math.pi/8))*identity-U-ua-ep*V-em*va
    k11=2*(1+math.cos(math.pi/8))*identity-em*U-ep*ua-V-va
    k01=a*(U+va)+b*(identity+U@va)
    matrix=np.block([[k00,k01],[k01.conj().T,k11]])
    d0=2j*(a*U+b*U@va); d1=-2j*(a*va+b*U@va)
    derivatives=[np.block([[-2j*U+2j*ua,d0],[d0.conj().T,-2j*em*U+2j*ep*ua]]),
                 np.block([[-2j*ep*V+2j*em*va,d1],[d1.conj().T,-2j*V+2j*va]])]
    return matrix,derivatives


def numerical_checks():
    records, summaries=[],[]
    for u in [(0.,0.),(.11,.23),(.28,.35)]:
        eigen=np.linalg.eigvalsh(plane_matrix(*u)[0]); rho=-eigen[0]
        reduced,derivatives=reduced_with_derivatives(*u)
        ev,vec=np.linalg.eigh(reduced)
        assert abs(ev[0]+rho)<5e-13
        drho=-np.array([np.vdot(vec[:,0],d@vec[:,0]).real for d in derivatives])
        difference=[]
        for axis in range(2):
            lo,hi=list(u),list(u); lo[axis]-=1e-5; hi[axis]+=1e-5
            derivative=-(np.linalg.eigvalsh(reduced_with_derivatives(*hi)[0])[0]-
                         np.linalg.eigvalsh(reduced_with_derivatives(*lo)[0])[0])/2e-5
            difference.append(abs(derivative-drho[axis]))
        assert max(difference)<2e-8
        local=[]
        for angle in np.linspace(0,math.pi/2,101):
            direction=np.array([math.cos(angle),math.sin(angle)])
            lo,hi=0.,math.pi/8
            for _ in range(48):
                radius=(lo+hi)/2; alpha=math.pi/8+radius*direction
                delta=2-2*np.cos(2*alpha[:,None]+np.arange(4)*math.pi/2)
                if delta[0].min()+delta[1].min()>rho: lo=radius
                else: hi=radius
            for fraction in (.001,.01,.05,.1,.25,.5,.75,.9,.99,.999,.99999):
                x=lo*fraction*direction; alpha=math.pi/8+x
                delta=2-2*np.cos(2*alpha[:,None]+np.arange(4)*math.pi/2)
                derivative=4*np.sin(2*alpha[:,None]+np.arange(4)*math.pi/2)
                values=eigen[:,None,None]+delta[0,None,:,None]+delta[1,None,None,:]
                assert values.min()>0
                ratios=(x[0]*derivative[0,None,:,None]+x[1]*derivative[1,None,None,:])/values
                W=-ratios.sum()
                soft=-rho+delta[0,:,None]+delta[1,None,:]
                v=-np.array([(derivative[0,:,None]/soft).sum(),(derivative[1,None,:]/soft).sum()])
                Wf=x@v; radial=x@x
                spectator=(W-Wf)*np.eye(2)+np.outer(x,v)+np.outer(v,x)
                inplane=(2+W-Wf)*np.eye(2)
                mixed=np.outer(drho,x)*np.sum(1/soft)
                toron=np.block([[inplane,mixed],[mixed.T,spectator]])
                allowed=math.sqrt((2+W-Wf)/(np.sum(1/soft)**2*(x@np.linalg.solve(spectator,x))))
                simple_allowed=math.sqrt((1+2/Wf)*(4*Wf*Wf/radial-v@v))/np.sum(1/soft)
                row=dict(u=list(u),x=x.tolist(),minimum_soft=float(soft.min()),
                         normal_coefficient=float(2+W-Wf+ratios.min()),
                         spectator_minimum_over_r2=float(np.linalg.eigvalsh(spectator)[0]/radial),
                         full_toron_minimum_over_r2=float(np.linalg.eigvalsh(toron)[0]/radial),
                         gradient_alignment=float(Wf/(np.linalg.norm(x)*np.linalg.norm(v))),
                         allowed_rho_gradient=float(allowed),
                         simplified_allowed_rho_gradient=float(simple_allowed))
                assert row['normal_coefficient']>.6
                assert row['spectator_minimum_over_r2']>1/200
                assert row['gradient_alignment']>.51
                # This last assertion is a numerical probe only.
                assert row['full_toron_minimum_over_r2']>0
                assert row['simplified_allowed_rho_gradient']>.75
                records.append(row); local.append(row)
        summaries.append(dict(u=list(u),rho=float(rho),rho_gradient=drho.tolist(),
                              derivative_check_error=max(difference),samples=len(local),
                              minima={key:min(row[key] for row in local) for key in
                                      ('normal_coefficient','spectator_minimum_over_r2',
                                       'full_toron_minimum_over_r2','gradient_alignment',
                                       'allowed_rho_gradient','simplified_allowed_rho_gradient')}))
    return dict(summary=summaries,records=records)


def main():
    data=dict(status='PASS',rho_derivative_certificate=derivative_bounds(),
              exact_determinant=exact_determinant_certificate(),
              exact_local_algebra=exact_local_algebra(),numerical_wilson_checks=numerical_checks(),
              mixed_toron_sign_certified=False, global_dilation_coercivity_proved=False,
              actual_wilson_eigenstate_computed=False, physical_mass_gap_proved=False,
              volume_uniformity_proved=False,lean_verified=False)
    path=ROOT/'tmp/ym-toron-virial-diagnostic.json'
    path.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',positive_coefficients=len(data['exact_determinant']['positive_coefficient_records']),
                         numerical_cases=len(data['numerical_wilson_checks']['records']),
                         summary=data['numerical_wilson_checks']['summary'],output=str(path)),indent=2),flush=True)


if __name__=='__main__':
    main()
