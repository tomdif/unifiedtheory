#!/usr/bin/env python3
"""Structural checks for full-family scalar escape and uncertainty.

The actual eigenstate estimate is analytical. This script does not
compute Wilson eigenfunctions, a global field, or geometric constants.
"""
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as s

from probe_yang_mills_stable_flux_holonomy import full_field
from probe_yang_mills_linearized_blocking import qexp,qmul
from probe_yang_mills_energy_generator import gradients

ROOT=Path(__file__).resolve().parents[1]


def reset_checks():
    sites,edges,faces,base=full_field(0.)
    axis=np.array([mu for (_,mu),edge in sorted(edges.items(),key=lambda item:item[1])])
    assert len(axis)==len(base)
    rng=np.random.default_rng(2026111507)
    centers=[np.array([0.,0.,math.pi/8,math.pi/8]),
             np.array([math.pi/2,-math.pi/4,math.pi/8,-3*math.pi/8])]
    centers+=list(rng.uniform(-math.pi,math.pi,size=(8,4)))
    centers+=[math.pi*np.array(signs) for signs in [(1,1,1,1),(-1,-1,-1,-1),
                                                  (1,-1,1,-1),(-1,1,-1,1)]]
    rows=[];expected_action=256*(1-math.cos(math.pi/8))
    origin=(1,1,0,0);offset=np.array([-math.pi/2,math.pi/2,0.,0.])
    for trial,p in enumerate(centers):
        delta=rng.uniform(-1/1024,1/1024,size=4)
        length=16*float(np.linalg.norm(p));assert length<=32*math.pi+2e-13
        for time in (0.,.25,.75,1.):
            angles=(1-time)*p+delta
            phase=np.zeros((len(base),3));phase[:,2]=angles[axis]
            field=qmul(base,qexp(phase))
            hol,_,force=gradients(field,faces)
            action=float(np.sum(1-hol[:,0]));force_error=float(np.max(np.abs(force)))
            action_error=abs(action-expected_action)
            loops=[]
            for mu in range(4):
                point=list(origin);word=np.array([1.,0.,0.,0.])
                for _ in range(4):
                    word=qmul(word,field[edges[tuple(point),mu]])
                    point[mu]=(point[mu]+1)%4
                loops.append(word[0]+1j*word[3])
            expected=np.exp(1j*(offset+4*angles))
            loop_error=float(np.max(np.abs(np.array(loops)-expected)))
            jac=np.vstack((np.diag((4j*expected).real),np.diag((4j*expected).imag)))
            rank_error=float(np.max(abs(np.linalg.svd(jac,compute_uv=False)-4)))
            assert force_error<5e-13 and action_error<2e-11
            assert loop_error<2e-13 and rank_error<2e-14
            rows.append(dict(trial=trial,time=time,first_leg_length=length,
                             force_error=force_error,action_error=action_error,
                             winding_error=loop_error,toron_rank_error=rank_error))
    return rows


def uncertainty_checks():
    x=s.symbols('x',real=True);rows=[]
    roots_list=[(s.Rational(0),),(s.Rational(-1),s.Rational(1)),
                (s.Rational(-1,1024),s.Rational(1,1024)),(s.Rational(0),s.Rational(0))]
    for center,width in [(s.Rational(0),s.Rational(1)),(s.Rational(1,3),s.Rational(2)),
                         (s.Rational(0),s.Rational(1,64)),(s.Rational(2),s.Rational(1,2))]:
        for roots in roots_list:
            endpoints={center-width,center,center+width}
            ordered=sorted(set(roots))
            for a,b in zip(ordered,ordered[1:]):
                midpoint=(a+b)/2
                if center-width<midpoint<center+width:endpoints.add(midpoint)
            endpoints=sorted(endpoints);mass=kinetic=position=s.Rational(0)
            for a,b in zip(endpoints,endpoints[1:]):
                mid=(a+b)/2
                hat=1+(x-center)/width if mid<center else 1-(x-center)/width
                closest=min(roots,key=lambda root:abs(mid-root))
                mass+=s.integrate(hat**2,(x,a,b))
                kinetic+=s.integrate(s.diff(hat,x)**2,(x,a,b))
                position+=s.integrate((x-closest)**2*hat**2,(x,a,b))
            assert mass==2*width/3 and kinetic==2/width
            assert mass**2<=128*len(roots)**2*position*kinetic
            rows.append(dict(center=str(center),width=str(width),roots=list(map(str,roots)),
                             mass=str(mass),kinetic=str(kinetic),position=str(position),
                             mass_squared_over_XK=str(s.cancel(mass**2/(position*kinetic)))))
    assert (Fraction(1,3)-Fraction(1,2))/2==Fraction(-1,12)
    return rows


def main():
    mixed=json.loads((ROOT/'tmp/ym-schur-polynomial-diagnostic.json').read_text())
    assert mixed['status']=='PASS' and mixed['negative']==0
    assert mixed['mixed_toron_sign_certified']
    resets=reset_checks();uncertainty=uncertainty_checks()
    data=dict(status='PASS',neutral_reset_cases=resets,exact_uncertainty_cases=uncertainty,
              rate_arithmetic_exact=True,mixed_sign_certificate_used=True,
              actual_wilson_eigenstate_computed=False,global_vector_field_computed=False,
              geometric_constants_computed=False,physical_mass_gap_proved=False,
              global_auxiliary_gap_proved=False,volume_uniformity_proved=False,lean_verified=False)
    path=ROOT/'tmp/ym-flux-family-exclusion-diagnostic.json'
    path.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',neutral_reset_cases=len(resets),
                         exact_uncertainty_cases=len(uncertainty),
                         max_errors={key:max(row[key] for row in resets) for key in
                                     ('force_error','action_error','winding_error','toron_rank_error')},
                         output=str(path)),indent=2),flush=True)


if __name__=='__main__':main()
