#!/usr/bin/env python3
"""Check the signed volume curvature of the canonical predictor lift.

The formulas concern commuting constant flat backgrounds. Small torus
grids and Sobol integrals do not certify the sign for original buffered
geometries or a flux escape, and no actual source density is controlled.
"""
import hashlib
import itertools
import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy.stats import qmc

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
from probe_yang_mills_predictor_branch import roll_marginal
from probe_yang_mills_coupled_flux_lift import predict_two
from probe_yang_mills_lift_gauge_response import symbols_with_derivatives
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

PIN=ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def jets(q,length,depth):
    q=np.atleast_2d(q)
    n=len(q);radius=(depth+3)*length
    coords=np.arange(-radius,radius+1,dtype=float)
    at,mass=roll_marginal(length,depth)
    bm1=-2*np.mean(np.sin(q[:,:,None]*coords/2)**2,axis=2)
    wm1=-2*np.einsum('nir,r->ni',np.sin(q[:,:,None]*at/2)**2,mass)
    box,roll=1+bm1,1+wm1
    bp=-np.mean(coords*np.sin(q[:,0,None]*coords),axis=1)
    bpp=-np.mean(coords**2*np.cos(q[:,0,None]*coords),axis=1)
    wp=-np.einsum('nr,r->n',at*np.sin(q[:,0,None]*at),mass)
    wpp=-np.einsum('nr,r->n',at**2*np.cos(q[:,0,None]*at),mass)
    m=np.zeros((n,4),complex);mp=m.copy();mpp=m.copy()
    for axis in range(4):
        others=[i for i in range(4) if i!=axis]
        c0=np.zeros(n);cw=c0.copy();c0p=c0.copy();cwp=c0.copy();c0pp=c0.copy();cwpp=c0.copy()
        for count in range(4):
            for before in itertools.combinations(others,count):
                after=[i for i in others if i not in before]
                weight=1/(4*math.comb(3,count))
                left=np.prod(box[:,list(before)],axis=1)
                right=np.prod(roll[:,after],axis=1)
                c0+=weight*left;cw+=weight*left*right
                if 0 in before:
                    rest=[i for i in before if i!=0]
                    product=np.prod(box[:,rest],axis=1)
                    c0p+=weight*product*bp;c0pp+=weight*product*bpp
                    cwp+=weight*product*bp*right;cwpp+=weight*product*bpp*right
                elif 0 in after:
                    rest=[i for i in after if i!=0]
                    product=np.prod(roll[:,rest],axis=1)
                    cwp+=weight*left*product*wp;cwpp+=weight*left*product*wpp
        den=np.expm1(1j*q[:,axis]);nonzero=abs(den)>1e-12
        r0=np.divide(bm1[:,axis],den,out=np.zeros(n,complex),where=nonzero)
        rw=np.divide(bm1[:,axis]-wm1[:,axis],den,out=np.zeros(n,complex),where=nonzero)
        m[:,axis]=r0*c0-rw*cw
        if axis!=0:
            mp[:,axis]=r0*c0p-rw*cwp
            mpp[:,axis]=r0*c0pp-rw*cwpp
        else:
            dd=1j*np.exp(1j*q[:,0]);ddd=-np.exp(1j*q[:,0])
            for numerator,np1,np2,coefficient,sign,var in [
                    (bm1[:,0],bp,bpp,c0,1.,float(np.mean(coords**2))),
                    (bm1[:,0]-wm1[:,0],bp-wp,bpp-wpp,cw,-1.,float(np.mean(coords**2)-mass@(at.astype(float)**2)))]:
                rp=np.zeros(n,complex);rpp=np.zeros(n,complex)
                d=den[nonzero];d1=dd[nonzero];d2=ddd[nonzero]
                v=numerator[nonzero];v1=np1[nonzero];v2=np2[nonzero]
                rp[nonzero]=v1/d-v*d1/d**2
                rpp[nonzero]=v2/d-2*v1*d1/d**2-v*d2/d**2+2*v*d1*d1/d**3
                rp[~nonzero]=.5j*var;rpp[~nonzero]=.5*var
                mp[:,0]+=sign*coefficient*rp;mpp[:,0]+=sign*coefficient*rpp
    centers=np.arange(length)-(length-1)/2
    u=np.mean(np.cos(q[:,:,None]*centers),axis=2)
    up=-np.mean(centers*np.sin(q[:,0,None]*centers),axis=1)
    upp=-np.mean(centers**2*np.cos(q[:,0,None]*centers),axis=1)
    other=np.prod(u[:,1:]**depth,axis=1)
    w=np.prod(u**depth,axis=1)
    wp=depth*u[:,0]**(depth-1)*up*other
    wpp=(depth*(depth-1)*u[:,0]**(depth-2)*up**2+depth*u[:,0]**(depth-1)*upp)*other
    integer=np.arange(length)
    exp=np.exp(1j*q[:,:,None]*integer)
    seg=exp.sum(axis=2)
    segp=1j*np.sum(integer*exp[:,0],axis=1)
    segpp=-np.sum(integer**2*exp[:,0],axis=1)
    diagonal=w[:,None]*seg
    dp=wp[:,None]*seg;dp[:,0]+=w*segp
    dpp=wpp[:,None]*seg;dpp[:,0]+=2*wp*segp+w*segpp
    dc=np.expm1(1j*length*q)
    dcp=np.zeros((n,4),complex);dcpp=dcp.copy()
    dcp[:,0]=1j*length*np.exp(1j*length*q[:,0])
    dcpp[:,0]=-length**2*np.exp(1j*length*q[:,0])
    b=diagonal[:,None,:]*np.eye(4)-dc[:,:,None]*m[:,None,:]
    b1=dp[:,None,:]*np.eye(4)-dcp[:,:,None]*m[:,None,:]-dc[:,:,None]*mp[:,None,:]
    b2=dpp[:,None,:]*np.eye(4)-dcpp[:,:,None]*m[:,None,:]-2*dcp[:,:,None]*mp[:,None,:]-dc[:,:,None]*mpp[:,None,:]
    return b,b1,b2


def alias_matrices(k,length,depth):
    k=np.atleast_2d(k)
    alias=np.array(list(itertools.product(range(length),repeat=4)))
    q=(k[:,None,:]+2*math.pi*alias)/length
    q=(q+math.pi)%(2*math.pi)-math.pi
    bb=jets(q.reshape(-1,4),length,depth)
    x,xp,xpp=[v.reshape(len(k),len(alias),4,4).transpose(0,2,1,3).reshape(len(k),4,-1)/length**2 for v in bb]
    u,s,vh=np.linalg.svd(x,full_matrices=False)
    inverse=vh.conj().transpose(0,2,1)/s[:,None,:]@u.conj().transpose(0,2,1)
    e=np.tile(np.array([1.,0.,0.,0.]),len(alias))
    return q,x,xp,xpp,inverse,e,u,s,vh


def kernel(k,length=3,depth=4,details=False):
    q,x,xp,xpp,inverse,e,u,s,vh=alias_matrices(k,length,depth)
    c1=xp@inverse;c2=xpp@inverse
    z=(x*e)@inverse;z1=(xp*e)@inverse
    determinant=-8*np.trace(c2-c1@c1,axis1=1,axis2=2).real
    bracket=-8*np.trace(1j*z1-1j*c1@z,axis1=1,axis2=2).real
    if details:
        white_xp=(u.conj().transpose(0,2,1)@xp)/s[:,:,None]
        v=vh.conj().transpose(0,2,1)
        f=white_xp-(white_xp@v)@vh
        ec=vh*e
        c=ec-(ec@v)@vh
        f2=np.sum(abs(f)**2,axis=(1,2));c2=np.sum(abs(c)**2,axis=(1,2))
        cross=np.sum(f*c.conj(),axis=(1,2)).imag
        remainder=8*(f2+cross)
        square=np.sum(abs(f+.5j*c)**2,axis=(1,2))
        return dict(curvature=determinant+bracket,remainder=remainder,f2=f2,c2=c2,square=square,
                    potential_derivative=(remainder-determinant-bracket)/8,
                    potential=np.trace(c1,axis1=1,axis2=2).real)
    return determinant+bracket,determinant,bracket,s


def jet_checks():
    rows=[]
    for length,depth in [(3,4),(3,8),(5,4)]:
        for q in [np.zeros(4),np.array([.1,.2,.3,.4]),np.array([0.,.2,0.,-.5])]:
            b,b1,b2=jets(q,length,depth)
            old=symbols_with_derivatives(q,length,depth)
            h=1e-4;e=np.array([h,0.,0.,0.])
            dd=(-symbols_with_derivatives(q+2*e,length,depth)['db'][0]
                +8*symbols_with_derivatives(q+e,length,depth)['db'][0]
                -8*symbols_with_derivatives(q-e,length,depth)['db'][0]
                +symbols_with_derivatives(q-2*e,length,depth)['db'][0])/(12*h)
            errors=[float(abs(b-old['b']).max()),float(abs(b1-old['db'][0]).max()),float(abs(b2-dd).max())]
            assert errors[0]<2e-12 and errors[1]<2e-11 and errors[2]<2e-5
            rows.append(dict(block_length=length,rolls=depth,mode=q.tolist(),symbol_and_derivative_errors=errors))
    return rows


def power_checks():
    rows=[]
    for length in [2,3,5,7]:
        for time in [.001,.01,.05]:
            s=np.exp(2j*time*np.arange(length)).sum()
            from_symbol=-2*math.log(abs(s)/length)
            from_haar=2*math.log(length*math.sin(time)/math.sin(length*time))
            assert abs(from_symbol-from_haar)<2e-14
            rows.append(dict(power=length,time=time,log_haar_jacobian=from_haar,
                             determinant_formula_error=abs(from_symbol-from_haar),
                             exact_second_variation=2*(length**2-1)/3,
                             comparison_model_not_original_predictor=True))
    return rows


def bloch_checks():
    rows=[]
    length,depth=3,4;radius=(depth+3)*length
    x,y=np.indices((2*radius+length+1,)*2)-radius
    amplitude=np.array([.2+.13j,-.17+.11j])
    for q,time,charged in itertools.product([np.array([.17,-.23,0.,0.]),np.zeros(4)],[.01,.03],[True,False]):
        mode=amplitude[None,None,:]*np.exp(1j*(q[0]*x+q[1]*y))[...,None]
        tangent=np.zeros(mode.shape+(3,))
        if charged:
            tangent[...,0]=mode.real;tangent[...,1]=mode.imag
        else:
            tangent[...,2]=mode.real
        base_vector=np.zeros((2,3));base_vector[0,2]=time
        coarse_vector=length*base_vector
        shifted=q+np.array([2*time,0.,0.,0.]) if charged else q
        expected_complex=jets(shifted,length,depth)[0][0,:2,:2]@amplitude
        expected=np.zeros((2,3))
        if charged:
            expected[:,0]=expected_complex.real;expected[:,1]=expected_complex.imag
        else:
            expected[:,2]=expected_complex.real
        errors=[]
        for step in [.002,.001,.0005]:
            plus,_=predict_two(qmul(qexp(step*tangent),qexp(base_vector)),length,depth)
            minus,_=predict_two(qmul(qexp(-step*tangent),qexp(base_vector)),length,depth)
            actual=qmul((plus-minus)/(2*step),qinv(qexp(coarse_vector)))[:,1:]
            errors.append(float(np.max(abs(actual-expected))))
        assert errors[-1]<2e-6
        # Neutral constant fields can have errors at the solver roundoff floor.
        if errors[0]>2e-10:
            assert errors[1]<.4*errors[0] and errors[2]<.4*errors[1]
        rows.append(dict(block_length=length,rolls=depth,mode=q.tolist(),background_angle=time,
                         charged_color=charged,steps=[.002,.001,.0005],derivative_errors=errors,
                         numerical_global_minimum_certified=False))
    return rows


def path_divergence(k,time,length,depth):
    q,x,xp,xpp,inverse,e,u,s,vh=alias_matrices(k,length,depth)
    shifted=q.copy();shifted[...,0]+=2*time
    bb=jets(shifted.reshape(-1,4),length,depth)
    xt,xtp=[v.reshape(q.shape[0],q.shape[1],4,4).transpose(0,2,1,3).reshape(q.shape[0],4,-1)/length**2 for v in bb[:2]]
    c=xt@inverse
    trace=np.trace(np.linalg.solve(c,xtp@inverse+1j*(xt*e)@inverse),axis1=1,axis2=2)
    return -4*trace.real


def trace_checks():
    rows=[]
    modes=np.array([[.3,.5,-.7,.9],[0.,0.,0.,0.],[2.,-2.3,.6,-1.2],[math.pi]*4])
    for depth in [4,8]:
        data=kernel(modes,3,depth,True)
        h=2e-5
        fd=(path_divergence(modes,h,3,depth)-path_divergence(modes,-h,3,depth))/(2*h)
        e=np.array([h,0.,0.,0.])
        potential=3*(kernel(modes+e,3,depth,True)['potential']-kernel(modes-e,3,depth,True)['potential'])/(2*h)
        for i,k in enumerate(modes):
            relative=abs(fd[i]-data['curvature'][i])/(1+abs(data['curvature'][i]))
            potential_relative=abs(potential[i]-data['potential_derivative'][i])/(1+abs(data['potential_derivative'][i]))
            square_error=abs(data['remainder'][i]-(8*data['square'][i]-2*data['c2'][i]))
            assert relative<3e-5 and potential_relative<3e-5 and square_error<3e-10
            assert data['c2'][i]<=1+1e-12 and data['remainder'][i]>=-2-1e-10
            rows.append(dict(rolls=depth,coarse_frequency=k.tolist(),volume_curvature=float(data['curvature'][i]),
                             divergence_derivative_relative_error=float(relative),
                             periodic_derivative_relative_error=float(potential_relative),
                             completed_square_error=float(square_error),bounded_projection_term=float(data['c2'][i]),
                             remainder=float(data['remainder'][i])))
    return rows


def grid_checks():
    rows=[]
    for depth in [4,8]:
        for period in [2,4,6,8]:
            angles=2*math.pi*np.fft.fftfreq(period)
            k=np.array(list(itertools.product(angles,repeat=4)))
            values=[];det=[];bra=[]
            for start in range(0,len(k),32):
                a,b,c,_=kernel(k[start:start+32],3,depth)
                values.extend(a);det.extend(b);bra.extend(c)
            assert np.all(np.isfinite(values))
            rows.append(dict(rolls=depth,coarse_period=period,modes=len(k),
                             mean_volume_curvature=float(np.mean(values)),minimum=float(np.min(values)),
                             maximum=float(np.max(values)),determinant_mean=float(np.mean(det)),
                             bracket_mean=float(np.mean(bra)),original_patch_buffer_satisfied=False,
                             finite_periodized_algebra_probe=True,uniform_sign_certified=False))
    return rows


def constant_path_checks():
    rows=[]
    nodes,weights=np.polynomial.legendre.leggauss(8)
    for period in [2,4]:
        angles=2*math.pi*np.fft.fftfreq(period)
        modes=np.array(list(itertools.product(angles,repeat=4)))
        curvature=float(np.sum(kernel(modes,3,4)[0]))
        errors=[];evenness=[];logs=[]
        for time in [.002,.001,.0005]:
            values=[]
            for sign in [1.,-1.]:
                integral=0.
                for node,weight in zip(nodes,weights):
                    at=sign*time*(node+1)/2
                    integral+=weight*float(np.sum(path_divergence(modes,at,3,4)))
                values.append(sign*time*integral/2)
            evenness.append(abs(values[0]-values[1]))
            logs.append(.5*(values[0]+values[1]))
            errors.append(abs(logs[-1]-.5*time*time*curvature))
        assert max(evenness)<3e-9
        assert errors[-1]<errors[0]/80+3e-11
        rows.append(dict(coarse_period=period,block_length=3,rolls=4,
                         angles=[.002,.001,.0005],paired_log_jacobians=logs,
                         fourth_order_remainder_errors=errors,sign_evenness_errors=evenness,
                         gauss_nodes=8,original_patch_buffer_satisfied=False,
                         trace_formula_integrated=True,full_nonlinear_flow_integrated=False))
    return rows


def integral_checks():
    rows=[]
    for depth,seed in itertools.product([4,8],[3,5]):
        points=(qmc.Sobol(4,scramble=True,seed=seed).random_base2(12)*2-1)*math.pi
        all_values={key:[] for key in ['curvature','remainder','f2','c2','potential_derivative']}
        for start in range(0,len(points),32):
            data=kernel(points[start:start+32],3,depth,True)
            assert np.max(data['c2'])<=1+2e-12
            assert np.max(abs(data['remainder']-8*data['square']+2*data['c2']))<3e-9
            assert np.min(data['remainder'])>=-2-1e-9
            for key in all_values:
                all_values[key].extend(data[key])
        rows.append(dict(rolls=depth,sobol_seed=seed,samples=len(points),
                         means={key:float(np.mean(v)) for key,v in all_values.items()},
                         minimum_sampled_remainder=float(np.min(all_values['remainder'])),
                         rigorous_integration_error_bound=False,positive_integral_certified=False))
    return rows


def main():
    groups=dict(symbol_jets=jet_checks(),power_map=power_checks(),bloch_shift=bloch_checks(),
                trace_decomposition=trace_checks(),finite_grids=grid_checks(),
                constant_path_jacobian=constant_path_checks(),brillouin_integrals=integral_checks())
    local=['scripts/probe_yang_mills_lift_volume.py','scripts/probe_yang_mills_lift_gauge_response.py',
           'scripts/probe_yang_mills_exact_predictor_lift.py','scripts/probe_yang_mills_coupled_flux_lift.py',
           'scripts/probe_yang_mills_prediction_remainder.py','scripts/probe_yang_mills_predictor_branch.py',
           'scripts/probe_yang_mills_linearized_blocking.py','scripts/probe_yang_mills_quadratic_symbol.py']
    upstream=['YM/RG/Patch.lean','YM/RG/Block.lean','YM/Branch/Transport.lean','YM/Branch/Predict.lean']
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    record=dict(status='lift_volume_diagnostics_passed',**groups,
                source_sha256={p:sha(ROOT/p) for p in local},
                upstream_source_sha256={p:sha(PIN/p) for p in upstream},
                commuting_background_bloch_formula_analytic=True,
                signed_second_volume_formula_analytic=True,normalized_large_volume_lower_bound=-2,
                constant_path_finite_displacement_asymptotic_analytic=True,
                positive_large_volume_coefficient_certified=False,
                actual_flux_escape_jacobian_controlled=False,actual_source_density_controlled=False,
                calendar_uniform_constants_proved=False,selected_history_constructed=False,
                new_statements_lean_verified=False,mass_gap_proved=False)
    (ROOT/'data/yang_mills_lift_volume_diagnostic.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(dict(status=record['status'],cases={k:len(v) for k,v in groups.items()},mass_gap_proved=False)))


if __name__=='__main__':
    main()
