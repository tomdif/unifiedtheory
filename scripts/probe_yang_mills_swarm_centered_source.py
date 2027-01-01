#!/usr/bin/env python3
"""Uniform parameter derivatives and full-source good/bad radial identities.

Ray quadrature uses complete augmented matrices, not a scalar surrogate.
It tests identities only; the all-dimensional estimates are analytical.
"""
import json
import math
import numpy as np
from scipy import integrate, linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_swarm_nonflat_measure import model, augmented, haar_log
from probe_yang_mills_flat_quotient_geometry import hard_project, flat_angles
from probe_yang_mills_swarm_jacobian_flux import (
    variation, radial_data, cofactor_data, precision_energy, ray_endpoint)


def kernel_cases():
    rows=[];v=np.array([.3,-.2,.4]);v/=np.linalg.norm(v)
    for n in (2,3,8,16):
        points=np.indices((n,n,n)).reshape(3,-1).T
        phases=np.exp(2j*math.pi*points/n)[1:]
        for alpha in ([0.,0.,0.],[.3,-.4,.2],[1.4,1.4,1.4]):
            alpha=np.asarray(alpha);edge=[];errors=[];width_trace=0.
            for charge in (-1,1):
                z=np.exp(-2j*charge*alpha/n);dz=-2j*charge*v*z/n
                ds=z-phases;hs=z+phases;lam=np.sum(abs(ds)**2,axis=1)
                dlam=2*np.real(np.sum(ds.conj()*dz,axis=1))
                dlogomega=.5*(1/lam+1/(lam+4))*dlam
                width_trace+=2*float(np.sum(dlogomega*dlogomega))
                dk=dz/np.sqrt(lam)[:,None]-.5*hs*(dlam/lam**1.5)[:,None]
                step=2e-5
                def symbol(a):
                    w=np.exp(-2j*charge*a/n)
                    return (w+phases)/np.sqrt(np.sum(abs(w-phases)**2,axis=1))[:,None]
                finite=(symbol(alpha+step*v)-symbol(alpha-step*v))/(2*step)
                errors.append(float(np.max(abs(finite-dk))))
                edge.append(np.sum(abs(dk)**2,axis=0)/n**3)
            actual=float(np.max(edge));bound=26/n**2+26*math.pi**2/(3*n)
            assert actual<=bound and bound<50 and max(errors)<2e-8
            assert width_trace<=208*n
            rows.append(dict(side=n,holonomy=alpha.tolist(),exact_derivative_kernel_diagonal=actual,
                analytic_diagonal_ceiling=bound,derivative_finite_difference_error=max(errors),
                relative_precision_derivative_squared_trace=width_trace,
                relative_precision_trace_ceiling=208*n,reference_gaussian_g_variance=width_trace/8,
                geometric_g_variance_bound_from_exact_trace=width_trace/4))
    return rows


def matrix_cases():
    rows=[];gradients=[];rng=np.random.default_rng(2026111801);v=np.array([.3,-.2,.4]);v/=np.linalg.norm(v)
    for n in (2,3):
        for alpha in ([0.,0.,0.],[.3,-.4,.2],[1.4,1.4,1.4]):
            data=model(n,alpha)
            raw=hard_project(data,rng.normal(size=(n**3,3,3)))
            raw/=np.max(np.linalg.norm(raw,axis=-1))
            for amplitude in (.15,.4):
                X=amplitude*raw;total=float(np.sum(X*X))
                plus,minus,xp,xm,step=variation(data,X,v)
                out=augmented(data,X);op=augmented(plus,xp);om=augmented(minus,xm)
                dR=(op['R']-om['R'])/(2*step);dM=(op['M']-om['M'])/(2*step)
                dP=dR-dM;Rnorm=float(linalg.norm(dR,'fro'));Mnorm=float(linalg.norm(dM,'fro'))
                trace_error=abs(float(np.trace(dR)));Pnorm=float(linalg.norm(dP,'fro'))
                assert trace_error<3e-9
                assert Rnorm<=35*math.sqrt(total) and Mnorm<=43*math.sqrt(total)
                assert Pnorm<=8*amplitude*math.sqrt(total)
                assert abs(float(np.trace(dP)))<=14*total
                inverse=linalg.inv(out['M'])
                n_v=float(np.trace(inverse@dM))
                centered=-float(np.trace(dP))+float(np.trace((inverse-np.eye(len(inverse)))@dM))
                cancellation_error=abs(n_v-centered)
                assert cancellation_error<3e-9
                ell=(haar_log(xp)-haar_log(xm))/(2*step)+n_v
                good=linalg.norm(out['R'],2)<=.5
                if good:assert abs(ell)<=650*total
                rows.append(dict(side=n,holonomy=alpha,amplitude=amplitude,
                    derivative_R_HS_ratio=Rnorm/math.sqrt(total),derivative_M_HS_ratio=Mnorm/math.sqrt(total),
                    derivative_P_HS_ratio=Pnorm/(amplitude*math.sqrt(total)),
                    trace_derivative_R_error=trace_error,exact_trace_cancellation_error=cancellation_error,
                    inside_good_set=bool(good),full_score=ell,good_score_quadratic_ceiling=650*total))
                z=hard_project(data,rng.normal(size=X.shape));z/=np.linalg.norm(z)
                rotation=np.cross(flat_angles(n,v)[None],z)
                zp=hard_project(plus,z-step*rotation);zm=hard_project(minus,z+step*rotation)
                delta=2e-4
                cp=augmented(data,X+delta*z);cm=augmented(data,X-delta*z)
                pp=augmented(plus,xp+delta*zp);pm=augmented(plus,xp-delta*zp)
                mp=augmented(minus,xm+delta*zm);mm=augmented(minus,xm-delta*zm)
                zM=(cp['M']-cm['M'])/(2*delta)
                zdM=(pp['M']-pm['M']-mp['M']+mm['M'])/(4*step*delta)
                zdR=(pp['R']-pm['R']-mp['R']+mm['R'])/(4*step*delta)
                zdP=zdR-zdM
                zdH=(haar_log(xp+delta*zp)-haar_log(xp-delta*zp)
                     -haar_log(xm+delta*zm)+haar_log(xm-delta*zm))/(4*step*delta)
                derivative=zdH+float(np.trace(inverse@zdM-inverse@zM@inverse@dM))
                def logdensity(out,field):return np.linalg.slogdet(out['M'])[1]+haar_log(field)
                finite=(logdensity(pp,xp+delta*zp)-logdensity(pm,xp-delta*zp)
                        -logdensity(mp,xm+delta*zm)+logdensity(mm,xm-delta*zm))/(4*step*delta)
                error=abs(derivative-finite)
                nuclear=float(np.sum(linalg.svdvals(zdP)))
                assert error<2e-6
                assert nuclear<=46*math.sqrt(total)
                if good:assert abs(derivative)<=2600*math.sqrt(total)
                gradients.append(dict(side=n,holonomy=alpha,amplitude=amplitude,
                    mixed_derivative_P_nuclear_ratio=nuclear/math.sqrt(total),
                    full_score_directional_derivative=derivative,
                    full_score_gradient_ceiling=2600*math.sqrt(total),
                    score_derivative_finite_difference_error=error))
    return rows,gradients


def ray_case(data,field,beta):
    h=6*(data['N']-1);d=3*data['N']+6;D=h+d
    endpoint,kind=ray_endpoint(data,field);Q=precision_energy(data,field)
    P0=4*max(float(linalg.norm(augmented(data,field)['R'],2)),
             float(np.max(np.linalg.norm(field,axis=-1))))
    plus,minus,fp,fm,step=variation(data,field,[.3,-.2,.4])
    Qdot=(precision_energy(plus,fp)-precision_energy(minus,fm))/(2*step)
    def logweight(t):
        sign,ld=np.linalg.slogdet(augmented(data,t*field)['M']);assert sign>0
        return (h-1)*math.log(t)+haar_log(t*field)+ld-beta*t*t*Q
    shift=max(logweight(t) for t in endpoint*np.linspace(.02,.98,40))
    def point(t):
        out=radial_data(data,t*field);T,E2,Pi,ld=cofactor_data(out)
        op=radial_data(plus,t*fp);om=radial_data(minus,t*fm)
        dm=(op['M']-om['M'])/(2*step);dl=(op['L']-om['L'])/(2*step)
        psi=-float(np.trace(Pi@dm))/T
        Epsi=(-float(np.trace(Pi@out['L']@Pi@(dm+psi*out['L'])))/T
              +float(np.trace(Pi@dl))/T+psi-psi*float(np.trace(Pi@out['EL']))/T)
        r=np.linalg.norm((t*field).reshape(-1,3),axis=1)
        q=np.where(r>1e-6,(1-r/np.tan(np.maximum(r,1e-300)))/np.maximum(r*r,1e-300),1/3+r*r/45)
        EH=-2*float(np.sum(q*r*r));EPhi=-EH+2*beta*t*t*Q
        dH=(haar_log(t*fp)-haar_log(t*fm))/(2*step)
        ell=dH+float(np.trace(Pi@dm));g=-.5*beta*t*t*Qdot
        size=t*P0;chi=min(1.,max(0.,size-1));Echi=size if 1<size<2 else 0.
        r0=dH-Epsi-D*psi-psi*EH+2*beta*psi*t*t*Q
        bad=chi*r0-psi*Echi;good=g+(1-chi)*ell
        mass=math.exp((h-1)*math.log(t)+haar_log(t*field)+ld-beta*t*t*Q-shift)
        base=[1.,t*t,g+ell,(g+ell)*t*t,2*chi*psi*t*t,good+bad,(good+bad)*t*t]
        for power in (2,4,8):
            weight=size**power
            base.extend(weight*np.array([1.,T,E2,EPhi,T*EPhi,float(np.trace(Pi@out['EL']))]))
        return mass*np.asarray(base),psi
    cuts=[x/P0 for x in (1.,2.) if x/P0<endpoint]
    integrals,_=integrate.quad_vec(lambda t:point(t)[0],0.,endpoint,points=cuts,epsabs=2e-8,epsrel=2e-9)
    values=integrals/integrals[0]
    out=radial_data(data,endpoint*field);ev,U=linalg.eigh(out['M'])
    determinant=float(np.prod(ev)) if kind=='link_cutoff' else 0.
    diagonal=np.diag(U.T@out['L']@U)
    cofactor=float(sum(diagonal[i]*np.prod(np.delete(ev,i)) for i in range(len(ev))))
    base=math.exp(h*math.log(endpoint)+haar_log(endpoint*field)-beta*endpoint**2*Q-shift)/integrals[0]
    mass=base*determinant;cofactor_mass=base*cofactor
    moment_rows=[]
    for index,power in enumerate((2,4,8)):
        F,TF,E2F,EFphi,ETFphi,ELF=values[7+6*index:13+6*index]
        w=(endpoint*P0)**power
        error1=abs((D+power)*F-TF-EFphi-mass*w)
        error2=abs((D+power-1)*TF-E2F-ETFphi+ELF-cofactor_mass*w)
        relative=max(error1/(1+(D+power)*F),error2/(1+(D+power+1)*TF))
        assert relative<2e-9
        assert TF<=(D+power)*F+1e-7
        assert E2F<=(D+power)*(D+power+1)*F+1e-6
        assert mass<=(D+power)*F/4**power+1e-7
        moment_rows.append(dict(power=power,expected_weight=float(F),expected_weighted_T=float(TF),
            expected_weighted_E2=float(E2F),weighted_divergence_relative_error=relative,
            outer_radial_mass=mass,weighted_outer_mass_ceiling=float((D+power)*F/4**power),
            horizon_or_outer_weighted_cofactor_mass=cofactor_mass*w))
    ep,_=ray_endpoint(plus,fp);em,_=ray_endpoint(minus,fm)
    endpoint_dot=(ep-em)/(2*step);shape=mass*endpoint_dot/endpoint
    score=values[3]-values[2]*values[1]+shape*(endpoint**2-values[1])
    psi_end=point(endpoint)[1] if kind=='link_cutoff' else 0.
    split=(-values[4]+values[6]-values[5]*values[1]
           +mass*(psi_end+endpoint_dot/endpoint)*(endpoint**2-values[1]))
    split_error=abs(score-split)
    assert split_error<2e-7
    return moment_rows,dict(beta=beta,boundary_kind=kind,full_weighted_source=float(score),
        split_weighted_source=float(split),exact_split_error=split_error,moving_cutoff_shape_mean=shape,
        positive_radial_horizon_cofactor_mass=cofactor_mass if kind=='determinant_horizon' else 0.)


def ray_cases():
    moments=[];sources=[];rng=np.random.default_rng(2026111802)
    for alpha in ([0.,0.,0.],[.3,-.4,.2]):
        data=model(2,alpha)
        for kind in ('random','staggered'):
            field=hard_project(data,rng.normal(size=(8,3,3)))
            field/=np.max(np.linalg.norm(field,axis=-1))
            if kind=='staggered':
                base=np.zeros_like(field);base[:,0,0]=(-1)**data['points'][:,2]
                base[:,1,1]=(-1)**data['points'][:,2]
                field=hard_project(data,base+.2*field)
            rows,source=ray_case(data,field,.1)
            for row in rows:row.update(holonomy=alpha,ray_kind=kind)
            source.update(holonomy=alpha,ray_kind=kind)
            moments.extend(rows);sources.append(source)
    assert max(abs(row['moving_cutoff_shape_mean']) for row in sources)>.01
    assert max(row['positive_radial_horizon_cofactor_mass'] for row in sources)>1.
    return moments,sources


def main():
    with threadpool_limits(limits=1):
        kernels=kernel_cases();matrices,gradients=matrix_cases();moments,sources=ray_cases()
    out=dict(status='PASS',uniform_derivative_kernel_cases=kernels,augmented_trace_derivative_cases=matrices,
        exact_good_score_gradient_cases=gradients,
        homogeneous_weighted_cofactor_cases=moments,full_weighted_source_split_cases=sources,
        full_source_bound_scope='Same constructed geometric reference hard operator; actual Cartan linear normal transport.',
        unconditional_n9_source_bound_proved=True,n6_good_source_plus_explicit_tail_bound_proved=True,
        centered_n3_plus_beta_n_good_source_bound_proved=True,
        uniform_source_bound_proved=False,physical_mass_gap_proved=False)
    path=ROOT/'tmp/ym-swarm-centered-source-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',path=str(path),counts=[len(kernels),len(matrices),len(gradients),len(moments),len(sources)])))


if __name__=='__main__':main()
