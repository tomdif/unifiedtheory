#!/usr/bin/env python3
"""Full augmented radial/cofactor identities and moving weighted-source checks.

Ray quadrature keeps all augmented matrix blocks; it is a diagnostic of
the analytic identities, not a full-dimensional numerical integration.
"""
import json
import math
import numpy as np
from scipy import integrate, linalg, optimize
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_swarm_nonflat_measure import model, augmented, haar_log
from probe_yang_mills_flat_quotient_geometry import hard_project, flat_angles
from probe_yang_mills_holonomy_chamber import background


def radial_data(data,X):
    out=augmented(data,X);blocks=[];derivatives=[]
    qco=[1/3,1/45,2/945,1/4725,2/93555,1382/638512875]
    for x in X.reshape(-1,3):
        t=float(x@x);r=math.sqrt(t);J=t*np.eye(3)-np.outer(x,x)
        if r<.05:
            q=sum(c*t**k for k,c in enumerate(qco))
            a=sum((1+2*k)*c*t**k for k,c in enumerate(qco))
        else:
            q=(1-r/math.tan(r))/t
            a=1/math.sin(r)**2-1/t
        blocks.append(np.eye(3)+a*J)
        derivatives.append(2*(1+a*t)*q*J)
    L=data['V'].T@linalg.block_diag(*blocks)@data['V']
    EL=data['V'].T@linalg.block_diag(*derivatives)@data['V']
    out.update(L=L,EL=EL)
    return out


def cofactor_data(out):
    M,L=out['M'],out['L']
    ev,U=linalg.eigh(M)
    assert ev[0]>0
    root=U/np.sqrt(ev)
    mu=linalg.eigvalsh(root.T@L@root)
    T=float(mu.sum())
    E2=float(2*np.dot(mu,np.cumsum(mu)-mu))
    inverse=(U/ev)@U.T
    return T,E2,inverse,float(np.log(ev).sum())


def precision_energy(data,X):
    n,N=data['n'],data['N'];old=background(n,data['alpha'])
    modes=np.fft.fftn(X.reshape(n,n,n,9),axes=(0,1,2),norm='ortho').reshape(N,9)
    total=0.
    for k in range(1,N):
        ev,U=linalg.eigh(old['covariance'][k]);keep=ev>1e-11
        components=U[:,keep].conj().T@modes[k]
        total+=float(np.sum(abs(components)**2/(2*ev[keep])))
    return total


def variation(data,X,direction,step=2e-4):
    n=data['n'];v=np.asarray(direction)
    plus=model(n,data['alpha']+step*v);minus=model(n,data['alpha']-step*v)
    rotation=np.cross(flat_angles(n,v)[None],X)
    xp=hard_project(plus,X-step*rotation)
    xm=hard_project(minus,X+step*rotation)
    return plus,minus,xp,xm,step


def differential_cases():
    rows=[];rng=np.random.default_rng(2026111723)
    for n in (2,3):
        for alpha in ([0.,0.,0.],[.3,-.4,.2]):
            data=model(n,alpha)
            X=hard_project(data,rng.normal(size=(n**3,3,3)))
            X*=.3/np.max(np.linalg.norm(X,axis=-1))
            direction=np.array([.4,-.7,.2]);direction/=np.linalg.norm(direction)
            plus,minus,xp,xm,step=variation(data,X,direction)
            out=radial_data(data,X);op=radial_data(plus,xp);om=radial_data(minus,xm)
            dotM=(op['M']-om['M'])/(2*step);dotL=(op['L']-om['L'])/(2*step)
            T,E2,Pi,_=cofactor_data(out);psi=-float(np.trace(Pi@dotM))/T
            Er=(out['M']-out['L'])
            dt=2e-4
            finite=(augmented(data,(1+dt)*X)['M']-augmented(data,(1-dt)*X)['M'])/(2*dt)
            radial_error=float(np.max(abs(finite-Er)))
            EL_finite=(radial_data(data,(1+dt)*X)['L']-radial_data(data,(1-dt)*X)['L'])/(2*dt)
            L_error=float(np.max(abs(EL_finite-out['EL'])))
            Epsi=(-float(np.trace(Pi@out['L']@Pi@(dotM+psi*out['L'])))/T
                   +float(np.trace(Pi@dotL))/T+psi-psi*float(np.trace(Pi@out['EL']))/T)
            def psi_at(t):
                o=radial_data(data,t*X);tp,_,ip,_=cofactor_data(o)
                dm=(augmented(plus,t*xp)['M']-augmented(minus,t*xm)['M'])/(2*step)
                return -float(np.trace(ip@dm))/tp
            Epsi_finite=(psi_at(1+dt)-psi_at(1-dt))/(2*dt)
            psi_error=abs(Epsi-Epsi_finite)
            K=float(linalg.norm(dotM,2));J=float(linalg.norm(dotL,2))
            assert radial_error<3e-8 and L_error<3e-8 and psi_error<3e-7
            assert abs(psi)<=K+2e-12 and abs(Epsi)<=K*math.sqrt(E2)+J+3*K+2e-10
            assert K<=32*n*math.sqrt(3*n**3) and J<=16*math.sqrt(3*n**3)
            assert linalg.eigvalsh(out['L'])[0]>=1-2e-12
            assert linalg.eigvalsh(out['EL'])[0]>=-2e-12
            assert linalg.eigvalsh(2*out['L']-out['EL'])[0]>=-2e-12
            rows.append(dict(side=n,holonomy=alpha,radial_matrix_identity_error=radial_error,
                radial_L_identity_error=L_error,radial_ratio_derivative_error=psi_error,
                determinant_flux_ratio=psi,radial_ratio_derivative=Epsi,
                cofactor_T=T,distinct_cofactor_E2=E2,actual_M_parameter_norm=K,actual_L_parameter_norm=J))
    return rows


def ray_endpoint(data,field):
    cutoff=1/float(np.max(np.linalg.norm(field,axis=-1)))
    minimum=lambda t:float(linalg.eigvalsh(augmented(data,t*field)['M'])[0])
    if minimum(cutoff)>0:
        return cutoff,'link_cutoff'
    return optimize.brentq(minimum,0.,cutoff,xtol=2e-13),'determinant_horizon'


def ray_integrals(data,field,beta,var=None):
    N=data['N'];h=6*(N-1);d=3*N+6;D=h+d
    endpoint,kind=ray_endpoint(data,field);Q=precision_energy(data,field)
    if var:
        plus,minus,fp,fm,step=var
        Qdot=(precision_energy(plus,fp)-precision_energy(minus,fm))/(2*step)
    def logweight(t):
        M=augmented(data,t*field)['M'];sign,logdet=np.linalg.slogdet(M)
        assert sign>0
        return (h-1)*math.log(t)+haar_log(t*field)+logdet-beta*t*t*Q
    grid=endpoint*np.linspace(.02,.98,40)
    shift=max(logweight(t) for t in grid)
    def integrand(t):
        if t<=0:return np.zeros(11)
        X=t*field;out=radial_data(data,X);T,E2,Pi,logdet=cofactor_data(out)
        r=np.linalg.norm(X.reshape(-1,3),axis=1)
        q=np.where(r>1e-6,(1-r/np.tan(np.maximum(r,1e-300)))/np.maximum(r*r,1e-300),1/3+r*r/45)
        EH=-2*float(np.sum(q*r*r));EPhi=-EH+2*beta*t*t*Q
        mass=math.exp((h-1)*math.log(t)+haar_log(X)+logdet-beta*t*t*Q-shift)
        ell=g=0.
        if var:
            dm=(augmented(plus,t*fp)['M']-augmented(minus,t*fm)['M'])/(2*step)
            ell=(haar_log(t*fp)-haar_log(t*fm))/(2*step)+float(np.trace(Pi@dm))
            g=-.5*beta*t*t*Qdot
        return mass*np.array([1.,T,E2,EPhi,T*EPhi,float(np.trace(Pi@out['EL'])),ell,g,t*t,ell*t*t,g*t*t])
    integrals,error=integrate.quad_vec(integrand,0,endpoint,epsabs=2e-9,epsrel=2e-9)
    values=integrals/integrals[0]
    out=radial_data(data,endpoint*field);ev,U=linalg.eigh(out['M'])
    determinant=float(np.prod(ev)) if kind=='link_cutoff' else 0.
    diagonal=np.diag(U.T@out['L']@U)
    cofactor=float(sum(diagonal[i]*np.prod(np.delete(ev,i)) for i in range(len(ev))))
    base=math.exp(h*math.log(endpoint)+haar_log(endpoint*field)-beta*endpoint**2*Q-shift)/integrals[0]
    boundary1=base*determinant;boundary2=base*cofactor
    first_error=abs(D-values[1]-values[3]-boundary1)
    second_error=abs((D-1)*values[1]-values[2]-values[4]+values[5]-boundary2)
    assert values[1]<=D+3e-7 and values[2]<=D*(D+1)+3e-5
    assert first_error<3e-6 and second_error<3e-4
    return dict(endpoint=endpoint,boundary_kind=kind,values=values,logZ=math.log(integrals[0])+shift,
        boundary_radial_mass=boundary1,boundary_radial_cofactor_mass=boundary2,
        first_divergence_identity_error=first_error,second_divergence_identity_error=second_error,
        quadrature_error_estimate=float(error))


def ray_cases():
    rows=[];sources=[];rng=np.random.default_rng(2026111724)
    n=2
    for alpha in ([0.,0.,0.],[.3,-.4,.2]):
        data=model(n,alpha)
        for kind in ('random','staggered'):
            raw=rng.normal(size=(n**3,3,3))
            field=hard_project(data,raw)
            field/=np.max(np.linalg.norm(field,axis=-1))
            if kind=='staggered':
                points=data['points'];base=np.zeros_like(field)
                base[:,0,0]=(-1)**points[:,2];base[:,1,1]=(-1)**points[:,2]
                field=hard_project(data,base+.2*field)
            for beta in (.1,20.):
                var=variation(data,field,[.3,-.2,.4]) if beta==.1 else None
                result=ray_integrals(data,field,beta,var)
                values=result['values']
                rows.append(dict(side=n,holonomy=alpha,ray_kind=kind,beta=beta,
                    endpoint=result['endpoint'],boundary_kind=result['boundary_kind'],
                    expected_T=float(values[1]),expected_E2=float(values[2]),T_ceiling=72,E2_ceiling=72*73,
                    boundary_radial_mass=result['boundary_radial_mass'],
                    nonnegative_cofactor_boundary_mass=result['boundary_radial_cofactor_mass'],
                    first_divergence_identity_error=result['first_divergence_identity_error'],
                    second_divergence_identity_error=result['second_divergence_identity_error']))
                if var:
                    plus,minus,fp,fm,step=var
                    rp=ray_integrals(plus,fp,beta);rm=ray_integrals(minus,fm,beta)
                    logZdot=(rp['logZ']-rm['logZ'])/(2*step)
                    Edot=(rp['values'][8]-rm['values'][8])/(2*step)
                    endpoint_dot=(rp['endpoint']-rm['endpoint'])/(2*step)
                    shape=result['boundary_radial_mass']*endpoint_dot/result['endpoint']
                    normalization_error=abs(logZdot-values[6]-2*values[7]-shape)
                    # u=h0*t²: <h,partial u>/sqrt(Z)=E(g*t²).
                    source=values[9]+values[10]-(values[6]+values[7])*values[8]+shape*(result['endpoint']**2-values[8])
                    rhs=.5*logZdot*values[8]+Edot-.5*(values[6]+shape)*values[8]-source
                    projection_error=abs(values[10]-rhs)
                    assert normalization_error<2e-5 and projection_error<2e-5
                    sources.append(dict(side=n,holonomy=alpha,ray_kind=kind,beta=beta,boundary_kind=result['boundary_kind'],
                        moving_endpoint_velocity=endpoint_dot,moving_shape_mean=shape,
                        full_probability_score_normalization_error=normalization_error,
                        full_weighted_projection_source_error=projection_error))
    return rows,sources


def main():
    with threadpool_limits(limits=1):
        differential=differential_cases();rays,sources=ray_cases()
    # These must be appreciable so dropping or reversing the moving-cutoff
    # term and horizon cofactor flux would be detected by the identities.
    assert max(abs(row['moving_shape_mean']) for row in sources)>.01
    assert max(row['nonnegative_cofactor_boundary_mass'] for row in rays
               if row['boundary_kind']=='determinant_horizon')>1.
    out=dict(status='PASS',exact_augmented_differential_cases=differential,
        full_augmented_ray_cofactor_cases=rays,moving_ray_weighted_source_cases=sources,
        full_geometric_source_finite_volume_bound_proved=True,
        volume_uniform_source_bound_proved=False,physical_Wilson_operator_identified=False,
        physical_mass_gap_proved=False,
        diagnostic_scope='Ray quadrature of full matrices checks identities; all-dimensional moment/source bounds are analytical.')
    path=ROOT/'tmp/ym-swarm-jacobian-flux-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',path=str(path),counts=[len(differential),len(rays),len(sources)])))


if __name__=='__main__':
    main()
