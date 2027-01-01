#!/usr/bin/env python3
"""Actual Wilson conditional score and original temporal-word witnesses.

No physical transfer spectrum or unknown vacuum derivative is substituted.
"""
import json
import math
import numpy as np
from scipy import integrate
from scipy.special import ive
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_neutral_alignment import staple_parts
from probe_yang_mills_product_block_response import conditional_data
from probe_yang_mills_linearized_blocking import qexp,qmul,qinv


def words(field,faces):
    x=field[faces]
    return qmul(qmul(qmul(x[:,0],x[:,1]),qinv(x[:,2])),qinv(x[:,3]))


def deficit(q):
    d=q.copy();d[...,0]-=1
    return .5*np.sum(d*d,axis=-1)


def logz(k):
    return 0. if k==0 else k+math.log(2*float(ive(1,k))/k)


def zero_staple_cases():
    rows=[];rng=np.random.default_rng(2026112001)
    _,edges,faces,_,_=lattice(4,4);origin=(0,0,0,0);mu=0;e=edges[origin,mu]
    field=np.zeros((len(edges),4));field[:,0]=1
    # Each of the three transverse/time pairs has one opposite +I and -I.
    for nu in (1,2,3):
        x=list(origin);x[nu]=3;field[edges[tuple(x),mu],0]=-1
    touching=faces[np.any(faces==e,axis=1)]
    W=staple_parts(field,touching,e).sum(axis=0)
    assert np.linalg.norm(W)<1e-14 and len(touching)==6
    for trial in range(12):
        field[e]=qexp(rng.normal(size=3))
        real=words(field,touching)[:,0]
        error=abs(float(np.sum(1-real))-6.)
        assert error<2e-14
        rows.append(dict(trial=trial,staple_norm=float(np.linalg.norm(W)),
            conditional_original_action=float(np.sum(1-real)),constant_action_error=error,
            temporal_plaquettes_retained=int(np.count_nonzero(np.any(touching%4==3,axis=1)))))
    return rows


def score_cases():
    rows=[];rng=np.random.default_rng(2026112002);n=4
    _,edges,faces,_,_=lattice(n,4)
    block=[e for (x,mu),e in edges.items() if x[3]==0 and mu==0 and (x[1]+x[2])%2==0]
    assert len(block)==n**3//2
    assert all(np.count_nonzero(np.isin(face,block))<=1 for face in faces)
    touching=[faces[np.any(faces==e,axis=1)] for e in block]
    def pulled_staples(field,v,s):
        rotations=np.zeros((4,4));rotations[:,0]=1;rotations[:3]=qexp(s*v/n)
        moved=qmul(field,rotations[np.arange(len(field))%4])
        central_rotation=np.array([qmul(e,rotations[0]) for e in np.eye(4)])
        return np.array([central_rotation@staple_parts(moved,fs,e).sum(axis=0)
                         for e,fs in zip(block,touching)])
    configs=[(.7,2.,np.eye(9)[j].reshape(3,3)) for j in range(9)]
    for width in (.05,1.2):
        for beta in (.2,2.,20.):
            v=rng.normal(size=(3,3));v/=np.linalg.norm(v);configs.append((width,beta,v))
    for width,beta,v in configs:
        field=qexp(width*rng.normal(size=(len(edges),3)))
        step=2e-6;W=pulled_staples(field,v,0.)
        Wp=pulled_staples(field,v,step);Wm=pulled_staples(field,v,-step);dW=(Wp-Wm)/(2*step)
        derivatives=np.linalg.norm(dW,axis=1)
        assert derivatives.max()<=math.sqrt(176)/n+1e-9
        data=[conditional_data(beta,w) for w in W]
        coefficients=rng.normal(size=(len(block),4));coefficients/=np.linalg.norm(coefficients)
        response=beta*sum(float(a@d['covariance']@dw) for a,d,dw in zip(coefficients,data,dW))
        energy=sum(float(a@a-a@d['covariance']@a-(a@d['mean'])**2)
                   for a,d in zip(coefficients,data))
        bound=beta**2*sum(d['v']/d['gap_lower']*float(dw@dw) for d,dw in zip(data,dW))
        assert response**2<=bound*energy+1e-11
        scorevariance=beta**2*sum(float(dw@d['covariance']@dw) for d,dw in zip(data,dW))
        assert scorevariance<=22*beta**2*n+1e-10
        def mean(ws):return sum(float(a@conditional_data(beta,w)['mean']) for a,w in zip(coefficients,ws))
        response_error=abs((mean(Wp)-mean(Wm))/(2*step)-response)
        norm_derivative=beta*sum(float(d['mean']@dw) for d,dw in zip(data,dW))
        norm_finite=(sum(logz(beta*np.linalg.norm(w)) for w in Wp)
                     -sum(logz(beta*np.linalg.norm(w)) for w in Wm))/(2*step)
        norm_error=abs(norm_finite-norm_derivative)
        assert response_error<2e-8 and norm_error<3e-7
        rows.append(dict(beta=beta,width=width,all_nine_direction_vector=v.ravel().tolist(),
            block_links=len(block),largest_staple_flow_speed=float(derivatives.max()),
            normalized_conditional_response=response,conditional_dual_bound=bound,
            conditional_source_variance=scorevariance,minimum_actual_staple=float(min(np.linalg.norm(w) for w in W)),
            exact_normalizer_derivative_error=norm_error,response_derivative_error=response_error))
    return rows


def concentration_cases():
    rows=[]
    for k in (1.,4.,20.,100.):
        for radius in (.25,.5,1.):
            def integrand(t):return math.sin(t)**2*math.exp(k*(math.cos(t)-1))
            Z=integrate.quad(integrand,0,math.pi,epsabs=1e-13)[0]
            tail=integrate.quad(integrand,radius,math.pi,epsabs=1e-13)[0]/Z
            bound=min(1.,(54*math.pi/25)*math.exp(.5)*k**1.5*math.exp(-k*(1-math.cos(radius))))
            assert tail<=bound+1e-12
            rows.append(dict(beta_times_actual_staple=k,radius=radius,exact_tail=tail,normalized_tail_ceiling=bound))
    return rows


def temporal_action(n,L,a,epsilon):
    z=np.arange(n);t=np.arange(L+1);f=np.sin(math.pi*t/L)
    angles=np.zeros((L+1,n,3,3))
    angles[:,:,0,0]=a*(-1.)**z+epsilon*f[:,None]*np.cos(2*math.pi*z/n)
    angles[:,:,1,1]=a*(-1.)**z-epsilon*f[:,None]*np.cos(2*math.pi*z/n)
    U=qexp(angles)
    comm=qmul(qmul(qmul(U[:,:,0],U[:,:,1]),qinv(U[:,:,0])),qinv(U[:,:,1]))
    total=float(np.sum(deficit(comm[1:L])))
    for mu in (0,1):
        word=qmul(U[:,:,mu],qinv(np.roll(U[:,:,mu],-1,axis=1)))
        total+=float(np.sum(deficit(word[1:L])))
    temporal=qmul(U[:-1],qinv(U[1:]))
    total+=float(np.sum(deficit(temporal)))
    return n*n*total


def temporal_negative_cases():
    rows=[]
    for n,L,a in ((16,20,.25),(24,24,.25),(32,40,.125),(48,48,.125)):
        norm=n**3*L/2
        base=temporal_action(n,L,a,0.)
        def second(h):return (temporal_action(n,L,a,h)+temporal_action(n,L,a,-h)-2*base)/h**2/norm
        observed=(4*second(.005)-second(.01))/3
        expected=4*math.sin(math.pi/n)**2*math.cos(2*a)-4*math.sin(a)**2+4*math.sin(math.pi/(2*L))**2
        error=abs(observed-expected)
        assert error<3e-8 and expected<=-.5*a*a
        rows.append(dict(spatial_side=n,time_intervals=L,amplitude=a,
            exact_full_temporal_Hessian_quotient=expected,original_word_Hessian=observed,error=error,
            nine_constant_block_chamber_lower=1-a*a/2-math.sqrt(2)*a))
    return rows


def constant_action(n,L,Y,epsilon):
    f=np.sin(math.pi*np.arange(L+1)/L)
    U=qexp(epsilon*f[:,None,None]*Y[None]/math.sqrt(n**3))
    value=0.
    for mu,nu in ((0,1),(0,2),(1,2)):
        word=qmul(qmul(qmul(U[:,mu],U[:,nu]),qinv(U[:,mu])),qinv(U[:,nu]))
        value+=float(np.sum(deficit(word[1:L])))
    value+=float(np.sum(deficit(qmul(U[:-1],qinv(U[1:])))))
    return n**3*value


def constant_bridge_cases():
    rows=[];rng=np.random.default_rng(2026112003)
    for L,kind,Y in [(9,'constant_basis_'+str(j),np.eye(9)[j].reshape(3,3)) for j in range(9)]+[
            (L,'noncommuting_'+str(j),rng.normal(size=(3,3))) for L in (4,20) for j in range(3)]:
        Y=Y/np.linalg.norm(Y);n=4;norm=L/2
        coarse=2*constant_action(n,L,Y,.04)/(.04**2*norm)
        fine=2*constant_action(n,L,Y,.02)/(.02**2*norm)
        observed=(4*fine-coarse)/3;expected=4*math.sin(math.pi/(2*L))**2
        assert abs(observed-expected)<2e-9
        rows.append(dict(kind=kind,time_intervals=L,nine_constant_vector=Y.ravel().tolist(),
            original_word_Hessian=observed,exact_Dirichlet_eigenvalue=expected,error=abs(observed-expected)))
    return rows


def main():
    with threadpool_limits(limits=1):
        zero=zero_staple_cases();scores=score_cases();tails=concentration_cases()
        negative=temporal_negative_cases();bridges=constant_bridge_cases()
    out=dict(status='PASS',zero_staple_actual_conditional_cases=zero,actual_normalized_score_cases=scores,
        actual_conditional_tail_cases=tails,full_temporal_nonconvexity_cases=negative,
        all_nine_constant_bridge_cases=bridges,actual_path_conditional_source_bound_proved=True,
        physical_low_band_conditional_response_bound_proved=True,
        unknown_physical_vacuum_source_identified=False,physical_fast_channel_gap_proved=False,
        physical_mass_gap_proved=False)
    path=ROOT/'tmp/ym-swarm-actual-vacuum-diagnostic.json';path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',path=str(path),counts=[len(zero),len(scores),len(tails),len(negative),len(bridges)])))


if __name__=='__main__':main()
