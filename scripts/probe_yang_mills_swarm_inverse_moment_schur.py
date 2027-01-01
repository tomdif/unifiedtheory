#!/usr/bin/env python3
"""Full source Schur inverses, generated moments and actual finite bridges."""
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT


def positive_pseudoinverse(A):
    values,frame=linalg.eigh(A)
    keep=values>1e-10
    return (frame[:,keep]/values[keep])@frame[:,keep].T


def raw_source_checks():
    rng=np.random.default_rng(202611161031);rows=[]
    for dimension in (6,10,14):
        rank=dimension//2
        for trial in range(3):
            frame,_=linalg.qr(rng.normal(size=(dimension,dimension)))
            values=np.concatenate(([0.],rng.uniform(.08,.9,dimension-1)))
            A=(frame*values)@frame.T;h=frame[:,0]
            Ai=(frame[:,1:]/values[1:])@frame[:,1:].T
            Pi=np.eye(dimension)-np.outer(h,h)
            A00=A[:rank,:rank];B=A[:rank,rank:];D=A[rank:,rank:]
            Di=linalg.inv(D);mu=float(linalg.eigvalsh(D)[0])
            K=Di@B.T;S=A00-B@Di@B.T;E=np.vstack((np.eye(rank),-K))
            Z=E.T@E;ze,zv=linalg.eigh(Z)
            Zhalf=(zv*np.sqrt(ze))@zv.T;Zihalf=(zv/np.sqrt(ze))@zv.T
            J=E@Zihalf;Gamma=Zihalf@S@Zihalf;Gi=positive_pseudoinverse(Gamma)
            QDiQ=np.zeros_like(A);QDiQ[rank:,rank:]=Di
            R=Pi@QDiQ@Pi
            full=J@Gi@J.T+R
            identity_error=float(linalg.norm(Ai-full,2))
            assert identity_error<8e-11
            assert linalg.eigvalsh(R)[0]>-1e-12
            assert linalg.eigvalsh(Pi/mu-R)[0]>-1e-11
            eta=h[:rank];zeta=h[rank:]
            assert np.linalg.norm(E@eta-h)<1e-12
            assert abs(eta@Z@eta-1)<1e-12
            assert np.linalg.norm(J@(Zhalf@eta)-h)<1e-12
            g=Pi@rng.normal(size=dimension);g/=np.linalg.norm(g)
            q=g[rank:];r=E.T@g;rt=J.T@g
            susceptibility=float(g@Ai@g)
            decomposition=float(q@Di@q+rt@Gi@rt)
            assert abs(susceptibility-decomposition)<2e-11
            inverse=Ai@g
            assert abs(np.linalg.norm(inverse)-np.linalg.norm(Gi@rt))<=1/mu+1e-12
            # Both equivalent recurrences are compared to full inverse
            # powers, including the nonzero raw-vacuum subtraction.
            current=g.copy();Si=positive_pseudoinverse(S)
            recurrence_error=0.;centering_terms=[]
            for j in range(4):
                rj=E.T@current;qj=current[rank:];uj=Si@rj
                kappa=float(eta@(Z@uj-B@Di@Di@qj))
                raw=E@uj+np.concatenate((np.zeros(rank),Di@qj))-h*kappa
                abstract=J@Gi@(J.T@current)+R@current
                expected=Ai@current
                recurrence_error=max(recurrence_error,float(np.linalg.norm(raw-expected)),
                                      float(np.linalg.norm(abstract-expected)))
                next_r=Z@uj-B@Di@Di@qj-(Z@eta)*kappa
                next_q=Di@qj-K@uj-zeta*kappa
                assert np.linalg.norm(E.T@expected-next_r)<1e-7
                assert np.linalg.norm(expected[rank:]-next_q)<1e-7
                centering_terms.append(kappa);current=expected
            assert recurrence_error<1e-7
            regularized=[]
            for u in (.03,.2,1.):
                Du=D+u*np.eye(dimension-rank);Dui=linalg.inv(Du)
                Su=A00+u*np.eye(rank)-B@Dui@B.T
                ru=g[:rank]-B@Dui@q;vu=linalg.solve(Su,ru)
                direct=linalg.solve(A+u*np.eye(dimension),g)
                Rg=float(g@direct)
                grouped=float(q@Dui@q+ru@vu)
                Z_u=np.eye(rank)+B@Dui@Dui@B.T
                second=float(q@Dui@Dui@q+vu@Z_u@vu-2*vu@B@Dui@Dui@q)
                assert abs(grouped-Rg)<2e-12
                assert abs(second-direct@direct)<2e-11
                def value(v):return float(g@linalg.solve(A+v*np.eye(dimension),g))
                def derivative(step):return -(value(u+step)-value(u-step))/(2*step)
                observed=(4*derivative(5e-5)-derivative(1e-4))/3
                assert abs(observed-second)<2e-7
                regularized.append(dict(regularization=u,full_susceptibility=Rg,
                                        second_inverse_moment=second,finite_difference=observed))
            rows.append(dict(dimension=dimension,trial=trial,raw_vacuum_tail=float(np.linalg.norm(zeta)),
                             fast_gap=mu,full_inverse_identity_error=identity_error,
                             susceptibility=susceptibility,generated_source_recurrence_error=recurrence_error,
                             raw_vacuum_centering_terms=centering_terms,regularized_checks=regularized))
    return rows


def conditional_bridge_checks():
    rows=[]
    for e in (.125,.05,.01,.002,.0004,.00008):
        pi=np.array([(1-e)/2,(1-e)/2,e]);h=np.sqrt(pi)
        P=np.array([[1-1.5*e,.5*e,e],[.5*e,1-1.5*e,e],[(1-e)/2,(1-e)/2,e]])
        T=h[:,None]*P/h[None,:]
        v=np.array([1.,-1.,0.])/math.sqrt(2)
        Pi=np.eye(3)-np.outer(h,h);V=np.outer(v,v);W=Pi-V
        assert P.min()>0 and np.linalg.norm(P@np.ones(3)-1)<2e-15
        assert np.linalg.norm(T-(np.outer(h,h)+(1-2*e)*V))<3e-15
        A=np.eye(3)-T;A2=np.eye(3)-T@T
        Ai=V/(2*e)+W;A2i=V/(4*e*(1-e))+W
        # Build the actual pi-conditional projection from its partition.
        E=np.zeros((3,3))
        for cell in ((0,2),(1,)):
            for x in cell:E[x,list(cell)]=pi[list(cell)]/pi[list(cell)].sum()
        Q=np.eye(3)-h[:,None]*E/h[None,:]
        q=np.array([math.sqrt(2*e/(1+e)),0.,-math.sqrt((1-e)/(1+e))])
        assert np.linalg.norm(Q-np.outer(q,q))<3e-15
        assert linalg.eigvalsh(A-(2/3)*Q)[0]>-3e-14
        M1=float(q@Ai@q);M2=float(q@Ai@Ai@q)
        assert abs(M1-3/(2*(1+e)))<1e-11
        assert abs(M2-(1/(4*e)+1)/(1+e))<1e-8
        for u in (.001,.1,1.):
            value=float(q@linalg.solve(A+u*np.eye(3),q))
            assert value<=1/(2/3+u)+2e-11
        # Independently integrate both neighbors and the actual central
        # conditional bridge; no proposed rational coefficient is used.
        C=np.zeros((3,3));C[1,1]=1
        for x in (0,2):
            for y in (0,2):
                for a in range(3):
                    for b in range(3):
                        den=sum(P[a,z]*P[z,b] for z in (0,2))
                        C[x,y]+=P[x,a]*P[x,b]*P[a,y]*P[y,b]/den
        ell=float(C[0,2]+C[2,0])
        rational=(416*e**6-944*e**5+521*e**4+176*e**3-134*e**2-82*e+48)/(3*(e-2)*(5*e-4)*(7*e*e-10*e+4))
        assert abs(ell-rational)<3e-15 and .5<=ell<=1
        L=np.eye(3)-h[:,None]*C/h[None,:]
        assert np.linalg.norm(L-ell*Q)<4e-15
        assert linalg.eigvalsh(A2-L)[0]>-3e-14
        f=np.array([0.,0.,h[2]]);g=Q@f;gpath=L@f
        assert np.max(abs(g/h))<=1
        moment3=float(g@Ai@Ai@Ai@g)
        expected3=e*(1-e)/(1+e)**2*(e/(2*e)**3+1)
        assert abs(moment3-expected3)<=2e-8*expected3
        path3=float(gpath@A2i@A2i@A2i@gpath)
        expected_path3=ell*ell*e*(1-e)/(1+e)**2*(e/(4*e*(1-e))**3+1)
        assert abs(path3-expected_path3)<=2e-8*expected_path3
        path1=float(gpath@A2i@gpath);bound=float(f@L@f)
        assert path1<=bound+2e-14
        rows.append(dict(epsilon=e,global_innovation_constant=2*(1+e)/3,
                         normalized_source_first_moment=M1,normalized_source_second_moment=M2,
                         actual_bridge_innovation_coefficient=ell,
                         bounded_conditional_source_third_moment=moment3,
                         bounded_path_source_third_moment=path3,
                         epsilon_times_path_third_moment=e*path3,
                         path_susceptibility=path1,path_susceptibility_bound=bound))
    return rows


def main():
    with threadpool_limits(limits=1):
        raw=raw_source_checks();bridge=conditional_bridge_checks()
    result=dict(status='PASS',high_level_checks=len(raw)+len(bridge),
                scope='Exact source Schur identities and genuine finite conditional/ordinary bridge examples; no Wilson higher-moment bound is claimed.',
                raw_vacuum_source_inverses=raw,actual_conditional_bridge_counterexamples=bridge)
    dest=ROOT/'tmp'/'ym-swarm-inverse-moment-schur-diagnostic.json'
    dest.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],high_level_checks=result['high_level_checks'],diagnostic=str(dest)),indent=2))


if __name__=='__main__':main()
