#!/usr/bin/env python3
"""Actual-word conditional algebra, cell parity, and continuous SU2 ledger tests."""
import itertools,json,math
from pathlib import Path
import numpy as np
from scipy import integrate,optimize,linalg
from threadpoolctl import threadpool_limits

ROOT=Path(__file__).resolve().parents[1];RNG=np.random.default_rng(20261116201)


def center_model(beta):
    states=np.array(list(itertools.product((-1.,1.),repeat=8)))
    # Eight original parallel links on a periodic row: eight two-link faces and32 one-link faces.
    free=[((0,0,i,0),1) for i in range(8)];index={e:i for i,e in enumerate(free)}
    def step(v,mu,d=1):
        w=list(v);w[mu]=(w[mu]+d)%8;return tuple(w)
    faces={}
    for v,mu in free:
        for nu in range(4):
            if nu==mu:continue
            a,b=sorted((mu,nu))
            for base in (v,step(v,nu,-1)):
                faces[base,a,b]=[(base,a),(step(base,a),b),(step(base,b),a),(base,b)]
    assert len(faces)==40
    original=np.zeros(len(states));counts={}
    for word in faces.values():
        ids=[index[e] for e in word if e in index];counts[len(ids)]=counts.get(len(ids),0)+1
        original+=1-np.prod(states[:,ids],axis=1)
    formula=np.sum(1-states*np.roll(states,-1,axis=1),axis=1)+4*np.sum(1-states,axis=1)
    assert counts=={1:32,2:8} and np.max(np.abs(original-formula))==0
    prob=np.exp(-beta*(original-original.min()));prob/=prob.sum()
    def proj(j):
        q=np.zeros((len(states),len(states)))
        for i,s in enumerate(states):
            same=np.all(np.delete(states,j,axis=1)==np.delete(s,j),axis=1)
            q[i,same]=prob[same]/prob[same].sum()
        return q
    return states,prob,proj(1),proj(2)


def reflect_values(v,states):
    lookup={tuple(s):i for i,s in enumerate(states)}
    inds=[lookup[tuple(s[::-1])] for s in states]
    return np.conj(v[inds])


def local_budget_cases():
    rows=[]
    for beta in (.05,.2,.7):
        s,p,q1,q2=center_model(beta)
        f=s[:,0]+.3*s[:,1]*s[:,2]+.2j*s[:,3]+.4
        moment=lambda v:np.dot(p,v*reflect_values(v,s))
        before=moment(f)
        g1=np.diag((s[:,0]>0).astype(float));g2=np.diag((s[:,3]>0).astype(float));eye=np.eye(len(s))
        h1=g1@q1+eye-g1;h2=g2@q2+eye-g2
        assert np.max(np.abs(h1@h1-h1))<1e-13 and np.max(np.abs(p@h1-p))<1e-13
        words=[q1,q2@q1,q1@q2@q1@q2,h2@h1@q2@q1]
        errors=[abs(moment(w@f)-before) for w in words]
        mix=.35*words[1]+.65*words[3]
        errors.append(abs(moment(mix@f)-before))
        innovation=f-q1@f;null=abs(moment(innovation))
        assert max(errors)<2e-13 and null<2e-13
        comm=float(linalg.norm(q1@q2-q2@q1,2));assert comm>0
        real=s[:,0]*s[:,1];innov=real-q1@real
        positive=np.maximum(innov,0);positive_root=abs(moment(positive))**.5
        assert positive_root>0 and abs(moment(innov))<3e-13
        rows.append(dict(scope='Finite center-Haar model with all40 original4D touching plaquettes',beta=beta,
                         Euclidean_matrix_commutator_norm_nonzero_diagnostic=comm,
                         replicated_complex_moment=complex(before).__repr__(),
                         max_word_guarded_mixture_budget_error=max(errors),
                         innovation_root_squared=null,
                         positive_mask_of_zero_budget_innovation_root=positive_root))
    return rows


def ledger_cases():
    rows=[]
    for beta in (.05,.25,.6):
        s,p,q1,q2=center_model(beta);eye=np.eye(len(s))
        qq=[q1,q2,q1,q2,q1]
        bb=[np.diag((s[:,0]<0).astype(float)),np.diag((s[:,3]<0).astype(float))]*3;bb=bb[:5]
        hh=[(eye-b)@q+b for q,b in zip(qq,bb)]
        def word(items):
            ans=eye.copy()
            for a in items:ans=a@ans
            return ans
        actual=word(qq)-word(hh);rhs=np.zeros_like(actual)
        f=RNG.normal(size=len(s))+1j*RNG.normal(size=len(s));g=RNG.normal(size=len(s))+1j*RNG.normal(size=len(s))
        bounds=[];terms=[]
        for j in range(5):
            future=word(hh[j+1:]);past=word(qq[:j])
            term=-future@bb[j]@(eye-qq[j])@past;rhs+=term
            fj=future.conj().T@(p*f)/p
            gj=past@g
            aa=bb[j]@(eye-qq[j])@fj;cc=bb[j]@(eye-qq[j])@gj
            bound=np.sqrt(np.dot(p,np.abs(aa)**2)*np.dot(p,np.abs(cc)**2))
            val=abs(np.vdot(f,p*(term@g)));assert val<=bound+1e-12
            bounds.append(float(bound));terms.append(float(val))
        error=float(np.max(np.abs(actual-rhs)));assert error<2e-13
        # A guard reading the updated link is generally not stationary.
        inside=np.diag((s[:,1]>0).astype(float));badguard=inside@q1+eye-inside
        imbalance=float(np.linalg.norm(p@badguard-p,1));assert imbalance>0
        rows.append(dict(beta=beta,steps=5,noncommuting_exact_ledger_error=error,
                         actual_weighted_terms=terms,innovation_Cauchy_bounds=bounds,
                         inside_reading_guard_stationarity_error=imbalance))
    return rows


def parity_cases():
    rows=[]
    for b,q in ((2,2),(3,2),(3,3),(2,4),(5,5)):
        maxerr=0;trials=0
        for _ in range(120):
            r=RNG.integers(q,size=4);i=RNG.integers(4,size=4);x=RNG.integers(b,size=4)
            er=r%2;ei=i%2;j=q*i+r+ei*(q-1-2*r)
            small0=b*r+np.where(er==1,b-1-x,x)
            larger=q*b*i+np.where(ei==1,q*b-1-small0,small0)
            smallcopy=b*j+np.where(j%2==1,b-1-x,x)
            maxerr=max(maxerr,int(np.max(np.abs(larger-smallcopy))))
            assert np.all(j%2==(r+i)%2)
            assert int(np.sum(j%2))%2==(int(np.sum(er))+int(np.sum(ei)))%2
            trials+=1
        assert maxerr==0
        rows.append(dict(small_side=b,integer_ratio=q,arbitrary_complex_source=True,
                         trials=trials,position_error=maxerr,reflection_and_conjugation_parity='exact'))
    return rows


def continuous_bad_probability(beta,eta,theta):
    a=1+5*math.cos(theta);b=5*math.sin(theta);rho=math.hypot(a,b)
    def weight(phi):
        si=math.sin(phi);xx=beta*b*si
        angular=math.sinh(xx)/xx if abs(xx)>1e-9 else 1+xx*xx/6
        return si*si*math.exp(beta*a*math.cos(phi)-beta*rho)*angular
    cutoff=2*math.asin(eta/2)
    den=integrate.quad(weight,0,math.pi,epsabs=1e-13,epsrel=2e-11)[0]
    num=integrate.quad(weight,cutoff,math.pi,epsabs=1e-13,epsrel=2e-11)[0]
    return num/den


def original_commutator_cases():
    rows=[]
    for beta,eta in ((4.,1.),(12.,.6),(40.,.4)):
        threshold=4/(9*eta*eta)*math.log(192/eta**3);assert beta>threshold
        p0=continuous_bad_probability(beta,eta,0.);p1=continuous_bad_probability(beta,eta,math.pi)
        assert p0<.5<p1
        angle=optimize.brentq(lambda t:continuous_bad_probability(beta,eta,t)-.5,0,math.pi,xtol=1e-12)
        median=continuous_bad_probability(beta,eta,angle)
        norm=math.sqrt(median*(1-median));assert abs(norm-.5)<1e-12
        upper0=96/eta**3*math.exp(-2.25*beta*eta**2)
        upper1=96/eta**3*math.exp(-(8-2.5*eta**2)*beta)
        assert p0<=upper0+1e-12 and 1-p1<=upper1+1e-12
        rows.append(dict(scope='Continuous original SU2 six-staple conditional, target staple fixedI',
                         beta=beta,eta=eta,rigorous_onset=threshold,
                         flat_outside_bad_probability=p0,frustrated_outside_bad_probability=p1,
                         intermediate_staple_angle=angle,conditional_median=median,
                         exact_conditional_commutator_norm=norm,
                         actual_probability_vs_operator_scope='Stationary rarity does not change this essential norm'))
    return rows


def main():
    with threadpool_limits(limits=1):
        groups=dict(source_budgets=local_budget_cases(),noncommuting_ledger=ledger_cases(),
                    aligned_reflection_parity=parity_cases(),original_rare_mask_commutator=original_commutator_cases())
    out=dict(status='PASS',cases=sum(map(len,groups.values())),groups=groups,
             physical_gap_claim=False,retained_source_contraction_proved=False)
    path=ROOT/'tmp/ym-physical-propagation-ledger-diagnostic.json';path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',cases=out['cases'],diagnostic=str(path))))

if __name__=='__main__':main()
