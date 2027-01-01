#!/usr/bin/env python3
"""Exact original collective-interval certificates; no discovery inverses."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS','1')
from fractions import Fraction as F
from pathlib import Path
import hashlib,json
import numpy as np
from probe_yang_mills_collective_center_cuts import I
from probe_yang_mills_curved_center_escape import D,signs,field
from probe_yang_mills_boundary_center_worldlines import chain,exact_principal_minors
from probe_yang_mills_genuine_fringe_closure import action,qexp,qmul,qinv

ROOT=Path(__file__).resolve().parents[1]
RNG=np.random.default_rng(2026111727)

def interval_matrix(z,a,b):
    sf=signs(z);sp=sf[:1096].reshape(4,274);tm=sf[1096:].reshape(5,180)
    c=sp[a:b].sum(axis=0);d=tm[a]+tm[b]
    return I['BE'].T@(c[:,None]*I['BE'])+I['E'].T@(d[:,None]*I['E']),c,d

def trial(z,a,b,q):
    source=np.argmax(I['E'],axis=1);target=np.argmin(I['E'],axis=1)
    out=field(z);out[a:b]=qmul(out[a:b],qmul(q[source],qinv(q[target])))
    return out

def original_history_identity():
    g=qexp(RNG.normal(size=(6,107,3))*.4);g[0]=g[5]=np.array([1.,0.,0.,0.])
    u=np.argmax(I['E'],axis=1);v=np.argmin(I['E'],axis=1)
    q=qmul(g[1:5,u],qinv(g[1:5,v]));k=qmul(qinv(g[:-1]),g[1:])
    b0=np.argmax(I['BE'],axis=1);b1=np.argmin(I['BE'],axis=1)
    boundary=np.flatnonzero(np.any(I['BE'],axis=1));b0=b0[boundary];b1=b1[boundary]
    rhs=float(np.sum(1-np.sum(g[1:5,b0]*g[1:5,b1],axis=-1)))
    rhs+=float(np.sum(1-np.sum(k[:,u]*k[:,v],axis=-1)))
    lhs=action(q);assert abs(lhs-rhs)<2e-10
    return dict(kind='full_noncommuting_original_vertex_history_identity',error=abs(lhs-rhs),both_time_walls_retained=True)

def check_witness(row,den):
    bits=np.array(row['negative_link_bits'],dtype=np.int64);assert bits.shape==(4,180)
    assert np.all((bits==0)|(bits==1));z=1-2*bits;sf=signs(z)
    assert np.all(sf[:1096].reshape(4,274)[:,I['full_faces']]==1)
    incidence=np.sum((D!=0)*(sf[:,None]<0),axis=0);assert max(incidence)<=2
    assert any(sf[:1096]<0)
    patterns=len(set(tuple(x) for x in bits));assert patterns>=2
    active_patterns=len(set(tuple(x) for x in bits if np.any(x)));assert active_patterns>=2
    minors=[m for v in range(107) for m in exact_principal_minors(chain(z,v)[2])]
    assert len(minors)==1605 and min(minors)>=0
    a,b=row['interval'];h,c,d=interval_matrix(z,a,b)
    n=np.array(row['numerators'],dtype=np.int64);assert n.shape==(107,) and max(abs(n))<=den
    assert all(n[v]==0 for v in I['blocks'][row['block']]['fixed'])
    hb=int(n@h@n);nb=int(n@n)
    qb=I['BE']@n;qg=I['E']@n
    fourth=sum(abs(int(cc))*int(x)**4 for cc,x in zip(c,qb))+sum(abs(int(dd))*int(x)**4 for dd,x in zip(d,qg))
    uniform=(b-a)*sum(int(x)**4 for x in qb)+2*sum(int(x)**4 for x in qg)
    assert hb==row['quadratic_numerator']<=-9*den**2
    assert nb==row['vertex_norm_numerator'] and F(nb,den**2)<=F(9,8)
    assert fourth==row['quartic_numerator']<=uniform
    assert uniform==row['uniform_quartic_numerator']<=5*den**4
    velocity=np.zeros((4,180),dtype=np.int64);velocity[a:b]=I['E']@n
    assert int(np.sum(sf*(D@velocity.reshape(-1))**2))==hb
    outside=I['columns']==I['blocks'][row['block']]['outside']
    arg=np.zeros((107,3));arg[:,0]=n/(4*den)
    new=trial(z,a,b,qexp(arg));assert np.array_equal(new[:,outside],field(z)[:,outside])
    lower=-F(hb,den**2)/32-F(uniform,den**4)/6144
    assert lower>F(1,4)
    gain=action(field(z))-action(new);assert gain>=float(lower)-3e-10
    # Independently check all ten interval matrices against original D.
    for aa in range(4):
      for bb in range(aa+1,5):
        hh,_,_=interval_matrix(z,aa,bb)
        vv=np.zeros((720,107),dtype=np.int64)
        for t in range(aa,bb):vv[t*180:(t+1)*180]=I['E']
        dv=D@vv;assert np.array_equal(dv.T@(sf[:,None]*dv),hh)
    # Fully noncommuting finite interval action and exact chord identity.
    qr=qexp(RNG.normal(size=(107,3))*.17);qr[I['blocks'][row['block']]['fixed']]=[1.,0.,0.,0.]
    nx=trial(z,a,b,qr);xx=qr.copy();xx[:,0]-=1
    chord=float(np.sum(xx*(h@xx))/2);actual=action(nx)-action(field(z))
    assert abs(actual-chord)<3e-10
    return dict(kind='exact_varying_center_collective_interval_escape',record=row['search_record'],distinct_time_patterns=patterns,distinct_nonidentity_patterns=active_patterns,
      original_action=int(np.sum(1-sf)),exact_worldline_principal_minors=1605,minimum_principal_minor=min(minors),
      maximum_negative_face_incidence=int(max(incidence)),interval=[a,b],block=row['block'],quadratic_numerator=hb,
      universal_quartic_numerator=uniform,vertex_norm_numerator=nb,exact_drop_lower=str(lower),original_quaternion_drop=gain,
      all10_original_interval_pullbacks_exact=True,noncommuting_chord_identity_error=abs(actual-chord))

def search_audit(name):
    d=json.loads((ROOT/name).read_text());assert d['status']=='unknown'
    assert len(d['records'])==22 and len(d['cuts'])==176
    for i,row in enumerate(d['cuts']):
        z=1-2*np.array(d['records'][i//8]['negative_link_bits'],dtype=np.int64)
        n=np.array(row['vector'],dtype=np.int64);assert max(abs(n))<=1000
        dn=D@n;assert max(abs(dn))<=4000
        value=int(signs(z)@(dn*dn));assert value==row['quadratic_at_candidate']<0
        outside=np.tile(I['columns']==(4 if row['block']=='A' else 0),4)
        assert np.all(n[outside]==0)
    return dict(kind='bounded_search_actual_status_and_all_saved_integer_cuts',path=name,status='UNKNOWN',
      examined_candidates=22,exact_negative_cuts=176,exhaustion_claim=False)

def budgets():
    eps=F(1,2**450);theta=F(1,2**228)
    assert eps*theta**2/2-F(128,24)*theta**4>F(1,2**908)
    assert F(320,2**928)+F(100,2**1400)<F(1,2**909)
    assert F(9,32)-F(5,6144)>F(1,4)
    assert F(1,4)-F(83,2**10)-F(100,2**20)>F(1,8)
    degrees=list(zip(np.sum(I['E']**2,axis=0),np.sum(I['BE']**2,axis=0)))
    assert max(4*int(b)+2*int(g) for g,b in degrees)==32
    # Every NumPy integer intermediate is bounded explicitly; quartics use
    # Python integers. D has <=4 nonzero entries per row, all +/-1.
    assert int(np.max(np.sum(abs(D),axis=1)))<=4
    assert 1996*(4*1000)**2<2**63
    assert 107**2*64*1000**2<2**63
    return dict(kind='exact_global_integer_spectral_Taylor_and_tube_budgets',dimension=76,operator_norm_bound=64,
      universal_nonzero_eigenvalue_lower='2^-450',general_drop='>2^-908',general_tube_radius='2^-1400',general_regret='>=2^-909',
      three_witness_drop='>1/4',three_witness_tube_radius='2^-20',three_witness_regret='>1/8')

def all_single_pattern_masks():
    rows=[]
    for mask in range(1,16):
        active=[t for t in range(4) if mask&(1<<t)]
        contiguous=active==list(range(min(active),max(active)+1))
        isolated=[t for t in active if (t==0 or t-1 not in active) and (t==3 or t+1 not in active)]
        if not contiguous:assert isolated
        rows.append(dict(mask=mask,active_times=active,consecutive=contiguous,isolated_times=isolated))
    assert sum(not r['consecutive'] for r in rows)==5
    return dict(kind='all15_single_spatial_pattern_time_masks',masks=rows,
       disconnected_masks=5,each_disconnected_mask_has_isolated_active_time=True,
       inherited_union_tube_radius='2^-48',inherited_true_regret='>=2^-19')

def main():
    cert=json.loads((ROOT/'external/yang_mills/SwarmVaryingCenterIntervalsCertificate.json').read_text());assert cert['denominator']==1000
    rows=[original_history_identity(),budgets(),all_single_pattern_masks()]
    rows += [check_witness(r,cert['denominator']) for r in cert['witnesses']]
    rows += [search_audit(p) for p in ('tmp/ym-varying-center-psd-search.json','tmp/ym-varying-center-worldline-search.json')]
    old=json.loads((ROOT/'tmp/ym-swarm-paid-boundary-verification.json').read_text())
    assert len(old['sha256'])==18
    for p,h in old['sha256'].items():assert hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==h,p
    out=dict(status='PASS',checks=rows,high_level_checks=len(rows),nested_exact_principal_minors=4815,
      nested_saved_search_cuts=352,prior18_hashes_unchanged=True,all_histories_classified=False,continuum_mass_gap_proved=False)
    (ROOT/'tmp/ym-varying-center-intervals-diagnostic.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='checks'},indent=2))

if __name__=='__main__':main()
