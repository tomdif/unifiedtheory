#!/usr/bin/env python3
"""Original geometry, integer escapes, and proof-artifact checks.

The exhaustive Boolean proof is checked separately, not inferred from
the supplementary quaternion samples in this file.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS','1')
import sys
if sys.flags.optimize:
    raise RuntimeError('Certificate checks require assertions; do not use -O or -OO')
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import hashlib,json
import numpy as np
from probe_yang_mills_collective_center_cuts import I
from probe_yang_mills_curved_center_escape import D,COL,signs,field
from probe_yang_mills_genuine_fringe_closure import action,qexp,qmul
from build_yang_mills_all_center_cnf import build,dimacs

ROOT=Path(__file__).resolve().parents[1]
CERT=ROOT/'external/yang_mills/SwarmAllCenterCertificate.json'
RNG=np.random.default_rng(2026111728)

def rank2(matrix):
    basis={}
    for row in matrix:
        bits=sum((int(x)&1)<<j for j,x in enumerate(row))
        while bits:
            pivot=bits.bit_length()-1
            if pivot in basis:bits^=basis[pivot]
            else:basis[pivot]=bits;break
    return len(basis)

def geometry():
    ds=I['DS'];e=I['E'];full=I['full_faces']
    assert ds.shape==(274,180) and e.shape==(180,107) and D.shape==(1996,720)
    assert len(full)==98 and rank2(ds[full])==74 and rank2(e)==106
    assert np.all(ds[full]@e==0)
    assert 180-74==106 and 107-106==1
    direct=np.zeros((1996,720),dtype=np.int64)
    for t in range(4):direct[t*274:(t+1)*274,t*180:(t+1)*180]=ds
    for t in range(5):
        for j in range(180):
            if t:direct[1096+t*180+j,(t-1)*180+j]=-1
            if t<4:direct[1096+t*180+j,t*180+j]=1
    assert np.array_equal(direct,D)
    assert np.all(np.sum(D!=0,axis=0)==6) and np.max(np.sum(abs(D),axis=1))==4
    adj=[set() for _ in range(107)]
    for u,v in I['B']:adj[u].add(v);adj[v].add(u)
    unseen=set(range(107));sizes=[]
    while unseen:
        todo=[unseen.pop()];seen=set(todo)
        while todo:
            for v in adj[todo.pop()]:
                if v in unseen:unseen.remove(v);seen.add(v);todo.append(v)
        sizes.append(len(seen))
    assert sorted(sizes)==[1]*24+[83]
    return dict(kind='exact_original_geometry_and_complete_vertex_parametrization',free_links=720,faces=1996,
      free_graph_vertices=107,free_graph_edges=180,incidence_GF2_rank=106,fully_free_face_count=98,
      fully_free_face_GF2_rank=74,gradient_image_equals_flat_face_kernel=True,
      per_slice_vertex_bit_gauge_redundancy_dimension=1,boundary_components=sorted(sizes),both_time_walls_reconstructed=True)

def core_vectors():
    cert=json.loads(CERT.read_text());assert len(cert['core'])==971
    vectors=[];norms=[];fourths=[];freqs=[]
    for row in cert['core']:
        n=np.zeros(720,dtype=np.int64);positions=[j for j,x in row['vector_nonzero']]
        assert len(set(positions))==len(positions) and all(0<=j<720 for j in positions)
        for j,x in row['vector_nonzero']:
            assert isinstance(x,int) and 0<abs(x)<=5;n[j]=x
        assert np.any(n)
        legal=[]
        if np.all(n[np.tile(COL==4,4)]==0):legal.append('A')
        if np.all(n[np.tile(COL==0,4)]==0):legal.append('B')
        assert legal and legal==row['legal_blocks']
        dv=D@n
        assert max(abs(dv))<=20
        norms.append(sum(int(x)**2 for x in n));fourths.append(sum(int(x)**4 for x in dv));freqs.append(int(max(abs(dv))))
        vectors.append(n)
    assert max(norms)==534 and max(fourths)==22886 and max(freqs)==7
    assert 4*5<2**63 and 1996*(4*5)**4<2**63
    return np.array(vectors),dict(kind='all971_fixed_original_link_witnesses_and_uniform_integer_bounds',
      witnesses=971,maximum_link_norm_squared=max(norms),maximum_face_fourth_sum=max(fourths),
      maximum_face_frequency=max(freqs),every_witness_legal_in_actual_A_or_B=True,
      all_quartic_sums_use_Python_integers=True)

def budgets():
    theta=F(1,128);drop=theta**2/2-F(22886,24)*theta**4
    assert drop==F(86861,3221225472)>F(1,2**16)
    assert (20*theta)**2*5*534<81
    assert F(1,2**16)-F(9,2**21)-F(100,2**42)>F(1,2**17)
    assert F(1,2**48)<=F(1,2**42)<=F(1,2**40)<F(1,64)
    assert F(1,2**19)<=F(1,2**17)<23
    return dict(kind='exact_uniform_finite_move_and_all_case_tube_budget',angle='1/128',drop_lower=str(drop),
      remaining_class_tube_radius='2^-42',remaining_class_true_regret='>2^-17',
      all_nonidentity_center_union_tube_radius='2^-48',all_center_true_regret='>=2^-19',
      genuine_restricted_HS='12^576 exp(5760) beta^864 exp(-beta/2^20)')

def link_pattern_predicate():
    checked=0
    for states in product(range(8),repeat=4):
        active=[x!=0 for x in states]
        formula=any(active[t] and active[u] and states[t]!=states[u]
                    for t in range(4) for u in range(t+1,4))
        target=len({x for x in states if x})>=2
        assert formula==target;checked+=1
    assert checked==4096
    return dict(kind='complete_small_alphabet_link_pattern_exclusion_truth_table',checked=checked,
      predicate='at least two distinct nonidentity LINK patterns',
      scope='Tests the Boolean pattern predicate, not enumeration of the720-link configurations')

def original_move(record,vectors):
    bits=np.array(record['negative_link_bits'],dtype=np.int64);z=1-2*bits;sf=signs(z)
    assert np.all(sf[:1096].reshape(4,274)[:,I['full_faces']]==1)
    assert np.any(sf[:1096]<0)
    assert max(np.sum((D!=0)*(sf[:,None]<0),axis=0))<=2
    assert len({tuple(x) for x in bits if any(x)})>=2
    vals=[int(sf@((D@v)**2)) for v in vectors];j=int(np.argmin(vals));v=vectors[j];h=vals[j]
    assert h<0
    fourth=sum(int(x)**4 for x in D@v);lower=-F(h,2*128**2)-F(fourth,24*128**4)
    assert lower>F(1,2**16)
    zq=field(z);trial=field(z,v,1/128);gain=action(zq)-action(trial)
    assert gain>=float(lower)-4e-10
    block='A' if np.all(v[np.tile(COL==4,4)]==0) else 'B'
    outside=COL==(4 if block=='A' else 0)
    assert np.array_equal(zq[:,outside],trial[:,outside])
    x=RNG.normal(size=(4,180,3))*1e-10;small=qexp(x)
    near=qmul(zq,small);near_trial=qmul(trial,small)
    assert np.array_equal(near[:,outside],near_trial[:,outside])
    eta=float(np.sum(2*np.sin(np.linalg.norm(x,axis=-1)/2)**2));assert eta<2**-48
    near_gain=action(near)-action(near_trial);assert near_gain>2**-19
    return dict(kind='actual_original_remaining_center_finite_escape_and_noncommuting_tube',witness_index=j,
      original_action=int(sum(1-sf)),negative_quadratic=h,quartic=fourth,legal_block=block,
      exact_drop_lower=str(lower),quaternion_drop=gain,nearby_squared_chord=eta,nearby_quaternion_drop=near_gain,
      both_time_walls_and_full_original_faces_retained=True)

def encoding_replay():
    c,meta=build(CERT);raw=dimacs(c);saved=(ROOT/'tmp/ym-all-center28.cnf').read_bytes()
    assert raw==saved and c.top==64379 and len(c.clauses)==270872 and len(raw)==5438865
    return dict(kind='deterministic_final_encoder_reconstructs_checked_CNF_byte_for_byte',variables=c.top,
      clauses=len(c.clauses),bytes=len(raw),**meta,sha256=hashlib.sha256(raw).hexdigest())

def proof_receipts():
    p=ROOT/'tmp/ym-all-center-rup28-verification.json';receipt=json.loads(p.read_text())
    assert receipt['status']=='VERIFIED UNSAT' and receipt['verified_empty_clause']
    assert receipt['deletion_steps_ignored'] and receipt['self_tests']
    assert set(receipt['sha256'])=={'tmp/ym-all-center28.cnf','tmp/ym-all-center28-trimmed.drat'}
    assert receipt['verified_RUP_additions']==24296
    for f,h in receipt['sha256'].items():assert hashlib.sha256((ROOT/f).read_bytes()).hexdigest()==h
    log=(ROOT/'tmp/ym-all-center-drat-trim28.log').read_text()
    assert 's VERIFIED' in log and '0 RAT lemmas in core' in log
    before=(ROOT/'tmp/ym-rup28-running-source.py').read_text()
    final=(ROOT/'scripts/check_yang_mills_rup.py').read_text()
    guard="import sys\nif sys.flags.optimize:\n    raise RuntimeError('Proof verification requires assertions enabled; do not run with -O or -OO')\n"
    assert final.count(guard)==1 and final.replace(guard,'',1)==before
    return dict(kind='independent_UNSAT_proof_receipts_match_checked_input_and_proof',
      Python_verified_RUP_additions=receipt['verified_RUP_additions'],checked_empty_clause=True,
      official_pinned_C_checker='VERIFIED,0 RAT core lemmas',
      completed_replay='trimmed proof against full original CNF, using final guarded checker',
      earlier_raw_partial_run_source_diff='only explicit rejection of Python optimization mode',
      no_unchecked_proof_step_accepted=True)

def main():
    rows=[geometry()];vectors,row=core_vectors();rows+=[row,budgets(),link_pattern_predicate()]
    discovery=json.loads((ROOT/'tmp/ym-interval-sat-search28.json').read_text())
    assert discovery['status']=='unsat' and len(discovery['records'])==2
    rows += [original_move(r,vectors) for r in discovery['records']]
    rows += [encoding_replay(),proof_receipts()]
    old=json.loads((ROOT/'tmp/ym-swarm-bridge-observer-verification.json').read_text())
    assert len(old['sha256'])==23
    for p,h in old['sha256'].items():assert hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==h,p
    out=dict(status='PASS',checks=rows,high_level_checks=len(rows),core_witnesses=971,
      all_nonidentity_centers_in_original_fixed_buffer_classified=True,
      noncenter_complement_controlled=False,continuum_mass_gap_proved=False,prior23_hashes_unchanged=True)
    (ROOT/'tmp/ym-all-center-certificate28-diagnostic.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='checks'},indent=2))
if __name__=='__main__':main()
