#!/usr/bin/env python3
"""Finite-period boundary/clock checks; no continuum spectral simulation."""
from pathlib import Path
from itertools import product
import json
import sympy as sp
import numpy as np
import mpmath as mp
mp.mp.dps=70
ROOT=Path(__file__).resolve().parents[1]
checks=[]
def record(name,**kw): checks.append(dict(name=name,pass_check=True,**kw))
def fmt(x): return mp.nstr(x,20)
M=sp.Matrix([[3,1],[1,2]])/2
L=6; W=2*L; Z=sp.trace(M**W)
f=[1+sp.I,sp.Rational(-2,3)]; g=[sp.Rational(3,4),-1+sp.I/2]
h=[sp.Rational(1,3)-sp.I,sp.Rational(4,5)]
Af=M**2*sp.diag(*f)*M*sp.diag(*g)*M**3
Ag=M**3*sp.diag(*h)*M**3
A0=M**L
Bexact=sp.simplify(sp.trace(Af.conjugate().T*Ag)/Z)
Bpath=0; normpath=0; partition=0
for x in product(range(2),repeat=W):
 weight=sp.prod(M[x[t],x[(t+1)%W]] for t in range(W))
 Fref=f[x[(-2)%W]]*g[x[(-3)%W]]
 G=h[x[3]]
 Bpath+=weight*sp.conjugate(Fref)*G
 normpath+=weight*sp.conjugate(Fref)*(f[x[2]]*g[x[3]])
 partition+=weight
assert partition==Z and sp.simplify(Bpath/Z-Bexact)==0
assert sp.simplify(normpath/Z-sp.trace(Af.conjugate().T*Af)/Z)==0
record('exact_complete_periodic_path_and_OS_HS',period_steps=W,enumerated_paths=2**W,complex_mixed_Gram=str(Bexact))

nu=sp.Matrix(2,2,lambda i,j:A0[i,j]**2/Z)
ff=sp.Matrix(2,2,lambda i,j:Af[i,j]/A0[i,j])
fg=sp.Matrix(2,2,lambda i,j:Ag[i,j]/A0[i,j])
assert sum(nu)==1
assert sp.simplify(sum(nu[i,j]*sp.conjugate(ff[i,j])*fg[i,j] for i in range(2) for j in range(2))-Bexact)==0
for left,right in product(range(2),repeat=2):
 mass=marked=0
 for interior in product(range(2),repeat=L-1):
  x=(left,)+interior+(right,)
  weight=sp.prod(M[x[t],x[t+1]] for t in range(L))
  mass+=weight; marked+=weight*f[x[2]]*g[x[3]]
 assert mass==A0[left,right] and sp.simplify(marked/mass-ff[left,right])==0
record('exact_squared_kernel_boundary_law_and_complete_conditional',boundary_weights=[[str(nu[i,j]) for j in range(2)] for i in range(2)],singleton_product_used=False)

for k in [-1,1,2]:
 shifted=M**(2+k)*sp.diag(*f)*M*sp.diag(*g)*M**(3-k)
 assert all(sp.simplify(v)==0 for v in shifted-M**k*Af*M**(-k))
 record('exact_safe_bilateral_translation_'+str(k),fine_step_shift=k)

# Independent actual conditional update inside the positive half.
# Update x2, keeping x1,x3; this conditional includes both neighboring bonds.
Areg=sp.zeros(2)
for left,right in product(range(2),repeat=2):
 val=0
 for interior in product(range(2),repeat=L-1):
  x=(left,)+interior+(right,)
  weight=sp.prod(M[x[t],x[t+1]] for t in range(L))
  denom=sum(M[x[1],q]*M[q,x[3]] for q in range(2))
  cond=sum(M[x[1],q]*M[q,x[3]]*f[q]*g[x[3]] for q in range(2))/denom
  val+=weight*cond
 Areg[left,right]=sp.simplify(val)
assert all(sp.simplify(v)==0 for v in Areg-Af)
record('exact_original_conditional_tower_on_half_kernel',both_neighbor_factors_retained=True)

# Positive finite transfer: verify the bilateral measure and buffer inequalities.
K=np.array(M.tolist(),dtype=float)
eig,V=np.linalg.eigh(K); T=K/eig[-1]
energies=-np.log(eig/eig[-1])/.1
for case,(fv,gv) in enumerate([([1+1j,-2/3],[.75,-1+.5j]),([.2,1.3j],[1.,-.7])]):
 LL=12
 A=np.linalg.matrix_power(T,2)@np.diag(fv)@T@np.diag(gv)@np.linalg.matrix_power(T,LL-3)
 zz=float(np.trace(np.linalg.matrix_power(T,2*LL)))
 coeff=V.T@A@V
 weights=abs(coeff)**2/zz
 omega=energies[:,None]-energies[None,:]
 def C(t): return float(np.sum(weights*np.exp(-t*omega)))
 for k in [-1,0,1,2,4,8]:
  As=np.linalg.matrix_power(T,2+k)@np.diag(fv)@T@np.diag(gv)@np.linalg.matrix_power(T,LL-3-k)
  gram=np.vdot(A,As)/zz
  assert abs(gram-C(k*.1))<2e-14
 s=.2; delta=.1; a=.1
 filter_cost=float(np.sum(weights*np.exp(-2*s*omega)*abs(np.tanh(a*omega))))
 filter_bound=a*(C(s)+C(3*s))/(np.e*s)
 shift_cost=float(np.sum(weights*np.exp(-2*s*omega)*abs(1-np.exp(-delta*omega))**2))
 shift_bound=4*delta**2*(C(s)+C(4*s))/(np.e**2*s*s)
 assert filter_cost<=filter_bound and shift_cost<=shift_bound
 assert np.sum(weights[omega<0])>0
 record('bilateral_source_buffer_case_'+str(case),negative_mass=float(np.sum(weights[omega<0])),tanh_cost=filter_cost,tanh_bound=filter_bound,source_shift_norm_squared=shift_cost,source_shift_bound=shift_bound)

# Explicit safe-period negative-frequency tails, including an excited right index.
for R in [1.,2.,5.]:
 freq=np.array([-1.7,-.2,0.,.8,4.])
 weight=np.array([.03,.1,.4,.2,.05])*np.exp(-R*np.maximum(-freq,0))
 def lap(t): return float(np.sum(weight*np.exp(-t*freq)))
 for eps in [.1,.5,1.]:
  assert np.sum(weight[freq<=-eps])<=np.exp(-R*eps)*lap(R)+1e-14
 s=.2; cutoff=.5
 buffered=weight*np.exp(-2*s*freq)
 assert np.sum(buffered[freq>=cutoff])<=np.exp(-2*s*cutoff)*lap(0)+1e-14
 assert np.sum(buffered[freq<=-cutoff])<=np.exp(-R*cutoff)*lap(2*s+R)+1e-14
 record('exact_positive_measure_tail_R'+str(R),finite_measure_test_only=True)

# Literal original anisotropic four-edge Wilson cycle: transfer a_l(b)^4.
def ratio(l,b): return mp.besseli(l+1,b)/mp.besseli(1,b)
for kappa in [mp.mpf(1),mp.mpf(4),mp.mpf(10)]:
 rows=[]
 for WW in [32,128,512]:
  b=kappa*WW
  mm=ratio(1,b)
  E1=-4*WW*mp.log(mm)
  thermal=mm**(4*WW)
  lower=thermal/(1+thermal)
  assert E1>0 and lower>0
  assert abs(E1-6/kappa)<mp.mpf(10)/(kappa*kappa*WW)
  rows.append(dict(time_steps=WW,E1=fmt(E1),right_excited_weight_lower=fmt(lower)))
 record('original_anisotropic_cycle_right_index_kappa'+str(kappa),rows=rows,limiting_lower=fmt(mp.exp(-6/kappa)/(1+mp.exp(-6/kappa))),difference_measure='delta_0 for the actual vacuum source',accepted_isotropic_trajectory=False)

# Actual cycle character source: finite-period time translations can increase norm.
# F=Re holonomy has matrix elements1/2 between adjacent SU2 characters.
for b in [mp.mpf(2),mp.mpf(8)]:
 LL=8; r=6
 mult=[ratio(l,b)**4 for l in range(30)]
 partition=sum(x**(2*LL) for x in mult)
 def source_norm(time):
  return sum((mult[l]**(2*time)*mult[l+1]**(2*(LL-time))+mult[l+1]**(2*time)*mult[l]**(2*(LL-time)))/4 for l in range(29))/partition
 before=source_norm(r); after=source_norm(r+1)
 assert after>before
 record('original_cycle_finite_period_noncontraction_b'+str(b),norm_before=fmt(before),norm_after=fmt(after),scope='character-truncation diagnostic; strict increase follows termwise analytically')

# Exact operator obstruction: zero difference energy does not imply low side energy.
EE=sp.diag(0,2,7)
for idx in [1,2]:
 A=sp.zeros(3); A[idx,idx]=1
 assert EE*A-A*EE==sp.zeros(3)
 assert sp.trace((A*EE).T*(A*EE))==EE[idx,idx]**2
 record('exact_zero_difference_high_right_energy_'+str(idx),right_energy=int(EE[idx,idx]),scope='linear algebra obstruction, not a separate physical state claim')

result=dict(status='PASS',high_level_checks=len(checks),checks=checks,
 complete_sources_and_both_original_boundary_factors_retained=True,
 accepted_mesh_volume_limits_swapped=False,
 stationary_Perron_embedding_assumed=False,
 side_energy_control_inferred_from_difference_energy=False,
 actual_RG_reconstruction_proved=False,
 continuum_mass_gap_proved=False,
 scope='Exact finite positive-transfer path/HS identities and conditional update; independent bilateral scalar inequalities; original anisotropic SU2 cycle eigenvalue diagnostics. No accepted-law simulation or numerical proof of ordered compactness.')
p=ROOT/'tmp/ym-ordered-boundary-recovery-diagnostic.json'
p.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(dict(status='PASS',checks=len(checks),diagnostic=str(p)),indent=2))
