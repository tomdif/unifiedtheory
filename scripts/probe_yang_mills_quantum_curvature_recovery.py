#!/usr/bin/env python3
"""Focused exact/HP checks, not a Yang--Mills vacuum simulation."""
from pathlib import Path
import json
import math
import mpmath as mp
import numpy as np

mp.mp.dps = 70
ROOT = Path(__file__).resolve().parents[1]
checks = []

def record(name, **data):
    checks.append(dict(name=name, pass_check=True, **data))

def fmt(x):
    return mp.nstr(x, 20)

def z(s):
    return 2 * mp.besseli(1, s) / s if s else mp.mpf(1)

def m(s):
    return mp.besseli(2, s) / mp.besseli(1, s) if s else mp.mpf(0)

def mt(s):
    return m(s) / s if s else mp.mpf(1) / 4

def mr(s):
    return 1 - m(s)**2 - 3 * mt(s)

def haar_integral(f):
    return mp.quad(lambda t: (2/mp.pi) * mp.sin(t)**2 * f(mp.cos(t)), [0, mp.pi/2, mp.pi])

for s in map(mp.mpf, ['0','0.3','2','10']):
    zz = haar_integral(lambda x: mp.exp(s*x))
    moments = [haar_integral(lambda x, k=k: x**k * mp.exp(s*x))/zz for k in range(4)]
    assert abs(zz-z(s)) < mp.mpf('1e-60') * zz
    assert abs(moments[1]-m(s)) < mp.mpf('1e-60')
    assert abs(moments[2]-moments[1]**2-mr(s)) < mp.mpf('1e-60')
    assert abs((1-moments[2])/3-mt(s)) < mp.mpf('1e-60')
    # A=x_0 and A=x_1, respectively: retain the contact contraction.
    radial_err = abs(4*moments[2] - s*(moments[1]-moments[3]) - 1)
    transverse_err = abs(4*(1-moments[2])/3 - 1 + s*(moments[1]-moments[3])/3)
    assert max(radial_err, transverse_err) < mp.mpf('1e-60')
    record('normalized_Ward_s'+str(s), normalization=fmt(zz), radial_variance=fmt(mr(s)), transverse_variance=fmt(mt(s)), maximum_contact_identity_error=fmt(max(radial_err,transverse_err)))

for b in map(mp.mpf, ['0.2','1','4','16','64']):
    def weight(x):
        return z(b * mp.sqrt(2+2*x)) / z(b)**2
    mass = haar_integral(weight)
    mean2 = haar_integral(lambda x: weight(x)*m(b*mp.sqrt(2+2*x))**2)
    within = haar_integral(lambda x: weight(x)*(1-m(b*mp.sqrt(2+2*x))**2))
    upper = (1-m(b)**2)/(1+m(b)**2)
    assert abs(mass-1) < mp.mpf('1e-55')
    assert abs(mean2+within-1) < mp.mpf('1e-55')
    assert within <= upper + mp.mpf('1e-55')
    assert mean2/4 >= m(b)**2/(2*(1+m(b)**2)) - mp.mpf('1e-55')
    record('actual_anisotropic_mixture_b'+str(b), mass=fmt(mass), within_trace=fmt(within), retained_covariance_per_component=fmt(mean2/4), linear_bridge_upper=fmt(upper), physical_plaquette_multiplier=fmt(m(b)**4), physical_energy_times_a=fmt(-4*mp.log(m(b))))

for b in map(mp.mpf, ['0.01','0.005','0.0025']):
    retained = haar_integral(lambda x: z(b*mp.sqrt(2+2*x))/z(b)**2*m(b*mp.sqrt(2+2*x))**2)/4
    assert abs(retained/b**2-mp.mpf(1)/32) < b**2/20
    record('retained_covariance_quadratic_b'+str(b), coefficient=fmt(retained/b**2), target='1/32')

# Nonuniform reversible positive Markov diagnostic of the exact time algebra.
# It is explicitly not a Wilson transfer approximation.
pi = np.array([.5, 1/3, 1/6])
c = np.array([[0,1/20,1/60],[1/20,0,1/30],[1/60,1/30,0]],float)
P = c/pi[:,None]
np.fill_diagonal(P,1-np.sum(P,axis=1))
P = (P+np.eye(3))/2
assert np.max(np.abs(pi[:,None]*P - pi[None,:]*P.T)) < 1e-15
root=np.sqrt(pi)
T=root[:,None]*P/root[None,:]
eval_, evect=np.linalg.eigh(T)
assert min(eval_)>0 and max(eval_)<1+1e-14
P2=P@P
A=np.linalg.solve(np.eye(3)+P2,P)

def norm2(f):
    return float(np.sum(pi*np.abs(f)**2))

def inner(f,g):
    return np.sum(pi*np.conj(f)*g)

for j,F in enumerate([np.array([1,-2,.4]), np.array([1+2j,-.3j,2-.7j]), np.ones(3)]):
    G=A@F
    mse=0.; optimal_mse=0.; projected_norm=0.
    for left in range(3):
        for right in range(3):
            denom=P2[left,right]
            pred=np.sum(P[left,:]*P[:,right]*F)/denom
            projected_norm+=pi[left]*denom*abs(pred)**2
            for mid in range(3):
                w=pi[left]*P[left,mid]*P[mid,right]
                optimal_mse+=w*abs(F[mid]-pred)**2
                mse+=w*abs(F[mid]-G[left]-G[right])**2
    exact=float(np.real(inner(F,np.linalg.solve(np.eye(3)+P2,(np.eye(3)-P2)@F))))
    assert abs(mse-exact)<2e-14
    assert optimal_mse<=exact+2e-14
    assert abs(optimal_mse+projected_norm-norm2(F))<2e-14
    record('true_weighted_bridge_algebra_'+str(j), nonlinear_conditional_residual=optimal_mse, optimal_linear_residual=mse, spectral_tanh_form=exact)

for a,s in [(mp.mpf('.1'),mp.mpf('.3')),(mp.mpf('.01'),mp.mpf('.8')),(mp.mpf('.001'),mp.mpf('2'))]:
    # Actual spectral scalar inequality, including energies away from its maximum.
    ratios=[]
    for E in [mp.mpf(0),mp.mpf('.01'),1/(2*s),mp.mpf(10),mp.mpf(1000)]:
        x=mp.tanh(a*E)*mp.exp(-2*s*E)
        bound=a/(2*mp.e*s)
        assert x<=bound+mp.mpf('1e-65')
        ratios.append(fmt(x/bound))
    record('heat_buffer_a'+str(a), s=str(s), checked_ratios=ratios)

# Original four-dimensional Wilson words for a legal near-flat six-staple collar.
def mul(q,r):
    a,x=q[0],q[1:]; b,y=r[0],r[1:]
    return np.r_[a*b-np.sum(x*y), a*y+b*x+np.cross(x,y)]
def inv(q):
    return np.r_[q[0],-q[1:]]
def exp3(t):
    return np.array([math.cos(t),0.,0.,math.sin(t)])
def shift(x,mu,sgn=1):
    y=list(x); y[mu]=(y[mu]+sgn)%4; return tuple(y)
I=np.array([1.,0.,0.,0.]); origin=(0,0,0,0)
for th in [.1,.3]:
    fields={(shift(origin,1),0):exp3(th),(shift(origin,1,-1),0):exp3(-th)}
    def U(x,mu,q):
        return q if (x,mu)==(origin,0) else fields.get((x,mu),I)
    def plaq(x,nu,q):
        return mul(mul(mul(U(x,0,q),U(shift(x,0),nu,q)),inv(U(shift(x,nu),0,q))),inv(U(x,nu,q)))
    w=4+2*math.cos(th)
    errors=[]
    for raw in [[1.,0.,0.,0.],[.7,.2,-.3,.4],[-.1,.5,.3,.2]]:
        q=np.array(raw); q=q/np.linalg.norm(q)
        action=sum(1-plaq(x,nu,q)[0] for nu in [1,2,3] for x in [origin,shift(origin,nu,-1)])
        errors.append(abs(action-(6-w*q[0])))
    assert max(errors)<3e-15
    record('original_six_plaquette_words_theta'+str(th), maximum_error=max(errors), staple_magnitude=w)
    theta=mp.mpf(str(th)); ww=4+2*mp.cos(theta)
    for beta in map(mp.mpf,['100','1000']):
        ss=beta*ww
        cov=mr(ss)*mp.cos(theta)**2-mt(ss)*mp.sin(theta)**2
        scaled=beta*cov
        target=-mp.sin(theta)**2/ww
        assert abs(scaled-target)<mp.mpf(1)/beta
        mean_difference=m(6*beta)-m(ss)*mp.cos(theta)
        assert abs(mean_difference-(1-mp.cos(theta)))<mp.mpf(1)/beta
        record('angular_covariance_theta'+str(th)+'_beta'+str(beta), covariance=fmt(cov), beta_scaled=fmt(scaled), limiting_coefficient=fmt(target), retained_mean_difference=fmt(mean_difference))

out=dict(status='PASS',total_high_level_checks=len(checks),checks=checks,
         true_Wilson_vacuum_replaced=False,
         auxiliary_diffusion_identified_with_physical_heat=False,
         actual_RG_roll_dispersion_identified_with_one_link_covariance=False,
         stationary_limit_identified_with_accepted_mesh_first_net=False,
         continuum_mass_gap_proved=False,
         scope='Exact original one-link SU2 conditional integrals and anisotropic Wilson mixture/plaquette formulas; exact original four-dimensional collar words; separate finite reversible model checks only the physical-time algebra. No vacuum simulation or isotropic continuum claim.')
path=ROOT/'tmp/ym-quantum-curvature-recovery-diagnostic.json'
path.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(dict(status=out['status'],checks=len(checks),diagnostic=str(path)),indent=2))
