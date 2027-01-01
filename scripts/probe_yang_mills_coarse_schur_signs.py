#!/usr/bin/env python3
"""Exact coarse-average Schur sign and locality tests, not Wilson spectra."""
import json
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.linalg import expm
from threadpoolctl import threadpool_limits

ROOT=Path(__file__).resolve().parents[1]


def laplacian(n, periodic=False):
    L=np.zeros((n,n))
    for i in range(n if periodic else n-1):
        j=(i+1)%n
        L[i,i]+=1; L[j,j]+=1; L[i,j]-=1; L[j,i]-=1
    return L


def frames(n):
    J=np.zeros((n,n//2)); Q=np.zeros_like(J)
    for j in range(n//2):
        J[2*j:2*j+2,j]=1/np.sqrt(2)
        Q[2*j,j]=1/np.sqrt(2); Q[2*j+1,j]=-1/np.sqrt(2)
    return J,Q


def schur(A,J,Q):
    A0=J.T@A@J; B=J.T@A@Q; D=Q.T@A@Q
    W=np.linalg.solve(D,B.T)
    S=A0-B@W; Z=np.eye(len(A0))+W.T@W
    z,V=np.linalg.eigh(Z)
    root=(V*(1/np.sqrt(z)))@V.T
    Gamma=root@S@root
    return S,Z,Gamma,D


def rational_cases():
    L=sp.Matrix(laplacian(6).astype(int))
    J=sp.zeros(6,3); Q=sp.zeros(6,3)
    for j in range(3):
        J[2*j,j]=J[2*j+1,j]=1
        Q[2*j,j]=1; Q[2*j+1,j]=-1
    rows=[]
    expected=[(sp.Rational(0),sp.Rational(1,70),sp.Rational(1,91)),
              (sp.Rational(1,100),sp.Rational(2264497,211561800),
               sp.Rational(211013591,27577743609))]
    for epsilon, s13, g13 in expected:
        A=(1-epsilon)*L/4+epsilon*(sp.eye(6)-sp.ones(6)/6)
        A0=J.T*A*J/2; B=J.T*A*Q/2; D=Q.T*A*Q/2
        S=A0-B*D.inv()*B.T; Z=sp.eye(3)+B*D.inv()**2*B.T
        assert S[0,2]==s13 and (Z.inv()*S)[0,2]==g13
        assert S*Z==Z*S
        assert S*sp.ones(3,1)==sp.zeros(3,1)
        assert min(D.eigenvals())>0
        rows.append(dict(epsilon=str(epsilon),exact_S13=str(s13),
                         exact_normalized_S13=str(g13),exact_commutator_zero=True))
    return rows


def finite_kernel_cases():
    L=laplacian(6); J,Q=frames(6); I=np.eye(6)
    rows=[]
    for epsilon in (0.,.0001,.001,.01,.02,.03):
        T=(1-epsilon)*(I-L/4)+epsilon*np.ones((6,6))/6
        A=I-T; S,Z,Gamma,D=schur(A,J,Q)
        C=J.T@T@J; X2=J.T@T@T@J
        memory=J.T@T@Q@Q.T@T@J
        assert np.max(abs(X2-C@C-memory))<1e-14
        assert np.min(T)>=-1e-15 and np.linalg.eigvalsh(T)[0]>0
        if epsilon>0: assert np.min(T)>0 and np.min(C)>0
        assert np.linalg.eigvalsh(D)[0]>=(1+epsilon)/2-1e-14
        expected=(3-73*epsilon-55*epsilon**2-3*epsilon**3)/(6*(epsilon+7)*(3*epsilon+5))
        assert abs(S[0,2]-expected)<1e-14 and S[0,2]>0
        assert Gamma[0,2]>0
        assert np.linalg.norm(S@Z-Z@S)<1e-14
        time=1e-4
        effective=expm(-time*Gamma)
        physical=J.T@expm(-time*A)@J
        assert effective[0,2]<0 and np.min(physical)>=-1e-15
        rows.append(dict(epsilon=epsilon,minimum_transition_entry=float(T.min()),
                         fast_gap=float(np.linalg.eigvalsh(D)[0]),
                         S13=float(S[0,2]),normalized_S13=float(Gamma[0,2]),
                         effective_heat_entry_13=float(effective[0,2]),
                         actual_compressed_heat_entry_13=float(physical[0,2]),
                         memory_identity_error=float(np.max(abs(X2-C@C-memory)))))
    return rows


def periodic_cases():
    rows=[]
    r=3-np.sqrt(8)
    for n in (8,12,16,24,32,48):
        L=laplacian(n,True); J,Q=frames(n); T=np.eye(n)-L/4
        S,Z,Gamma,D=schur(np.eye(n)-T,J,Q)
        N=n//2; k=2*np.pi*np.arange(N)/N; c=np.cos(k)
        s_symbol=(1-c)/(2*(3+c))
        z_symbol=1+np.sin(k)**2/(3+c)**2
        g_symbol=-c/12-1/36+8/(9*(5+3*c))
        F=np.exp(2j*np.pi*np.outer(np.arange(N),np.arange(N))/N)/np.sqrt(N)
        spectral_error=max(np.linalg.norm(S-(F*s_symbol)@F.conj().T),
                           np.linalg.norm(Z-(F*z_symbol)@F.conj().T),
                           np.linalg.norm(Gamma-(F*g_symbol)@F.conj().T))
        assert spectral_error<2e-13
        assert np.linalg.norm(T@Q,2)<=.5+1e-14
        assert np.linalg.eigvalsh(D)[0]>=.5-1e-14
        assert np.linalg.eigvalsh(Z)[-1]<=9/8+1e-14
        def s_coef(j):
            return np.sqrt(.5)*(-r)**abs(j)-(0.5 if j==0 else 0.)
        def g_coef(j):
            return (2/9)*(-1/3)**abs(j)-(1/36 if j==0 else 0.)-(1/24 if abs(j)==1 else 0.)
        s_periodized=np.array([sum(s_coef(j+m*N) for m in range(-25,26)) for j in range(N)])
        g_periodized=np.array([sum(g_coef(j+m*N) for m in range(-25,26)) for j in range(N)])
        tail_error=max(np.max(abs(S[0]-s_periodized)),np.max(abs(Gamma[0]-g_periodized)))
        assert tail_error<2e-14
        assert S[0,2]>0 and Gamma[0,2]>0
        epsilon=n**-4
        Tpositive=(1-epsilon)*T+epsilon*np.ones((n,n))/n
        gap=float(np.linalg.eigvalsh(np.eye(n)-Tpositive)[1])
        exact=epsilon+(1-epsilon)*np.sin(np.pi/n)**2
        assert abs(gap-exact)<2e-14 and Tpositive.min()>0
        rows.append(dict(fine_size=n,coarse_size=N,symbol_error=float(spectral_error),
                         periodized_spatial_tail_error=float(tail_error),
                         strict_positive_transfer_gap=gap,exact_gap=exact,
                         fast_gap=float(np.linalg.eigvalsh(D)[0]),
                         induced_norm_maximum=float(np.linalg.eigvalsh(Z)[-1]),
                         distance_two_S_entry=float(S[0,2]),
                         distance_two_normalized_entry=float(Gamma[0,2])))
    return rows


def main():
    with threadpool_limits(limits=1):
        rational=rational_cases(); kernels=finite_kernel_cases(); periodic=periodic_cases()
    out=dict(status='PASS',high_level_checks=len(rational)+len(kernels)+len(periodic),
             exact_rational=rational,finite_positive_kernels=kernels,
             local_periodic_models=periodic,models_are_original_Wilson=False,
             physical_continuum_mass_gap_proved=False)
    path=ROOT/'tmp/ym-coarse-schur-signs-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',high_level_checks=out['high_level_checks'],
                         max_symbol_error=max(x['symbol_error'] for x in periodic),
                         max_tail_error=max(x['periodized_spatial_tail_error'] for x in periodic))))


if __name__=='__main__': main()
