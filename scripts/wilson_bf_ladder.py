#!/usr/bin/env python3
"""Mass-regulated Wilson background determinant and finite magnetic controls.

Estimates in double precision. Compares the Wilson Hessian in the 12 plane
to the constant-spin reference used in Gemini Route C20 / D19. Neither
finite-mass prescription is the sym27 pin Schur determinant.
"""
import os
for key in ('VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','OPENBLAS_NUM_THREADS'):
    os.environ[key]='1'
from pathlib import Path
from argparse import ArgumentParser
from math import pi
import json
import numpy as np
from scipy.integrate import quad
from scipy.special import i0e,i1e

ROOT=Path(__file__).resolve().parents[1]

def response(m):
    def integrand(x,ref):
        s=np.exp(x)
        f,g=i0e(2*s),i1e(2*s)
        w=g/f
        v=(32-8*w*w/3)*s if ref else 6-2*w+s*(8+16*w+16*w*w/3)
        return v*np.exp(-s*m*m/4)*(-np.expm1(-.75*s*m*m))*f**4*s
    values=[quad(integrand,-36.,np.log(180./(m*m)),args=(ref,),
                 epsabs=2e-14,epsrel=2e-13,limit=150) for ref in [True,False]]
    return dict(m=m,constant_spin=values[0][0],Wilson=values[1][0],
                quadrature_error_estimate=max(q[1] for q in values))

def plane(N):
    # Construct the 12 Hessian from plaquette tangents, independent of
    # the small-B symbol. Landau gauge angle x_1*pi/N on a direction-2 link.
    # Use one transverse Bloch phase. Dependence on these phases is
    # exponentially suppressed for the masses in this check.
    B=pi/N
    k1,k2=.43,.73
    Q=np.zeros((2*N,2*N),complex)
    D=np.zeros((2*N,N),complex)
    for x in range(N):
        y=(x+1)%N
        t=np.exp(1j*k1) if y==0 else 1.
        a=x*B
        D[2*x,x]=-1
        D[2*x,y]=t
        D[2*x+1,x]=np.exp(1j*(k2+2*a))-1
        # Path +1 +2 -1 -2. Last negative step is in the
        # ending frame, which carries the full plaquette phase.
        idx=[2*x,2*y+1,2*x,2*x+1]
        z=np.array([1.,t,-np.exp(1j*(k2+2*a+2*B)),-np.exp(2j*B)])
        for i in range(4):
            for j in range(4):
                g=np.cos(B) if i==j else np.exp(-1j*B*np.sign(j-i))
                Q[idx[i],idx[j]]+=np.conj(z[i])*g*z[j]
    gauge_error=float(np.max(abs(Q@D)))
    return np.linalg.eigvalsh(Q+D@D.conj().T),gauge_error

def check(sides,steps,M=72):
    # The two remaining vector components cancel the charged ghosts.
    # For the neutral component the 12-curl has eigenvalue G12.
    v=2-2*np.cos(np.pi*(np.arange(M//2)+.5)/(M//2))
    sums=(v[:,None]+v[None,:]).reshape(-1)
    def calc(ev,m):
        total=0.
        for t in np.array_split(sums,6):
            x=ev[:,None]+t[None,:]
            if np.min(x)+.25*m*m<=0:
                raise ArithmeticError('unregulated unstable mode')
            total+=np.sum(-np.log1p(-.75*m*m/(x+m*m)))
        return total/(len(ev)*len(sums))
    free={m:calc(sums,m) for m in steps}
    cases=[]
    for N in sides:
        B=pi/N
        ev,err=plane(N)
        step={}
        for m in steps:
            charged=4*(calc(ev,m)-free[m])/B**2
            neutral=(calc(np.cos(B)*sums,m)-free[m])/B**2
            step[m]=charged+neutral
        print(f'N={N}, gauge error {err:.2g}, {step}',flush=True)
        cases.append(dict(N=N,B=B,gauge_error=err,delta=step))
    controls=[]
    for m in steps:
        ref=response(m)['Wilson']
        y=[c['delta'][m] for c in cases]
        extrap=[]
        for n in range(1,len(sides)):
            y=[(4**n*b-a)/(4**n-1) for a,b in zip(y,y[1:])]
            extrap.append(float(y[-1]))
        abs_err=abs(extrap[-1]-ref)
        ctrl=dict(m=m,Wilson=ref,extrapolation=extrap,absolute_difference=abs_err)
        print(ctrl)
        controls.append(ctrl)
    return dict(grid=M,cases=cases,controls=controls)

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    ladder=[dict(j=j,**response(4.*2.**(-j))) for j in range(19)]
    macros=[]
    for i in (1,7,13):
        rec={key:sum(v[key] for v in ladder[i:i+6]) for key in ('constant_spin','Wilson')}
        macros.append(dict(first_j=i,**rec))
    print(macros)
    magnetic=check((64,128,256,512),(4.,2.,1.))
    out=dict(steps=ladder,groups=macros,magnetic=magnetic)
    if max(d['absolute_difference'] for d in magnetic['controls'])>2.e-7:
        raise ArithmeticError('finite magnetic extrapolation mismatch')
    if args.write:
        (ROOT/'data'/'wilson_bf_ladder.json').write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':
    main()
