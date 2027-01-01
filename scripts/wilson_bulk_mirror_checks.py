"""Check the clock kernels, lattice projections, angular sectors and diagonal alias formula."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from itertools import combinations, product


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_bulk_mirror_checks.json"


def scalar(cnt):
    for m in (8,17,32):
        for j in range(m):
            r=F(j,m)
            def g(x):
                return 2*(1-r-2*x)/((1-r)**2+4*r*x)
            for i in range(m+1):
                x=F(i,m)
                for k in range(i,m+1):
                    y=F(k,m)
                    assert g(x)>=g(y)
                    assert x*(1-y)*(g(x)-g(1))<=y*(1-x)*(g(y)-g(1))
                    cnt["rational_row_tests"]+=1
    for L in range(2,101):
        assert 3*L**4-(3*L+1)*(L-1)**3==8*L**3-6*L**2+1
        cnt["interior_ranks"]+=1


def sector(cnt):
    # Worst coordinate of x, nearest phase in the two diagonal choices.
    for m in (6,8,11):
        p=np.array(list(product(range(m),repeat=4)))
        z=np.exp((2j*np.pi/m)*p)
        mag=abs(z-1)
        j=mag.argmax(axis=1)
        q=mag.max(axis=1)
        maxima=z[np.arange(len(p)),j]
        for l in range(4):
            use=mag[:,l]<q/2
            assert not np.any(use & (j==l))
            for sign in (-1,1):
                assert np.all(abs(z[use,l]*maxima[use]**sign-1)>=q[use]/2-1e-13)
            cnt["angular_choices"]+=len(p)-1
    for u,v in product(range(-16,17),repeat=2):
        assert max(abs(u+v),abs(u-v))>=abs(u)
        cnt["displacement_choices"]+=1


def green(n,cnt):
    # Compute the full covariance on a small periodic lattice from
    # the curl multiplier. All arrays use the lower-corner convention.
    grid=(n,)*4
    dims=tuple(range(4))
    alpha=list(combinations(dims,2))
    idx=np.indices(grid).transpose(1,2,3,4,0)
    z=np.exp(2j*np.pi*idx/n)
    q=z-1
    d=np.zeros(grid+(6,4),complex)
    for a,(i,j) in enumerate(alpha):
        d[...,a,j]=q[...,i]
        d[...,a,i]=-q[...,j]
    lam=(abs(q)**2).sum(-1)
    lam.flat[0]=1
    P=(d@d.conj().swapaxes(-1,-2))/lam[...,None,None]
    assert np.max(abs(P@P-P))<1e-12
    assert abs(P.trace(axis1=-2,axis2=-1).sum()-3*(n**4-1))<1e-9
    G=1.5*abs(np.fft.ifftn(P,axes=dims))**2
    S=np.fft.fftn(G,axes=dims)
    assert abs(S[0,0,0,0].sum()-4.5*(1-1/n**4))<1e-12
    assert np.linalg.eigvalsh(S).min()>3/64-1e-11
    cnt["gaussian_mode_matrices"]+=n**4
    weights=np.empty(grid+(6,),complex)
    for a,p in enumerate(alpha):
        i,j=sorted(set(dims)-set(p))
        weights[...,a]=(1+z[...,i])*(1+z[...,j])/4
    # x_0+x_1 is height and x_0-x_1 the transverse coordinate.
    D=np.zeros_like(weights)
    D[...,1]=weights[...,1]  # 02
    D[...,3]=-weights[...,3] # 12
    assert abs(D[n//2,n//2,0,0]).max()<1e-12
    A=np.einsum("...i,...ij,...j->...",D,S,D.conj())
    assert abs(A.imag).max()<1e-11
    A=A.real
    C=np.fft.ifftn(A)
    t,x,y,w=idx.transpose(4,0,1,2,3)
    B=C[(t+x)%n,(t-x)%n,y,w]
    H=np.fft.fftn(B).real
    # On the finite even torus only characters of the same parity occur.
    # The pullback repeats a point twice. Dividing by two gives the
    # normalized density on the actual image lattice.
    assert abs(H[(t+x)%2==1]).max()<1e-11
    half=n//2
    ans=(A+np.roll(A,(half,half),axis=(0,1)))/2
    assert np.max(abs(H[(t+x)%n,(t-x)%n,y,w]/2-ans))<1e-11
    cnt["parity_alias_checks"]+=n**4

    # Independent direct average of the 8 translated faces.
    shifts=[]
    for a,sgn in ((1,1),(3,-1)):
        i,j=sorted(set(dims)-set(alpha[a]))
        for e,f in product(range(2),repeat=2):
            v=np.zeros(4,dtype=int)
            v[i]=e
            v[j]=f
            shifts.append((a,v,sgn/4))
    C0=np.zeros(grid)
    for a,i,ai in shifts:
        for b,j,aj in shifts:
            C0+=ai*aj*np.roll(G[...,a,b],tuple(j-i),axis=dims)
    assert np.max(abs(C0-C))<1e-11
    cnt["physical_cell_covariances"]+=n**4


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    scalar(cnt)
    sector(cnt)
    for n in (4,6,8,10):
        green(n,cnt)
    s=json.dumps({"counts":cnt, "scope":"Exact scalar tests and finite Fourier models only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

