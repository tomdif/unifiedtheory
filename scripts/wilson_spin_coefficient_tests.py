"""Independent finite Fourier matrix evaluation and finite-stencil projections."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.special import i0e, i1e

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_spin_coefficient_tests.json"


def mode_table(d,n,cnt):
    # Sum independently over all four frequencies. Omit spatially
    # constant modes of the d-dimensional gradient projection.
    p=np.indices((n,)*4).reshape(4,-1).T*(2*np.pi/n)
    g=np.exp(1j*p)-1
    whole=(abs(g)**2).sum(axis=1)
    g=g[:,:d]
    mask=np.sum(abs(g)**2,axis=1)>0
    g=g[mask]
    w=np.sum(abs(g)**2,axis=1)
    s=1/whole[mask]
    t=abs(g)**2
    X=np.eye(d)[None,:,:]-g[:,:,None]*g.conj()[:,None,:]/w[:,None,None]
    X*=np.sqrt(s)[:,None,None]
    # Each column of X is a separate white input on one color.
    # The factor two below is the squared cross action on a unit color.
    def gram(a):
        a=a.reshape(d,-1)
        return 2*(a.conj()@a.T).real/n**4
    Dlist=[]
    Rlist=[]
    direct=np.zeros((d,d))
    filt=np.zeros((6,d,d))
    for u in range(d):
        v=np.eye(d)[u]
        DV=np.zeros_like(X)
        for i in range(d):
            for j in range(i+1,d):
                Z=g[:,i,None]*X[:,j]-g[:,j,None]*X[:,i]
                # Construct the two spin links and differentiate them directly.
                K_i=(1+g[:,i,None])*X[:,j]
                K_j=-(1+g[:,j,None])*X[:,i]
                spin_i=-g[:,i,None].conj()*(-4*K_i*v[j])
                spin_j=-g[:,j,None].conj()*(4*K_j*v[i])
                spin_i-=g[:,j,None].conj()*(-4*K_j*v[j]+Z*(-v[i]+2*v[j]))
                spin_j-=g[:,i,None].conj()*(4*K_i*v[i]+Z*(v[j]-2*v[i]))
                DV[:,i]+=spin_i
                DV[:,j]+=spin_j
        DV+=2*(g.conj()[:,:,None]*X).sum(axis=1)[:,None,:]*v[None,:,None]
        R=2*(1+g[:,u,None].conj())*X[:,u]+np.sum(g.conj()[:,:,None]*DV,axis=1)/w[:,None]
        assert np.max(abs(R+(2+g[:,u,None].conj())*X[:,u]))<3e-12
        assert np.max(abs(DV[:,u]+w[:,None]*X[:,u]))<3e-12
        Dlist.append(DV/np.sqrt(w[:,None,None]))
        Rlist.append(R)
        cnt["cell_rows"]+=len(g)
    Dlist=np.stack(Dlist)
    Rlist=np.stack(Rlist)
    GD,GR=gram(Dlist),gram(Rlist)
    G=np.sum(s)/n**4
    T=np.sum(t[:,0]*s)/n**4
    I=np.sum(t[:,0]*t[:,1]*s/w)/n**4
    for u in range(d):
        for v in range(d):
            f=np.eye(d)[u]+np.eye(d)[v]
            a=4*sum(np.sum(abs(X[:,k])**2) for k in range(d))*np.sum(f*f)
            for i in range(d):
                for j in range(i+1,d):
                    Z=g[:,i,None]*X[:,j]-g[:,j,None]*X[:,i]
                    a+=2*np.real(np.sum((-2*X[:,i]*f[j]).conj()*Z*(f[j]-2*f[i])))
                    a+=2*np.real(np.sum((-2*X[:,j]*f[i]).conj()*Z*(-f[i]+2*f[j])))
                    a-=4*np.sum(abs(Z)**2)*f[i]*f[j]
            direct[u,v]=2*a/n**4
    diag=np.diag(direct)/4
    direct=(direct-diag[:,None]-diag[None,:])/2
    e=np.eye(d)
    assert np.max(abs(direct-e*(d-1)*(8*G-4*T)))<5e-12
    assert np.max(abs(GD-e*(d-1)*(2*T+64*G/d-8*(T-(d-2)*I))))<5e-12
    assert np.max(abs(GR-e*2*(d-1)*(4*G/d-I)))<5e-12
    cnt["full_mixed_matrix_entries"]+=3*d*d
    for j,k in enumerate((1,2,4,8,16,64)):
        filt[j]=gram(Dlist*(1-w[None,:,None,None]/16)**k)
    assert np.all(np.linalg.eigvalsh(filt[:-1]-filt[1:])>0)
    cnt["strict_filter_improvements"]+=5
    assert np.linalg.eigvalsh(direct-GD+GR+2*e)[-1]<0.
    cnt["negative_even_with_ricci"]+=d

def scalar(cnt):
    def density(t,d):
        a=i0e(2*t)
        c=i1e(2*t)
        u=2*(a-c)
        return u**2*t*a**(d-2)*(1 if d==4 else a+c)
    def value(fun):
        val,err=quad(fun,0,np.inf,epsabs=1.e-12,epsrel=1.e-12)
        assert err<3e-12
        return val
    G=value(lambda t:i0e(2*t)**4)
    I=value(lambda t:density(t,4))
    assert abs(I-G/3)<1e-11
    J=value(lambda t:density(t,3))
    out=[]
    for d,t in ((3,J),(4,I)):
        free=(d-1)*(.5+(8-64/d)*G-8*(d-2)*t)
        phys=free+2*(d-1)*(4*G/d-t)
        if d==4:
            assert abs(free-(1.5-40*G))<1e-10
            assert abs(phys-(1.5-36*G))<1e-10
        assert phys+4*(d+2)*np.pi**2/(3*32**2)<-2
        cnt["negative_box_constants"]+=1
        out.append((d,t,free,phys))
    print("G4",G,"dimension, integral, penalty one, constrained",out)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    for d in (3,4):
        for n in (4,5,7,9):
            mode_table(d,n,cnt)
    scalar(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

