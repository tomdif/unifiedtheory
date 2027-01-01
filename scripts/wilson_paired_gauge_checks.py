"""Finite checks for paired Wilson forces, varying frames and the same-link bracket."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from wilson_rotation_current_checks import check, dot, quat
from itertools import combinations

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_paired_gauge_checks.json"


def conj(q):
    return q*np.array([1,-1,-1,-1])


def rot(q,v):
    p=np.concatenate([0*v[..., :1],v],axis=-1)
    return quat(quat(q,p),conj(q))[...,1:]


def derivative(u,a):
    return quat(np.eye(4)[1+a],u)


def skew(x):
    return np.cross(2*x,np.eye(3)).T


def variable_pair(cnt,rng):
    # Two noncommuting copies, a shared face and moving frames.
    h=1e-20
    for _ in range(25):
        q=rng.normal(size=(2,4))
        q/=np.linalg.norm(q,axis=1)[:,None]
        basis=rng.normal(size=(2,4,3))
        E=rng.normal(size=3)
        root=rng.normal(size=4)
        root/=np.linalg.norm(root)
        c=rng.normal(size=(2,4))
        beta=1.45
        def evaluate(a):
            p,b=a
            S=-dot(p,b)-np.sum(c*a)
            e=rot(quat(p,b),E)
            O=[rot(quat(p,root),np.eye(3)).T,rot(quat(b,p),np.eye(3)).T]
            phi=np.array([.83,.24])
            B=np.block([[O[i].T@skew(e)@O[j]*(phi[i]+phi[j])*.5
                        *(.65 if i!=j else 1.) for j in range(2)] for i in range(2)])
            chi=(p[0]+b[2]+1)**2/9
            f=np.einsum("ij,ijk->k",a,basis)
            df=np.vstack([quat(np.eye(4)[1:],a[j])@basis[j] for j in range(2)])
            alpha=df@(skew(E)@f)
            N=B*chi
            return S, N, alpha, df, np.exp(-beta*S)*(N.T@alpha), B, chi

        S,N,alpha,df,_,B,chi=evaluate(q)
        check(N.T,-N)
        J=np.zeros(6)
        dN=np.zeros((6,6,6))
        dB=np.zeros_like(dN)
        dc=np.zeros(6)
        da=np.zeros((6,6))
        div=0
        for j in range(6):
            z=q.astype(complex)
            z[j//3]+=1j*h*derivative(q[j//3],j%3)
            J[j],dN[j],da[j],_,F,dB[j],dc[j]=[x.imag/h for x in evaluate(z)]
            div+=F[j]
        br=np.zeros((6,6,6))
        for i in range(2):
            idx=slice(3*i,3*i+3)
            br[idx,idx,idx]=-2*np.cross(np.eye(3)[:,None,:],np.eye(3)[None,:,:])
        dform=da-da.T-np.einsum("ijk,k->ij",br,alpha)
        check(dform,2*(skew(E)@df.T).T@df.T)
        def velocity(M,dM):
            return M@J-(np.einsum("jlj->l",dM)+.5*np.einsum("lj,jlk->k",M,br))/beta
        Z=velocity(N,dN)
        check(Z,chi*velocity(B,dB)-B@dc/beta)
        # Exact differential identity before Haar integration.
        check(.5*np.sum(N.T*dform)/beta,alpha@Z+div*np.exp(beta*S)/beta,1e-8)
        cnt["varying_two_link_components"]+=36
        cnt["skew_divergence"]+=1


def shift(x,a,t=1):
    return np.roll(x,-t,axis=a)


def D(x,a):
    return shift(x,a)-x


def star(x,a):
    return shift(x,a,-1)-x


def lap(x):
    return sum(star(D(x,a),a) for a in range(4))


def mult(x,y):
    return x[...,None]*y


def con(k,x):
    axes=tuple(range(4))
    return np.fft.ifftn(np.fft.fftn(x,axes=axes)*np.fft.fftn(k)[...,None],axes=axes).real


def force(u):
    # Raw left forces from traversal of each positive face.
    j=np.zeros_like(u[...,1:])
    for a,b in combinations(range(4),2):
        x=u[a]
        y=shift(u[b],a)
        z=shift(u[a],b)
        w=u[b]
        p=quat(quat(x,y),conj(quat(w,z)))[...,1:]
        j[a]+=p
        j[b]+=shift(rot(conj(x),p),a,-1)
        j[a]-=shift(rot(conj(quat(quat(x,y),conj(z))),p),b,-1)
        j[b]-=rot(conj(quat(quat(x,y),conj(quat(w,z)))),p)
    return j

def hodge(cnt,rng):
    for n in (4,5,7,9):
        grid=(n,)*4
        idx=np.indices(grid)
        R=np.sqrt(np.sum(np.minimum(idx,n-idx)**2,axis=0))
        phi=np.maximum(1-R/(n*.53),0)
        sym=np.sum(4*np.sin(np.pi*idx/n)**2,axis=0)
        sym[R==0]=np.inf
        K=np.fft.ifftn(1/sym).real*np.maximum(1-(R/(n*.48))**2,0)**2
        psi=(R==0).astype(float)-lap(K)
        check(psi.sum(),1.)
        v=rng.normal(size=(4,)+grid+(3,))
        div=sum(star(v[a],a) for a in range(4))
        xi=con(K,div)
        j=np.stack([sum(star(D(v[a],b)-D(v[b],a),b) for b in range(4))
                    for a in range(4)])
        I=(0,)*4
        x=rng.normal(size=3)
        B=mult(phi,x+2*np.cross(x,xi-xi[I]))
        B0=mult(phi,x)
        check(B[I],x)
        for a in range(4):
            r=con(psi,v[a])
            q=con(K,j[a])
            C=con(K,mult(phi,j[a]))-mult(phi,q)
            check(v[a],D(xi,a)+q+r)
            hphi=shift(phi,a)
            Z=2*np.cross(x,mult(phi,q)+C*.5)
            residual=-D(B,a)+2*np.cross(shift(B0,a),v[a])-Z
            residual_check=-D(B0,a)+2*np.cross(x,mult(phi,r)-.5*C+
                           mult(hphi-phi,v[a]-shift(xi,a)+xi[I]))
            check(residual,residual_check)
            cnt["paired_gradient_and_profile_slots"]+=n**4
        def expval(eps):
            ln=np.sqrt(dot(v,v))[...,None]*eps
            return np.concatenate([np.cos(ln),v*eps*np.sinc(ln/np.pi)],axis=-1)
        t=1e-5
        check((force(expval(t))-force(expval(-t)))/(2*t),j,2e-7)
        u=expval(.15)
        p=rng.normal(size=(4,)+grid+(4,))
        p/=np.sqrt(dot(p,p))[...,None]
        internal=p.copy()
        internal[:]=p[0]
        gauge=np.stack([quat(quat(internal[a],u[a]),conj(shift(internal[a],a)))
                        for a in range(4)])
        check(force(gauge),rot(internal,force(u)))
        cnt["force_linearization_and_covariance_slots"]+=4*n**4


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(485)
    variable_pair(cnt,rng)
    hodge(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"finite identities and Taylor limits, no long rectangle or selected-law inference"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

