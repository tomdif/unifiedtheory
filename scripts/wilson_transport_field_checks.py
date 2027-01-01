"""Stress tests for the signed transport identities in Gaussian and compact posterior examples."""
import argparse
import json
from collections import Counter
from pathlib import Path
import numpy as np
from scipy.special import roots_legendre
from scipy.linalg import solve_continuous_lyapunov

if not __debug__:
    raise RuntimeError("Assertions required")
OUT = Path(__file__).resolve().parents[1]/"data/wilson_transport_field_checks.json"


def gaussian(rng, counts):
    # Potential 1/2 x'Kx + c'x/b. Move K by L, c by d.
    for n in [2,5,12,26]:
        for b in [1.,20.,50.,256.,1000.]:
            M=rng.normal(size=(n,n))
            K=np.eye(n)+M.T@M/n
            L=rng.normal(size=(n,n))
            L=(L+L.T)/2
            c,d=rng.normal(size=(2,n))
            S=-solve_continuous_lyapunov(K,L)
            a=-np.linalg.solve(K,d+S@c)/b
            x0=-np.linalg.solve(K,c)/b
            C=np.linalg.inv(K)/b
            mean=.5*(x0@L@x0+np.trace(C@L))+d@x0/b
            assert np.max(abs(S@C+C@S+b*C@L@C))<1e-11
            assert np.max(abs(S@x0+a+np.linalg.solve(K,d/b+L@x0)))<1e-11
            for x in rng.normal(size=(20,n)):
                adj=np.trace(S)/b-(S@x+a)@(K@x+c/b)
                h=.5*x@L@x+d@x/b
                assert abs(adj-h+mean)<1e-10
                counts["pointwise_Gaussian"]+=1


def compact(counts):
    # A single original Wilson tilt exp(b Re U) followed by a second
    # normalized likelihood exp(2 b V . U) at V=(cos(t),sin(t),0,0).
    # In the frame of the posterior pole integrate the radial variable
    # phi on S^3 and one tangent coordinate z on its S^2.
    node,w=roots_legendre(160)
    phi=(node+1)*np.pi/2
    wp=w*np.pi/2
    z,wz=roots_legendre(12)
    wz=wz/2
    s=np.cos(phi)
    sin=np.sin(phi)
    def radial(t,b):
        x,y=1+2*np.cos(t),2*np.sin(t)
        r=np.hypot(x,y)
        p=sin**2*np.exp(b*r*(s-1))
        coord=(s[:,None]*x-sin[:,None]*z*y)/r
        return coord,p/(p@wp)
    for b in [.1,.5,1.,4.,16.,64.]:
        for t in [.05,.71,1.32,2.1,2.7,3.01]:
            x,y=1+2*np.cos(t),2*np.sin(t)
            dx,dy=-y,2*np.cos(t)
            r=np.hypot(x,y)
            dr=(x*dx+y*dy)/r
            da=(x*dy-y*dx)/(r*r)
            coord,p=radial(t,b)
            E=lambda a: (wp*p)@(a@wz)
            mean=(wp*p)@s
            # Compute p(phi) * phi_dot via a one-dimensional flux.
            z0=wp@(sin**2*np.exp(b*r*(s-1)))
            psi=phi[:,None]*(node[None,:]+1)/2
            flux=-b*dr/z0*(phi/2)*((np.sin(psi)**2*
                np.exp(b*r*(np.cos(psi)-1))*(np.cos(psi)-mean))@w)
            assert np.max(abs(flux))>1e-9
            coord_y=(s[:,None]*y+sin[:,None]*z*x)/r
            score=b*(dx*coord+dy*coord_y)
            radial_grad=(-sin[:,None]*x-s[:,None]*z*y)/r
            for n in [1,2,3,5,7]:
                d=n*coord**(n-1)
                vel=E(-da*d*coord_y)+(wp*flux)@((d*radial_grad)@wz)
                cov=E(coord**n*score)-E(coord**n)*E(score)
                def H(u):
                    a,h=radial(u,b)
                    return (wp*h)@((a**n)@wz)
                def diff(h):
                    return (H(t+h)-H(t-h))/(2*h)
                eps=2e-4
                fd=(4*diff(eps)-diff(2*eps))/3
                fd2=(4*diff(eps/2)-diff(eps))/3
                assert abs(vel-cov)<3e-11 and max(abs(vel-fd),abs(vel-fd2))<1e-9,(t,b,n,vel,cov,fd)
                counts["compact_3_sphere"]+=1


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    c=Counter()
    gaussian(np.random.default_rng(272114),c)
    compact(c)
    body=json.dumps(c,sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=="__main__":
    main()
