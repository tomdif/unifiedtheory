"""Check a restricted face velocity against a rooted log derivative at walls."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from wilson_chart_row_checks import grid
from wilson_second_price_checks import exp, rot, skew, linearization

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_long_log_checks.json"


def restrict(small,big):
    table={v:j for j,v in enumerate(big)}
    return np.array([table[v] for v in small])


def mv(A,x):
    return np.einsum('ijk,ik->ij',A,x)


def check(shape,rng,cnt):
    (vs,es,fs,_),D,_,_,J,P,T=grid(shape)
    other=tuple(n+1 for n in shape)
    (_,ep,fp,_),_,_,_,Jp,_,Tp=grid(other)
    E=restrict(es,ep)
    I=restrict(fs,fp)
    beta=Tp.T[I]
    W=T@beta
    assert np.max(abs(Jp@W.T))<1e-12
    V=W[:,E]
    loss=np.max(abs(J@V.T),axis=0)
    assert max(loss)>.001
    ell=int(np.argmax(loss))
    assert np.linalg.norm(P@V[ell]-V[ell])>.001
    cnt["nonzero_restriction_errors"]+=1
    tails=np.argmin(D,axis=1)
    heads=np.argmax(D,axis=1)
    ix={x:i for i,(x,_) in enumerate(vs)}
    base=np.array([ix[x] for x,_ in fs])
    root=len(vs)-1
    a=P@rng.normal(size=(len(es),3))*.26
    v=rng.normal(size=(len(vs),3))*.16
    v-=v[root].copy()
    B=T[ell,:,None]*beta[:,E]
    # Test the operator with a synthetic change of frame O_e O_i^T.
    linear=[]
    for u in np.eye(3):
        h=V[ell,:,None]*u
        moving=2*np.cross(V[ell,:,None]*v[tails]-B.T@v[base],u)
        z=J@h
        z-=z[root].copy()
        linear.append(P@(moving-np.cross(a,h+z[tails]+z[heads])))
    first=np.stack(linear,axis=-1)
    leading=(P@V[ell])[:,None,None]*np.eye(3)
    assert np.linalg.norm(first+first.swapaxes(1,2))<2e-12
    assert np.linalg.norm(first)>.001
    assert np.linalg.norm(np.cross(leading.swapaxes(1,2),np.eye(3)))<1e-12
    cnt['wall_scalar_contractions']+=len(es)
    errors=[]
    for g in (.04,.02,.01,.005):
        R=rot(exp(g*v))
        zeta,deriv,_=linearization(a,D,exp(g*a),g)
        # Restore the root after the mean-zero solve.
        deriv+=2*g*np.einsum("eij,jka->eika",skew(a),zeta[root])
        weights=np.einsum("fe,eai,fbi->eab",B,R[tails],R[base])
        obs=np.einsum("eika,kab->eib",deriv,weights)
        error=np.linalg.norm(obs-leading-g*first)
        errors.append(error)
        assert error<.1*g*np.linalg.norm(first)
        assert np.linalg.norm(D.T@obs.reshape(len(es),9))<3e-12
        cnt["rotated_wall_jets"]+=obs.size
    ratios=np.asarray(errors[1:])/errors[:-1]
    assert np.all((ratios>.23)&(ratios<.27)),errors
    cnt["second_order_halvings"]+=len(ratios)
    # A signed test of the second log must be taken before the absolute
    # coefficient bound, including near the wall.
    w=rng.uniform(-1,1,len(es))
    mu=a[(np.arange(len(es))+3)%len(es)]
    X=T.T@(w[:,None]*mu)
    assert np.linalg.norm(np.sum(X*X)-np.sum((w[:,None]*mu)*(T@X)))<2e-12
    assert np.all(np.linalg.norm(X,axis=1)<=abs(T.T)@(abs(w)*np.linalg.norm(mu,axis=1))+1e-12)
    cnt["weighted_face_rows"]+=len(fs)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(445338)
    for shape in ((2,2,2,2),(3,2,2,2),(3,3,3,2)):
        check(shape,rng,cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite restricted velocities using outer open inverse curl rows and synthetic rotations."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

