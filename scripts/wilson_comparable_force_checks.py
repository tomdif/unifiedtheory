"""Check two nested SU(2) force insertions with compact and full test matrices."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from wilson_second_price_checks import (system, exp, im, rot, skew, quaternion,
                                         face_values, linearization)

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_comparable_force_checks.json"


def incidence(sys):
    vs,fs,D,d,J,P,A,heads,tails,cells=sys
    d2=np.zeros((len(cells),len(fs)))
    for c,word in enumerate(cells):
        for f,s,p in word:
            d2[c,f]=s
    assert not (d2@d).any() and not (d@D).any()
    def row(path):
        b=np.zeros(len(A))
        for e,s in path:
            b[e]+=s
        return b
    # The two coefficient tensors represent -Z1 and +Z3.
    C1=np.zeros((len(A),len(fs),len(A)))
    C3=np.zeros((len(cells),len(fs),len(A)))
    for f,w in enumerate(fs):
        for j,(e,s) in enumerate(w):
            C1[e,f]+=2*s*row(w[:j+(s<0)])
    for c,word in enumerate(cells):
        prev=np.zeros(len(A))
        for f,s,p in word:
            C3[c,f]-=s*(2*row(p)+prev)
            prev+=s*d[f]
    lap=d@d.T+d2.T@d2
    return d2,C1,C3,lap


def tensors(sys,g,root):
    vs,fs,D,d,J,P,A,heads,tails,cells=sys
    U=exp(g*A)
    F=im(face_values(U,fs))/g
    z,R,_=linearization(A,D,U,g)
    # Work in a fixed rooted section.
    R+=2*g*np.einsum('lab,bjk->lajk',skew(A),z[root])
    z-=z[root:root+1].copy()
    assert np.max(abs(D.T@R.reshape(len(A),-1)))<2e-10
    score=np.zeros_like(A)
    for f,w in enumerate(fs):
        for j,(e,s) in enumerate(w):
            score[e]+=s*rot(quaternion(U,w[:j+(s<0)])).T@F[f]
    div=np.zeros_like(A)
    for v in range(3):
        div+=2*g*np.cross(z[tails,:,np.arange(len(A)),v],np.eye(3)[v])
    return F,score-div,R


def check(cnt,rng,n):
    sys=system(n,rng)
    vs,fs,D,d,J,P,A,heads,tails,cells=sys
    d2,C1,C3,lap=incidence(sys)
    # Two arbitrary Green tests. In the first case the discrete terminal
    # rows vanish. In the second case keep both terminals explicitly.
    G=np.linalg.inv(lap)
    I=np.eye(len(fs))
    H=.1*I+.02*rng.normal(size=G.shape)
    H=(H+H.T)/2
    vals=[tensors(sys,t,0) for t in (1/50,1/100,1/200,1/400)]
    for main,inner in [(G,G),(.8*G,H),(H,G)]:
        b=d.T@main
        beta=d.T@inner
        assert np.max(abs(J@b))+np.max(abs(J@beta))<1e-12
        # Restrict to a few outputs to keep the memory footprint low.
        ix=np.arange(min(9,len(fs)))
        C=np.einsum('el,eik->lik',b[:,ix],C1)+np.einsum(
              'cl,cik->lik',(d2@main)[:,ix],C3)
        field=C@A
        assert np.max(abs((d@b+(d2.T@d2)@main)-lap@main))<1e-12
        for u in np.eye(3):
            v=beta@np.cross(u,field)
            assert np.max(abs(J@v))<2e-12 and np.max(abs(v@u))<1e-13
            cnt['adjoint_curl_corrections']+=1
        def crossrow(U):
            return np.cross(field,U).sum(axis=1)
        def contract(R):
            # Sum C[i,k] beta[e,i] (D_{e,u} a_k) cross u over i,e,k,u.
            mat=beta@C
            bundle=sum(np.cross(R[:,:,:,v].transpose(0,2,1),np.eye(3)[v])
                       for v in range(3))
            return np.einsum('lek,kec->lc',mat,bundle)
        assert np.max(abs(contract(np.einsum('ij,ab->iajb',P,np.eye(3)))))<1e-14
        prev=None
        for g,(F,score,R) in zip((1/50,1/100,1/200,1/400),vals):
            terminal=(I-lap@main).T@F
            short_terminal=(I-lap@inner).T@F
            lead=(b.T@score)[ix]
            rem=(F-terminal)[ix]-lead
            first=crossrow(F)
            self_term=contract(R)
            corr=crossrow(beta.T@score)-self_term
            # Direct product rule for the linear correction applied to a velocity.
            errors=np.array([np.linalg.norm(rem-g*first),
                             np.linalg.norm(rem-g*(corr+crossrow(short_terminal))),
                             np.linalg.norm(g*self_term)])
            control=np.linalg.norm(rem+g*first)
            assert np.max(errors)<3*g*g*np.sqrt(len(A))
            assert np.linalg.norm(rem-g*first)<.2*control
            if prev is not None:
                ratio=prev[0]/errors
                assert np.all((3.5<ratio)&(ratio<4.5)),ratio
                assert 1.85<prev[1]/control<2.15
                cnt['quadratic_remainder_ratios']+=3
                cnt['reversed_sign_linear_controls']+=1
            prev=errors,control
            cnt['tested_face_coordinates']+=3*len(ix)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    for n in (2,3):
        check(cnt,np.random.default_rng(87181+n),n)
    s=json.dumps({"counts":cnt, "scope":"finite open cubes with free boundary, numerical Taylor and sign checks only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

