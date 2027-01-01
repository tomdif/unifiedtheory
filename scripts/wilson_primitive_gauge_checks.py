"""Open primitive product rules, gradient feedback and endpoint uniqueness tests."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from wilson_chart_row_checks import grid
from wilson_second_price_checks import block, exp, skew, linearization, qmul

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_primitive_gauge_checks.json"


def test(cnt,rng,shape):
    (vs,es,fs,_),D,d,c,J,P,T=grid(shape)
    e=len(D)
    n=len(J)
    tail=np.argmin(D,axis=1)
    head=np.argmax(D,axis=1)
    index={x:i for i,(x,_) in enumerate(vs)}
    base=np.array([index[x] for x,_ in fs])
    theta=rng.normal(size=(len(d),3))*.01
    a=d.T@theta
    assert np.max(abs(T.T@a-d@T@theta))<2e-14
    assert np.max(abs(d.T@T.T@a-a))<2e-14
    assert np.max(abs(D.T@a))<2e-14
    h=rng.normal(size=(n,3))
    # (h_tail + h_head) cross a, and removal of the adjoint curl.
    y=np.cross(h[tail]+h[head],a)
    co=d.T@np.cross(2*h[base],theta)
    assert np.max(abs(J@co))<1e-13
    assert np.linalg.norm(y-co)>1e-4
    diff=h[head]-h[tail]
    rhs=np.zeros_like(y)
    for f in range(len(d)):
        for l in np.nonzero(d[f])[0]:
            rhs[l]+=d[f,l]*np.cross(h[tail[l]]+h[head[l]]-2*h[base[f]],theta[f])
            assert (np.linalg.norm(h[tail[l]]+h[head[l]]-2*h[base[f]])<=
                    2*sum(np.linalg.norm(diff[j]) for j in np.nonzero(d[f])[0])+1e-14)
            cnt['open_incidences']+=1
    assert np.max(abs(rhs-y+co))<2e-13
    assert np.max(abs(J@(rhs-y)))<2e-13
    assert abs(np.sum(diff*(y-rhs)))<1e-12
    cnt['product_orthogonality']+=1
    # Left/right quaternion finite generator estimate from the integral proof.
    z=exp(h)
    b=rng.normal(size=a.shape)*.03
    right=qmul(qmul(exp(-b),z[tail]),exp(a))
    def imag(x):
        return np.column_stack((np.zeros(len(x)),x))
    leading=qmul(z[tail],imag(a))-qmul(imag(b),z[tail])
    remainder=right-z[tail]-leading
    size=np.linalg.norm(b,axis=1)+np.linalg.norm(a,axis=1)
    assert np.all(np.linalg.norm(remainder,axis=1)<=size*np.linalg.norm(right-z[tail],axis=1))
    cnt['chord_remainders']+=e
    # Construct a sparse gradient feedback row by row, using only one
    # square at a time to write the two endpoint differences.
    I=np.eye(3)
    L=np.zeros((3*e,3*e))
    for f in range(len(d)):
        edges=np.nonzero(d[f])[0]
        for l in edges:
            w=np.zeros(n)
            w[tail[l]]+=1
            w[head[l]]+=1
            w[base[f]]-=2
            coeff=np.linalg.lstsq(D[edges].T,w,rcond=None)[0]
            assert np.linalg.norm(coeff@D[edges]-w)<2e-14
            for j,k in zip(edges,coeff):
                L[3*l:3*l+3,3*j:3*j+3]-=d[f,l]*k*skew(theta[f])
    assert np.max(abs(L@diff.ravel()-rhs.ravel()))<1e-13
    A=skew(a)
    r=np.linalg.norm(a,axis=1)
    W=block(((1-r/np.tan(r))/r**2)[:,None,None]*(A@A))
    L-=W
    K=np.eye(3*e)+W-block(A)
    J3=np.kron(J,I)
    D3=np.kron(D,I)
    dz=np.linalg.solve(np.eye(3*e)-D3@J3@L,D3@J3@K)
    zeta=J3@(K+L@dz)
    z0,_,_=linearization(a,D,exp(a),1.)
    assert np.max(abs(zeta-z0.reshape(3*n,-1)))<5e-13
    assert np.linalg.norm(D3@zeta-dz)<1e-12
    cnt['feedback_matrix_entries']+=zeta.size


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(913461)
    for shape in [(2,2,2,2),(3,2,2,2),(3,3,2,3)]:
        test(cnt,rng,shape)
    s=json.dumps({"counts":cnt, "scope":"finite open-cell identities and two independent linear solves only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

