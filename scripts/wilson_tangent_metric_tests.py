"""Direct flat Schur tests for the actual sequence of input actions; checks for the local extension."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from wilson_velocity_symbol_tests import BITS, one_step, omega, star
from wilson_covariant_lift_tests import cell_matrices, inverted, local_filter

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_tangent_metric_tests.json"


def precision(p,j):
    """Use the full covariance on lifted transverse probes and then invert the compression."""
    n=len(p)
    ok=omega(p)>1.e-20
    res=np.zeros((n,4,4),complex)
    k=p[ok]
    if not len(k):
        return res
    if j==0:
        g=np.expm1(1j*k)[:,:,None]
        res[ok] = omega(k)[:,None,None]*np.eye(4)-g@star(g)
        return res
    y=np.linalg.qr(np.expm1(1j*k)[:,:,None],mode="complete")[0][:,:,1:]
    base=y.copy()
    cov=np.zeros((len(k),3,3),complex)
    for l in range(j):
        t=y.reshape(len(base),-1,3)
        cov+=star(t)@t/12
        k=(k[:,None]/2+np.pi*BITS).reshape(-1,4)
        y=star(one_step(k))@np.repeat(y,16,axis=0)
    z=(y/np.sqrt(omega(k))[:,None,None]).reshape(len(base),-1,3)
    cov+=star(z)@z
    res[ok]=base@np.linalg.solve(cov,star(base))
    return res


def test(q,j,cnt):
    k=q/2+np.pi*BITS
    R=np.kron(np.exp(-1j*k@BITS.T)/4,np.eye(4))
    g,_,Q,free=cell_matrices(q)
    fine=precision(k,j)
    high=precision(q[None],j+1)[0]
    d=R.reshape(-1,4,64)
    P=star(R)@(fine@d).reshape(64,64)
    Hess=P+12*star(Q)@Q
    A=np.zeros((64,4),complex)
    K=Hess[np.ix_(free,free)]
    assert np.linalg.eigvalsh(K).min()>1.e-5
    A[free]=np.linalg.solve(K,12*star(Q[:,free]))
    assert np.max(abs(Hess@A-12*star(Q)))<1.e-10
    D=Q@A-np.eye(4)
    assert np.max(abs(star(A)@P@A+12*star(D)@D-high))<1.e-10
    cnt["successive_schur"]+=1
    cnt["fine_aliases"]+=16
    Av=(A+inverted(A,q))/2
    L=star(R)@local_filter(R@Av,k)
    T=np.linalg.lstsq(g,L-A,rcond=1.e-13)[0]
    assert np.max(abs(A+g@T-L)) < 2.e-9
    assert np.max(abs(star(L)@P@L-star(A)@P@A))<1.e-10
    cnt["gauge_identical_price"]+=1
    w=omega(q)
    if j:
        bare=precision(k,0)
        if np.linalg.norm(fine-bare)>1.e-6:
            cnt["distinct_inputs"]+=1
    # This is a finite diagnostic at chosen constants. The proof does not require
    # these to work at untested momenta or the full group average to equal inversion.
    kappa=8
    S=np.eye(4)+kappa*high-star(L)@(np.eye(64)+kappa*P)@L/4
    assert np.linalg.eigvalsh(S).min()>=w/40-1.e-9
    cnt['weighted_slack']+=1
    if w<1.e-22:
        assert np.max(abs(L-.5*np.tile(np.eye(4),(16,1)))) < 1.e-10
        cnt["harmonic_equalities"]+=1

def recursion(rng,cnt):
    for levels in [1,2,4,16,64]:
        n=6
        M=[]; R=[]; D=[]
        B0=np.eye(n)
        A=B0.copy()
        for j in range(levels):
            rand=rng.normal(size=(n,n))
            rot=np.linalg.qr(rand)[0]
            T=rot@np.diag([1,.93,.75,.6,.3,.1])
            noise=rng.normal(size=(n,n))*4.**(j-levels)*.005
            M.append(T+noise)
            D.append(np.eye(n)-T.T@T)
            R.append(M[-1].T@M[-1]+D[-1]-np.eye(n))
            A=M[-1].T@A@M[-1]+D[-1]
        N=np.eye(n); corr=np.eye(n); accum=np.zeros((n,n))
        for j in reversed(range(levels)):
            accum+=N.T@D[j]@N
            corr+=N.T@R[j]@N
            N=M[j]@N
        assert np.max(abs(A-corr))<1.e-12
        assert np.max(abs(A-N.T@B0@N-accum))<1.e-12
        cnt["noncommuting_levels"]+=levels
    for m in range(2,34):
        fold=lambda x: m-np.abs((x+m)%(4*m)-2*m)
        t=np.arange(-m,m+1)
        assert np.array_equal(fold(t),t)
        x=np.arange(-4*m,4*m+1)
        assert np.all(fold(x)==fold(x+4*m))
        assert np.all(np.abs(np.diff(fold(x)))==1)
        cnt["folded_edge_images"]+=len(x)-1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    rng=np.random.default_rng(247007)
    cnt=Counter()
    for j,count in enumerate([64,40,20,5]):
        pts=[np.zeros(4)]+[m*np.array([1.]*i+[0.]*(4-i)) for i in [1,2,4]
                                for m in [1.e-3,.7,np.pi]]
        pts.extend(rng.uniform(-np.pi,np.pi,(count,4)))
        for q in pts:
            test(q,j,cnt)
    recursion(rng,cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics, no certified uniform kappa"},
                 sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=='__main__':
    main()
