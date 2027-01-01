"""A 104-row Wilson curl minor by exact elimination and an independent modular check."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product,combinations
from wilson_target_rotation_tests import cayley,inv,mul


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_spacetime_chart_tests.json"

def box(L):
    d=4
    V=sorted(L)
    def add(x,i,s=1):
        return tuple(a+s*(j==i) for j,a in enumerate(x))
    E=sorted(set(e for v in V for i in range(d) for e in [(v,i),(add(v,i,-1),i)]))
    F=sorted(set((add(add(v,i,-u),j,-w),i,j) for v in V for i,j in combinations(range(d),2) for u,w in product(range(2),repeat=2)))
    def boundary(q):
        v,i,j=q
        return [(v,i,1),(add(v,i),j,1),(add(v,j),i,-1),(v,j,-1)]
    H=sorted(set((x,i) for f in F for x,i,s in boundary(f)))
    B=np.zeros((len(F),len(H)),dtype=np.int64)
    for n,q in enumerate(F):
        for x,i,s in boundary(q):
            B[n,H.index((x,i))]=s
    S=B[:,[H.index(e) for e in E]]
    return H,E,F,B,S


def bareiss(Y):
    A=[[int(z) for z in row] for row in Y]
    n=len(A)
    sign,old=1,1
    for k in range(n-1):
        i=next(i for i in range(k,n) if A[i][k])
        if i!=k:
            A[k],A[i]=A[i],A[k]
            sign=-sign
        pivot=A[k][k]
        for i in range(k+1,n):
            c=A[i][k]
            for j in range(k+1,n):
                a=A[i][j]*pivot-c*A[k][j]
                b,r=divmod(a,old)
                assert not r
                A[i][j]=b
        old=pivot
    return sign*A[-1][-1]


def basis(X,p):
    M=X.copy()%p
    m,n=M.shape
    piv=[]
    det=1
    for j in range(n):
        i=len(piv)
        if i==m:
            break
        nz=np.flatnonzero(M[i:,j])
        if not len(nz):
            continue
        a=i+int(nz[0])
        if i!=a:
            M[[i,a]]=M[[a,i]]
            det=-det
        det=(det*int(M[i,j]))%p
        M[i]=M[i]*pow(int(M[i,j]),p-2,p)%p
        M[i+1:]=(M[i+1:]-M[i+1:,j:j+1]*M[i])%p
        piv.append(j)
    return piv,det%p

def data():
    V=list(product(range(1),range(2),range(2),range(2)))[:6]
    H,E,F,B,S=box(V)
    X=np.array([(i*i%97)%7-3 for i in range(1,len(H)*3+1)],dtype=np.int64).reshape(-1,3)
    J=(S[:,:,None]*(B@X)[:,None,:]).reshape(len(F),-1)
    omit=[48,49,50,60,61,62,75,76,77,87,88,89,108,109,110,119,120,121,122]
    sel=[i for i in range(123) if i not in omit]
    return H,E,F,B,S,X,J,sel


def certify(cnt):
    H,E,F,B,S,X,J,sel=data()
    assert (len(E),len(F),len(H))==(41,104,204)
    assert J.shape==(104,123)
    assert np.all(np.sum(abs(B),axis=1)==4)
    assert np.all(np.sum(abs(S),axis=0)==6)
    # Entries have absolute value <=12, so the int64 operations forming J and
    # reducing mod 101 below cannot overflow. The exact determinant uses Python ints.
    assert np.max(abs(J))<=12
    assert basis(J,101)==(sel,33)
    det=bareiss(J[:,sel])
    assert det==4997199793249085501076282702240551423555847233440325564255564464128
    assert det%101==33
    cnt["rows"]=len(F)
    cnt["output_links"]=len(E)
    cnt["all_links"]=len(H)
    cnt["determinant"]=det
    cnt["mod101"]=det%101


def words(H,F):
    def add(x,i):
        return tuple(q+(k==i) for k,q in enumerate(x))
    return np.array([[H.index((v,i)),H.index((add(v,i),j)),
                      H.index((add(v,j),i)),H.index((v,j))] for v,i,j in F])


def hol(U,w):
    return mul(mul(U[w[:,0]],U[w[:,1]]),inv(mul(U[w[:,3]],U[w[:,2]])))

def derivatives(cnt):
    H,E,F,B,S,X,J,sel=data()
    w=words(H,F)
    idx=[H.index(e) for e in E]
    # Compute every component of the scaled row by differentiating
    # the original based product, including derivative of inverse orientation.
    for k in [6,9,13]:
        h=2.**(-k)
        U=cayley(h*X)
        A=hol(U,w)
        L=np.zeros_like(J,dtype=float)
        for j in range(123):
            d=np.zeros((len(H),4))
            i=idx[j//3]
            d[i]=mul(np.eye(4)[1+j%3],U[i])
            R=0.
            for a in range(4):
                z=[(d if a==q else U)[w[:,q]] for q in range(4)]
                R=R+mul(mul(z[0],z[1]),inv(mul(z[3],z[2])))
            L[:,j]=-R[:,0]/h
        assert np.max(abs(L-J))<300*h
        assert np.max(abs(A[:,1:]/h-B@X))<300*h
        if k==13:
            sign,val=np.linalg.slogdet(L[:,sel])
            assert sign==1 and abs(val-np.log(float(cnt["determinant"])))<.15
        cnt["original_group_entries"]+=L.size


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    certify(cnt)
    derivatives(cnt)
    s=json.dumps({"counts":cnt, "scope":"exact integer minor, exact modular replay and floating-point quaternion orientations"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

