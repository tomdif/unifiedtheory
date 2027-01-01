"""Numerical tests of small rotation limits, rank losses, and the radial convolution."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from scipy.linalg import null_space, block_diag
from scipy.spatial.transform import Rotation
from scipy.special import ive, roots_legendre

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_rotation_noise_tests.json"


def cross(x):
    return np.cross(x[:,None,:],np.eye(3)[None,:,:]).transpose(0,2,1)


def matrix(ends,R,n):
    out=np.zeros((len(R),3,n,3))
    i=np.arange(len(R))
    out[i,:,ends[:,0],:]+=np.eye(3)
    out[i,:,ends[:,1],:]-=R
    return out.reshape(3*len(R),3*n)


def graph_tests(cnt):
    rng=np.random.default_rng(3521879)
    for n in (4,7,12):
        ends=np.array([(i,j) for i in range(n) for j in range(i+1,n)
                       if j-i<=2 or j==n-1])
        m=len(ends)
        d=np.eye(n)[ends[:,0]]-np.eye(n)[ends[:,1]]
        u=null_space(d.T)
        assert u.shape==(m,m-n+1)
        for _ in range(20):
            x=rng.normal(size=(m,3))
            basis=2*cross(u.T@x).reshape(-1,3)/np.sqrt(n)
            e=np.linalg.eigvalsh(basis.T@basis)
            scale=2e5
            rot=Rotation.from_rotvec(2*x/scale).as_matrix()
            s=np.linalg.svd(matrix(ends,rot,n),compute_uv=False)
            got=(scale*s[-1:-4:-1])**2
            assert np.max(abs(got-e)) < 0.001*(1+e.max())
            cnt["flat_projected_eigenvalues"]+=3
            for kind in ("flat","axis","generic"):
                # Both endpoint frame choices vary.
                g=Rotation.random(n,random_state=rng).as_matrix()
                r=rng.normal(size=(m,3))
                if kind!="generic":
                    r[:,:2]=0.
                if kind=="flat":
                    r[:]=0.
                W=g[ends[:,0]]@Rotation.from_rotvec(r).as_matrix()@g[ends[:,1]].transpose(0,2,1)
                D=matrix(ends,W,n)
                h=null_space(D).shape[1]
                assert h==dict(flat=3,axis=1,generic=0)[kind]
                cnt["connection_kernel_ranks"]+=1
                if not h:
                    continue
                v=g[:,:,2]
                vv=v[ends[:,0]]
                J=block_diag(*[np.eye(3)-np.outer(t,t) for t in vv])
                N=null_space(D.T)
                a=N.T@J@N
                assert np.count_nonzero(np.linalg.eigvalsh(a)>1-1.e-9)>=2*(m-n)
                Wb=Rotation.from_rotvec(0.03*x).as_matrix()@W
                Nb=null_space(matrix(ends,Wb,n).T)
                assert N.shape[1]-Nb.shape[1]<=h
                # A same-size subspace after the maximal rank loss.
                keep=N@np.linalg.qr(rng.normal(size=(N.shape[1],Nb.shape[1])))[0]
                spectrum=np.linalg.eigvalsh(keep.T@J@keep)
                assert spectrum[0]>-1e-10 and spectrum[-1]<1+1e-10
                assert np.count_nonzero(spectrum>1-1.e-9)>=2*(m-n)-3
                cnt["compressed_unit_multiplicities"]+=1
                z=rng.normal(size=(m,3))
                kill=cross(z).reshape(-1,3)
                smaller=keep@null_space(kill.T@keep)
                assert np.linalg.norm(smaller.T@kill)<1e-10
                assert N.shape[1]-smaller.shape[1]<=6
                cnt["removal_of_arbitrary_remainder"]+=1

def radial_tests(cnt):
    # Z(a) with the constant e^a removed.
    def norm(a):
        a=np.asarray(a)
        return 2*ive(1,a)/np.where(a==0,1,a)+(a==0)
    v,w=roots_legendre(1200)
    t=(v+1)*(np.pi/2)
    weights=w*np.sin(t)**2
    s=2*np.sin(t/2)**2
    assert abs(np.sum(weights)-1)<1.e-11
    vals=[]
    for B in (50.,500.,5000.,50000.):
        tv=[]
        for a in (0.,0.1,1.,4.,np.sqrt(B),0.05*B,0.3*B,0.7*B,0.95*B,0.999*B):
            c=a*B/(B-a)
            p=np.exp(-a*s)/norm(a)
            r=np.sqrt((B+c)**2-2*B*c*s)
            # Avoid subtracting nearly equal concentrations in the exponent.
            q=np.exp(-2*B*c*s/(r+B+c))*norm(r)/(norm(B)*norm(c))
            assert max(abs(weights@p-1),abs(weights@q-1)) < 1e-8
            tv.append(float(weights@abs(p-q))/2)
            cnt["normalized_radial_convolutions"]+=1
        vals.append(max(tv))
    assert all(b<a for a,b in zip(vals,vals[1:])) and vals[-1]<5.e-5
    cnt["sampled_max_tv_decreases"]+=3


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    graph_tests(cnt)
    radial_tests(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

