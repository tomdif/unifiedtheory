"""Evaluate a frozen 18-edge test using the unmodified Route F Wave 15 or 16 C source."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT=Path(__file__).resolve().parents[1]
FOLDER=ROOT/"mass_gap_swarm_20261221"/"route_f_formal_comp"
sys.dont_write_bytecode=True
sys.path.insert(0,str(FOLDER))
import wave15_b44_lab as route
import numpy as np

DIRECTION=(-1,-5,-2,-4,-2,-4,1,-4,4,3,2,3,-5,4,-4,1,5,1)
CORNER=(3,0,0,3)
CFILE=FOLDER/"_wave15_b44_kernel.c"


def estimates(raw,b,L):
    ar=np.array(raw)
    A,B=ar[:,:2].T
    pref=b*np.sqrt(2*L-1)/L
    value=pref*B.mean()/np.sqrt(A.mean())
    lin=pref*(B-B.mean()*(A-A.mean())/(2*A.mean()))/np.sqrt(A.mean())
    return dict(estimate=value,se=lin.std(ddof=1)/np.sqrt(len(ar)),
                gradient=A.mean(),variance=B.mean(),cut=ar[:,2].mean(),
                internal=ar[:,3].mean(),raw=raw)


def run(lib,g,ext,b,warm,records,skip,seed,cold):
    ip=ctypes.POINTER(ctypes.c_int)
    dp=ctypes.POINTER(ctypes.c_double)
    def pi(a):return a.ctypes.data_as(ip)
    def pd(a):return a.ctypes.data_as(dp)
    index=np.array([q for q,r in enumerate(g["bdy_meta"]) if r[0]==CORNER])
    assert len(index)==18
    pids=g["bdy_pair_ids"][index]
    test=np.array(DIRECTION,dtype=float)
    test/=np.linalg.norm(test)
    weights=np.zeros((3,18,4))
    for j in range(3): weights[j,:,j+1]=test
    K,ptr,pair,w=route.pack_csr([(pids,weights[j]) for j in range(3)],4)
    W=ext["W_su2"]
    sign=W[index,0]
    assert np.max(np.abs(W[:,1:]))<1e-15
    hotstart=np.zeros((g["n_spokes"],4))
    hotstart[:,0]=1
    init=pd(hotstart) if cold else ctypes.cast(None,dp)
    fm=np.zeros(3)
    gm=np.zeros((g["n_bdy"],3))
    B=np.zeros((3,g["n_bdy"],3))
    A=np.zeros((3,3))
    summary=np.zeros(4)
    status=lib.b44_sample_su2(
        g["n_stars"],g["n_bdy"],g["n_int_plaqs"],g["n_odd_int"],
        *(pi(g[k]) for k in ("bdy_pairs","int_plaqs","anchor_in","anchor_out",
                                "spoke_odd_id","all_pairs")),
        b,pd(W),init,K,pi(ptr),pi(pair),pd(w),warm,records,skip,1,1,seed,
        pd(fm),pd(gm),pd(B),pd(A),pd(summary))
    assert status==0 and summary[2]==records
    # F is exactly the indicated contraction of boundary tangents.
    # Its population mean vanishes by conjugation, so undo sample centering.
    B+=fm[:,None,None]*gm[None,:,:]
    np.testing.assert_allclose(fm,(test*sign)@gm[index],atol=1e-12,rtol=0)
    var=sum((test*sign)@B[k,index,k] for k in range(3))/3
    return [np.trace(A)/3,var,summary[0],summary[1]]


def main():
    global CFILE,CORNER,route
    ap=argparse.ArgumentParser()
    ap.add_argument("--L",type=int,default=4,choices=[4,6])
    ap.add_argument("--beta",nargs="+",type=float,default=[1.2])
    ap.add_argument("--warm",type=int,default=512)
    ap.add_argument("--records",type=int,default=4096)
    ap.add_argument("--skip",type=int,default=1)
    ap.add_argument("--seed",type=int,default=747919)
    ap.add_argument("--chains",type=int,default=16)
    ap.add_argument("--workers",type=int,default=3)
    args=ap.parse_args()
    if args.L==6:
        import wave16_b64_lab as route
        CORNER=(5,0,0,5)
        CFILE=FOLDER/"_wave16_b64_kernel.c"
    result=dict(args=vars(args),direction=DIRECTION,corner=CORNER,
                c_sha256=hashlib.sha256(CFILE.read_bytes()).hexdigest(),runs={})
    with tempfile.TemporaryDirectory() as tmp,ThreadPoolExecutor(args.workers) as pool:
        out=Path(tmp)/(CFILE.stem+".so")
        subprocess.run(["clang","-O3","-march=native","-shared","-fPIC",
                        str(CFILE),"-framework","Accelerate","-o",str(out)],check=True)
        route.BASE_DIR=tmp
        lib=route.load_b44_lib() if args.L==4 else route.load_b64_lib()
        g=route.build_bl4_geom(4) if args.L==4 else route.build_b64_geom(6)
        ext=(route.build_bl4_exterior if args.L==4 else route.build_b64_exterior)(g,"CHAMP5_EXT","SU2")
        result["pairs"]=[r[1:3] for r in g["bdy_meta"] if r[0]==CORNER]
        for j,b in enumerate(args.beta):
            def worker(i):
                return run(lib,g,ext,b,args.warm,args.records,args.skip,
                           args.seed+991*(i+j*args.chains),i%2)
            result["runs"][str(b)]=estimates(list(pool.map(worker,range(args.chains))),b,args.L)
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
