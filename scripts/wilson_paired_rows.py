#!/usr/bin/env python3
"""Process the paired-connector diagnostic. Run with the binary output directory.

For reproduction compile wilson_paired_sampler.cpp as sample. For j=0..15
and m in (0,2,1) run in that directory
./sample $m 2.30 .92 $((28310000+101*j+7*m)) $((1-j%2)) 320 200 2 run_${m}_${j}
where m=0,1,2 means SU(2), U(1), O(2). Keep random-start results separate.
For the extended run in another directory replace 28310000 by 29830000,
append "orbit" to each invocation and use --orbit below.
"""
import argparse
from pathlib import Path
import json
import math
import numpy as np

BASE = Path(__file__).resolve().parents[1] / "data"
FILE = BASE/"wilson_paired_rows.json"
ARCHIVE = BASE/"wilson_paired_rows.npz"
N = 200
K = .92
shape = (4,)*6
names = ("SU2","U1","O2")


def read(f,m):
    comp = 4 if m == 0 else 2
    x = np.fromfile(f,dtype=np.float32).reshape(N,3+1024*comp).astype(float)
    # The binary has site index x0+4*x1+16*x2+64*x3.
    a = x[:,3:].reshape((N,)+(4,)*5+(comp,)).transpose(0,4,3,2,1,5,6)
    lens = np.sum(a*a,axis=-1)
    assert np.max(abs(lens-(lens>.5))) < 2.e-7
    ref = (lens < .5).mean(axis=(1,2,3,4,5))
    if m != 2:
        assert np.max(ref) == 0
    z = np.fft.fftn(a[...,1:],axes=(1,2,3,4))
    def estimate(sl):
        w = z[sl]
        H = -K**2*np.fft.ifftn(
            np.einsum("mxyztiu,mxyztju->xyztij",w.conj(),w),axes=(0,1,2,3)
        ).real/(256*w.shape[0]*(comp-1))
        E = a[sl,...,0].mean(axis=(0,1,2,3,4))
        for mu in range(4):
            H[0,0,0,0,mu,mu] += K*E[mu]
        return H
    tab = np.column_stack([x[:,:3],a[...,0].mean(axis=(1,2,3,4,5)),ref])
    if m == 2:
        p = 2*(lens > .5).astype(int) - 1
        wind = [p[...,mu].prod(axis=mu+1).mean(axis=(1,2,3)) for mu in range(4)]
        pl = np.mean([ (p[...,mu]*p[...,nu]*np.roll(p[...,mu],-1,nu+1)*
              np.roll(p[...,nu],-1,mu+1)).mean(axis=(1,2,3,4))
              for mu in range(4) for nu in range(mu)],axis=0)
        tab = np.column_stack([tab,(1-pl)/2,*wind])
    return np.stack([estimate(slice(None,N//2)),estimate(slice(N//2,None))]), tab


def geom():
    # Simultaneous lattice isometries fixing orientation only up to reversal.
    # Projecting test signs onto symmetry orbits reduces statistical error.
    dist = np.zeros(shape,dtype=int)
    key = np.zeros(shape,dtype=int)
    sign = np.zeros(shape,dtype=int)
    def d(y):
        return sum(min(i%4,(-i)%4) for i in y)
    dirs = np.eye(4,dtype=int)
    groups = {}
    for coord in np.ndindex(shape):
        p,q = coord[-2:]
        if p == q and not any(coord[:4]):
            continue
        y = np.array(coord[:4])
        dist[coord] = 1+min(d(y+i*dirs[q]-j*dirs[p]) for i in (0,1) for j in (0,1))
        diff = 2*y+dirs[q]-dirs[p]
        absdiff = np.minimum(diff%8,(-diff)%8)
        rest = tuple(sorted(absdiff[i] for i in range(4) if i not in (p,q)))
        if p == q:
            ky = (0,int(absdiff[p]),rest)
            sg = 1
        else:
            ky = (1,tuple(sorted((absdiff[p],absdiff[q]))),rest)
            # Reflecting either active coordinate reverses exactly one tangent.
            sg = (1 if diff[p]%8 < 4 else -1)*(1 if diff[q]%8 < 4 else -1)
        key[coord] = groups.setdefault(ky,len(groups)+1)
        sign[coord] = sg
    return key,sign,dist


def stat(x):
    x = np.array(x).reshape(-1)
    return [round(float(x.mean()),8),round(float(x.std(ddof=1)/math.sqrt(len(x))),8)]


def report(H,T,training):
    key,parity,dist = geom()
    entries = []
    for cyc in (0,1):
        sub = H[cyc::2].mean(axis=1)
        ts = T[cyc::2]
        train = sub[:training].mean(axis=0)
        data = sub[training:]
        paired_train = H[0:2*training:2].mean(axis=(0,1))
        raw = np.sign(train)*(key!=0)
        grouped = np.sign(np.bincount(key.ravel(),weights=(train*parity).ravel()))[key]*parity
        out = {"start":["ordered","random"][cyc],"chains":len(sub),
               "training":training}
        for i,k in enumerate(("fine_plaquette","acceptance","fine_off_component","mean_polar_real","pin_reflection")):
            out[k] = stat(ts[:,:,i].mean(axis=1))
            out[k+"_change"] = stat(ts[:,N//2:,i].mean(axis=1)-ts[:,:N//2,i].mean(axis=1))
        if ts.shape[-1] == 10:
            out["negative_square_fraction"] = stat(ts[:,:,5].mean(axis=1))
            out["trivial_wind_by_chain"] = [bool((t[:,6:]==1).all()) for t in ts]
            out["wind_average_by_chain"] = np.round(ts[:,:,6:].mean(axis=1),8).tolist()
        out["three_h"] = stat(np.trace(data[:,0,0,0,0,:,:],axis1=1,axis2=2)*.75)
        all_avg = data.mean(axis=0)
        out["max_ward_residual"] = round(float(max(abs(sum(all_avg[0,0,0,0,p,q]-
                  all_avg[tuple(3*(i==q) for i in range(4))+(p,q)] for q in range(4))) for p in range(4))),8)
        cold = np.sign(np.bincount(key.ravel(),weights=(paired_train*parity).ravel()))[key]*parity
        for nm,sg in (("raw",raw),("orbit",grouped),("ordered_sign",cold)):
            for typ,wt in (("Sh0",1),("Sh025",np.exp(.25*dist)),("Sc050",np.cosh(.5*dist))):
                v = np.einsum("a..., ... -> a",data,sg*wt,optimize=True)/4
                out[nm+"_"+typ] = stat(v)
                diff = H[cyc::2][training:,1]-H[cyc::2][training:,0]
                out[nm+"_"+typ+"_change"] = stat(np.einsum(
                    "a..., ... -> a",diff,sg*wt,optimize=True)/4)
        entries.append(out)
    return entries


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory",type=Path,nargs="?")
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--runs",type=int,default=16)
    parser.add_argument("--orbit",action="store_true")
    a = parser.parse_args()
    if a.orbit:
        FILE = BASE/"wilson_paired_orbits.json"
        ARCHIVE = BASE/"wilson_paired_orbits.npz"
    if a.directory is not None:
        combined = {}
        for m in (0,1,2):
            runs = [read(a.directory/("run_%d_%d"%(m,j)),m) for j in range(a.runs)]
            combined["H%d"%m],combined["T%d"%m] = [np.stack(t) for t in zip(*runs)]
        if a.write:
            assert a.runs==16
            np.savez_compressed(ARCHIVE,**combined)
    else:
        combined = np.load(ARCHIVE)
    out = {names[m]:report(combined["H%d"%m],combined["T%d"%m],2)
           for m in (0,1,2)}
    if a.write:
        FILE.write_text(json.dumps(out,indent=2)+"\n")
    if a.directory is None:
        assert out == json.loads(FILE.read_text())
    print(json.dumps(out,indent=2))

