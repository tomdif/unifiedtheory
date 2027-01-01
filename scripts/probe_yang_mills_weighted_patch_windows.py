#!/usr/bin/env python3
"""Exact finite diagnostics for weighted original-graph patch accounting."""
import json
from pathlib import Path
import numpy as np


def autocorrelation(w,d):
    left=[];right=[]
    for length,shift in zip(w.shape,d):
        left.append(slice(max(0,-shift),min(length,length-shift)))
        right.append(slice(max(0,shift),min(length,length+shift)))
    return int(np.sum(w[tuple(left)]*w[tuple(right)],dtype=np.int64))


def original_neighbor_displacements(mu):
    zero=np.zeros(4,dtype=int);out=[]
    for nu in range(3):
        if nu==mu:continue
        en=zero.copy();en[nu]=1
        em=zero.copy();em[mu]=1
        out.extend([(mu,en),(mu,-en),(nu,zero.copy()),(nu,em),
                    (nu,-en),(nu,em-en)])
    et=zero.copy();et[3]=1
    out.extend([(mu,et),(mu,-et)])
    assert len(out)==14
    assert len({(direction,*d) for direction,d in out})==14
    return out


def window_cases():
    out=[]
    for size in [2,3,4,5,8,12]:
        grid=np.indices((size,)*4)
        w=np.minimum(grid+1,size-grid).min(axis=0).astype(np.int64)
        levels=np.arange(size,0,-2,dtype=np.int64)
        s1=int(w.sum());s2=int((w*w).sum())
        g1=s2-autocorrelation(w,[1,0,0,0])
        g2=s2-autocorrelation(w,[1,-1,0,0])
        assert s1==int(np.sum(levels**4))
        assert s2==int(np.sum((2*np.arange(1,len(levels)+1)-1)*levels**4))
        assert g1==int(np.sum(levels**3))
        assert g2==int(np.sum(2*levels**3-levels**2))
        predicted=int(np.sum(14*levels**3-2*levels**2))
        for mu in range(3):
            actual=sum(s2-autocorrelation(w,d) for _,d in original_neighbor_displacements(mu))
            assert actual==predicted
        out.append({'side':size,'sum_weight':s1,'sum_squared_weight':s2,
                    'missing_neighbor_weight':predicted,
                    'weighted_boundary_ratio':predicted/s2,
                    'unweighted_gap_threshold_ratio':predicted/s1})
    return out


def product_gap_cases():
    # Full binary product conditional projections, with boundary/interior weights.
    out=[]
    for weights in [[1,2],[1,2,3],[1,3,4,1],[1,2,5,2,1]]:
        sites=len(weights);dim=2**sites
        refresh=np.ones((2,2))/2
        unweighted=np.zeros((dim,dim));weighted=np.zeros_like(unweighted)
        for site,weight in enumerate(weights):
            q=np.ones((1,1))
            for j in range(sites):q=np.kron(q,refresh if j==site else np.eye(2))
            defect=np.eye(dim)-q
            unweighted+=defect;weighted+=weight*defect
        e=np.linalg.eigvalsh(unweighted);ew=np.linalg.eigvalsh(weighted)
        assert abs(e[0])<2e-13 and abs(ew[0])<2e-13
        assert abs(e[1]-1)<2e-13
        assert abs(ew[1]-min(weights))<2e-13
        out.append({'weights':weights,'unweighted_gap':float(e[1]),
                    'weighted_gap':float(ew[1]),'average_weight':sum(weights)/sites})
    return out


def main():
    result={'status':'PASS','high_level_checks':10,
            'original_weighted_window_cases':window_cases(),
            'independent_product_gap_cases':product_gap_cases(),
            'new_large_beta_Wilson_gap_proved':False}
    path=Path(__file__).resolve().parents[1]/'tmp/ym-weighted-patch-windows-diagnostic.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':'PASS','high_level_checks':10,'path':str(path)}))


if __name__=='__main__':main()
