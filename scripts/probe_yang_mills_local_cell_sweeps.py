#!/usr/bin/env python3
"""Original geometric supports and independent projection/filter tests."""
import itertools
import json
from pathlib import Path

import numpy as np
from threadpoolctl import threadpool_limits
from probe_yang_mills_gauge_positive_cells import coordinates,random_quaternions

ROOT=Path(__file__).resolve().parents[1]


def lattice_cases():
    rng=np.random.default_rng(2026111611);rows=[]
    for n in (4,5,6):
        U=random_quaternions(rng,(n,n,n,3))
        _,_,_,_,_,used=coordinates(U)
        vertices=list(itertools.product(range(n),repeat=3))
        eye=np.eye(3,dtype=int)
        support={};selected={};neighbors={}
        for x in vertices:
            shift=np.array(x)
            support[x]={(tuple((np.array(z)+shift)%n),mu) for z,mu in used}
            selected[x]={(tuple((shift-eye[mu])%n),mu) for mu in range(3)}
            neighbors[x]=set()
            for y in vertices:
                diff=abs(np.array(x)-y);dist=int(np.minimum(diff,n-diff).sum())
                if 0<dist<=2:neighbors[x].add(y)
        assert max(map(len,neighbors.values()))<=24
        colors={}
        for x in vertices:
            forbidden={colors[y] for y in neighbors[x] if y in colors}
            colors[x]=next(j for j in range(25) if j not in forbidden)
        for x,y in itertools.combinations(vertices,2):
            if colors[x]==colors[y]:
                assert not selected[x]&selected[y]
                assert not selected[x]&support[y]
                assert not selected[y]&support[x]
        count=max(colors.values())+1
        active={(0,0,0)};sizes=[]
        for color in list(range(count))+list(reversed(range(count))):
            updated=active.copy()
            for x in active:
                if colors[x]==color:
                    for z,mu in support[x]:
                        target=tuple((np.array(z)+eye[mu])%n)
                        updated.add(target)
                        assert target==x or target in neighbors[x]
                        if target!=x:assert colors[target]!=color
            active=updated;sizes.append(len(active))
        rows.append(dict(side=n,vertices=len(vertices),colors=count,
                         maximum_dependency_degree=max(map(len,neighbors.values())),
                         exact_same_layer_cross_support_disjoint=True,
                         palindrome_support_sizes=sizes))
    return rows


def matrix_cases():
    rng=np.random.default_rng(2026111612);rows=[]
    for dim,layers in itertools.product((11,23),(3,5,7)):
        I=np.eye(dim);P=[]
        for j in range(layers):
            frame=np.linalg.qr(rng.normal(size=(dim,dim)))[0]
            rank=2+(2*j)%(dim-3)
            P.append(frame[:,:rank]@frame[:,:rank].T)
        frame=np.linalg.qr(rng.normal(size=(dim,dim)))[0]
        T=(frame*np.linspace(.03,1.,dim))@frame.T
        R=I.copy()
        for p in P:R=p@R
        S=R.T@R;D=sum((I-p for p in P),start=np.zeros_like(I))
        a=float(np.linalg.eigvalsh(D-(I-R).T@(I-R))[0])
        b=float(np.linalg.eigvalsh(4*D-(I-S))[0])
        total=sum(np.linalg.norm((I-p)@T,2)**2 for p in P)
        first=np.linalg.norm((I-R)@T,2)**2
        second=np.linalg.norm((I-S)@T,2)**2
        assert min(a,b)>-3e-12
        assert first<=total+1e-12 and second<=4*total+1e-12
        rows.append(dict(dimension=dim,layers=layers,union_form_margin=a,
                         palindrome_form_margin=b,summed_local_error=total,
                         one_pass_error_squared=first,palindrome_error_squared=second))
    return rows


def circle_cases():
    rng=np.random.default_rng(2026111613);rows=[]
    for N,k in itertools.product((12,20,32),(1,3,5,7)):
        x=np.arange(N);relative=(x[:,None]-x[None,:])%N
        label=relative<N//2
        def Fx(f):
            out=np.empty_like(f)
            for y in range(N):
                for flag in (False,True):
                    mask=label[:,y]==flag
                    out[mask,y]=f[mask,y].mean()
            return out
        def Fy(f):
            out=np.empty_like(f)
            for xx in range(N):
                for flag in (False,True):
                    mask=label[xx]==flag
                    out[xx,mask]=f[xx,mask].mean()
            return out
        f=np.broadcast_to(np.exp(2j*np.pi*k*x/N)[:,None],(N,N)).copy()
        expected=4/(N*N*np.sin(np.pi*k/N)**2)
        actual=Fy(Fx(Fy(f)))
        error=float(np.max(abs(actual-expected*f)))
        assert error<2e-14 and expected>0
        random=rng.normal(size=(N,N))+1j*rng.normal(size=(N,N))
        assert np.max(abs(Fx(Fx(random))-Fx(random)))<1e-15
        assert np.max(abs(Fy(Fy(random))-Fy(random)))<1e-15
        assert np.max(abs(Fx(np.ones((N,N)))-1))==0
        # A global-label projection is demonstrably a different map.
        global_projection=np.empty_like(f)
        for flag in (False,True):
            mask=label==flag;global_projection[mask]=f[mask].mean()
        assert np.max(abs(global_projection))<2e-15
        rows.append(dict(circle_nodes=N,Fourier_charge=k,
                         discrete_exact_nonzero_eigenvalue=expected,
                         independent_conditional_integration_error=error,
                         continuum_eigenvalue=4/(np.pi*np.pi*k*k),
                         global_label_projection_kills_mode=True))
    return rows


def main():
    with threadpool_limits(limits=1):
        lattice=lattice_cases();matrix=matrix_cases();circle=circle_cases()
    out=dict(status='PASS',high_level_checks=len(lattice)+len(matrix)+len(circle),
             original_geometric_layers=lattice,projection_union_bounds=matrix,
             moving_partition_circle=circle,physical_continuum_mass_gap_proved=False)
    path=ROOT/'tmp/ym-local-cell-sweeps-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',high_level_checks=out['high_level_checks'],
                         maximum_circle_identity_error=max(r['independent_conditional_integration_error'] for r in circle),
                         maximum_colors=max(r['colors'] for r in lattice))))


if __name__=='__main__':main()
