#!/usr/bin/env python3
"""Original SU2 lattice frame/cell covariance checks; no spectrum claim."""
import itertools
import json
from pathlib import Path

import numpy as np
from probe_yang_mills_linearized_blocking import qexp,qmul,qinv

ROOT=Path(__file__).resolve().parents[1]


def random_quaternions(rng, shape):
    x=rng.normal(size=(*shape,4))
    return x/np.linalg.norm(x,axis=-1,keepdims=True)


def frame(a,b):
    u=a[1:]/np.linalg.norm(a[1:])
    v=b[1:]-np.dot(b[1:],u)*u
    v/=np.linalg.norm(v)
    return np.column_stack((u,v,np.cross(u,v)))


def coordinates(U):
    n=U.shape[0]; eye=np.eye(3,dtype=int); origin=np.zeros(3,dtype=int)
    used=set()
    def at(x,mu):
        idx=tuple(np.asarray(x)%n)
        used.add((idx,mu))
        return U[(*idx,mu)]
    def plaquette(mu,nu):
        return qmul(qmul(qmul(at(origin,mu),at(eye[mu],nu)),
                         qinv(at(eye[nu],mu))),qinv(at(origin,nu)))
    A=plaquette(0,1); B=plaquette(0,2); O=frame(A,B)
    H=[]; prefixes=[]; selected=[]; detours=set()
    for mu in range(3):
        nu=(mu+1)%3; x=-eye[mu]
        edges=[(tuple(origin),nu),(tuple((x+eye[nu])%n),mu),(tuple(x%n),nu)]
        detours.update(edges)
        P=qmul(qmul(at(origin,nu),qinv(at(x+eye[nu],mu))),qinv(at(x,nu)))
        link=(tuple(x%n),mu); selected.append(link)
        H.append(qmul(P,at(x,mu))); prefixes.append(P)
    H=np.array(H); prefixes=np.array(prefixes)
    Y=np.column_stack((H[:,0],H[:,1:]@O))
    assert not set(selected)&detours
    return Y,H,O,prefixes,selected,used


def labels(Y,k):
    out=[]
    for q in Y:
        i=int(np.argmax(abs(q))); sign=int(q[i]>0)
        x=np.delete(q,i)/abs(q[i])
        index=np.clip(np.floor((x+1)*k/2).astype(int),0,k-1)
        out.append((i,sign,*index.tolist()))
    return out


def gauge_transform(U,g):
    out=np.empty_like(U)
    for mu in range(3):
        end=np.roll(g,-1,axis=mu)
        out[...,mu,:]=qmul(qmul(g,U[...,mu,:]),qinv(end))
    return out


def original_lattice_cases():
    rng=np.random.default_rng(2026111609); rows=[]
    for n,trial in itertools.product((4,5,6),range(4)):
        U=random_quaternions(rng,(n,n,n,3)); k=(1,2,5,11)[trial]
        Y,H,O,prefixes,B,used=coordinates(U)
        reconstructed=qmul(qinv(prefixes),H)
        original=np.array([U[(*x,mu)] for x,mu in B])
        assert np.max(abs(reconstructed-original))<3e-14
        for x,mu in used:
            x=np.array(x); target=(x+np.eye(3,dtype=int)[mu])%n
            assert np.minimum(x,n-x).sum()<=2
            assert np.minimum(target,n-target).sum()<=2
        g=random_quaternions(rng,(n,n,n))
        transformed=gauge_transform(U,g)
        Yg,Hg,Og,_,_,_=coordinates(transformed)
        gauge_error=float(np.max(abs(Y-Yg)))
        assert gauge_error<3e-11
        assert labels(Y,k)==labels(Yg,k)
        center_error=0.
        for directions in ((0,),(1,),(2,),(0,1,2)):
            centered=U.copy()
            for mu in directions:
                index=[slice(None)]*3+[mu,slice(None)]; index[mu]=n-1
                centered[tuple(index)]*=-1
            Yc,Hc,_,_,_,_=coordinates(centered)
            center_error=max(center_error,float(np.max(abs(Y-Yc))))
            assert np.max(abs(H-Hc))<2e-14
            assert labels(Y,k)==labels(Yc,k)
        # All nine selected right motions preserve the fixed exterior frame
        # and induce exactly the same right motion of the local holonomy.
        seam_error=0.
        for j in range(9):
            v=np.eye(9)[j].reshape(3,3)
            moved=U.copy()
            for mu,(x,direction) in enumerate(B):
                moved[(*x,direction)]=qmul(moved[(*x,direction)],qexp(.27*v[mu]))
            _,Hm,Om,_,_,_=coordinates(moved)
            seam_error=max(seam_error,float(np.max(abs(Hm-qmul(H,qexp(.27*v))))))
            assert np.max(abs(Om-O))<1e-14
        assert seam_error<3e-14
        rows.append(dict(side=n,trial=trial,cell_subdivisions=k,
                         geometric_links=len(used),geometric_radius=2,
                         actual_gauge_coordinate_error=gauge_error,
                         center_coordinate_error=center_error,
                         all_nine_motion_error=seam_error,
                         gauge_and_center_cell_labels_equal=True))
    return rows


def near_flag_cases():
    rng=np.random.default_rng(2026111610); rows=[]
    for separation in (.1,.001,.00001):
        a=qexp(np.array([.7,0.,0.]))
        b=qexp(.4*np.array([np.cos(separation),np.sin(separation),0.]))
        O=frame(a,b)
        g=random_quaternions(rng,())
        ag=qmul(qmul(g,a),qinv(g)); bg=qmul(qmul(g,b),qinv(g))
        Og=frame(ag,bg)
        expected=np.column_stack([qmul(qmul(g,np.r_[0.,O[:,j]]),qinv(g))[1:] for j in range(3)])
        error=float(np.max(abs(Og-expected)))
        assert error<2e-9
        rows.append(dict(anchor_separation=separation,covariance_error=error,
                         note='Nonzero flag separation; no uniform frame derivative is asserted.'))
    return rows


def main():
    original=original_lattice_cases(); flags=near_flag_cases()
    out=dict(status='PASS',high_level_checks=len(original)+len(flags),
             original_lattice=original,near_flag=flags,
             unknown_actual_vacuum_computed=False,
             spatial_conditional_weight_locality_proved=False,
             physical_continuum_mass_gap_proved=False)
    path=ROOT/'tmp/ym-gauge-positive-cells-diagnostic.json'
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status='PASS',high_level_checks=out['high_level_checks'],
                         max_gauge_error=max(x['actual_gauge_coordinate_error'] for x in original),
                         max_flag_covariance_error=max(x['covariance_error'] for x in flags))))


if __name__=='__main__': main()
