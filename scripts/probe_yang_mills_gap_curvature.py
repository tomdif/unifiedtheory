#!/usr/bin/env python3
"""Exact Haar checks for the auxiliary invariant gap's initial curvature.

This is a finite-volume Taylor-coefficient calculation, not a uniform
remainder estimate, weak-coupling certificate, or physical mass gap.
"""
from collections import deque
from fractions import Fraction as Q
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_covariant_noise import geometry, face_value
from probe_yang_mills_gauge_hessian_coercivity import qjet_mul, scalar_mul
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul


def haar_design():
    # Integer coordinates, divided by2: the24 Hurwitz unit quaternions.
    axes=[]
    for i in range(4):
        for sign in [-1,1]:
            x=np.zeros(4,dtype=np.int64); x[i]=2*sign; axes.append(x)
    points=np.array(axes+list(itertools.product([-1,1],repeat=4)),dtype=np.int64)
    assert points.shape == (24,4)
    assert np.all(np.sum(points*points,axis=1)==4)
    count=0
    for powers in itertools.product(range(5),repeat=4):
        degree=sum(powers)
        if degree>4:
            continue
        actual=Q(int(np.sum(np.prod(points**np.array(powers),axis=1))),24*2**degree)
        if any(n%2 for n in powers):
            expected=Q(0)
        else:
            numerator=math.prod(math.prod(range(1,n,2)) for n in powers)
            denominator=math.prod(4+2*i for i in range(degree//2))
            expected=Q(numerator,denominator)
        assert actual==expected
        count+=1
    return points,count


def exact_mean(numerator,denominator):
    return Q(int(np.sum(numerator)),int(numerator.size)*denominator)


def recoupling_checks():
    points,count=haar_design()
    a=points[:,None,None,:]
    b=points[None,:,None,:]
    u=points[None,None,:,:]
    # Xp=Tr(AU), Xq=Tr(U^-1 B), and Xouter=Tr(AB).
    xp=a[...,0]*u[...,0]-np.sum(a[...,1:]*u[...,1:],axis=-1)  # denominator2
    xq=np.sum(u*b,axis=-1)                                  # denominator2
    outer=a[...,0]*b[...,0]-np.sum(a[...,1:]*b[...,1:],axis=-1)
    product=xp*xq                                          # denominator4
    singlet=np.broadcast_to(outer,product.shape)             # denominator4
    triplet=product-singlet
    assert np.all(np.sum(product,axis=2)==24*outer[...,0])
    moments={
        'Xp2':exact_mean(xp*xp,4),
        'Xp4':exact_mean(xp**4,16),
        'product_norm2':exact_mean(product*product,16),
        'singlet_norm2':exact_mean(singlet*singlet,16),
        'triplet_norm2':exact_mean(triplet*triplet,16),
        'singlet_triplet':exact_mean(singlet*triplet,16),
    }
    assert moments==dict(Xp2=Q(1),Xp4=Q(2),product_norm2=Q(1),
                         singlet_norm2=Q(1,4),triplet_norm2=Q(3,4),singlet_triplet=Q(0))
    gamma_cross=4*singlet-product                           # denominator4
    lap_product=18*singlet+26*triplet                        # denominator4
    assert np.all(lap_product==24*product-2*gamma_cross)
    assert exact_mean(product*gamma_cross,16)==0
    assert exact_mean(product*lap_product,16)==24
    spin1=xp*xp-4                                         # denominator4
    assert exact_mean(spin1*spin1,16)==1
    gamma_self=16-xp*xp                                    # denominator1
    assert exact_mean(xp*xp*gamma_self,4)==8
    return dict(Haar_monomials_checked=count,product_design_nodes=int(product.size),
                exact_moments={k:str(v) for k,v in moments.items()},
                mixed_Gamma_matrix_element='0',same_face_Gamma_matrix_element='8',
                adjacent_channel_energies=[18,26],same_face_channel_energies=[0,32])


def effective_matrix_constants(plaquettes,degree):
    same_resolvent=Q(-1,12)+Q(1,20)
    adjacent_resolvent=Q(1,4)/6+Q(3,4)/14
    separated_resolvent=Q(1,12)
    assert adjacent_resolvent==Q(2,21)
    # H_beta=H0-3beta sum Xp+(beta^2/16)Gamma(sum Xp).
    diagonal_V2=Q(8+12*(plaquettes-1),16)
    diagonal_V1RV1=9*(same_resolvent+degree*adjacent_resolvent
                      +(plaquettes-1-degree)*separated_resolvent)
    diagonal=diagonal_V2-diagonal_V1RV1
    adjacent=-9*(Q(-1,12)+adjacent_resolvent)
    separated=-9*(Q(-1,12)+separated_resolvent)
    assert diagonal==Q(4,5)-Q(3,28)*degree
    assert adjacent==Q(-3,28) and separated==0
    lowest=diagonal+degree*adjacent
    assert lowest==Q(4,5)-Q(3,14)*degree
    return dict(plaquettes=plaquettes,degree=degree,
                extensive_V2_diagonal=str(diagonal_V2),
                extensive_resolvent_diagonal=str(diagonal_V1RV1),
                cancelled_diagonal=str(diagonal),adjacent_entry=str(adjacent),
                separated_entry=str(separated),lowest_second_order_coefficient=str(lowest))


def geometry_checks():
    rows=[]
    for n in [6,8]:
        _,edges,faces,_=geometry(n)
        incidence=[[] for _ in edges]
        for p,face in enumerate(faces):
            for edge in face:
                incidence[int(edge)].append(p)
        assert all(len(v)==6 for v in incidence)
        adjacent=[]
        for p,face in enumerate(faces):
            neighbors=[q for edge in face for q in incidence[int(edge)] if q!=p]
            assert len(neighbors)==20 and len(set(neighbors))==20
            adjacent.append(set(neighbors))
        visited={0}; queue=deque([0])
        while queue:
            p=queue.popleft()
            for q in adjacent[p]-visited:
                visited.add(q); queue.append(q)
        assert len(visited)==len(faces)
        signs=np.zeros(len(edges),dtype=np.int64)
        for (x,mu),edge in edges.items():
            signs[edge]=(-1)**sum(x[:mu])
        assert np.all(np.prod(signs[faces],axis=1)==-1)
        # The degree calculation plus the all-negative center background
        # underlies the written exclusion of nonempty <=4-face Z2 cycles.
        constants=effective_matrix_constants(len(faces),20)
        assert constants['lowest_second_order_coefficient']=='-122/35'
        rows.append(dict(side=n,links=len(edges),plaquettes=len(faces),
                         adjacency_degree=20,adjacency_connected=True,
                         simultaneous_plaquette_sign_flip=True,constants=constants))
    return rows


def adapted_observable_checks():
    coefficients={energy:Q(3,energy-12)-Q(1,4) for energy in [0,18,24,26,32]}
    assert coefficients=={0:Q(-1,2),18:Q(1,4),24:Q(0),26:Q(-1,28),32:Q(-1,10)}
    for energy,c in coefficients.items():
        # Differentiate the actual weighted eigenfunction equation.
        assert (energy-12)*c==Q(24-energy,4)
    degree=20
    pair_norm=Q(1,4)*coefficients[18]**2+Q(3,4)*coefficients[26]**2
    pair_energy=18*Q(1,4)*coefficients[18]**2+26*Q(3,4)*coefficients[26]**2
    centered_derivative_norm=coefficients[32]**2+2*degree*pair_norm
    derivative_energy=32*coefficients[32]**2+2*degree*pair_energy
    assert centered_derivative_norm==Q(3299,4900)
    assert derivative_energy==Q(15392,1225)
    # Independent evaluation of lambda_2=<F0,A'_0 F'_0> in Haar space.
    coefficient=-Q(1,4)*(32*coefficients[32]
                       +18*coefficients[18]*Q(degree,2)
                       +26*coefficients[26]*Q(3*degree,2))
    assert coefficient==Q(-122,35)
    log_coefficient=coefficient/12
    assert log_coefficient==Q(-61,210)
    toy=effective_matrix_constants(1,0)
    assert toy['lowest_second_order_coefficient']=='4/5'
    return dict(spectral_adaptation_coefficients={str(k):str(v) for k,v in coefficients.items()},
                centered_Haar_derivative_norm2=str(centered_derivative_norm),
                derivative_Dirichlet_energy=str(derivative_energy),
                independent_weighted_operator_gap_coefficient=str(coefficient),
                logarithmic_gap_beta2_coefficient=str(log_coefficient),
                single_plaquette_check=toy)


def nonlinear_pair_jet_checks():
    rng=np.random.default_rng(2026111523)
    _,edges,faces,_=geometry(6)
    p=0
    neighboring=[q for q in range(len(faces)) if q!=p and len(set(faces[p])&set(faces[q]))==1]
    assert len(neighboring)==20
    field=qexp(.8*rng.normal(size=(len(edges),3)))
    points,_=haar_design(); points=points/2
    rows=[]
    for q in neighboring:
        support=sorted(set(map(int,faces[p]))|set(map(int,faces[q])))
        shared=int(next(iter(set(faces[p])&set(faces[q]))))
        dim=3*len(support)
        jets={}
        for local,e in enumerate(support):
            first=np.zeros((dim,4)); second=np.zeros((dim,dim,4))
            for color in range(3):
                index=3*local+color
                first[index]=qmul(np.eye(4)[color+1],field[e])
                second[index,index]=-field[e]
            jets[e]=(field[e],first,second)
        def trace_jet(face):
            out=(np.array([1.,0.,0.,0.]),np.zeros((dim,4)),np.zeros((dim,dim,4)))
            for e,sign in zip(face,[1,1,-1,-1]):
                j=jets[int(e)]
                if sign<0:
                    j=tuple(qinv(x) for x in j)
                out=qjet_mul(out,j)
            return tuple(2*x[...,0] for x in out)
        a=trace_jet(faces[p]); b=trace_jet(faces[q])
        product=scalar_mul(a,b)
        old=field[shared].copy(); values=[]
        for u in points:
            field[shared]=u
            values.append(float(4*face_value(field[faces[p]])[0]*face_value(field[faces[q]])[0]))
        field[shared]=old
        singlet=float(np.mean(values))
        triplet=product[0]-singlet
        gamma=float(a[1]@b[1])
        errors=[abs(-float(np.trace(a[2]))-12*a[0]),
                abs(-float(np.trace(b[2]))-12*b[0]),
                abs(-float(np.trace(product[2]))-18*singlet-26*triplet),
                abs(gamma-(4*singlet-product[0]))]
        square=scalar_mul(a,a)
        errors.append(abs(-float(np.trace(square[2]))-32*(square[0]-1)))
        assert max(errors)<5e-12
        rows.append(dict(first_face=p,second_face=q,shared_link=shared,
                         supported_links=len(support),maximum_identity_error=max(errors)))
    return rows


def main():
    result=dict(status='passed',recoupling=recoupling_checks(),geometry=geometry_checks(),
                adaptation=adapted_observable_checks(),
                nonlinear_pair_jets=nonlinear_pair_jet_checks(),
                finite_volume_auxiliary_expansion='alpha_N(beta)=12-(122/35)beta^2+O_N(beta^4)',
                volume_uniform_Taylor_remainder_proved=False,
                finite_positive_coupling_bound_from_this_expansion=False,
                physical_mass_gap_proved=False,lean_verified=False)
    path=Path(__file__).resolve().parents[1]/'tmp/ym-gap-curvature-diagnostic.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],diagnostic=str(path),
                         recoupling=result['recoupling'],adaptation=result['adaptation'],
                         geometry_cases=len(result['geometry']),
                         nonlinear_pair_cases=len(result['nonlinear_pair_jets']),
                         maximum_pair_jet_error=max(v['maximum_identity_error'] for v in result['nonlinear_pair_jets'])),indent=2))


if __name__=='__main__':
    main()
