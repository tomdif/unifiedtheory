#!/usr/bin/env python3
"""Audit exterior-only flattening and bare-Wilson star moment budgets.

Geometry checks use the original noncommuting lattice transports. Universal
Wilson moment conclusions are analytic consequences of the existing
chessboard estimate and conditional star theorem, not Monte Carlo or Lean.
Finite probability tables below test a dependent-event product reduction.
"""
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_wilson_odd_pairing import STAR_EDGES, star_action, star_field

ROOT=Path(__file__).resolve().parents[1]
PIN=ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE=np.array([1.,0,0,0])
NEIGHBORS=[]
for axis in range(4):
    for sign in [1,-1]:
        v=np.zeros(4,dtype=int); v[axis]=sign; NEIGHBORS.append(v)
TRIANGLES=[t for t in itertools.combinations(range(8),3)
           if len({a//2 for a in t})==3]
EPSILON=Fraction(1,2**14)
DELTA=EPSILON**2/12
RATE=DELTA/128
BETA0=2**52
COLORS=625


def read(u,x,step):
    n=u.shape[0]
    axis=int(np.flatnonzero(step)[0]); sign=int(step[axis])
    assert np.count_nonzero(step)==1 and abs(sign)==1
    if sign==1:
        return u[tuple(np.asarray(x)%n)+(axis,)]
    return qinv(u[tuple((np.asarray(x)+step)%n)+(axis,)])


def transport(u,vertices):
    value=ONE.copy()
    for a,b in zip(vertices,vertices[1:]):
        value=qmul(value,read(u,np.asarray(a),np.asarray(b)-a))
    return value


def face_key(origin,step1,step2):
    corners=[origin,origin+step1,origin+step2,origin+step1+step2]
    base=np.min(corners,axis=0)
    axes=tuple(sorted([int(np.flatnonzero(step1)[0]),int(np.flatnonzero(step2)[0])]))
    return tuple(base),axes


def triangle_faces(triangle):
    a,b,c=[NEIGHBORS[i] for i in triangle]
    return [face_key(a,b,c),face_key(b,a,c),face_key(c,a,b)]


EXTERIOR_FACES=sorted({p for t in TRIANGLES for p in triangle_faces(t)})


def face_vertices(key):
    base,axes=key; x=np.array(base)
    a,b=np.eye(4,dtype=int)[list(axes)]
    return [x,x+a,x+a+b,x+b,x]


def boundary_transports(u):
    return {(a,b):transport(u,[NEIGHBORS[a],NEIGHBORS[a]+NEIGHBORS[b],NEIGHBORS[b]])
            for a,b in STAR_EDGES}


def directed(boundary,a,b):
    return boundary[a,b] if a<b else qinv(boundary[b,a])


def graph_path(boundary,vertices):
    result=ONE.copy()
    for a,b in zip(vertices,vertices[1:]):
        result=qmul(result,directed(boundary,a,b))
    return result


def flatten(boundary):
    tau={0:ONE.copy()}
    for a in range(2,8):
        tau[a]=directed(boundary,0,a)
    tau[1]=qmul(tau[2],directed(boundary,2,1))
    flat={(a,b):qmul(qmul(tau[a],value),qinv(tau[b])) for (a,b),value in boundary.items()}
    return tau,flat


def filling_paths(edge):
    a,b=edge
    if a==0 or edge==(1,2):
        return [],[]
    if a>=2:
        return [[0,a,b],[0,b]],[(0,a,b)]
    assert a==1
    if b>=4:
        return [[0,2,1,b],[0,2,b],[0,b]],[(2,1,b),(0,2,b)]
    assert b==3
    return [[0,2,1,3],[0,2,4,1,3],[0,4,1,3],[0,4,3],[0,3]],[
        (2,4,1),(0,2,4),(4,1,3),(0,4,3)]


def changed_subpaths(p,q):
    prefix=suffix=0
    while prefix<min(len(p),len(q)) and p[prefix]==q[prefix]:
        prefix+=1
    while suffix<min(len(p),len(q)) and p[-suffix-1]==q[-suffix-1]:
        suffix+=1
    assert prefix>=1 and suffix>=1
    return p[prefix-1:len(p)-suffix+1],q[prefix-1:len(q)-suffix+1]


def surface_checks():
    rows=[]
    for triangle in TRIANGLES:
        a,b,c=[NEIGHBORS[i] for i in triangle]; top=a+b+c
        paths=[[a,a+b,b,b+c],[a,a+b,top,b+c],
               [a,a+c,top,b+c],[a,a+c,c,b+c]]
        paths=[[tuple(x) for x in path] for path in paths]
        faces=[]
        for p,q in zip(paths,paths[1:]):
            pc,qc=changed_subpaths(p,q)
            vertices=set(pc+qc)
            assert len(pc)==len(qc)==3 and len(vertices)==4
            base=np.min(list(vertices),axis=0)
            extent=np.max(list(vertices),axis=0)-base
            assert sorted(extent)==[0,0,1,1]
            axes=tuple(np.flatnonzero(extent))
            face=(tuple(base),axes)
            assert vertices==set(map(tuple,face_vertices(face)))
            assert (0,0,0,0) not in vertices
            faces.append(face)
        assert set(faces)==set(triangle_faces(triangle))
        rows.append(dict(triangle=triangle,three_square_moves=True,
                         distinct_exterior_faces=len(set(faces)),all_vertices_avoid_center=True))
    return rows


def geometry_checks():
    assert len(TRIANGLES)==32 and len(EXTERIOR_FACES)==96
    for face in EXTERIOR_FACES:
        vertices=face_vertices(face)
        assert all(np.any(x!=0) for x in vertices)
        assert all(np.max(np.abs(x))<=1 for x in vertices)
    rows=[]
    for edge in STAR_EDGES:
        paths,triangles=filling_paths(edge)
        faces=[p for triangle in triangles for p in triangle_faces(triangle)]
        assert len(faces)==len(set(faces)) and len(faces)<=12
        assert all(p in EXTERIOR_FACES for p in faces)
        if paths:
            assert all(path[0]==0 and path[-1]==edge[1] for path in paths)
            for path in paths:
                assert all(a//2!=b//2 for a,b in zip(path,path[1:]))
            for p,q,triangle in zip(paths,paths[1:],triangles):
                pc,qc=changed_subpaths(p,q)
                assert sorted([len(pc),len(qc)])==[2,3]
                assert set(pc+qc)==set(triangle)
        rows.append(dict(edge=edge,graph_paths=paths,triangles=triangles,
                         exterior_plaquettes=len(faces),distinct_plaquettes=True,
                         all_fillings_avoid_active_star=True))
    assert sum(not row['graph_paths'] for row in rows)==7
    return rows


def field_checks():
    rng=np.random.default_rng(2026111387)
    rows=[]
    n=4
    for pattern in ['flat_holonomy','perturb_1e-8','perturb_1e-7','perturb_1e-5','haar']:
        for case in range(4):
            if pattern=='haar':
                u=rng.normal(size=(n,)*4+(4,4)); u/=np.linalg.norm(u,axis=-1)[...,None]
            else:
                angles=rng.uniform(-2,2,size=4)
                v=np.zeros((n,)*4+(4,3)); v[...,0]=angles
                u=qexp(v)
                if pattern!='flat_holonomy':
                    scale=float(pattern.split('_')[1])
                    u=qmul(qexp(scale*rng.normal(size=(n,)*4+(4,3))),u)
            boundary=boundary_transports(u); tau,flat=flatten(boundary)
            energies={face:float(np.linalg.norm(transport(u,face_vertices(face))-ONE)**2)
                      for face in EXTERIOR_FACES}
            q=sum(energies.values())
            max_triangle_error=max_triangle_bound=max_path_error=0.
            for triangle in TRIANGLES:
                a,b,c=[NEIGHBORS[i] for i in triangle]
                top=a+b+c
                paths=[[a,a+b,b,b+c],[a,a+b,top,b+c],
                       [a,a+c,top,b+c],[a,a+c,c,b+c]]
                products=[transport(u,path) for path in paths]
                pieces=[qmul(x,qinv(y)) for x,y in zip(products,products[1:])]
                exact=graph_path(boundary,[*triangle,triangle[0]])
                telescoped=qmul(qmul(pieces[0],pieces[1]),pieces[2])
                max_triangle_error=max(max_triangle_error,float(np.linalg.norm(exact-telescoped)))
                face_chords=sorted(math.sqrt(energies[f]) for f in triangle_faces(triangle))
                piece_chords=sorted(float(np.linalg.norm(p-ONE)) for p in pieces)
                max_triangle_bound=max(max_triangle_bound,max(abs(x-y) for x,y in zip(face_chords,piece_chords)))
            for edge in STAR_EDGES:
                paths,triangles=filling_paths(edge)
                if not paths:
                    assert np.linalg.norm(flat[edge]-ONE)<5e-14
                    continue
                values=[graph_path(boundary,path) for path in paths]
                loop=qmul(values[0],qinv(values[-1]))
                max_path_error=max(max_path_error,float(np.linalg.norm(loop-flat[edge])))
                faces=[p for tri in triangles for p in triangle_faces(tri)]
                bound=sum(math.sqrt(energies[f]) for f in faces)
                assert np.linalg.norm(flat[edge]-ONE)<=bound+2e-12
                assert bound**2<=len(faces)*q+2e-12
            maximum=float(max(np.linalg.norm(value-ONE) for value in flat.values()))
            assert maximum**2<=12*q+2e-12
            spokes=np.array([read(u,np.zeros(4,dtype=int),step) for step in NEIGHBORS])
            common=np.array([qmul(spokes[a],qinv(tau[a])) for a in range(8)])
            quotient=qmul(qinv(common[0]),common)
            action_error=abs(star_action(spokes,[boundary[e] for e in STAR_EDGES])
                             -star_action(quotient,[flat[e] for e in STAR_EDGES]))
            assert action_error<2e-12
            gauge=rng.normal(size=(n,)*4+(4,)); gauge/=np.linalg.norm(gauge,axis=-1)[...,None]
            moved=u.copy()
            for axis in range(4):
                moved[...,axis,:]=qmul(qmul(gauge,u[...,axis,:]),qinv(np.roll(gauge,-1,axis=axis)))
            _,flat_moved=flatten(boundary_transports(moved))
            root_g=gauge[tuple(NEIGHBORS[0]%n)]
            gauge_error=max(float(np.linalg.norm(flat_moved[edge]-qmul(qmul(root_g,value),qinv(root_g))))
                            for edge,value in flat.items())
            q_moved=sum(float(np.linalg.norm(transport(moved,face_vertices(face))-ONE)**2)
                        for face in EXTERIOR_FACES)
            assert gauge_error<2e-12 and abs(q-q_moved)<2e-11
            assert max(max_triangle_error,max_triangle_bound,max_path_error)<2e-12
            good=q<=float(DELTA)
            if good:
                assert maximum<=float(EPSILON)+2e-12
            rows.append(dict(pattern=pattern,case=case,exterior_energy=q,good_exterior=good,
                             maximum_flattened_transport_chord=maximum,
                             triangle_telescoping_error=max_triangle_error,
                             triangle_face_chord_error=max_triangle_bound,tree_cycle_error=max_path_error,
                             exterior_flattening_action_error=float(action_error),
                             exterior_gauge_covariance_error=gauge_error,
                             exterior_energy_gauge_error=abs(q-q_moved)))
    assert any(x['good_exterior'] and x['pattern']=='perturb_1e-7' for x in rows)
    return rows


def disjoint_geometry_checks():
    offsets=list(itertools.product([-1,0,1],repeat=4))
    rows=[]
    for n in [6,8,9,12]:
        # A deterministic greedy coloring of the cyclic distance-two graph.
        sites=list(itertools.product(range(n),repeat=4))
        colors={}
        nearby=list(itertools.product(range(-2,3),repeat=4))
        for site in sites:
            forbidden={colors[x] for d in nearby
                       if (x:=tuple((site[i]+d[i])%n for i in range(4))) in colors}
            color=0
            while color in forbidden:
                color+=1
            assert color<COLORS
            colors[site]=color
        # Check one complete color directly; the degree proof covers all.
        selected=[site for site,c in colors.items() if c==0]
        boxes=[{tuple((site[i]+d[i])%n for i in range(4)) for d in offsets} for site in selected]
        occupied=set()
        for box in boxes:
            assert not occupied.intersection(box)
            occupied.update(box)
        rows.append(dict(period=n,vertices=n**4,colors_used=max(colors.values())+1,
                         checked_color_size=len(selected),local_vertex_boxes_disjoint=True,
                         universal_color_ceiling=COLORS))
    return rows


def product_reduction_checks():
    """Dependent bad-event tables; subset bounds are actually computed."""
    rng=np.random.default_rng(2026111388)
    states=np.array(list(itertools.product([0.,1.],repeat=5)))
    rows=[]
    for case in range(24):
        weights=rng.uniform(.01,1,size=len(states)); weights/=weights.sum()
        p=0.
        for size in range(1,6):
            for subset in itertools.combinations(range(5),size):
                moment=float(weights@np.prod(states[:,subset],axis=1))
                p=max(p,moment**(1/size))
        good=float(rng.uniform(1,4)); penalty=float(rng.uniform(.1,4))
        actual=float(weights@np.prod(good+penalty*states,axis=1))
        bound=(good+penalty*p)**5
        assert actual<=bound+2e-10
        rows.append(dict(case=case,actual_dependent_product=actual,subset_expansion_bound=bound,
                         subset_probability_root_bound=p,actual_wilson_sample=False))
    return rows


def scalar_budgets():
    assert DELTA==Fraction(1,12*2**28)
    assert BETA0*RATE>3936+234  # log 2<1 handles (9/2)log beta0.
    assert BETA0*RATE>Fraction(9,2)
    tau=float(DELTA)/(896*math.pi**2)
    t0=1/(2*math.pi**2)
    mean_ceiling=21*math.pi**2*math.log(56)
    assert tau<t0/2
    assert math.isclose(7*math.pi**2*tau,float(RATE),rel_tol=1e-14)
    rows=[]
    for factor in [1,2,4,16,256,1000000]:
        beta=BETA0*factor
        log_bad_weight=3936+.5*math.log(beta)-float(RATE)*beta
        log_beta4_bad=log_bad_weight+4*math.log(beta)
        assert log_beta4_bad<0
        excess_rows=[]
        for fraction in [.001,.1,1.]:
            source=fraction*tau
            x=source*beta*7*math.pi**2
            log_expm1=x+math.log1p(-math.exp(-x)) if x>1 else math.log(math.expm1(x))
            log_bad_excess=3936+.5*math.log(beta)-float(DELTA)*beta/64+log_expm1
            log_excess_bound=math.log(source*7*math.pi**2)-3*math.log(beta)
            assert log_bad_excess<=log_excess_bound+1e-8
            excess_rows.append(dict(source_fraction=fraction,log_bad_excess=log_bad_excess,
                                    log_source_linear_beta_cubed_bound=log_excess_bound))
        rows.append(dict(beta=beta,log_exceptional_source_bound=log_bad_weight,
                         log_beta_fourth_exceptional_source_bound=log_beta4_bad,
                         source_excess_budgets=excess_rows))
    return dict(exterior_faces=96,threshold=str(DELTA),near_flat_chord_threshold=str(EPSILON),
                beta_onset=BETA0,minimum_period=1152,period_divisor=4,
                single_star_source=tau,arbitrary_star_set_source=tau/COLORS,
                conditional_moment_ceiling=56**10.5,bad_source_bound='beta^-4',
                joint_log_moment_per_source_per_star=mean_ceiling,
                joint_log_moment_error='7*pi^2*beta^-3',
                normalized_joint_mgf_bound='log E exp(s beta sum_A E_x) <= s |A| (21*pi^2*log(56)+7*pi^2/beta^3)',
                monotonicity_onset_product=str(BETA0*RATE),rows=rows)


def constant_flux_checks():
    """Evaluate local neighborhoods of a globally defined stationary flux.

    No N^4 array is allocated. The universal stationarity and minimum claims
    are the analytic constant-flux and positive-quadratic-form arguments.
    These configurations are not draws from the Wilson probability.
    """
    rows=[]
    theta_bound=Fraction(1,2**19)
    assert 16*theta_bound**2<=DELTA
    assert 12*theta_bound<=EPSILON
    assert 36*theta_bound+384*theta_bound**2<Fraction(1,8)
    for n in [2048,4096,8192]:
        theta=2*math.pi/n**2

        def positive(x,axis):
            x=np.asarray(x)%n
            phase=theta*x[0] if axis==1 else -theta*n*x[1] if axis==0 and x[0]==n-1 else 0.
            return np.array([math.cos(phase),0.,0.,math.sin(phase)])

        def local_read(x,step):
            axis=int(np.flatnonzero(step)[0])
            return positive(x,axis) if step[axis]==1 else qinv(positive(np.asarray(x)+step,axis))

        def local_transport(origin,vertices):
            result=ONE.copy()
            for a,b in zip(vertices,vertices[1:]):
                result=qmul(result,local_read(origin+np.asarray(a),np.asarray(b)-a))
            return result

        centers=[(0,0,0,0),(n-1,0,0,0),(0,n-1,0,0),(n-1,n-1,0,0),
                 (n//2,n//3,n-1,0),(n-2,n-2,n-2,n-2)]
        for center in centers:
            origin=np.array(center)
            boundary={(a,b):local_transport(origin,[NEIGHBORS[a],NEIGHBORS[a]+NEIGHBORS[b],NEIGHBORS[b]])
                      for a,b in STAR_EDGES}
            tau,flat=flatten(boundary)
            q=np.array([local_read(origin,step) for step in NEIGHBORS])
            common=np.array([qmul(q[a],qinv(tau[a])) for a in range(8)])
            r=qmul(qinv(common[0]),common)
            b_values=[flat[e] for e in STAR_EDGES]
            exterior_q=sum(float(np.linalg.norm(local_transport(origin,face_vertices(face))-ONE)**2)
                           for face in EXTERIOR_FACES)
            expected_q=64*math.sin(theta/2)**2
            assert abs(exterior_q-expected_q)<1e-18
            assert exterior_q<float(DELTA)
            assert max(np.linalg.norm(z-ONE) for z in flat.values())<=12*theta+2e-12
            assert np.max(np.linalg.norm(r-ONE,axis=-1))<=2*theta+2e-12
            matrix=np.zeros((28,28))
            for (i,j),b in zip(STAR_EDGES,b_values):
                if i==0:
                    continue
                operator=np.stack([qmul(e,qinv(b)) for e in np.eye(4)],axis=1)
                si,sj=slice(4*(i-1),4*i),slice(4*(j-1),4*j)
                matrix[si,sj]=-.5*operator; matrix[sj,si]=-.5*operator.T
            residual=0.
            for i in range(1,8):
                h=star_field(r,b_values,i); lam=.5*np.dot(r[i],h)
                residual=max(residual,float(np.linalg.norm(h-2*lam*r[i])))
                si=slice(4*(i-1),4*i); matrix[si,si]=lam*np.eye(4)
            eigenvalue=float(np.linalg.eigvalsh(matrix)[0])
            assert residual<3e-12 and eigenvalue>.25
            flux_face=face_key(np.zeros(4,dtype=int),np.eye(4,dtype=int)[0],np.eye(4,dtype=int)[1])
            holonomy=local_transport(origin,face_vertices(flux_face))
            expected=np.array([math.cos(theta),0.,0.,math.sin(theta)])
            assert np.linalg.norm(holonomy-expected)<2e-12
            chord_square=float(np.linalg.norm(holonomy-ONE)**2)
            assert chord_square>0
            rows.append(dict(period=n,center=center,flux_angle=theta,nonzero_plaquette_chord_squared=chord_square,
                             exterior_energy=exterior_q,stationary_residual=residual,
                             global_quadratic_form_minimum_eigenvalue=eigenvalue,
                             actual_quotient_is_unique_minimum_analytic=True,
                             all_centered_star_displacements_zero_analytic=True,
                             total_wilson_action=n**4*2*math.sin(theta/2)**2,
                             field_is_wilson_probability_sample=False))
    return rows


def main():
    record=dict(status='star_exterior_and_joint_wilson_budget_checks_passed',
                exterior_triangle_surfaces=surface_checks(),tree_cycle_fillings=geometry_checks(),noncommuting_fields=field_checks(),
                disjoint_star_coloring=disjoint_geometry_checks(),
                dependent_product_reductions=product_reduction_checks(),scalar_budgets=scalar_budgets(),
                constant_flux_stationary_fields=constant_flux_checks(),
                exterior_gauge_uses_no_active_star_links=True,
                bare_wilson_exterior_probability_bound_analytic=True,
                bare_wilson_unconditional_centered_star_moment_analytic=True,
                bare_wilson_joint_star_moment_analytic=True,
                bare_wilson_local_signed_cubic_bound_analytic=True,
                pointwise_full_curvature_control_by_all_centered_stars_refuted=True,
                actual_predictor_patch_centered_moment_supplied=False,
                actual_predictor_mixed_observable_identified=False,evolved_law_bounds_proved=False,
                universal_statements_lean_verified=False,full_yang_mills_measure_sampled=False,
                uniform_scale_iteration_proved=False,mass_gap_proved=False)
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    local=['scripts/probe_yang_mills_star_exterior.py','scripts/probe_yang_mills_wilson_odd_pairing.py',
           'data/yang_mills_wilson_odd_pairing_diagnostic.json','scripts/probe_yang_mills_quantitative_fiber.py',
           'data/yang_mills_quantitative_fiber_diagnostic.json','scripts/probe_yang_mills_linearized_blocking.py']
    upstream=['YM/Wilson/Law.lean','YM/Cells/Chess.lean','YM/Lattice/Faces.lean']
    record['source_sha256']={p:sha(ROOT/p) for p in local}
    record['upstream_source_sha256']={p:sha(PIN/p) for p in upstream}
    (ROOT/'data/yang_mills_star_exterior_diagnostic.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(dict(status=record['status'],tree_cycles=len(record['tree_cycle_fillings']),
                          exterior_triangles=len(record['exterior_triangle_surfaces']),
                          field_cases=len(record['noncommuting_fields']),
                          coloring_cases=len(record['disjoint_star_coloring']),
                          product_cases=len(record['dependent_product_reductions']),
                          constant_flux_cases=len(record['constant_flux_stationary_fields']),
                          scalar_budgets=len(record['scalar_budgets']['rows']),mass_gap_proved=False)))


if __name__=='__main__':
    main()
