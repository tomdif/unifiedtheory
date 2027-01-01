#!/usr/bin/env python3
"""Static Gauss sectors, exterior frames and original conditional sources.

Finite center-valued Wilson cells diagnose operator algebra. Their exact
cyclic rank is not an assertion about the full continuous Wilson model.
Gaussian quotients are explicitly limiting witnesses, not finite-beta gaps.
"""
import itertools
import json
import math

import numpy as np
from scipy import linalg
from scipy.special import ive
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_swarm_local_innovation_sweep import conditional_projection
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_wilson_patch_modes import geometry, observable, shift


def cell_data():
    indices = np.array(list(itertools.product(range(2), repeat=8)))
    spins = 2*indices-1
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    loop = np.column_stack([spins[:, :4].prod(axis=1), spins[:, 4:].prod(axis=1)])
    score = loop.sum(axis=1)+(spins[:, :4]*spins[:, 4:]).sum(axis=1)
    powers = 2**np.arange(7, -1, -1)
    permutations = []
    for signs in itertools.product((-1, 1), repeat=3):
        gauge = np.array((1,)+signs)
        factor = np.array([gauge[x]*gauge[y] for x,y in edges]*2)
        moved = (spins*factor+1)//2
        permutations.append(moved@powers)
    G = sum(np.eye(256)[perm] for perm in permutations)/8
    return indices, spins, loop, score, permutations, G


def finite_sector_checks():
    indices, spins, loops, score, permutations, G = cell_data()
    I = np.eye(256)
    eigen, U = linalg.eigh(G); U = U[:, eigen > .5]
    assert U.shape[1] == 32
    rows = []
    for beta in (.1, .7, 2.):
        mass = np.exp(beta*(score-score.max())); mass /= mass.sum()
        omega = np.sqrt(mass)
        Q = [conditional_projection(indices, mass, (j,)) for j in range(8)]
        P = [I-q for q in Q]
        commutator = max(float(np.max(abs(G@q-q@G))) for q in Q)
        assert commutator < 3e-14
        assert np.linalg.norm(G@omega-omega) < 2e-14
        H = sum(P, start=np.zeros_like(I))
        HD = sum(P[:4], start=np.zeros_like(I))
        vals = linalg.eigvalsh(HD); full_cond_gap = float(vals[vals > 1e-9][0])
        vals0 = linalg.eigvalsh(U.T@HD@U); sector_cond_gap = float(vals0[vals0 > 1e-9][0])
        assert abs(full_cond_gap-sector_cond_gap) < 3e-12
        EA = conditional_projection(indices, mass, (0, 1, 2))
        EB = conditional_projection(indices, mass, (1, 2, 3))
        EY = conditional_projection(indices, mass, (0, 1, 2, 3))
        D = EA@EB-EY
        full_angle = float(linalg.svdvals(D)[0])
        sector_angle = float(linalg.svdvals(U.T@D@U)[0])
        assert abs(full_angle-sector_angle) < 2e-12
        # The closed subspace of pointwise independent-time gauge functions
        # consists here of functions of the two plaquette signs.
        _, labels = np.unique(loops, axis=0, return_inverse=True)
        weights = np.bincount(labels, weights=mass)
        Ephys = ((labels[:, None] == labels[None, :])*omega[:, None]*omega[None, :]
                 /weights[labels[:, None]])
        source = loops[:, 0]*omega
        leakage = float(np.linalg.norm((I-Ephys)@(Q[0]@source)))
        assert leakage > 1e-6
        H0 = U.T@H@U
        rows.append(dict(beta=beta, model='Finite original plaquette-word cell with two time slices; not a full3D torus',
                         states=256, static_sector_dimension=32, static_commutator_error=commutator,
                         full_global_gap=float(linalg.eigvalsh(H)[1]),
                         static_global_gap=float(linalg.eigvalsh(H0)[1]),
                         full_conditional_gap=full_cond_gap, static_conditional_gap=sector_cond_gap,
                         full_overlap_angle=full_angle, static_overlap_angle=sector_angle,
                         independent_time_source_leakage=leakage))
    return rows


def exact_modular_cyclic_check():
    indices, spins, loops, score, perms, G = cell_data()
    canonical = np.min(np.stack(perms), axis=0)
    representatives = np.unique(canonical)
    assert len(representatives) == 32
    orbit = {int(rep): j for j,rep in enumerate(representatives)}
    orbit_index = np.array([orbit[int(x)] for x in canonical])
    prime = 1000003
    # beta=log(2)/2. All scores are even, so every normalized heatbath
    # coefficient is rational. Reduction modulo prime is exact.
    assert np.all(score % 2 == 0)
    Q = []
    for variable in range(8):
        mat = np.zeros((32, 32), dtype=np.int64)
        bit = 2**(7-variable)
        for row, rep in enumerate(representatives):
            choices = (int(rep) & ~bit, int(rep) | bit)
            weights = [pow(2, int(score[c]//2), prime) for c in choices]
            normalizer = sum(weights) % prime
            assert normalizer != 0
            inverse = pow(normalizer, -1, prime)
            for choice, weight in zip(choices, weights):
                col = orbit_index[choice]
                mat[row, col] = (mat[row, col]+weight*inverse) % prime
        Q.append(mat)
    basis = []; pivots = []; queue = []
    def add(vector, depth):
        vector = np.asarray(vector, dtype=np.int64) % prime
        for pivot, old in zip(pivots, basis):
            vector = (vector-vector[pivot]*old) % prime
        nonzero = np.flatnonzero(vector)
        if not len(nonzero): return
        pivot = int(nonzero[0]); vector = vector*pow(int(vector[pivot]), -1, prime) % prime
        pivots.append(pivot); basis.append(vector); queue.append((vector, depth))
    add(np.ones(32, dtype=np.int64), 0)
    add(loops[representatives, 0], 0); add(loops[representatives, 1], 0)
    processed = 0; depth_max = 0
    while processed < len(queue):
        vector, depth = queue[processed]; processed += 1; depth_max = max(depth_max, depth)
        for q in Q: add((q@vector) % prime, depth+1)
    # A structural missing direction gives the matching rank upper bound:
    # F=product(all spins)/rho is killed by every one-site conditional
    # mean and is orthogonal to every one-slice source. It is static GI.
    missing = np.array([int(np.prod(spins[rep]))*pow(2, -int(score[rep]//2), prime) % prime
                        for rep in representatives], dtype=np.int64)
    assert np.any(missing)
    assert all(np.all((q@missing) % prime == 0) for q in Q)
    assert len(basis) == 31
    return [dict(model='Exact finite center gauge cell, not continuous Wilson equality',
                 beta='log(2)/2', prime=prime, initial_physical_span_dimension=3,
                 exact_cyclic_rank_mod_prime=len(basis), exact_static_sector_dimension=32,
                 maximum_generated_depth=depth_max,
                 missing_direction_auxiliary_energy=8,
                 conclusion='Rank31 modulo prime plus the explicit missing direction proves exact rational cyclic rank31 in this cell only')]


def reference_geometry(n):
    sites = list(itertools.product(range(n), repeat=3))
    keys = [(x, mu) for x in sites for mu in range(3)]
    edge = {key:i for i,key in enumerate(keys)}
    def target(x, mu):
        y=list(x); y[mu]=(y[mu]+1) % n; return tuple(y)
    paths = {}
    for x in sites:
        here=(0,0,0); path=[]
        for mu in range(3):
            for _ in range(x[mu]): path.append(edge[here,mu]); here=target(here,mu)
        paths[x]=path
    windings=[]
    for mu in (0,1):
        here=(0,0,0); path=[]
        for _ in range(n): path.append(edge[here,mu]); here=target(here,mu)
        windings.append(path)
    return sites, keys, edge, target, paths, windings


def quaternion_frame_checks():
    rng=np.random.default_rng(20261117041); rows=[]
    sites, keys, edge, target, paths, windings=reference_geometry(3)
    one=np.array([1.,0.,0.,0.])
    def product(field, path):
        out=one.copy()
        for e in path: out=qmul(out,field[e])
        return out
    def canonical(B,U):
        T={x:product(B,path) for x,path in paths.items()}
        h1,h2=[product(B,path)[1:] for path in windings]
        n1=h1/np.linalg.norm(h1); n2=h2-n1*(n1@h2); n2/=np.linalg.norm(n2)
        frame=np.column_stack([n1,n2,np.cross(n1,n2)])
        values=[]; rooted=[]
        for e,(x,mu) in enumerate(keys):
            raw=qmul(qmul(T[x],U[e]),qinv(T[target(x,mu)]))
            values.append(np.r_[raw[0],frame.T@raw[1:]]); rooted.append(raw[1:])
        return np.array(values),np.array(rooted)
    for scale in (.1,.4,1.):
        for trial in range(2):
            B=qexp(scale*rng.normal(size=(len(keys),3)))
            U=qexp(rng.normal(size=(len(keys),3)))
            gauges={x:qexp(rng.normal(size=3)) for x in sites}
            Bp=B.copy(); Up=U.copy()
            for e,(x,mu) in enumerate(keys):
                Bp[e]=qmul(qmul(gauges[x],B[e]),qinv(gauges[target(x,mu)]))
                Up[e]=qmul(qmul(gauges[x],U[e]),qinv(gauges[target(x,mu)]))
            before, root_before=canonical(B,U); after,root_after=canonical(Bp,Up)
            error=float(np.max(abs(before-after)))
            assert error<2e-12
            weights=rng.normal(size=len(keys))
            invariant_before=float(np.linalg.norm(weights@root_before)**2)
            invariant_after=float(np.linalg.norm(weights@root_after)**2)
            assert abs(invariant_before-invariant_after)<1e-9
            independent,_=canonical(B,Up)
            assert np.linalg.norm(independent-before)>1e-3
            rows.append(dict(reference_scale=scale,trial=trial,spatial_links=len(keys),
                             canonical_coordinate_gauge_error=error,
                             rooted_quadratic_error=abs(invariant_before-invariant_after),
                             independent_time_coordinate_change=float(np.linalg.norm(independent-before))))
    return rows


def gaussian_and_magnetic_checks():
    rng=np.random.default_rng(20261117042); rows=[]
    for L in (3,4,6):
        geo=geometry(L); m=geo['m']
        vertex=(1,1,1)
        phi=lambda x: float(x==vertex)
        vsp=np.array([phi(shift(x,mu))-phi(x) for x,mu in geo['edgekeys'][:m]])
        assert np.linalg.norm(geo['Hsp']@vsp)<1e-13
        sine=np.sin(math.pi*np.arange(1,L+1)/(L+1))
        v=np.kron(sine,vsp); lam=4*math.sin(math.pi/(2*(L+1)))**2
        eigen_error=float(np.linalg.norm(geo['H']@v-lam*v))
        assert eigen_error<2e-12
        norm=float(v@v); quartic=float(np.sum(v**4))
        linear=lam/6
        singlet=lam/3-lam*lam*quartic/(36*norm*norm)
        assert 0<singlet<=2*linear
        # The previously constructed magnetic observable is independent-time GI.
        ne=len(geo['edgekeys']); field=qexp(.4*rng.normal(size=(L,ne,3)))
        vertices=set(x for x,mu in geo['edgekeys'])|set(shift(x,mu) for x,mu in geo['edgekeys'])
        gauges={(t,x):qexp(rng.normal(size=3)) for t in range(L) for x in vertices}
        moved=field.copy()
        for t in range(L):
            for e,(x,mu) in enumerate(geo['edgekeys']):
                moved[t,e]=qmul(qmul(gauges[t,x],field[t,e]),qinv(gauges[t,shift(x,mu)]))
        magnetic_error=abs(observable(field,geo)-observable(moved,geo))
        assert magnetic_error<2e-9
        rows.append(dict(L=L,scope='Exact Gaussian limiting quotient and nonlinear magnetic invariance',
                         longitudinal_eigen_error=eigen_error,linear_color_quotient=linear,
                         surviving_singlet_quotient=singlet,singlet_upper=lam/3,
                         independent_time_magnetic_gauge_error=magnetic_error))
    return rows


def exact_source_leakage_checks():
    rows=[]
    for beta in (.01,.1,1.,10.):
        before=float(ive(2,6*beta)/ive(1,6*beta))
        after=float(ive(2,4*beta)/ive(1,4*beta))
        assert before>after
        rows.append(dict(beta=beta,original_identity_conditional=before,
                         after_neighbor_time_center_gauge=after,
                         unchanged_physical_plaquette=1.,exact_source_leakage=before-after))
    return rows


def main():
    with threadpool_limits(limits=1):
        out=dict(status='PASS',date='2026-11-16',
                 scope='Finite operator diagnostics and limiting formulas; no full Wilson cyclic-space equality or physical gap.',
                 finite_sector=finite_sector_checks(),exact_cyclic=exact_modular_cyclic_check(),
                 quaternion_frame=quaternion_frame_checks(),gaussian_magnetic=gaussian_and_magnetic_checks(),
                 source_leakage=exact_source_leakage_checks())
    out['high_level_cases']=sum(len(out[k]) for k in
        ('finite_sector','exact_cyclic','quaternion_frame','gaussian_magnetic','source_leakage'))
    target=ROOT/'tmp/ym-swarm-physical-sector-diagnostic.json'
    target.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status=out['status'],cases=out['high_level_cases'],diagnostic=str(target))))


if __name__=='__main__':main()
