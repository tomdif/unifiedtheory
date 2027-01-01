"""Local gapped detectors, noncommuting volume/momentum, and the maximal-slice test."""

import numpy as np
from scipy.linalg import eigh, polar
from scipy.integrate import solve_ivp


def detector_test():
    # Finite basis of log-volume samples; real spatial hoppings couple the sites.
    n = 6
    y = .31*(np.arange(n)-(n-1)/2)
    volume = np.diag(np.exp(y))
    move = np.roll(np.eye(n),1,axis=0)
    p = 1.5*(move-move.T)/(2j*.31)
    inv_volume = np.diag(np.exp(-y))
    ordered_trace = p@inv_volume@p
    base, strength = 2/15, 3/10
    near, far = np.array([1.,0]),np.array([0.,1.])
    bare = np.kron(np.eye(n),near[:,None])
    operator = np.kron(volume,np.outer(far,far))
    transverse = np.kron(p,np.array([[0,1],[1,0]]))
    # A bounded intersite slow force that fails to commute with the local detector.
    ypair = np.add.outer(y,-y).flatten()**2
    two_site = np.diag(ypair)
    site_diag = np.diag(y)
    # In the enlarged basis the factors are (shape_1,qubit_1,shape_2,qubit_2).
    id_s, id_f = np.eye(n),np.eye(2*n)
    enlarged_force = np.kron(np.kron(site_diag@site_diag,np.eye(2)),id_f)
    enlarged_force += np.kron(id_f,np.kron(site_diag@site_diag,np.eye(2)))
    enlarged_force -= 2*np.kron(np.kron(site_diag,np.eye(2)),np.kron(site_diag,np.eye(2)))
    results = []
    assert np.linalg.norm(p@volume-volume@p)>1
    for gap in (2.e2,2.e3,2.e4,2.e5):
        arm = np.kron(base*ordered_trace,np.eye(2))+gap*operator+np.sqrt(gap*strength)*transverse
        _,vecs = eigh(arm,subset_by_index=(0,n-1))
        # Canonical polar overlap compares every clock setting on the same subspace.
        rot,_ = polar(vecs.conj().T@bare)
        w = vecs@rot
        shared = np.kron(w,w)
        errors,leaks = [],[]
        compressed = []
        for n0,n1 in ((.7,1.4),(1.6,.35)):
            h = n0*np.kron(arm,id_f)+n1*np.kron(id_f,arm)+.3*(n0+n1)*enlarged_force
            goal = (base-strength)*(n0*np.kron(ordered_trace,id_s)+n1*np.kron(id_s,ordered_trace))
            goal += .3*(n0+n1)*two_site
            action = h@shared
            reduced = shared.conj().T@action
            errors.append(np.linalg.norm(reduced-goal,2))
            leaks.append(np.linalg.norm(action-shared@reduced,2))
            compressed.append((action,reduced,goal))
        a,b = compressed
        actual_comm = a[0].conj().T@b[0]-b[0].conj().T@a[0]
        goal_comm = a[2]@b[2]-b[2]@a[2]
        results.append((max(errors),max(leaks),np.linalg.norm(actual_comm-goal_comm,2)))
    assert all(results[-1][i]<results[0][i]/20 for i in range(3))
    print("Common two-lapse subspace: generator / leakage / commutator discrepancies")
    for row in results:
        print(" ", "  ".join(f"{x:.7g}" for x in row))


def saturation_and_clock():
    # Energy per proper volume. The variable w is trace momentum / proper volume.
    b,g = 2/15,3/10
    def energy(w,gap):
        return b*w*w-g*w*w/(.5+np.sqrt(.25+g*w*w/gap))
    for gap in (1.,9.,25.):
        pstar = np.sqrt(gap*((g/b)**2-1)/(4*g))
        np.testing.assert_allclose(energy(pstar,gap)/gap,-25/144)
        assert energy(pstar,gap)<energy(.99*pstar,gap)<0
    # Legendre response to K=diag(1,0,0) on a flat spacetime foliation.
    ones = np.ones((3,3))
    target_inverse = np.eye(3)-.5*ones
    calibrated = np.eye(3)-(.2+g)*ones
    rank_one = np.diag([1.,0,0]).diagonal()
    np.testing.assert_allclose(rank_one@np.linalg.solve(calibrated,rank_one),0,atol=1e-12)
    np.testing.assert_allclose(calibrated,target_inverse)
    np.testing.assert_allclose(energy(.4,1.e6)/.4**2,-1/6,rtol=1e-7)
    for load_fraction in (.01,.09,.16):
        disc = (g-b)**2-4*b*g*load_fraction
        roots = [(g-b-2*b*load_fraction+sign*np.sqrt(disc))/(2*b*b)
                 for sign in (-1,1)]
        np.testing.assert_allclose([energy(np.sqrt(x),1) for x in roots],
                                   -load_fraction,atol=2e-14)
    # Global relaxation has zero discrepancy exactly on CMC profiles.
    rng = np.random.default_rng(94)
    weight = rng.uniform(.1,3,19)
    w = rng.normal(size=19)
    mean = np.average(w,weights=weight)
    shared = b*(weight@w**2)-g*sum(weight)*mean**2
    gr = (b-g)*(weight@w**2)
    np.testing.assert_allclose(shared-gr,g*(weight@((w-mean)**2)))
    # The positive-band constraint cannot hold even on a curved helical flat-torus slice.
    k,axis,r=.8,1.1,.37
    curvature = -2*(k/axis)**2*np.sinh(r)**2
    assert curvature<0
    print(f"Homogeneous true minimum / gap {-25/144:.9f}; "
          f"compact helical slice scalar curvature {curvature:.8f}")


def curved_wave():
    # Exact two-derivative shape and curvature terms, finite detector gap.
    # The gap in this continuum example is the energy per unit proper volume.
    b,g,k = 2/15,3/10,1.
    def terms(y,gap):
        ell,x,r,pe,px,pr = y
        v = np.exp(ell)
        w = 1.5*pe/v
        root = np.sqrt(1+4*g*w*w/gap)
        energy = b*w*w-2*g*w*w/(1+root)
        slope = 2*w*(b-g/root)
        scale = k*k*np.exp(2*x-2*ell/3)
        pot = 2*scale*np.sinh(r)**2
        tangential = (px*px/6+pr*pr/2)/v
        return v, w, energy, slope, scale, pot, tangential
    def flow(y,gap):
        ell,x,r,pe,px,pr = y
        v,w,energy,slope,scale,pot,tangential = terms(y,gap)
        return np.array([1.5*slope, px/(3*v), pr/v,
                         tangential-v*(energy-w*slope)-v*pot/3,
                         -2*v*pot,-4*v*scale*np.sinh(r)*np.cosh(r)])
    def curvature(y,gap):
        tangent = flow(y,gap)
        accel = np.imag(flow(y+1.e-24j*tangent,gap))/1.e-24
        ell,x,r = y[:3]
        el,xx,rr = tangent[:3]
        ell_tt,x_tt,r_tt = accel[:3]
        bends = np.array([xx/2+el/3+rr/2,xx/2+el/3-rr/2,el/3-xx])
        bends_t = np.array([x_tt/2+ell_tt/3+r_tt/2,x_tt/2+ell_tt/3-r_tt/2,
                            ell_tt/3-x_tt])
        scale = k*k*np.exp(2*x-2*ell/3)
        spatial = 2*scale*np.array([np.sinh(r)*np.cosh(r),-np.sinh(r)*np.cosh(r),
                                    -np.sinh(r)**2])
        return np.r_[-sum(bends_t+bends*bends),spatial+bends_t+el*bends]
    maxima = []
    for gap in (30.,300.,3000.,np.inf):
        y = np.array([0.,.05,.32,0.,.27,.21])
        _,_,_,_,_,pot,tangential = terms(y,gap)
        load = pot+tangential
        ratio = load/gap
        # Rationalized smaller root of E(w)=-load. pe<0 picks expanding volume.
        w2 = 2*load*(1+ratio)/(g-b-2*b*ratio+np.sqrt((g-b)**2-4*b*g*ratio))
        y[3] = -np.sqrt(w2)*2/3
        sol = solve_ivp(lambda t,v:flow(v,gap),(0,1),y,rtol=2e-13,atol=1e-15,
                        method='DOP853',t_eval=np.linspace(0,1,19))
        assert sol.success and abs(sol.y[2,-1]-y[2])>.06
        charges=[]
        for state in sol.y.T:
            v,_,energy,_,_,pot,tangential = terms(state,gap)
            charges.append(tangential+v*(energy+pot))
        assert max(abs(np.array(charges)))<1e-10
        maxima.append(max(np.linalg.norm(curvature(state,gap),np.inf) for state in sol.y.T))
        print(f"Gap {gap:g}, wave r={y[2]:.5f} -> {sol.y[2,-1]:.5f}, "
              f"peak Ricci component {maxima[-1]:.8g}")
    assert maxima[2]<maxima[1]/9 and maxima[1]<maxima[0]/9 and maxima[3]<2e-13


if __name__=='__main__':
    detector_test()
    saturation_and_clock()
    curved_wave()
