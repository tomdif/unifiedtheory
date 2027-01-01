"""Signed clock and positive Gaussian screen. Finite-strength focusing and Kasner tests."""

import numpy as np
from numpy.polynomial.hermite import hermgauss
from scipy.integrate import solve_ivp


def native_null_pair():
    # q_xx=q_yy=−g u/2 and q_zz=−(V−g²u/4)/g.
    g = .83
    dq = np.array([[-g/2,0],[-g/2,0],[g/4,-1/g]])
    grad = np.eye(3)-np.ones((3,3))
    np.testing.assert_allclose(dq.T@grad@dq,[[0,-1],[-1,0]],atol=1e-14)
    np.testing.assert_allclose(np.array([-1,-1,0])@dq/g,[1,0],atol=1e-14)
    print("Native axial inertia and curvature row give a null pair and the linear area improvement.")


def gaussian_moments(precision, change):
    # Integrate against ψ_M² in axes of M. Gauss-Hermite order 4 integrates the
    # quartic moment of the score exactly, with no choice of shape coordinates.
    vals, vecs = np.linalg.eigh(precision)
    roots, weights = hermgauss(4)
    points = np.array(np.meshgrid(roots,roots)).reshape(2,-1)
    y = vecs@(points/np.sqrt(vals)[:,None])
    scores = -.5*np.sum(y*(change@y),axis=0)
    w = np.outer(weights,weights).ravel()/np.pi
    return w@scores,w@(scores**2)


def null_pulse():
    def shear(x):
        base = np.sin(np.pi*x)**4
        rate = 4*np.pi*np.sin(np.pi*x)**3*np.cos(np.pi*x)
        P, Pd = .21*base, .21*rate
        Q = .29*base*np.sin(2*np.pi*x)
        Qd = .29*(rate*np.sin(2*np.pi*x)+2*np.pi*base*np.cos(2*np.pi*x))
        exp = np.exp(P)
        M = np.array([[exp,exp*Q],[exp*Q,1/exp+exp*Q**2]])
        dM = np.array([[exp*Pd,exp*(Pd*Q+Qd)],
                       [exp*(Pd*Q+Qd),-Pd/exp+exp*(Pd*Q**2+2*Q*Qd)]])
        return M,dM,Pd**2+exp**2*Qd**2

    # Derive the radius evolution from the native null row with an independently measured
    # unit longitudinal rod. Compare with the geometric tidal invariant of the 4-metric.
    def evolve(x,z):
        m, dm, _ = shear(x)
        _, shape_norm = gaussian_moments(m,dm)
        return [z[1],-z[0]*shape_norm]
    times = np.linspace(0,1,81)
    run = solve_ivp(evolve,(0,1),[1.,0.],t_eval=times,rtol=1e-11,atol=1e-13)
    assert run.success
    residuals = []
    for x,(r,dr) in zip(times,run.y.T):
        m, dm, known = shear(x)
        score, shape_norm = gaussian_moments(m,dm)
        ddr = evolve(x,[r,dr])[1]
        # R_uu = −2 r''/r − tr[(M⁻¹ M')²]/4 at ρ=0.
        curvature = -2*ddr/r-np.trace(np.linalg.matrix_power(np.linalg.solve(m,dm),2))/4
        area, da, dda = r**2,2*r*dr,2*(dr**2+r*ddr)
        dV = dr/r
        native = dda-2*da*dV+2*(dr**2+2*r*dr*score+area*shape_norm)
        residuals.extend((curvature,native,4*shape_norm-known))
    assert np.max(np.abs(residuals))<1e-12
    m0,m1 = shear(.31)[0],shear(.66)[0]
    assert np.linalg.norm(m0@m1-m1@m0)>.01
    print(f"Finite pulse: exit area {run.y[0,-1]**2:.8f}, exit area rate "
          f"{2*run.y[0,-1]*run.y[1,-1]:.8f}, maximum row/curvature error {max(map(abs,residuals)):.3g}")


def kasner():
    speed = .8
    times = np.linspace(0,2,401)
    ideal = 1+speed*times
    errors = []
    for mass in (8,16,32,64,128):
        # Conformal time. The initial data satisfy the exact finite-strength Hamiltonian constraint.
        F0 = -speed**2/(4*mass**2)
        vdot0 = ((speed/2)**2+(mass*F0)**2/2)/speed
        def rhs(t,fields):
            u, v, r, udot, vdot, rdot = fields
            F = u-r*r
            forcing = mass**2*np.exp(2*v)*F
            return [udot,vdot,rdot,forcing*F,forcing,forcing*r]
        run = solve_ivp(rhs,(0,times[-1]),[1+F0,0,1,speed,vdot0,speed/2],method="DOP853",
                        t_eval=times,rtol=2e-12,atol=5e-14)
        assert run.success
        u,v,r,ud,vd,rd = run.y
        F = u-r**2
        energy = -ud*vd+rd**2+mass**2*np.exp(2*v)*F**2/2
        assert np.max(abs(energy))<2e-10
        area = r**2
        rho = v-np.log(r)
        errors.append(max(np.max(abs(area-ideal)),np.max(abs(rho+np.log(ideal)/4))))
        assert errors[-1]<.5/mass**2
    assert np.all(np.array(errors[1:])<np.array(errors[:-1])*.4)
    print("Kasner area and longitudinal log-rod maximum errors:",
          " ".join(f"{e:.3g}" for e in errors))


if __name__=="__main__":
    native_null_pair()
    null_pulse()
    kasner()
