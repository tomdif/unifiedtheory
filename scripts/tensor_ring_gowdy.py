"""Evolve a polarized toroidal gravitational wave with the stationary ring energy."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import jv

from tensor_ring_vacuum import closure, contraction


def lapse_profile(time,z,amplitude=.7):
    j0, j1, j2 = jv(np.arange(3), time)
    lam = amplitude**2*(time**2*(j0**2+2*j1**2-j0*j2)/4
                        -time*j1*j0*np.cos(2*z)/2)
    return np.exp(lam/4)/time**.25


def gowdy(time, z, amplitude=.7):
    j0,j1 = jv(np.arange(2),time)
    shape = amplitude*j0*np.cos(z)
    shape_rate = -amplitude*j1*np.cos(z)
    shape_gradient = -amplitude*j0*np.sin(z)
    lam_rate = time*(shape_rate**2+shape_gradient**2)
    clock = lapse_profile(time,z,amplitude)
    rods = np.array([np.sqrt(time)*np.exp(shape/2),np.sqrt(time)*np.exp(-shape/2),clock])
    boost = np.array([(1/time+shape_rate)/2,(1/time-shape_rate)/2,
                      (lam_rate-1/time)/4])/clock
    momenta = 2*rods.prod(axis=0)*(boost-boost.sum(axis=0))/rods
    return clock, np.array([rods,momenta])


def step(field,sign,spacing):
    return sign*(np.roll(field,-sign,axis=-1)-field)/spacing


def spatial_energy(rods,clock,sign,spacing):
    a,b,c = rods
    da,db,dn = step(np.array([a,b,clock]),sign,spacing)
    return -2*((b*da+a*db)*dn+clock*da*db)/c


def verify_rotation_energy(rods,clock,spacing):
    coframe = np.zeros((len(clock),4,4))
    for i,scale in enumerate((clock,*rods)):
        coframe[:,i,i] = scale
    for sign in (-1,1):
        jet = np.zeros((len(clock),4,4,4))
        jet[:,3,:,:] = sign*(np.roll(coframe,-sign,axis=0)-coframe)/spacing
        direct = np.linalg.det(coframe)*contraction(closure(coframe,jet))
        np.testing.assert_allclose(direct,spatial_energy(rods,clock,sign,spacing),atol=2e-14)


def flow(state,clock,spacing):
    rods,momenta = state
    a,b,c = rods
    volume = rods.prod(axis=0)
    weighted = rods*momenta
    trace = weighted.sum(axis=0)
    kinetic = (np.sum(weighted**2,axis=0)-trace**2/2)/(4*volume)
    slope = (2*weighted-trace)/(4*volume)
    rods_rate = clock*rods*slope
    momenta_rate = clock*(kinetic/rods-momenta*slope)
    for sign in (-1,1):
        da,db,dn = step(np.array([a,b,clock]),sign,spacing)
        # The two edge orientations each have weight one half. The
        # adjoint of the forward difference is minus the backward one.
        momenta_rate[0] += dn*db/c-step((b*dn+clock*db)/c,-sign,spacing)
        momenta_rate[1] += dn*da/c-step((a*dn+clock*da)/c,-sign,spacing)
        momenta_rate[2] += spatial_energy(rods,clock,sign,spacing)/(2*c)
    return np.array([rods_rate,momenta_rate])


def evolution():
    errors = []
    for sites in (16,32,64,128):
        spacing = 2*np.pi/sites
        z = spacing*np.arange(sites)
        first,last = 1.,1.6
        clock,initial = gowdy(first,z)
        verify_rotation_energy(initial[0],clock,spacing)
        if sites==16:
            rng = np.random.default_rng(802)
            state = initial+.04*rng.normal(size=initial.shape)
            direction = rng.normal(size=initial.shape)
            rods,momenta = state+1e-18j*direction
            weighted = rods*momenta
            kinetic = clock*(np.sum(weighted**2,axis=0)-weighted.sum(axis=0)**2/2)/(4*rods.prod(axis=0))
            energy = kinetic+sum(spatial_energy(rods,clock,s,spacing)/2 for s in (-1,1))
            velocity,force = flow(state,clock,spacing)
            expected = np.sum(velocity*direction[1]-force*direction[0])
            np.testing.assert_allclose(energy.sum().imag/1e-18,expected,atol=2e-13)
        def rhs(time,flat):
            prescribed_lapse = lapse_profile(time,z)
            return flow(flat.reshape(initial.shape),prescribed_lapse,spacing).ravel()
        result = solve_ivp(rhs,(first,last),initial.ravel(),method="DOP853",
                           rtol=3e-11,atol=3e-12,t_eval=[last])
        assert result.success
        target = gowdy(last,z)[1]
        actual = result.y[:,-1].reshape(initial.shape)
        errors.append(np.max(np.abs(actual-target),axis=(1,2)))
    errors = np.array(errors)
    assert np.max(errors[1:]/errors[:-1]) < .29
    print("Gowdy maximum coframe and momentum errors")
    for sites,row in zip((16,32,64,128),errors):
        print(f"{sites:3d}   {row[0]:.8g}   {row[1]:.8g}")


if __name__ == "__main__":
    evolution()
