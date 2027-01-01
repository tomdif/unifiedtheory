"""Test a spin-singlet spring and the high-frequency pole of a coupled density drive."""

import numpy as np
from scipy.optimize import brentq

from tensor_dirac_hybrid_clock import ALPHA, BETA


SINGLET = np.array([0., 1., -1., 0.]) / np.sqrt(2)
PROJECTOR = np.outer(SINGLET, SINGLET)
IDENTITY = np.eye(4)
GENER = np.kron(np.diag([.5, -.5]), np.eye(2))


def bond(hx, hy, b, j):
    spin_z = np.array([.5, -.5])
    phases = np.kron(np.exp(-1j*b*hx*spin_z), np.exp(-1j*b*hy*spin_z))
    moved = phases[:,None]*PROJECTOR*phases.conj()[None,:]
    return j * (2*IDENTITY - PROJECTOR - moved)


def dimer_check():
    b, j = .73, 2.3
    for hx, hy in ((1.2,1.2),(.31,-.56),(-.61,.12)):
        e = np.linalg.eigvalsh(bond(hx,hy,b,j))
        c = abs(np.cos(b*(hx-hy)/2))
        np.testing.assert_allclose(e, j*np.array([1-c, 1+c, 2, 2]),atol=3e-15)
    np.testing.assert_allclose(bond(1.2,1.2,b,j),bond(0,0,b,j),atol=2e-16)
    e,u = np.linalg.eigh(bond(0,0,b,j))
    comm = GENER@PROJECTOR - PROJECTOR@GENER
    v = 1j*j*b*comm
    v2 = j*b*b*(GENER@comm-comm@GENER)
    contact = (u[:,0]@v2@u[:,0]).real
    gap = e[1:]-e[0]
    weights = abs(u[:,1:].conj().T@v@u[:,0])**2
    for nu in (0.,.3,4.,20.):
        gamma = contact - np.sum(2*gap*weights/(gap**2+nu**2))
        expected = (j*b*b/4)*(1+nu**2/(4*j*j+nu**2))
        np.testing.assert_allclose(gamma,expected,atol=1e-14)
    print(f"Dimer contact {contact:.9f}, static Hessian {j*b*b/4:.9f}, "
          f"relative-coordinate inertia {2*np.sum(weights/gap**3):.9f}")


def matter_bands(spacing, side):
    """Four connected flavor orbitals and eight native sine cones."""
    mass, heavy, c, d, t, mix = 1., 3., .8, .3, 1., .9
    cz = np.sqrt(c*c + 2*mass*d*d*(mass+heavy)/((mass+heavy)**2-mix**2))
    sx = np.array([[0,1],[1,0]])
    x1, x2 = np.kron(sx,np.eye(2)), np.kron(np.eye(2),sx)
    bridge = np.zeros((4,4))
    bridge[1,2] = bridge[2,1] = 1
    rest = np.kron(BETA,np.diag([mass,heavy,heavy,heavy])) + mix*np.kron(IDENTITY,bridge)
    velocity = [c*IDENTITY+d*x1, c*IDENTITY-d*x1, cz*IDENTITY]
    hops = np.array([np.kron(a,v) for a,v in zip(ALPHA,velocity)])
    charge = t*np.kron(IDENTITY,x2)
    angles = 2*np.pi*(np.arange(side)+.5)/side
    p = np.stack(np.meshgrid(angles,angles,angles,indexing="ij"),axis=-1)
    h = np.einsum("...i,ijk->...jk",np.sin(p),hops) + spacing*rest
    e, u = np.linalg.eigh(h)
    det = (c*c-d*d)*cz
    coeff_x = 8*4*t*t*(c*c+d*d)/(12*np.pi**2*det)
    coeff_z = 8*4*t*t*cz**2/(12*np.pi**2*det)
    return e,u,charge,np.array([coeff_x, coeff_x, coeff_z])


def particle_hole_moments(e, u, charge, step):
    # All positive/negative transitions with equal Fourier source normalization.
    steps = (step,0,0) if np.isscalar(step) else step
    shifts = tuple(-s for s in steps)
    eplus = np.roll(e[...,8:],shifts,axis=(0,1,2))
    uplus = np.roll(u[...,8:],shifts,axis=(0,1,2))
    gap = eplus[..., :,None] - e[...,:8][..., None,:]
    transition = uplus.conj().swapaxes(-1,-2) @ charge @ u[...,:8]
    weighted = (2*abs(transition)**2*gap)/np.prod(e.shape[:3])
    return gap.ravel()**2, weighted.ravel()


def static_check():
    side, a, finite = 6, .04, .3
    levels,u,charge,coeff = matter_bands(a,side)
    g0,w0 = particle_hole_moments(levels,u,charge,0)
    pin = np.sum(w0/g0)
    spring = coeff*np.log(1/a)+finite
    lowest_bare, lowest_joint = np.inf,np.inf
    for steps in np.ndindex(side,side,side):
        if steps==(0,0,0):
            continue
        g,w = particle_hole_moments(levels,u,charge,steps)
        k2 = 4*np.sin(np.pi*np.array(steps)/side)**2
        bare = pin - np.sum(w/g)
        lowest_bare = min(lowest_bare,bare/k2.sum())
        lowest_joint = min(lowest_joint,(bare+2*(spring@k2))/k2.sum())
    print(f"All 215 nonuniform torus modes, minimum dimensionless Hessian/qhat²: "
          f"sea {lowest_bare:.7f}, with singlets {lowest_joint:.7f}")
    assert lowest_bare < 0 < lowest_joint


def high_speed_check():
    side, j, i0, finite_spring = 6, 1., 1., .3
    for log_cutoff in (8,16,32,64):
        a = np.exp(-log_cutoff)
        e,u,charge,coeff = matter_bands(a,side)
        static = coeff[0]*log_cutoff+finite_spring
        g0, w0 = particle_hole_moments(e,u,charge,0)
        mass_pin = np.sum(w0/g0)
        poles = []
        residues = []
        for step in (1,2):
            theta = 2*np.pi*step/side
            sine2 = 4*np.sin(theta/2)**2
            gap2, weights = particle_hole_moments(e,u,charge,step)
            def inverse(x):
                magnetic = 2*static*sine2*(2+4*j*j/(x-4*j*j))
                return -i0*x+magnetic+mass_pin+np.sum(weights/(x-gap2))
            lo = max(4*j*j,gap2.max()) + .0001
            assert inverse(lo)>0
            x = brentq(inverse,lo,100*(static+lo+1))
            neg_derivative = (i0+8*j*j*static*sine2/(x-4*j*j)**2
                              +np.sum(weights/(x-gap2)**2))
            residues.append(1/neg_derivative)
            poles.append(np.sqrt(x))
        secant = (poles[1]-poles[0])/(np.pi/3)
        predicted = 2*np.sqrt(static/i0)*(np.sqrt(3)-1)/(np.pi/3)
        print(f"log(1/a)={log_cutoff:2}, high-branch speed ≥{secant:.6f}, "
              f"scaled speed {secant/predicted:.6f}, pole residue {residues[0]:.6f}")
    assert abs(secant/predicted-1)<.012
    assert min(residues)>.98


if __name__ == "__main__":
    dimer_check()
    static_check()
    high_speed_check()
