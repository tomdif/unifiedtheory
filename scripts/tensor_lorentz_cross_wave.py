"""Unpolarized shape response from Gaussian measurements and all 24 connection variations."""

from itertools import combinations

import numpy as np
from scipy.linalg import expm
from tensor_lorentz_packet_transport import IDENTITY, PAULI, packet_increment, parity, microscopic, vector_generator
from tensor_lorentz_plane_clock import group, inv, levels


gens = np.concatenate((PAULI/2, -1j*PAULI/2))
pairs = list(combinations(range(4), 2))


def rod_data(base):
    n, c, area, p, q = base
    ep, em = np.exp(p/2), np.exp(-p/2)
    rods = np.diag([n, np.sqrt(area)*ep, np.sqrt(area)*em, c])
    rods[2, 1] = np.sqrt(area)*ep*q
    derivative = np.zeros((2, 4, 4))
    derivative[0, 1, 1] = rods[1, 1]/2
    derivative[0, 2, 1] = rods[2, 1]/2
    derivative[0, 2, 2] = -rods[2, 2]/2
    derivative[1, 2, 1] = rods[1, 1]
    return rods, derivative


def packet_moment(u, v, x, step=0.00001):
    pos = packet_increment(u, v, expm(step*x))
    neg = packet_increment(u, v, expm(-step*x))
    return -(pos-neg).imag/(2*step)


def connection_response(rods, dr):
    hessian = np.zeros((24, 24))
    linear = np.zeros((24, 4))
    for mu, nu in pairs:
        m, n = sorted(set(range(4)) - {mu, nu})
        sign = parity((m, n, mu, nu))
        # The packet moment is bilinear in its two signed rods. Measure its
        # derivatives with separately prepared jets, also for a vanishing rod.
        for direction, other, minus in ((mu, nu, -1), (nu, mu, 1)):
            if direction not in (0, 3):
                continue
            for a, x in enumerate(gens):
                for polar in (0, 1):
                    response = (packet_moment(dr[polar, m], rods[n], x)
                                + packet_moment(rods[m], dr[polar, n], x))
                    linear[6*other+a, 2*(direction == 3)+polar] += sign*minus*response
        for a, x in enumerate(gens):
            for b, y in enumerate(gens):
                commutator = x@y-y@x
                if np.any(commutator):
                    value = sign*packet_moment(rods[m], rods[n], commutator)
                    hessian[6*mu+a, 6*nu+b] = value
                    hessian[6*nu+b, 6*mu+a] = value
    solution = -np.linalg.solve(hessian, linear)
    return hessian, linear, solution


def torus_test(size):
    """Evaluate the full cyclic history, so boundary derivatives cancel directly."""
    a = 2*np.pi/size
    freq = np.fft.fftfreq(size, 1/size)
    def fourier(field, axis, multiplier):
        shape = [1]*field.ndim
        shape[axis] = size
        return np.fft.ifft(multiplier.reshape(shape)*np.fft.fft(field,axis=axis),axis=axis)
    def deriv(field, axis):
        return fourier(field, axis, 1j*freq)
    t,z = np.meshgrid(a*np.arange(size), a*np.arange(size), indexing="ij")
    N, C, U = 1.17, .86, 1.31
    p = .35+.10*np.sin(t)+.22*np.cos(z)
    q = -.26+.18*np.cos(t)+.31*np.sin(z)
    rods = np.zeros((size,size,4,4))
    rods[:,:,0,0], rods[:,:,3,3] = N,C
    rods[:,:,1,1] = np.sqrt(U)*np.exp(p/2)
    rods[:,:,2,1] = rods[:,:,1,1]*q
    rods[:,:,2,2] = np.sqrt(U)*np.exp(-p/2)
    grad = np.zeros((size,size,4,4,4))
    grad[:,:,0],grad[:,:,3] = deriv(rods,0).real,deriv(rods,1).real
    # For the full history use the independently equivalent linear torsion
    # equations; the local overlap test checks this elimination at a mixed jet.
    transforms = np.array([vector_generator(g) for g in gens])
    system = np.zeros((size,size,6,4,4,6))
    rhs = np.zeros((size,size,6,4))
    for r,(i,j) in enumerate(pairs):
        system[:,:,r,:,i,:] = np.einsum("gab,tzb->tzag",transforms,rods[:,:,j])
        system[:,:,r,:,j,:] = -np.einsum("gab,tzb->tzag",transforms,rods[:,:,i])
        rhs[:,:,r] = grad[:,:,j,i]-grad[:,:,i,j]
    coeff = np.linalg.solve(system.reshape(size,size,24,24),rhs.reshape(size,size,24,1))
    omega = np.einsum("tzia,ajk->tzijk",coeff.reshape(size,size,4,6),gens)
    omega[:,:,3] = fourier(omega[:,:,3],1,np.exp(.5j*a*freq))
    g = group(a*omega)
    rate = inv(g)@deriv(g,0)
    rod_u = (rods[:,:,:,0,None,None]*IDENTITY
             +np.einsum("tzia,ajk->tzijk",rods[:,:,:,1:],PAULI))
    rod_v = 2*rods[:,:,:,0,None,None]*IDENTITY-rod_u
    total = 0.
    for i,j in pairs:
        m,n = sorted(set(range(4))-{i,j})
        sgn = parity((m,n,i,j))
        if i == 0:
            total += sgn*np.mean(np.einsum("tzij,tzjk,tzki->tz",rate[:,:,j],rod_u[:,:,m],rod_v[:,:,n]).imag)/a
            shifted = np.roll(g[:,:,0],-1,axis=1) if j == 3 else g[:,:,0]
            loop = inv(g[:,:,j])@g[:,:,0]@g[:,:,j]@inv(shifted)
        else:
            gj = np.roll(g[:,:,j],-1,axis=1) if i == 3 else g[:,:,j]
            gi = np.roll(g[:,:,i],-1,axis=1) if j == 3 else g[:,:,i]
            loop = g[:,:,i]@gj@inv(gi)@inv(g[:,:,j])
        total -= np.mean(levels(sgn*rod_u[:,:,m].reshape(-1,2,2),rod_v[:,:,n].reshape(-1,2,2),
                                loop.reshape(-1,2,2),a))/a**3
    target = np.mean(U/4*(-C/N*((.10*np.cos(t))**2+np.exp(2*p)*(.18*np.sin(t))**2)
                         +N/C*((.22*np.sin(z))**2+np.exp(2*p)*(.31*np.cos(z))**2)))
    return total,target


def check():
    base = (1.17, .86, 1.31, .47, -.38)
    n, c, area, p, q = base
    rods, dr = rod_data(base)
    h, linear, sol = connection_response(rods, dr)
    evals = np.linalg.eigvalsh(h)
    assert np.min(abs(evals)) > .1
    induced = linear.T @ sol/2  # quadratic coefficient, not its Hessian
    predicted = area/4*np.diag([-c/n, -c/n*np.exp(2*p), n/c, n/c*np.exp(2*p)])
    np.testing.assert_allclose(induced, predicted, atol=1e-9, rtol=0)
    jet = np.array([.31, -.42, .19, .74])
    assert abs(np.linalg.det(jet.reshape(2, 2))) > .2
    dx = np.zeros((4, 4, 4))
    dx[0] = np.einsum("a,aij->ij", jet[:2], dr)
    dx[3] = np.einsum("a,aij->ij", jet[2:], dr)
    coeff = sol@jet
    con = np.einsum("ia,abc->ibc", coeff.reshape(4,6), gens)
    torsion = 0.
    lor = np.array([vector_generator(v) for v in con])
    for i,j in pairs:
        torsion = max(torsion, np.linalg.norm(dx[i,j]-dx[j,i]+lor[i]@rods[j]-lor[j]@rods[i]))
    assert torsion < 3e-9
    # With a locally constant solved connection the integrated-by-parts
    # term is the linear term above. Test the remaining commutator term
    # through the full finite-gap Gaussian level plus the temporal side.
    exact = jet @ predicted @ jet
    zero = np.zeros((4, 4, 2, 2), complex)
    errs = []
    for a in (.16, .08, .04, .02):
        measured = microscopic(rods, con, zero, a) + coeff @ linear @ jet
        errs.append(abs(measured-exact))
    assert errs[-1] < .3*errs[0]
    print(f"Connection rank {np.linalg.matrix_rank(h)}; torsion residual {torsion:.2e}")
    print(f"Measured shape coefficients {np.diag(induced)}; maximum discrepancy {np.max(abs(induced-predicted)):.2e}")
    print(f"Polarization jet determinant {np.linalg.det(jet.reshape(2, 2)):.6f}, signed density {exact:.8f}; finite-spacing errors {np.array(errs)}")
    profile_errors = []
    for size in (16,32,64):
        measured,target = torus_test(size)
        profile_errors.append(abs(measured-target))
        print(f"Full periodic history {size}x{size}: packet mean {measured:.9f}, target {target:.9f}")
    assert profile_errors[-1] < .25*profile_errors[0]


if __name__ == "__main__":
    check()
