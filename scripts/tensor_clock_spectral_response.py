"""Normal-mode clock response, tilted wave records and native causal propagation."""
import numpy as np
from scipy.linalg import eigh, expm

from compact_tensor_constraint_audit import stencil_symbols
from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators


def finite_spin_excitation_cost():
    capacity = 2
    fast, slow, states = finite_parent(capacity, thin_carrier_constraint())
    _, lowering = finite_operators(12, 6, capacity, 2*capacity)
    difference = np.zeros_like(fast)
    for site, sign in [(0, 1), (1, -1)]:
        for a in lowering[6*site:6*site+6]:
            q, ip = (a+a.T)/np.sqrt(2), (a-a.T)/np.sqrt(2)
            difference += sign*(.2*q@q-.5*ip@ip).toarray()
        n = np.array([sum(state[6*site:6*site+6]) for state in states])
        difference[np.diag_indices_from(fast)] += sign*.4*(5*n/(2*capacity)+n**3/capacity**2)
    # Each site's local energy gets half the common bond energy.
    first, second = (slow+difference)/2, (slow-difference)/2
    levels, basis = eigh(fast)
    kernel = levels < 1e-9
    low, high, gap = basis[:, kernel], basis[:, ~kernel], levels[~kernel].min()
    a, b = high.T@first@low, high.T@second@low
    defect = 1j*(a.T@b-b.T@a)
    values, vectors = eigh(defect)
    state = vectors[:, -1]
    x, y = a@state, b@state
    weight = abs(x)**2+abs(y)**2
    charge = float(values[-1])
    cost = levels[~kernel]@weight
    assert charge > .001 and cost >= gap*charge
    for strength in (1., 25., 100.):
        np.testing.assert_allclose((strength*levels[~kernel])@weight, strength*cost)
    print(f"784 states, extra commutator {charge:.8f}, fast cost {cost:.8f}, lower bound {gap*charge:.8f}")

    # On the thin ring the two spatial copies of each constraint row have
    # opposite sign. Half the rows carry half the full fast operator.
    shifts = []
    for strength in (20., 80., 320.):
        spectrum, frames = eigh(strength*fast+slow)
        rank = low.shape[1]
        gap_to_band = spectrum[rank:,None]-spectrum[None,:rank]
        assert gap_to_band.min() > strength*gap/2
        # Half the total Hamiltonian has zero off-diagonal matrix elements,
        # leaving half the difference of the two site energies.
        derivative = -(frames[:,rank:].T@difference@frames[:,:rank])/(2*gap_to_band)
        shifts.append(np.linalg.norm(derivative,2))
    assert np.max(np.array(shifts[1:])/shifts[:-1]) < .3
    print(f"Low-band projector slopes at penalties 20, 80, 320: {np.array(shifts)}")


def mode_data(point, length, stencils):
    weights = np.array([1, 1, 1, np.sqrt(2), np.sqrt(2), np.sqrt(2)])
    gauge, scalar = np.zeros((6,3), complex), np.zeros((1,6), complex)
    for i,j,offset,c in stencils[0]:
        gauge[i,j] += c*weights[i]*np.exp(1j*np.dot(point,offset))
    for i,j,offset,c in stencils[1]:
        scalar[i,j] += c*np.exp(1j*np.dot(point,offset))/weights[j]
    constraint = np.vstack((gauge.conj().T, scalar))
    values, basis = eigh(constraint.conj().T@constraint)
    ell = np.sum(abs(np.expm1(1j*point))**2)
    exact = np.sort([0., 0., 2*ell, 2*ell, 4*ell, 2*ell**2])
    np.testing.assert_allclose(values, exact, atol=1e-14, rtol=1e-9)
    return basis, exact, ell+length**(-4)


def averaged_vertex(fast_out, stiffness_out, fast_in, stiffness_in, bond, duration):
    """Gaussian average of exp(-X_out t) vertex exp(X_in t) without time stepping."""
    def rotation(fast, spring):
        kinetic, potential = 1+fast, spring+fast
        omega = np.sqrt(kinetic)*np.sqrt(potential)
        return omega, np.array([[0, kinetic/omega], [-potential/omega, 0]])
    a, left = rotation(fast_out, stiffness_out)
    b, right = rotation(fast_in, stiffness_in)
    delta, total = abs(a-b)*duration, (a+b)*duration
    near = np.exp(-.5*min(delta, 50.)**2)
    far = np.exp(-.5*min(total, 50.)**2)
    # sin(a t)sin(b t) can be much smaller than either Gaussian transform.
    product = near*(-np.expm1(-2*(duration*a)*(duration*b)))/2
    native = np.array([[0., 1.], [-bond, 0.]])
    return (near+far)/2*native-product*(left@native@right)


def filtered_clock_loop():
    (_, _, _, gauge, scalar), _ = stencil_symbols()
    length = 512
    h = 2*np.pi/length
    p, k = h*np.array([1,1,0]), h*np.array([1,0,0])
    base, _, s0 = mode_data(p, length, (gauge, scalar))
    physical = base[:, :2]
    strength = float(length)**64
    def frequency_window(duration):
        loop = np.zeros((2,2), complex)
        for sign in (-1,1):
            r = p+sign*k
            modes, gaps, sr = mode_data(r, length, (gauge,scalar))
            overlap = modes.conj().T@physical
            bond = length**(-4)+np.sum(np.expm1(-1j*r)*np.expm1(1j*p)*(1+np.exp(1j*(r-p)))/2).real
            for i, fast in enumerate(strength*gaps):
                outward = averaged_vertex(fast, sr, 0., s0, bond, duration)
                inward = averaged_vertex(0., s0, fast, sr, bond, duration)
                loop -= sign*.5*(inward@outward)[0,0]*np.outer(overlap[i].conj(), overlap[i])
        return np.linalg.eigvalsh(loop)/(np.sin(k)@np.sin(p))
    # The soft scalar normal has gap proportional to ell squared; vector
    # and longitudinal normals have gaps proportional to ell.
    full = frequency_window(0.)
    scalar_only = frequency_window(8/(2*strength*h**2))
    slow = frequency_window(8/(2*strength*h**4))
    np.testing.assert_allclose(full, [1.,1.], atol=1e-10)
    np.testing.assert_allclose(scalar_only, [1.045,1.1], atol=1e-4)
    np.testing.assert_allclose(slow, [1.0725,1.1], atol=1e-4)
    print(f"Clock loop with all, scalar-normal, and physical intermediate modes: {full}, {scalar_only}, {slow}")


def polarizations(direction):
    n = np.asarray(direction, float)/np.linalg.norm(direction)
    seed = np.eye(3)[np.argmin(abs(n))]
    u = np.cross(n, seed)
    u /= np.linalg.norm(u)
    v = np.cross(n, u)
    return (np.outer(u,u)-np.outer(v,v))/np.sqrt(2), (np.outer(u,v)+np.outer(v,u))/np.sqrt(2)


def sampled_wave():
    # All variables use macroscopic box units on a 2 pi torus.
    length = 32
    x = 2*np.pi*np.arange(length)/length
    grid = np.stack(np.meshgrid(x,x,x,indexing='ij'), axis=-1)
    X,Y,Z = np.moveaxis(grid,-1,0)
    f = .2*np.sin(X)+.089*np.cos(Y+Z)
    a = np.stack([.2*np.cos(X), -.089*np.sin(Y+Z), -.089*np.sin(Y+Z)],axis=-1)
    lap_f = -.2*np.sin(X)-.178*np.cos(Y+Z)
    modes = np.fft.fftfreq(length)*length
    def derivative(field, axis):
        shape = [1]*field.ndim
        shape[axis] = length
        return np.fft.ifft(np.fft.fft(field,axis=axis)*(1j*modes).reshape(shape),axis=axis).real
    def drift(field):
        return sum(a[...,i,None,None]*derivative(field,i) for i in range(3))
    def divergence(field):
        return sum(derivative(field[...,i,:], i) for i in range(3))
    H = np.zeros(f.shape+(3,3))
    dot, ddot, pi = (np.zeros_like(H) for _ in range(3))
    for p, coeff, phase in [(np.array([1,1,0]), .61, .3), (np.array([0,1,2]), -.35, -.4)]:
        w = np.linalg.norm(p)
        plus, cross = polarizations(p)
        shape = plus+.47*cross
        arg = grid@p-w*f+phase
        H += coeff*np.cos(arg)[...,None,None]*shape
        dot += coeff*w*np.sin(arg)[...,None,None]*shape
        ddot -= coeff*w**2*np.cos(arg)[...,None,None]*shape
        # Direct contraction of ambient derivatives with the densitized unit normal.
        pi += coeff*(w-a@p)[...,None,None]*np.sin(arg)[...,None,None]*shape
    denom = (1-np.sum(a*a,axis=-1))[...,None,None]
    velocity = (pi-drift(H))/denom
    lap = sum(derivative(derivative(H,i),i) for i in range(3))
    acceleration = (lap-lap_f[...,None,None]*velocity-2*drift(velocity))/denom
    residual_h = divergence(H)-np.einsum('...i,...ij->...j',a,velocity)
    residual_u = divergence(velocity)-np.einsum('...i,...ij->...j',a,acceleration)
    err = max(np.max(abs(residual_h)), np.max(abs(residual_u)))
    np.testing.assert_allclose(velocity,dot,atol=2e-13)
    np.testing.assert_allclose(acceleration,ddot,atol=2e-12)
    assert err < 2e-12 and np.max(abs(divergence(H))) > .04
    print(f"Tilted free-wave graph, ordinary divergence {np.max(abs(divergence(H))):.8f}, constraint error {err:.2e}")


def moving_slice_loops():
    sites = np.random.default_rng(120).uniform(0., 2*np.pi, size=(50,3))

    def profile(wave, sine):
        angle = sites@wave
        value, slope = (np.sin(angle),np.cos(angle)) if sine else (np.cos(angle),-np.sin(angle))
        return value, slope[:,None]*wave, -value[:,None,None]*np.outer(wave,wave)

    def read(first, second, step, p, tensor):
        f, grad, hessian = first
        g, dg, _ = second
        norm = (1-step**2*np.sum(grad**2, axis=1))**(-.5)
        dn = step**2*norm[:,None]**3*np.einsum('xb,xib->xi',grad,hessian)
        time = step*(f+g*norm)
        place = sites+step**2*(g*norm)[:,None]*grad
        basis = np.eye(3)+step**2*((dg*norm[:,None]+g[:,None]*dn)[:,:,None]*grad[:,None,:]
                                   +(g*norm)[:,None,None]*hessian)
        signal = np.exp(1j*(place@p-np.linalg.norm(p)*time))
        return signal[:,None,None]*(basis@tensor@basis.swapaxes(1,2))

    def comm(first, second, p, tensor):
        step = .0015
        even = sum(read(second,first,t,p,tensor)-read(first,second,t,p,tensor) for t in (step,-step))
        return even/(2*step**2)

    k, p = np.array([1,0,0]), np.array([1,1,0])
    translation = []
    for tensor in polarizations(p):
        measured = comm(profile(k,False),profile(k,True),p,tensor)
        target = 1j*(np.exp(1j*sites@p)[:,None,None])*tensor
        translation.append(np.linalg.norm(measured-target)/np.linalg.norm(target))
    assert max(translation) < 2e-5
    p = np.array([0,0,1])
    tensor = np.diag([1.,-1.,0.])/np.sqrt(2)
    errors = []
    for s in (1,2):
        k, l = np.array([1,s,0]), np.array([1,-s,0])
        result = sum(1j**(a+b)*comm(profile(k,a),profile(l,b),p,tensor)
                     for a in range(2) for b in range(2))/s
        gradient = -np.outer(k+l,l-k)/s
        target = np.exp(1j*sites@(p+k+l))[:,None,None]*(gradient@tensor+tensor@gradient.T)
        errors.append(np.linalg.norm(result-target)/np.linalg.norm(target))
    assert max(errors) < 5e-5
    print(f"Moving-slice relative errors, translations {translation}, oblique clock pairs {errors}")


def phase_and_tidal_front():
    # Unitary Weyl loop in a number-basis regulator, with coherent backgrounds.
    n = 60
    lower = np.diag(np.sqrt(np.arange(1,n)),1)
    pos = (lower+lower.T)/np.sqrt(2)
    mom = (lower-lower.T)/(1j*np.sqrt(2))
    t, alpha, beta = .83, .71, -.42
    u = expm(1j*alpha*(np.cos(t)*pos+np.sin(t)*mom))
    v = expm(1j*beta*pos)
    loop = u@v@u.conj().T@v.conj().T
    for tilt, shift in [(0.,0.), (1.8,.8), (-2.1,1.2)]:
        state = expm(1j*(tilt*pos-shift*mom))[:,0]
        np.testing.assert_allclose(np.vdot(state,loop@state),np.exp(1j*alpha*beta*np.sin(t)),atol=2e-13)
    # Polynomial numerator of the electric Weyl causal kernel; a component
    # sum tests all directions without choosing a momentum-dependent helicity.
    for p in ([2.,3.,-1.],[-4.,1.,2.],[0.,0.,1.]):
        p = np.array(p)
        p2 = p@p
        pnum = p2*np.eye(3)-np.outer(p,p)
        num = (np.einsum('ik,jl->ijkl',pnum,pnum)+np.einsum('il,jk->ijkl',pnum,pnum)
               -np.einsum('ij,kl->ijkl',pnum,pnum))/2
        physical = sum(np.einsum('ij,kl->ijkl',h,h) for h in polarizations(p))
        np.testing.assert_allclose(num, p2**2*physical, atol=2e-13)
        np.testing.assert_allclose(np.einsum('ijij',num), 2*p2**2)
    print("Coherent wave commutator and electric Weyl causal numerator agree in all controls")


if __name__ == "__main__":
    finite_spin_excitation_cost()
    filtered_clock_loop()
    sampled_wave()
    moving_slice_loops()
    phase_and_tidal_front()
