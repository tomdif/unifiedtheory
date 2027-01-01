"""Volume force after releasing sources on the microscopic hopping singlet."""

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigh
from scipy.optimize import root
from scipy.special import i0e


def spin_operators(k):
    # Exact invariant sector of the four-spin seed with one chosen polarization.
    n = len(k)
    lower = []
    masks = np.arange(2**n)
    for i in range(n):
        b = np.zeros((len(masks), len(masks)))
        full = masks[(masks & (1 << i)) != 0]
        b[full ^ (1 << i), full] = 1.
        lower.append(b)
    h = sum(k[i,j]*lower[i].T@lower[j] for i in range(n) for j in range(n))
    return h, np.array(lower)


def pair_contact(k):
    n = len(k)
    free = np.kron(k,np.eye(n))+np.kron(np.eye(n),k)
    coincident = np.arange(n)*(n+1)
    diagonal_green = np.linalg.inv(free)[np.ix_(coincident, coincident)]
    return np.linalg.inv(diagonal_green)


def ground(h):
    eigen, state = eigh(h, subset_by_index=[0,0])
    return eigen[0], state[:,0]


def check_release():
    k = np.array([[1.4,-.6,0.],[-.6,1.7,-.8],[0.,-.8,1.3]])
    h, b = spin_operators(k)
    contact = pair_contact(k)
    a = np.array([.78,1.07,.92])
    ports = np.array([.3,0.,.42])
    alpha = .8
    x = b+b.transpose(0,2,1)
    y = (b-b.transpose(0,2,1))/(2j)
    occupation = b.transpose(0,2,1)@b
    j0 = k@a
    j2 = a*(contact@a**2)
    predicted_quartic = .5*a**2@contact@a**2
    assert np.linalg.eigvalsh(contact)[0] > 0
    assert np.max(abs(contact-np.diag(np.diag(contact)))) > .1
    energy_errors, force_errors = [], []
    for eps in (.10,.05,.025,.0125):
        def biased(j):
            return ground(h-eps*np.einsum('i,ijk->jk',j,x))
        def values(state, ops):
            return np.einsum('i,kij,j->k',state,ops,state)
        def mismatch(j):
            return values(biased(j)[1],b)/eps-a
        result = root(mismatch,j0+eps**2*j2,tol=1e-11)
        assert result.success and np.max(abs(mismatch(result.x))) < 1e-11
        j = result.x
        energy, state = biased(j)
        constrained = energy/eps**2 + 2*j@a
        measured_quartic = (constrained-a@k@a)/eps**2
        released = h-eps*np.einsum('i,ijk->jk',ports,x)
        velocity = values(state,1j*(released@y-y@released)/eps).real
        inversion = 1-2*values(state,occupation)
        pressure = a*velocity/(alpha*inversion)
        assert np.max(abs(pressure+a*(j-ports)/alpha)) < 3e-11
        measured_correction = (pressure+a*(j0-ports)/alpha)/eps**2
        energy_errors.append(abs(measured_quartic-predicted_quartic))
        force_errors.append(max(abs(measured_correction+a*j2/alpha)))
    assert energy_errors[-1] < energy_errors[0]/50 and force_errors[-1] < force_errors[0]/50
    print(f"native release: measured quartic {measured_quartic:.7f}, "
          f"two-body value {predicted_quartic:.7f}; pressure coefficient error "
          f"{force_errors[0]:.2g} -> {force_errors[-1]:.2g}")


def cubic_pair_green(q, hopping=1.):
    # Exact Brillouin integral on the infinite simple cubic lattice, q along x.
    c = np.cos(q/2)
    decay = 2*np.sin(q/4)**2
    def integrand(t):
        return np.exp(-decay*t)*i0e(c*t)*i0e(t)**2
    # Rescale the large-time tail: for small q it extends to order q^-2.
    def tail(u):
        if u == 0:
            return 2/(2*np.pi)**1.5 if q == 0 else 0.
        return 2*integrand(1/u**2)/u**3
    integral = quad(integrand,0,1,epsabs=1e-13)[0]+quad(tail,0,1,epsabs=1e-13)[0]
    return integral/(4*hopping)


def check_contact_cusp():
    g = .8
    zero = cubic_pair_green(0,g)
    predicted = 1/(16*np.pi*g*zero**2)
    slopes = [(1/cubic_pair_green(q,g)-1/zero)/q for q in (.1,.05,.025,.0125,.00625)]
    assert abs(slopes[-1]/predicted-1) < .005
    print(f"cubic collisions: zero-momentum contact {1/zero:.7f}, "
          f"infrared slope {slopes[-1]:.7f} vs {predicted:.7f}")


def check_triple_response():
    # Three distinguishable weakly dressed native seeds. Projecting on
    # occupation at x leaves exactly three distinguishable one-particle
    # excitations at leading order. Keep all many-body sectors in the check.
    k = np.array([[1.1,-.65],[-.65,1.3]])
    j = np.array([.5,.65])
    envelope = np.linalg.solve(k,j)
    h, b = spin_operators(k)
    number = b.transpose(0,2,1)@b
    gap, shear_hop = .8,.35
    hd = np.array([[gap+shear_hop,-shear_hop],[-shear_hop,gap+shear_hop]])
    eig, vec = eigh(k)
    ed, vd = eigh(hd)
    def heat(t):
        return (vec*np.exp(-eig*t))@vec.T
    def propagator(i,j,t):
        return heat(t)[i,j]**3*((vd[i]*vd[j])@np.exp(-ed*t))
    prediction = np.empty((2,2))
    for i,jj in np.ndindex(2,2):
        prediction[i,jj] = (envelope[i]*envelope[jj])**3*quad(
            lambda t: propagator(i,jj,t),0,np.inf,epsabs=2e-13)[0]
    errors = []
    for eps in (.08,.04,.02,.01):
        driven = h-eps*np.einsum('i,ijk->jk',j,b+b.transpose(0,2,1))
        energy, basis = eigh(driven)
        steps = energy-energy[0]
        # The complete resolvent is diagonal in these four native eigenbases.
        den = (steps[:,None,None,None]+steps[None,:,None,None]
               +steps[None,None,:,None]+ed[None,None,None,:])
        branch = []
        for i in range(2):
            amps = basis.T@number[i]@basis[:,0]
            branch.append(np.einsum('a,b,c,d->abcd',amps,amps,amps,vd[i]).ravel())
        branch = np.array(branch)
        measured = (branch/den.ravel())@branch.T/eps**6
        errors.append(np.linalg.norm(measured-prediction)/np.linalg.norm(prediction))
    assert prediction[0,1] > .0001 and errors[-1] < errors[0]/50
    print(f"coherent triple occupation: full spectral response error {errors[0]:.2g} "
          f"-> {errors[-1]:.2g}; transmitting term {measured[0,1]:.7g}, "
          f"predicted {prediction[0,1]:.7g}")


def uniform_overlap(gap, hopping, detector_hopping, grid=96):
    # Three reservoir gaps plus the specified detector gap are passed together.
    # The single-axis return propagators factor along all three cubic axes.
    k = 2*np.pi*np.arange(grid)/grid
    energy = 4*np.sin(k/2)**2
    def integrand(t):
        walk = np.fft.ifft(np.exp(-hopping*t*energy)).real
        detector = np.fft.ifft(np.exp(-detector_hopping*t*energy)).real
        return np.exp(-gap*t)*(walk**3@detector)**3
    return quad(integrand,0,np.inf,epsabs=2e-12)[0]


def check_coefficient_ratio():
    cases = [(.3,.6,.1), (.03,1.,.5), (.8,.85,2.)]
    ratios = []
    for mu, trace_gap, hopping in cases:
        shear = uniform_overlap(4*mu,hopping,hopping)
        trace = uniform_overlap(3*mu+trace_gap,hopping,0.)
        # With no marker detector the fourth propagator is identically one,
        # so sum the cubes of native transition amplitudes on each axis.
        energies = 4*hopping*np.sin(np.pi*np.arange(96)/96)**2
        def raw_integrand(t):
            p = np.fft.ifft(np.exp(-energies*t)).real
            return np.exp(-3*mu*t)*np.sum(p**3)**3
        uncentered = quad(raw_integrand,0,np.inf,epsabs=2e-12)[0]
        ratios.append((trace/shear,(trace+uncentered)/shear))
    assert all(0 < cond <= 4 and cond < raw < 18 for cond,raw in ratios)
    print("uniform trace/shear response ratios, centered and raw trace:",
          np.round(ratios,6).tolist(), "(Einstein value 18)")


if __name__ == "__main__":
    check_release()
    check_contact_cusp()
    check_triple_response()
    check_coefficient_ratio()
