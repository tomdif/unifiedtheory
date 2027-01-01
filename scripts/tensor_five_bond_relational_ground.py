"""Three actual four-spin cells, a positive shell Hamiltonian and a scalar clock."""
import numpy as np
from numpy.linalg import eigh


def cell():
    pauli = [np.array([[0,1],[1,0]]), np.array([[0,-1j],[1j,0]]), np.diag([1,-1])]
    spin = []
    for site in range(4):
        group = []
        for axis in pauli:
            op = np.ones((1,1))
            for j in range(4):
                op = np.kron(op, axis/2 if site == j else np.eye(2))
            group.append(op)
        spin.append(group)
    bond = lambda i,j: sum(a@b for a,b in zip(spin[i],spin[j]))
    h = sum(bond(i,j) for i in range(4) for j in range(i+1,4) if (i,j)!=(2,3))
    e = h + 7*np.eye(16)/4
    total = np.sum(spin,axis=0)
    singlet = np.array([0.,1.,-1.,0.])/np.sqrt(2)
    eta = np.kron(singlet,singlet)
    cross = bond(0,2)
    omega = cross@eta
    np.testing.assert_allclose(np.linalg.norm(omega), np.sqrt(3)/4)
    omega /= np.linalg.norm(omega)
    return spin, e, total, eta, omega, cross


def apply_axis(op, arr, axis):
    return np.moveaxis(np.tensordot(op,arr,axes=(1,axis)),0,axis)


def spin_length(hist, base_gap, delta, kappa, coupling, gain=.15):
    # Order a,b,o,r; c2 supports η,Ω on a,o, and c3 supports Ω,η on b,r.
    x = np.eye(4)[[2,3,0,1]]
    p = (1-np.exp(-2*gain**2))/2
    effective = (1-p)*hist+p*x@hist@x+gain**2*np.eye(4)
    limiting, spinors = eigh(effective)
    a0,b0 = spinors[:2,0]
    assert np.linalg.norm(spinors[2:,0]) < 1e-12
    target = 2*np.sqrt(2)*gain*a0*b0
    upper = 9*coupling/16+(1+delta+2*kappa)*gain**2+gain**4*(1+gain**2)
    assert upper < min(base_gap,.75)
    print(f"Joint positive parent: uniform trial {upper:.7f}, limit energy {limiting[0]:.9f}, "
          f"conditional length amplitude {target:.9f}")
    errors = []
    for cap in (4,16,64,128):
        n = np.arange(cap+1,dtype=float)
        b = np.diag(np.sqrt(n[1:]*(1-(n[1:]-1)/cap)),1)
        q = (b+b.T)/np.sqrt(2)
        slow = n-n**2/cap+n**3/cap**2
        h = np.kron(np.diag(slow)+cap**2*(b.T@b+gain**2*np.eye(cap+1)),np.eye(4))
        h += np.kron(np.eye(cap+1),hist)-cap**2*gain*np.kron(b+b.T,x)
        selected = np.flatnonzero(np.kron((-1)**n,[1,1,-1,-1])>0)
        values, vec = eigh(h[np.ix_(selected,selected)])
        ground = np.zeros(4*len(n))
        ground[selected] = vec[:,0]
        ground = ground.reshape(cap+1,4)
        assert values[0] < upper
        # Directly condition the joint vector on the actual four-outcome clock.
        def conditional(t):
            phase = np.exp(1j*t)
            eta = (ground[:,0]+phase*ground[:,3])/2
            omega = (ground[:,2]+phase*ground[:,1])/2
            prob = np.vdot(eta,eta).real+np.vdot(omega,omega).real
            length = (np.vdot(eta,q@eta)+np.vdot(omega,q@omega)).real/prob
            trace = 2*np.vdot(eta,omega).real/prob
            np.testing.assert_allclose(prob, .25, atol=2e-13)
            assert abs(length-np.sqrt(2)*gain*trace) <= 2*np.sqrt(2*values[0])/cap
            return length
        amplitude = conditional(0.)
        for t in (.6,1.6,2.8):
            np.testing.assert_allclose(conditional(t),amplitude*np.cos(t),atol=2e-13)
        errors.append(abs(amplitude-target))
        print(f"R={cap:3}: joint energy {values[0]:.9f}, conditional length "
              f"{amplitude:.9f}, limiting discrepancy {errors[-1]:.3g}")
    assert errors[-1] < errors[0]/8


def main():
    spin, e, total, eta, omega, cross = cell()
    energies, vec = eigh(e)
    clocks = [np.kron(omega,omega), (np.kron(omega,eta)+np.kron(eta,omega))/np.sqrt(2),
              np.kron(eta,eta)]
    triplets = sum(np.kron(b@eta,c@eta) for b,c in zip(spin[2],spin[0]))
    np.testing.assert_allclose(np.linalg.norm(triplets),np.sqrt(3)/4)
    clocks.append(triplets/np.linalg.norm(triplets))
    for k,v in enumerate(clocks):
        v = v.reshape(16,16)
        np.testing.assert_allclose(apply_axis(e,v,0)+apply_axis(e,v,1),k*v,atol=3e-14)
        for s in total:
            np.testing.assert_allclose(apply_axis(s,v,0)+apply_axis(s,v,1),0.,atol=2e-14)
    np.testing.assert_allclose(np.array(clocks).conj() @ np.array(clocks).T,np.eye(4),atol=2e-15)
    a = np.kron(eta,clocks[2]).reshape(16,16,16)
    b = np.kron(omega,clocks[3]).reshape(16,16,16)

    def interaction(w):
        w = apply_axis(cross,w,0)
        return sum(apply_axis(sc,apply_axis(sb,w,1),2) for sb,sc in zip(spin[2],spin[0]))

    # These inputs have total energy label 3. Apply the resonant block P3VP3
    # using the exact ten Fourier rotations of the three microscopic cells.
    def resonant(w):
        result = np.zeros_like(w,dtype=complex)
        driven = interaction(w)
        for t in 2*np.pi*np.arange(10)/10:
            rot = (vec*np.exp(1j*t*energies))@vec.conj().T
            term = driven
            for site in range(3):
                term = apply_axis(rot,term,site)
            result += np.exp(-3j*t)*term/10
        return result

    np.testing.assert_allclose(resonant(a),3*b/16,atol=2e-14)
    np.testing.assert_allclose(resonant(b),3*a/16+b/4,atol=2e-14)
    off1 = np.kron(eta,clocks[3]).reshape(16,16,16)
    off2 = np.kron(omega,clocks[2]).reshape(16,16,16)
    native = np.array([[0,np.sqrt(3)/4],[np.sqrt(3)/4,-.5]])
    full = np.kron(native,native)
    basis = (a,off1,off2,b)
    for i,v in enumerate(basis):
        np.testing.assert_allclose(interaction(v),sum(full[j,i]*w for j,w in enumerate(basis)),
                                   atol=2e-14)
    # The sector gap estimate uses only integer energy labels and SU(2) spin.
    delta, kappa, u, coupling = 1., .13, .10, .20
    base_gap = min(delta,2*kappa,2*u)
    assert 9*coupling/16 < base_gap
    difference = 6*kappa+4*u
    reduced = np.diag([0.,difference])+coupling*(9*np.eye(2)/16-np.array([[0.,3/16],[3/16,1/4]]))
    levels, modes = eigh(reduced)
    amps = modes[:,0]*np.sign(modes[0,0])
    assert levels[0] < base_gap
    ground = amps[0]*a+amps[1]*b
    differences = np.array(spin[0])-spin[1], np.array(spin[2])-spin[3]
    def rod(shape):
        return sum(shape[i,j]*differences[0][i]@differences[1][j]
                   for i in range(3) for j in range(3))
    trace_rod = rod(np.eye(3)/np.sqrt(3))
    shear_rod = rod(np.diag([1.,-1.,0.])/np.sqrt(2))
    shear_shapes = [np.diag([1.,-1.,0.])/np.sqrt(2), np.diag([1.,1.,-2.])/np.sqrt(6)]
    for i,j in ((0,1),(1,2),(2,0)):
        shape = np.zeros((3,3)); shape[i,j] = shape[j,i] = 1/np.sqrt(2)
        shear_shapes.append(shape)
    shear_states = np.column_stack([rod(shape)@eta for shape in shear_shapes])
    np.testing.assert_allclose(shear_states.conj().T@shear_states,np.eye(5),atol=3e-15)
    np.testing.assert_allclose(e@shear_states,3*shear_states,atol=2e-14)
    q = shear_rod@eta
    np.testing.assert_allclose(e@q,3*q,atol=2e-14)
    np.testing.assert_allclose(trace_rod@eta,omega,atol=2e-14)
    for t in (0.,.6,2.,4.4):
        time = sum(np.exp(-1j*j*t)*v for j,v in enumerate(clocks))/2
        conditional = 2*np.einsum("bc,abc->a", time.conj().reshape(16,16), ground)
        np.testing.assert_allclose(conditional,np.exp(2j*t)*(amps[0]*eta+amps[1]*np.exp(1j*t)*omega),
                                   atol=2e-14)
        np.testing.assert_allclose(np.vdot(conditional,trace_rod@conditional),
                                   2*np.prod(amps)*np.cos(t),atol=2e-14)
        quadrature = -1j*(e@trace_rod-trace_rod@e)
        np.testing.assert_allclose(np.vdot(conditional,quadrature@conditional),
                                   2*np.prod(amps)*np.sin(t),atol=2e-14)
        np.testing.assert_allclose([np.vdot(conditional,rod(shape)@conditional)
                                    for shape in shear_shapes],0.,atol=2e-14)
        prop = (vec*np.exp(1j*energies*t))@vec.conj().T
        initial = amps[0]*eta + amps[1]*omega
        for readout, expected in [(trace_rod,amps[0]**2*np.exp(1j*t)+amps[1]**2*np.exp(-1j*t)),
                                  (shear_rod,amps[0]**2*np.exp(-2j*t))]:
            np.testing.assert_allclose(np.vdot(initial,prop@readout@prop.conj().T@readout@initial),
                                       expected,atol=3e-14)
    leakage = amps[1]**2/3
    print(f"Three-cell physical dimension {ground.size}; unique ground energy {levels[0]:.9f}, "
          f"certified competing-sector floor {base_gap:.3f}")
    print(f"Relational trace visibility {2*amps[0]*amps[1]:.9f}, "
          f"shear correlation weight {amps[0]**2:.9f}, rank-one reciprocal-gap cost {leakage:.9g}")
    for stiffness in (1.,10.,100.):
        unaveraged = np.diag([0.,stiffness+2*kappa+4*u,stiffness+2*kappa,difference])
        unaveraged += coupling*(9*np.eye(4)/16-full)
        vals, states = eigh(unaveraged)
        outside = np.linalg.norm(states[1:3,0])
        bound = np.sqrt(6)*coupling*abs(states[3,0])/(8*(stiffness-vals[0]))
        assert 0 < outside <= bound
        print(f"Raw interacting ground Δ={stiffness:g}: off-shell norm {outside:.8f}, bound {bound:.8f}")
    hist = np.diag([0.,difference,delta+2*kappa,delta+2*kappa+4*u])
    hist += coupling*9*np.eye(4)/16
    hist[:2,:2] = reduced
    spin_length(hist,base_gap,delta,kappa,coupling)


if __name__ == "__main__":
    main()
