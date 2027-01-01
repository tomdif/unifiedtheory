"""Exact XX ground-state comparison of charge, local energy and energy-current modes."""

from itertools import combinations

import numpy as np
from scipy.linalg import eigh
from scipy.sparse import csr_matrix


def mode_data(length, n, hopping=1.):
    if length%4 != 2 or not 0 < n < length//2:
        raise ValueError("Use a 4m+2 periodic spin ring and positive sub-Fermi momentum.")
    k = 2*np.pi*n/length
    offset = 2*np.pi*(np.arange(n)-(n-1)/2)/length
    velocity = 2*hopping
    delta_energy = 2*velocity*np.sin(k/2)*np.cos(offset)
    weight = velocity**2*np.sin(offset)**2/length
    current_ratio = velocity*np.cos(offset)
    assert np.all(delta_energy >= velocity*np.sin(k)-2e-14)
    assert np.all(delta_energy <= 2*velocity*np.sin(k/2)+2e-14)
    scale = length**1.5/(2*np.pi*velocity)
    return n/length, weight.sum(), 2*scale**2*np.sum(weight*current_ratio)/velocity


def microscopic_ring():
    length, hopping = 10, .87
    sites = range(length)
    states = [sum(1<<i for i in occupied) for occupied in combinations(sites,length//2)]
    lookup = {state:i for i,state in enumerate(states)}
    bonds, charges = [], []
    for x in sites:
        y = (x+1)%length
        src, dst = [], []
        for i, state in enumerate(states):
            if ((state>>x)^(state>>y))&1:
                src.append(i)
                dst.append(lookup[state^(1<<x)^(1<<y)])
        bonds.append(csr_matrix((np.full(len(src),-hopping),(dst,src)),shape=(len(states),)*2))
        charges.append(np.array([((state>>x)&1)-.5 for state in states]))
    ham = sum(bonds)
    levels, basis = eigh(ham.toarray())
    ground = basis[:,0]
    currents = [1j*(bonds[x-1]@bonds[x]-bonds[x]@bonds[x-1]) for x in sites]
    for n in (1,2,3,4):
        angle = 2*np.pi*n*np.arange(length)/length
        def actions(sign):
            phase = np.exp(1j*sign*angle)/np.sqrt(length)
            energy = np.exp(1j*sign*np.pi*n/length)*sum(z*(b@ground) for z,b in zip(phase,bonds))
            current = sum(z*(b@ground) for z,b in zip(phase,currents))
            charge = sum(z*b for z,b in zip(phase,charges))*ground
            return energy,current,charge
        ep,jp,qp = actions(1)
        em,jm,_ = actions(-1)
        velocity = 2*hopping
        scale = length**1.5/(2*np.pi*velocity)
        mixed = scale**2*(np.vdot(jp,ep)-np.vdot(em,jm))/velocity
        measured = [np.vdot(qp,qp),np.vdot(ep,ep),mixed]
        np.testing.assert_allclose(measured,mode_data(length,n,hopping),atol=5e-14)
    # Use a fermion current between the occupied edge mode and its first
    # n-step empty partner as a Hermitian witness for the soft constraint.
    edge_momentum = np.pi/2-np.pi/length
    site_array = np.arange(length)
    for n in (2,3):
        k = 2*np.pi*n/length
        # Build c†_(p+k)c_p from spin occupation states including the Jordan-Wigner signs.
        transition = np.zeros(ham.shape,dtype=complex)
        counts = [bin(b).count("1") for b in range(1<<length)]
        for col,state in enumerate(states):
            for y in sites:
                if not (state>>y)&1:
                    continue
                middle = state^(1<<y)
                for x in sites:
                    if (middle>>x)&1:
                        continue
                    parity_power = counts[state&((1<<y)-1)] + counts[middle&((1<<x)-1)]
                    phase = np.exp(1j*((edge_momentum+k)*x-edge_momentum*y))
                    transition[lookup[middle^(1<<x)],col] += (-1)**parity_power*phase/length
        witness = 1j*(transition-transition.conj().T)
        assert abs(np.linalg.norm(witness@ground)-1)<1e-12
        scale = length**1.5/(2*np.pi*(2*hopping))
        cosine = (scale/np.sqrt(length))*sum(np.cos(k*(x+.5))*bonds[x] for x in site_array)
        half_commutator = np.vdot(cosine@ground,witness@ground).imag
        coefficient = length*np.sin((n-1)*np.pi/length)/(4*np.pi)
        np.testing.assert_allclose(half_commutator,coefficient,atol=2e-14)
        print(f"mode {n}: soft compensation lower bound {coefficient:.8f}, "
              f"large-ring limit {(n-1)/4:g}")
    # A doubled state is a coefficient matrix W. A local difference row acts as [h_x,W].
    # Thermal purifications interpolate from exact gluing to the doubled ground.
    neighbor = bonds[0]
    physical = bonds[1]
    parity = np.array([1 if ((state^(state>>1))&1)==0 else -1 for state in states])
    np.testing.assert_allclose(parity[:,None]*physical.toarray()*parity, -physical.toarray())
    for inverse_temperature in (0., .4, 4., 100.):
        coeff = np.exp(-inverse_temperature*(levels-levels[0])/2)
        coeff /= np.linalg.norm(coeff)
        w = (basis*coeff)@basis.T
        energy = np.vdot(w,physical@w).real
        residual = np.linalg.norm(neighbor@w-(neighbor@w.T).T)
        assert residual+1e-12 >= abs(energy)/2
        if inverse_temperature==0.:
            assert abs(energy)+residual<2e-13
        if inverse_temperature==100.:
            np.testing.assert_allclose(energy,-2*hopping/(length*np.sin(np.pi/length)),rtol=1e-12)
            print(f"Doubled ground: energy per bond {energy:.7f}, "
                  f"local gluing error {residual:.7f}, required minimum {abs(energy)/2:.7f}")
    print(f"Exact spin-ring energy, occupation and mixed commutator agree for n=1..4 "
          f"in the {len(states)}-dimensional half-filled sector.")


def large_rings():
    for n in (1,2,3,4,5):
        expected = (n**3-n)/6
        values = [mode_data(length,n)[2] for length in (202,2002,20002)]
        if n>1:
            errs = np.abs(np.array(values)-expected)
            assert np.all(errs[1:] < errs[:-1]/90)
            assert errs[-1] < 2e-5
        else:
            assert values == [0.,0.,0.]
        print(f"mode {n}: microscopic vacuum commutator {values[-1]:.9f}, limit {expected:g}")


if __name__=="__main__":
    microscopic_ring()
    large_rings()
