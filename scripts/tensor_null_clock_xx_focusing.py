"""Two-hop focusing of a local half-filled XX chain in its actual Slater basis."""

from collections import defaultdict
from itertools import combinations

import numpy as np

from tensor_null_clock_exchange_tower import compact_fourier
from tensor_null_clock_xx_current import bond_vertex, ring


def active_orbitals(size, cutoff):
    # A first hop from the sea is within M of a Fermi point. A second can
    # extend this by at most M. The chosen excitation displaces an edge by one.
    edges = (size//4, 3*size//4)
    reach = 2*cutoff+2
    return sorted({(edge+r)%size for edge in edges for r in range(-reach,reach+1)})


def hopping_problem(size, cutoff, linear=False):
    spacing, momenta, energies = ring(size)
    orbitals = active_orbitals(size, cutoff)
    position = {global_index: local for local,global_index in enumerate(orbitals)}
    frozen = energies<0
    frozen[orbitals] = False
    frozen_prefix = np.concatenate(([0],np.cumsum(frozen)))
    right_edge = 3*size//4
    sea = sum(1<<s for s,i in enumerate(orbitals) if energies[i]<0)
    excitation = sea^(1<<position[right_edge-1])^(1<<position[right_edge])
    hops = []
    for source,i in enumerate(orbitals):
        for mode in (*range(-cutoff,0),*range(1,cutoff+1)):
            j = (i+mode)%size
            if j not in position:
                continue
            if linear:
                # The right branch has velocity and vertex one; the left has vertex zero.
                if not (i>size//2 and j>size//2):
                    continue
                coefficient = 1.
            else:
                coefficient = (energies[j]-energies[i])*bond_vertex(momenta[i],spacing*mode)/mode
            first,last = sorted((i,j))
            if (frozen_prefix[last]-frozen_prefix[first+1])%2:
                coefficient = -coefficient
            target = position[j]
            lo,hi = sorted((source,target))
            between = (1<<hi)-(1<<(lo+1))
            hops.append((1<<source,1<<target,between,coefficient))
    energy = np.asarray(orbitals,dtype=float)-right_edge+.5 if linear else energies[orbitals]
    return energy, hops, sea, excitation


def apply_hops(state, hops):
    for source,target,between,coefficient in hops:
        if state&source and not state&target:
            sign = -1 if bin(state&between).count("1")%2 else 1
            yield state^source^target, sign*coefficient


def output_energy(initial, final, energy):
    diff = initial^final
    total = 0.
    while diff:
        orbital = diff&-diff
        val = energy[orbital.bit_length()-1]
        total += val if final&orbital else -val
        diff ^= orbital
    return total


def two_hop_column(initial, energy, hops):
    endpoints = defaultdict(float)
    for mid, first in apply_hops(initial,hops):
        for final, second in apply_hops(mid,hops):
            endpoints[final] += first*second
    finals = list(endpoints)
    frequencies = [output_energy(initial,final,energy) for final in finals]
    amplitudes = compact_fourier(frequencies)*np.fromiter(endpoints.values(),dtype=float)
    return finals, amplitudes


def slater_response(problem, cutoff):
    energy,hops,*probes = problem
    v = compact_fourier(0).real*cutoff*(cutoff+1)/2
    residuals = []
    for probe in probes:
        states,amplitudes = two_hop_column(probe,energy,hops)
        diagonal = states.index(probe)
        amplitudes[diagonal] -= v
        residuals.append(np.linalg.norm(amplitudes)**2)
    return np.array(residuals)


def bosonic_reference(cutoff):
    modes = np.arange(1,cutoff+1,dtype=float)
    m,n = np.meshgrid(modes,modes,indexing="ij")
    vacuum_residual = 2*np.sum(m*n*abs(compact_fourier(m+n))**2)
    stimulated = 4*np.sum(modes*(abs(compact_fourier(modes-1))**2+abs(compact_fourier(modes+1))**2))
    return np.array([vacuum_residual,vacuum_residual+stimulated])


def dense_fock_check():
    size, cutoff = 8, 1
    energy,hops,sea,probe = hopping_problem(size,cutoff)
    states = [sum(1<<i for i in occupied) for occupied in combinations(range(size),size//2)]
    index = {s:i for i,s in enumerate(states)}
    derivative = np.zeros((len(states),len(states)))
    for j,s in enumerate(states):
        for out,value in apply_hops(s,hops):
            derivative[index[out],j] = value
    np.testing.assert_allclose(derivative,derivative.T, atol=1e-13)
    totals = np.array([sum(v for i,v in enumerate(energy) if s&(1<<i)) for s in states])
    focusing = compact_fourier(totals[:,None]-totals[None,:])*(derivative @ derivative)
    assert np.linalg.eigvalsh(focusing)[0] >= -1e-13
    for s in (sea,probe):
        endpoints, amps = two_hop_column(s,energy,hops)
        column = np.zeros(len(states),dtype=complex)
        column[[index[out] for out in endpoints]] = amps
        np.testing.assert_allclose(column, focusing[:,index[s]], atol=2e-14)
    print("Dense 70-determinant check passed on both probe columns.")


def proper_window_and_subtraction():
    # The half-circle kills every even Fourier coefficient, so use modes 1 and 2.
    cutoff = 4
    energy, hops, sea, _ = hopping_problem(128, cutoff, linear=True)

    def apply(vector, mode=None):
        values = defaultdict(float)
        for initial, amplitude in vector.items():
            for final, value in apply_hops(initial, hops):
                if mode is None or output_energy(initial, final, energy) == mode:
                    values[final] += amplitude * value
        return values

    vacuum = {sea: 1.}
    pair = apply(apply(vacuum, 1), 2)
    assert np.isclose(sum(x*x for x in pair.values()), 2)
    pair = {state: val/np.sqrt(2) for state,val in pair.items()}
    derivatives = [apply(state) for state in (vacuum, pair)]
    inner = np.array([[sum(val*right.get(state, 0) for state,val in left.items())
                       for right in derivatives] for left in derivatives])
    baseline = cutoff*(cutoff+1)/2
    block = (inner-np.eye(2)*baseline).astype(complex)/2
    # Integral e^{3ix} dx/(2π) on [0,π].
    block[0,1] = inner[0,1]*1j/(3*np.pi)
    block[1,0] = block[0,1].conjugate()
    np.testing.assert_allclose(block.diagonal(), [0, 3], atol=2e-14)
    assert np.isclose(abs(block[0,1]), 2*np.sqrt(2)/(3*np.pi))
    minimum = np.linalg.eigvalsh(block)[0]
    assert minimum < 0
    print(f"Half-circle subtracted-square minimum on vacuum and two currents: {minimum:.8f}")

    def full_flux_weight(k, p):
        return np.sin((k+p)/2)**2*(.5+(np.sin(k)+np.sin(p))/4)**2

    for size in (128, 512, 4096):
        _, momenta, energies = ring(size)
        filled = energies < 0
        differences = []
        for hole, particle in ((3*size//4-1, 3*size//4), (size//4, size//4-1)):
            h,p = momenta[[hole, particle]]
            gradient = (1.-2*filled) @ (full_flux_weight(p,momenta)-full_flux_weight(h,momenta))
            self_term = full_flux_weight(p,p)+full_flux_weight(h,h)-2*full_flux_weight(p,h)
            differences.append(gradient-self_term)
        print(f"N={size:4}, full-band subtracted-square right/left changes {differences}")
    np.testing.assert_allclose(differences, [-7/6,-1/6], atol=2e-6)


def check_full_band_energy_block():
    partitions = [(4,), (3,1), (2,2), (2,1,1), (1,1,1,1)]
    tests = [((),()), ((1,),(1,))]
    tests += [(p,()) for p in partitions] + [((),p) for p in partitions]
    target = np.array([-(7*sum(right)+sum(left))/6 for right,left in tests])
    previous = None
    for size in (128, 256, 512):
        _, momenta, energies = ring(size)
        sea = energies < 0
        # Differentiate the actual forward-difference primitive, including Nyquist.
        transfer = momenta[:,None]-momenta[None,:]
        denominator = np.expm1(-1j*transfer)
        np.fill_diagonal(denominator,1)
        derivative = (1j*(np.cos(momenta)[None,:]-np.cos(momenta)[:,None])
                      * bond_vertex(momenta[None,:],transfer)/denominator)
        components = []
        for right,left in tests:
            occ = sea.copy()
            for partition,reflect in ((right,False),(left,True)):
                old = 3*size//4-1-np.arange(len(partition),dtype=int)
                new = old+np.array(partition,dtype=int)
                if reflect:
                    old,new = size-1-old,size-1-new
                occ[old],occ[new] = False,True
            components.append(occ)
        diagonal = np.array([np.linalg.norm(derivative[~occ][:,occ])**2 for occ in components])
        diagonal -= diagonal[0]
        offdiag = []
        for initial,final in combinations(components,2):
            particles = np.flatnonzero(final & ~initial)
            holes = np.flatnonzero(initial & ~final)
            if len(holes)==2 and (particles.sum()-holes.sum())%size==0:
                # A Slater sign of unit magnitude multiplies this matrix element.
                offdiag.append(2*abs(np.linalg.det(derivative[np.ix_(particles,holes)])))
        assert len(offdiag)>4
        errors = np.array([np.max(abs(diagonal-target)), max(offdiag)])
        print(f"N={size:4}, projected diagonal and exchange errors {errors}"
              f" ({len(offdiag)} allowed two-hop entries)")
        if previous is not None:
            assert np.all(errors < .35*previous)
        previous = errors


def check_chiral_stress_mode():
    # Spatial Fourier selection of (S_L−7 S_R)/8 after a real even time window.
    mode = 3
    window = lambda omega: compact_fourier(omega,start=-1,stop=1).real
    harmonic = window(mode)
    target = mode*(mode**2-1)/12
    last_errors = None
    commutators = []
    for size in (32,64,128,256,512):
        spacing, momenta, energies = ring(size)
        occupied = energies < 0
        full_transfer = momenta[:,None]-momenta[None,:]
        denominator = np.expm1(-1j*full_transfer)
        np.fill_diagonal(denominator,1)
        link_flux = 1j*(np.cos(momenta)[None,:]-np.cos(momenta)[:,None])/denominator
        right_vertex = bond_vertex(momenta[None,:],full_transfer)
        right = link_flux*right_vertex
        left = link_flux*(1-right_vertex)
        sea_sign = 1.-2*occupied
        one_matrix = ((left*sea_sign)@left - 7*(right*sea_sign)@right)/8
        filled = np.flatnonzero(occupied)
        empty = np.flatnonzero(~occupied)
        h,k = np.triu_indices(len(filled),1)
        h,k = filled[h],filled[k]
        p,q = np.triu_indices(len(empty),1)
        p,q = empty[p],empty[q]
        # Group pair totals modulo N to include every allowed Umklapp matrix element.
        hole_groups = [(h[(h+k)%size==value],k[(h+k)%size==value]) for value in range(size)]
        total_weights = []
        errors = []
        for signed in (mode,-mode):
            final = (filled+signed)%size
            holes = filled[~occupied[final]]
            particles = (holes+signed)%size
            amplitude = one_matrix[particles,holes]*window(energies[particles]-energies[holes])/harmonic
            expected = holes - 3*size//4 + .5 + mode/2 if signed>0 else np.zeros(len(holes))
            # Align the common half-site phase of the lattice forward primitive.
            errors.append(max(abs(amplitude*np.exp(-.5j*spacing*signed)-expected)))
            two_pair_weight = 0.
            for total in range(size):
                selected = (p+q)%size==total
                rows,partners = p[selected,None],q[selected,None]
                cols,others = hole_groups[(total-signed)%size]
                if not len(rows) or not len(cols):
                    continue
                minors = lambda d: d[rows,cols]*d[partners,others]-d[rows,others]*d[partners,cols]
                amplitudes = (minors(left)-7*minors(right))/4
                excitation = energies[rows]+energies[partners]-energies[cols]-energies[others]
                two_pair_weight += np.sum(abs(amplitudes*window(excitation)/harmonic)**2)
            errors.append(np.sqrt(two_pair_weight))
            total_weights.append(np.sum(abs(amplitude)**2)+two_pair_weight)
        central = total_weights[0]-total_weights[1]
        commutators.append(central)
        errors = np.array(errors+[abs(central-target)])
        print(f"N={size:4}, stress m={mode}, right/left one- and two-pair errors {errors[:4]},"
              f" normalized commutator {central:.8f} (target {target:g})")
        if last_errors is not None:
            assert np.all(errors < .7*last_errors)
        last_errors = errors
    assert errors[-1] < .01
    extrapolated = (4*commutators[-1]-commutators[-2])/3
    assert abs(extrapolated-target)<.001
    print(f"Quadratic-spacing extrapolation of the commutator {extrapolated:.8f}")


def check_bulk_subtraction():
    bulk = 11/256 + 7/(48*np.pi**2)
    errors = []
    for size in (32,64,128,256):
        spacing, momenta, _ = ring(size)
        occupied = abs(momenta) < np.pi/2
        incoming = momenta[occupied][None,:]
        outgoing = momenta[~occupied][:,None]
        midpoint = (incoming+outgoing)/2
        right_vertex = bond_vertex(incoming,outgoing-incoming)
        vacuum_square = np.sum((np.sin(midpoint)*right_vertex)**2)
        isolated_chiral_offset = -0.75*(vacuum_square-size**2*bulk)
        errors.append(abs(isolated_chiral_offset+1/24))
    assert all(current < .3*previous for previous,current in zip(errors, errors[1:]))
    assert errors[-1] < 1e-5
    print(f"Bulk-subtracted chiral vacuum offset {isolated_chiral_offset:.9f} (limit {-1/24:.9f})")


def main():
    dense_fock_check()
    proper_window_and_subtraction()
    check_full_band_energy_block()
    check_chiral_stress_mode()
    check_bulk_subtraction()
    cutoff = 5
    target = bosonic_reference(cutoff)
    test_linear = slater_response(hopping_problem(128,cutoff,linear=True),cutoff)
    np.testing.assert_allclose(test_linear,target,atol=1e-12)
    print(f"Fixed M={cutoff}, continuum squared residuals: {target}")
    last = None
    for size in (64,128,256,512):
        actual = slater_response(hopping_problem(size,cutoff),cutoff)
        error = abs(actual-target)
        print(f"N={size:>4}, lattice {actual}, absolute errors {error}")
        if last is not None:
            assert np.all(error < .35*last)
        last = error
    print("Diagonal squared residuals (sea, one right particle-hole excitation):")
    for cutoff in (4,6,8,10,12):
        size = cutoff**3
        actual = slater_response(hopping_problem(size,cutoff),cutoff)
        target = bosonic_reference(cutoff)
        np.testing.assert_allclose(slater_response(hopping_problem(size,cutoff,linear=True),cutoff),
                                   target,atol=2e-11)
        v = compact_fourier(0).real*cutoff*(cutoff+1)/2
        print(f"M={cutoff:2}, N={size:4}, v={v:.5f}, lattice {actual}, continuum {target}")


if __name__=="__main__":
    main()
