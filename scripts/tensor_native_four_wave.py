"""Fixed-volume four-wave response of the unmodified finite-capacity spin Hamiltonian."""
from itertools import combinations_with_replacement

import numpy as np
from scipy.linalg import null_space

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions


COMPONENTS = ((0,0),(1,1),(2,2),(0,1),(1,2),(2,0))


def native_modes(shape, r, g):
    sites = np.array(list(np.ndindex(shape)))
    volume = len(sites)
    modes = 6*volume
    evaluate = symbol_functions(stencil_symbols()[0])
    physical = np.zeros((modes,modes), complex)
    freq2 = np.zeros((modes,modes), complex)
    for idx in sites:
        k = 2*np.pi*idx/shape
        plane = np.exp(1j*(sites@k))/np.sqrt(volume)
        plane_projector = np.outer(plane,plane.conj())
        kernel = null_space(evaluate(k)[2])
        physical += np.kron(plane_projector,kernel@kernel.conj().T)
        freq2 += np.kron(plane_projector,(r+4*g*np.sum(np.sin(k/2)**2))*np.eye(6))
    np.testing.assert_allclose(physical.imag,0,atol=1e-14)
    return sites, physical.real, freq2.real


def helicity_pair(sites, shape, axis, helicity):
    unit = np.eye(3)
    waves = []
    for sign in (-1,1):
        k = sign*2*np.pi*unit[axis]/shape[axis]
        vector = (unit[(axis+1)%3]+1j*sign*helicity*unit[(axis+2)%3])/np.sqrt(2)
        polar = np.outer(vector,vector)
        spin = [polar[i,j]*(1 if i==j else np.sqrt(2))*np.exp(.5j*(k[i]+k[j]))
                for i,j in COMPONENTS]
        waves.append(np.outer(np.exp(1j*sites@k),spin).ravel()/np.sqrt(len(sites)))
    first,second = waves
    return (np.outer(first,second)+np.outer(second,first))/np.sqrt(2)


def onsite_channels(physical, sites):
    volume = len(sites)
    channels = []
    for i,j in combinations_with_replacement(range(6),2):
        flavor = np.zeros((6,6))
        flavor[i,j] = flavor[j,i] = 1 if i==j else 1/np.sqrt(2)
        onsite = np.kron(np.eye(volume),flavor)/np.sqrt(volume)
        channels.append((physical@onsite@physical.T).ravel())
    return np.array(channels).T


def raw_actions(pair, triples, capacity):
    """Apply B and B* to a normalized first-quantized symmetric two-particle tensor."""
    modes = len(pair)
    row,col = np.indices(pair.shape)
    lower = np.sqrt(2*(1-(row//6==col//6)/capacity))*pair
    pair_coeff = np.where(row==col,pair,np.sqrt(2)*pair)
    upper = np.zeros((len(triples),modes),complex)
    for slot in range(3):
        mode = triples[:,slot]
        other = np.delete(triples,slot,axis=1)
        mult = np.sum(triples==mode[:,None],axis=1)
        local = np.sum(triples//6==mode[:,None]//6,axis=1)
        # Process each occupied output mode once for each output configuration.
        use = np.ones(len(triples),bool) if slot==0 else mode!=triples[:,slot-1]
        gain = np.sqrt(mult*np.maximum(0,1-(local-1)/capacity))
        upper[np.flatnonzero(use),mode[use]] = (gain*pair_coeff[other[:,0],other[:,1]])[use]
    return lower.T,upper


def connected_wave_vertex(sites,shape,omega,flip):
    """Independent coefficient extraction with physical oscillator leg normalizations."""
    legs, momenta = [], []
    for axis,sign,incoming,helicity in [(2,1,True,1),(2,-1,True,1),
                                        (0,1,False,flip),(0,-1,False,flip)]:
        k = sign*2*np.pi*np.eye(3)[axis]/shape[axis]
        vector = (np.eye(3)[(axis+1)%3]+1j*sign*helicity*np.eye(3)[(axis+2)%3])/np.sqrt(2)
        tensor = np.outer(vector,vector)
        polar = np.array([tensor[i,j]*np.exp(.5j*(k[i]+k[j]))*(1 if i==j else np.sqrt(2))
                          for i,j in COMPONENTS])
        q = np.outer(np.exp(1j*sites@k),polar)/np.sqrt(2*omega*len(sites))
        if not incoming:
            q = q.conj()
        legs.append(q)
        momenta.append((-1j if incoming else 1j)*omega*q)
    result = 0j
    for mask in range(1,16):
        active = [i for i in range(4) if mask & (1<<i)]
        q = sum(legs[i] for i in active)
        p = sum(momenta[i] for i in active)
        q2,p2 = np.sum(q*q,axis=1),np.sum(p*p,axis=1)
        result -= (-1)**len(active)*np.sum((q2+p2)*(p2+omega**2*q2))/4
    return result


def run():
    shape = (3,1,3)
    r,g = .25,.25
    sites,physical,stiffness = native_modes(shape,r,g)
    size = len(physical)
    volume = len(sites)
    one_energy = (np.eye(size)+stiffness)/2
    channels = onsite_channels(physical,sites)
    gram = channels.T@channels
    tensors = channels.T.reshape(-1,size,size)
    weighted = (one_energy@tensors+tensors@one_energy.T).reshape(len(tensors),-1)
    gram_energy = channels.T@weighted.T
    vals,basis = np.linalg.eigh(gram)
    incoming = helicity_pair(sites,shape,2,1)
    outgoing = [helicity_pair(sites,shape,0,s) for s in (1,-1)]
    energy = 1+r+4*g*np.sin(np.pi/shape[0])**2
    for pair in [incoming,*outgoing]:
        np.testing.assert_allclose(physical@pair@physical.T,pair,atol=1e-14)
        np.testing.assert_allclose(one_energy@pair+pair@one_energy.T,energy*pair,atol=1e-14)
        np.testing.assert_allclose(np.linalg.norm(pair),1)
    onsite = np.repeat(np.arange(volume),6)
    same = onsite[:,None]==onsite[None,:]
    triples = np.array(list(combinations_with_replacement(range(size),3)))
    for omega in (.33,1.,1.7):
        for flip in (-1,1):
            value = connected_wave_vertex(sites,shape,omega,flip)
            np.testing.assert_allclose(volume*value,-(1+omega**2)/8,atol=5e-14)
    target = -energy/8
    for capacity in (2,5,32,256,4096,16384):
        delta = 1/(capacity-1)
        root = np.sqrt(1+delta*vals)
        f = (basis*(-delta/(root*(1+root))))@basis.T
        inv = (basis/root**2)@basis.T
        effective = 2*energy*f+f@gram_energy@f+6*r*(1+delta)/capacity**2*inv
        def embed(pair):
            normalized = pair+(channels@(f@(channels.T@pair.ravel()))).reshape(pair.shape)
            return np.where(same,np.sqrt(1+delta)*normalized,normalized)
        measured = []
        if capacity in (2,5):
            input_spin = embed(incoming)
            down,up = raw_actions(input_spin,triples,capacity)
            np.testing.assert_allclose(down@(np.eye(size)-physical),0,atol=1e-14)
        for pair in outgoing:
            np.testing.assert_allclose(np.vdot(pair,incoming),0,atol=1e-14)
            overlap = np.vdot(pair[same],incoming[same])
            np.testing.assert_allclose(volume*overlap,1/8,atol=1e-13)
            short = (channels.T@pair.ravel()).conj()@effective@(channels.T@incoming.ravel())
            if capacity in (2,5):
                output_spin = embed(pair)
                lo,hi = raw_actions(output_spin,triples,capacity)
                # Exact P², Q stiffness and guard between states of number two.
                raw = np.sum(one_energy*(lo.conj().T@down+hi.conj().T@up))/2
                raw += 6*r/capacity**2*np.vdot(output_spin[same],input_spin[same])
                np.testing.assert_allclose(raw,short,atol=2e-13)
            assert abs(short.imag)<1e-13
            measured.append(capacity*volume*short.real)
        print(f'R={capacity}: R V times resonant matrix element, preserved {measured[0]:.9f}, '
              f'reversed {measured[1]:.9f}, leading coefficient {target:.9f}')
    np.testing.assert_allclose(measured,[target,target],atol=4e-5)


if __name__ == '__main__':
    run()
