"""Test mixed fermion-link vacuum clocks and their Fermi-edge particle-hole vertices."""

from itertools import combinations
import numpy as np


def many_body(matrix, basis):
    sites = matrix.shape[0]
    location = {bits:i for i,bits in enumerate(basis)}
    result = np.zeros((len(basis),len(basis)),complex)
    for source,bits in enumerate(basis):
        for j in range(sites):
            if not bits & (1 << j):
                continue
            removed = bits ^ (1 << j)
            first = bin(bits & ((1 << j)-1)).count("1")
            for i in range(sites):
                if removed & (1 << i):
                    continue
                second = bin(removed & ((1 << i)-1)).count("1")
                result[location[removed | (1 << i)],source] += (-1)**(first+second)*matrix[i,j]
    return result


def mode(sites, p):
    return np.exp(1j*p*np.arange(sites))/np.sqrt(sites)


def finite_check(theta):
    sites, t, delta, n = 6, 1., 1.9, 2
    q = 2*np.pi*n/sites
    basis = [sum(1 << j for j in indices) for indices in combinations(range(sites),sites//2)]
    occupied = np.array([[(bits >> j)&1 for j in range(sites)] for bits in basis])
    zas = 1-2*((np.arange(2**sites)[:,None] >> np.arange(sites)) & 1)
    gate = np.exp(1j*theta*(occupied @ zas.T))
    filled = 2*np.pi*np.array([-1,0,1])/sites
    orbitals = np.array([mode(sites,p) for p in filled]).T
    sea = np.array([np.linalg.det(orbitals[row.astype(bool)]) for row in occupied])
    product = np.repeat(sea[:,None],2**sites,axis=1)/np.sqrt(2**sites)
    omega = gate*product
    np.testing.assert_allclose(np.linalg.norm(omega),1,atol=2e-14)
    bond_rows, densities = [], []
    for j in range(sites):
        bond = np.zeros((sites,sites))
        bond[j,(j+1)%sites] = bond[(j+1)%sites,j] = -t
        bond_rows.append(many_body(bond,basis))
        densities.append(np.diag(occupied[:,j]))
    centers = np.arange(sites)+.5
    coeff = sites/(2*np.pi)*np.cos(q*centers)
    bare_cos = sum(w*b for w,b in zip(coeff,bond_rows))
    def actual_cos(state, improvement=0.):
        state = gate.conj()*state
        value = bare_cos @ state
        for j,w in enumerate(coeff):
            flipped = state[:,np.arange(2**sites) ^ (1<<j)]
            value += w*delta*(state-flipped)/2
            # Divergence of a mixed density n_j Xtilde_j keeps the physical total energy.
            value += improvement*(w-coeff[(j+1)%sites])*(densities[j] @ flipped)
        return gate*value
    def dressed_matter(matrix,state):
        return gate*(matrix @ (gate.conj()*state))
    def expectation(a,b):
        return np.vdot(a,b)
    y_difference=np.zeros_like(bare_cos)
    ph_states=[]
    for r in range(n):
        p=np.pi/2-(r+.5)*2*np.pi/sites
        transition=many_body(np.outer(mode(sites,p+q),mode(sites,p).conj()),basis)
        y_difference+=(-1)**r*1j*(transition-transition.conj().T)
        ph_states.append(dressed_matter(transition,omega))
    np.testing.assert_allclose([[expectation(a,b) for b in ph_states] for a in ph_states],
                               np.eye(n),atol=3e-14)
    edge=np.cos(theta)**2
    for p in 2*np.pi*np.fft.fftfreq(sites):
        occupation=many_body(np.outer(mode(sites,p),mode(sites,p).conj()),basis)
        actual=np.vdot(omega,occupation @ omega).real
        predicted=edge*float(np.cos(p)>0)+(1-edge)/2
        np.testing.assert_allclose(actual,predicted,atol=2e-14)
    bare_y=y_difference @ omega
    dressed_y=dressed_matter(y_difference,omega)
    raw_response=expectation(bare_cos @ omega,bare_y).imag
    full_raw_response=expectation(actual_cos(omega),bare_y).imag
    full_dressed_response=expectation(actual_cos(omega),dressed_y).imag
    assert abs(raw_response-edge*full_dressed_response)<2e-14
    assert abs(full_raw_response-raw_response)<2e-14
    assert abs(full_dressed_response)>.7
    free_matrix=sum(bond_rows)
    e=np.vdot(sea,free_matrix @ sea).real
    # True joint Hamiltonian has the translated free spectrum and this is its ground.
    total_on_ground=dressed_matter(free_matrix,omega)
    np.testing.assert_allclose(total_on_ground,e*omega,atol=3e-14)
    assert abs(e-np.linalg.eigvalsh(free_matrix)[0])<2e-14
    for improvement in (0.,.47,-1.3):
        row=actual_cos(omega,improvement)
        values=np.array([expectation(a,row) for a in ph_states])
        expected=np.array([-t*np.cos(np.pi/2+(n/2-r-.5)*2*np.pi/sites)*sites/(2*np.pi)
                           for r in range(n)])
        np.testing.assert_allclose(values-values.mean(),expected-expected.mean(),atol=3e-14)
    purity=np.trace((omega@omega.conj().T)@(omega@omega.conj().T)).real
    assert purity<.999
    print(f"entangled six-site ground: angle {theta:.6f}, matter purity {purity:.7f}, "
          f"bare and dressed responses {full_raw_response:.8f}, {full_dressed_response:.8f}")


def check_scaling():
    for n in (2,3,4):
        bound=np.sqrt(n*(n*n-1)/6) # v_R^2+v_L^2=8 for t=1.
        previous=np.inf
        for sites in (30,62,126,254,510):
            step=2*np.pi/sites
            r=np.arange(n)+.5
            matrix=2*np.sin(step*(n/2-r))/step
            norm=np.linalg.norm(matrix)/np.sqrt(2)
            error=abs(norm-bound)
            assert error<previous and norm<bound
            previous=error
        assert error<9e-4
        print(f"harmonic {n}: cosine-clock norm {norm:.8f}, limiting lower bound {bound:.8f}")


def check_local_schmidt_support():
    for width in (2,3,4,5):
        sites=62
        momentum=2*np.pi*np.fft.fftfreq(sites)
        waves=np.exp(1j*np.outer(np.arange(width),momentum[np.cos(momentum)>0]))/np.sqrt(sites)
        eigenvalues=np.linalg.eigvalsh(waves@waves.conj().T)
        minimum=np.prod(np.minimum(eigenvalues,1-eigenvalues))
        assert minimum>0 and np.max(eigenvalues)<1
        print(f"support on {width} consecutive bare sites: least Schmidt probability {minimum:.4g}")


if __name__ == "__main__":
    finite_check(.72)
    finite_check(np.pi/2)
    check_scaling()
    check_local_schmidt_support()
