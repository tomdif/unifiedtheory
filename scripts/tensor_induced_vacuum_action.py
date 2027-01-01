"""Test a filled, gapped lattice band whose renormalized vacuum energy induces curvature."""
import numpy as np
from scipy.linalg import eigh


def finite_band():
    # A nonconstant four-dimensional coframe. The four axes are Euclidean.
    n, dim = 3, 4
    sites = list(np.ndindex(*(n,)*dim))
    v = np.empty(len(sites))
    raw = []
    h = 2*np.pi/n
    for i, pos in enumerate(sites):
        x = np.asarray(pos)*h
        b = np.diag(np.exp(.12*np.cos(x)))
        b[0,3] = .17*np.sin(x[1])
        raw.append(b)
        v[i] = np.sqrt(np.linalg.det(b.T@b))
    ports = []
    for i,pos in enumerate(sites):
        diff = np.zeros((dim,len(sites)))
        for j in range(dim):
            nbr = list(pos)
            nbr[j] = (nbr[j]+1)%n
            diff[j,np.ravel_multi_index(nbr,(n,)*dim)] = 1/h
            diff[j,i] = -1/h
        ports.append(raw[i].T@(diff/np.sqrt(v)))
    ports = np.vstack(ports)
    lap = ports.T@ports
    levels, waves = eigh(lap)
    assert abs(levels[0])<1e-12 and levels[1]>.1
    m, coupling, delta = 2.3, .7, .5
    unit = np.eye(len(sites))
    high = np.linalg.matrix_power(m*unit+lap,3)
    band = np.block([[-delta*unit,coupling*unit],[coupling*unit,high-delta*unit]])
    energies, states = eigh(band)
    filled = energies<0
    assert sum(filled)==len(sites)
    local_clock = np.array([np.cos(h*p[1])+.4*np.sin(h*p[3])+.15 for p in sites])
    clock = np.tile(local_clock,2)
    derivative = band*(clock[:,None]+clock[None,:])/2
    force = np.sum(states[:,filled]*(derivative@states[:,filled]))+delta*local_clock.sum()
    d = (m+levels)**3
    shift = -2*coupling**2/(d+np.hypot(d,2*coupling))
    predicted = np.sum((local_clock@(waves**2))*shift)
    np.testing.assert_allclose(force,predicted,atol=2e-10)
    np.testing.assert_allclose(energies[filled].sum()+delta*len(sites),shift.sum(),atol=1e-11)
    return abs(force-predicted)


def sphere_residual(m, radius):
    """Full occupied-band sum on S^4 in the continuum, with an explicit tail bound."""
    cutoff = max(150000,256*m)
    ell = np.arange(cutoff+1,dtype=float)
    multiplicity = (2*ell+3)*(ell+1)*(ell+2)/6
    l = ell*(ell+3)/radius**2
    d = (m+l)**3
    g2 = float(m)**2
    # Use the stable avoided-crossing eigenvalue even in ultraviolet modes.
    shift = -2*g2/(d+np.hypot(d,2*np.sqrt(g2)))
    volume = 8*np.pi**2*radius**4/3
    induced = -192*np.pi**2*(np.dot(multiplicity,shift)/volume+m/(32*np.pi**2))
    # For ell>cutoff the multiplicity is <= 4 ell^3 and D >= ell^6/radius^6.
    error = (192*np.pi**2/volume)*2*g2*radius**6/cutoff**2
    return induced,error


def reflected_density(n=6):
    # Reflection across a link exchanges 0 and 1 in the fourth graph direction.
    # In this model it preserves each orbital and the site occupation.
    m, g = 1.3, 1.1
    k = 2*np.pi*np.fft.fftfreq(n)
    lap = sum(4*np.sin(p/2)**2 for p in np.meshgrid(k,k,k,k,indexing='ij'))
    d = (m+lap)**3
    hyp = np.hypot(d,2*g)
    upper_filled = 2*g**2/(hyp*(hyp+d))
    p0 = upper_filled.mean()
    p1 = np.fft.ifftn(upper_filled)[0,0,0,1]
    # The two-site upper-orbital occupancy is the determinant of the restricted
    # one-body projector for the filled Slater state.
    weights = upper_filled.mean(axis=(0,1,2))/n
    both = sum(weights[i]*weights[j]*abs(np.exp(1j*k[i])-np.exp(1j*k[j]))**2
               for i in range(n) for j in range(i))
    reflection_form = both-p0**2
    np.testing.assert_allclose(reflection_form,-abs(p1)**2,rtol=1e-12)
    assert p1.real>0 and reflection_form<0
    return reflection_form


if __name__ == '__main__':
    print(f'reflected centered density expectation {reflected_density():.9g}')
    print(f'finite lattice local vacuum-energy derivative residual {finite_band():.3g}')
    for r in (1.,1.4):
        for m in (16,64,256,1024,4096):
            observed,tail = sphere_residual(m,r)
            print(f'r={r}, m={m}, curvature from filled vacuum {observed:.7f}, '
                  f'exact {12/r**2:.7f}, sum tail <= {tail:.4g}')
        assert abs(observed-12/r**2)+tail < .015
