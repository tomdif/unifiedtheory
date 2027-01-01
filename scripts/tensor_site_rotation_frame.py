"""Cross-site Lie obstruction and two charged beams in a global SO(V) frame."""

from itertools import permutations, product

import numpy as np
from scipy.linalg import expm


def rotation(n, a, b):
    out = np.zeros((n,n), int)
    out[a,b], out[b,a] = 1,-1
    return out


def cross_site():
    side = 5
    count = side**2
    def index(x,y):
        return (x%side)*side+y%side
    def edge(x,y,axis):
        return rotation(count,index(x,y),index(x+(axis==0),y+(axis==1)))
    def vertex(x,y,axis):
        return edge(x,y,axis)+edge(x-(axis==0),y-(axis==1),axis)

    sumsq = np.zeros((count,count),int)
    for x,y in product(range(side), repeat=2):
        a, b = vertex(x,y,0), vertex(x+1,y+1,1)
        comm = a@b-b@a
        assert np.array_equal(comm,rotation(count,index(x,y),index(x+1,y+1)))
        sumsq += comm.T@comm
        for axis in (0,1):
            recovered = sum((-1)**i*vertex(x-i*(axis==0),y-i*(axis==1),axis)
                            for i in range(side))
            assert np.array_equal(recovered, 2*edge(x,y,axis))
    assert np.array_equal(sumsq, 2*np.eye(count))
    print("Cross-site rotation sum of squares = 2I; all 50 edge generators recovered.")


def reference_frame():
    n = 5
    casimir = np.zeros((n,n))
    cross = np.zeros((n*n,n*n), complex)
    for i in range(n):
        for j in range(i):
            generator = 1j*rotation(n,i,j)
            casimir += (generator@generator).real
            cross += np.kron(generator,generator)
    swap = np.eye(n*n).reshape(n,n,n,n).swapaxes(2,3).reshape(n*n,n*n)
    invariant = np.eye(n).ravel()
    np.testing.assert_allclose(casimir, (n-1)*np.eye(n))
    np.testing.assert_allclose(cross,swap-np.outer(invariant,invariant))
    eye = np.eye(n)
    g = expm(np.pi/4*rotation(n,0,n-1))
    dressed = np.outer(g@eye[0],g@eye[0])
    detector = np.outer(eye[-1],eye[-1])
    obstruction = np.linalg.norm(dressed@detector-detector@dressed,2)
    assert abs(obstruction-.5) < 1e-14

    # The rotations of a cube already twirl a vector state exactly.
    psi = np.array([.5, .4j, .65])
    psi /= np.linalg.norm(psi)
    rho = np.zeros((3,3), complex)
    samples = 0
    for perm in permutations(range(3)):
        for signs in product((1,-1),repeat=3):
            g = np.eye(3)[list(perm)]*signs
            if np.linalg.det(g)>0:
                beam = g@psi
                rho += np.outer(beam,beam.conj())
                samples += 1
    np.testing.assert_allclose(rho/samples,np.eye(3)/3,atol=1e-14)
    print(f"Full Casimir, matter twirl and distant detector commutator {obstruction:.3f}.")


def charged_beams():
    side = 96
    offset = np.minimum(np.arange(side),side-np.arange(side))
    one = np.maximum(1-offset/3,0)
    envelope = np.einsum("i,j,k->ijk",one,one,one)
    envelope /= np.linalg.norm(envelope)
    momentum = .72
    current = np.sin(momentum)*envelope*(np.roll(envelope,1,axis=0)
                                         +np.roll(envelope,-1,axis=0))/2
    edge = 4*np.sin(np.pi*np.fft.fftfreq(side))**2
    symbol = edge[:,None,None]+edge[None,:,None]+edge[None,None,:]
    symbol[0,0,0] = np.inf
    transform = np.fft.fftn(current)
    coulomb = np.fft.ifftn(abs(transform)**2/symbol).real[0,0]
    contact = np.sum(current*np.roll(current,12,axis=2))
    assert contact == 0
    p = current.sum()
    extracted = 8*np.pi*8*(coulomb[8]-coulomb[16])/p**2
    assert .92 < extracted < 1.08
    # Matching simultaneous opposite carrier momenta reverses this cross energy.
    reverse = np.fft.ifftn(transform.conj()*(-transform)/symbol).real[0,0]
    np.testing.assert_allclose(coulomb,-reverse,atol=1e-15)
    print(f"Separated carrier packets: total momentum {p:.8f}, native contact {contact:.1f}, "
          f"Coulomb energies at r=8,16: {coulomb[8]:.8f}, {coulomb[16]:.8f}; "
          f"normalized 1/r difference {extracted:.5f}")
    # Now use genuine positive-band Weyl beams. A C-infinity Fourier cutoff
    # supported away from the nodes gives rapidly decreasing spatial tails.
    k = 2*np.pi*np.fft.fftfreq(side)
    x,y,z = np.meshgrid(k,k,k,indexing="ij",sparse=True)
    decay = 1-((x-1.05)**2+y*y+z*z)/.85**2
    bump = np.zeros_like(decay)
    inside = decay > 0
    bump[inside] = np.exp(-1/decay[inside])
    sx,sy,sz = np.sin(x),np.sin(y),np.sin(z)
    norm = np.sqrt(sx*sx+sy*sy+sz*sz)
    norm[~inside] = 1
    up = bump*(1+(sz+sx-1j*sy)/norm)
    down = bump*(1+(sx+1j*sy-sz)/norm)
    assert np.max(abs(sz*up+(sx-1j*sy)*down-norm*up)) < 1e-15
    assert np.max(abs((sx+1j*sy)*up-sz*down-norm*down)) < 1e-15
    psi = np.stack((np.fft.ifftn(up),np.fft.ifftn(down)),axis=-1)
    psi /= np.linalg.norm(psi)
    green, overlap, mom = np.zeros(side),np.zeros(side),[]
    for axis in range(3):
        dpsi = (np.roll(psi,-1,axis=axis)-np.roll(psi,1,axis=axis))/(2j)
        flux = np.sum((psi.conj()*dpsi).real, axis=-1)
        power = abs(np.fft.fftn(flux))**2
        green += np.fft.ifftn(power/symbol).real[0,0]
        overlap += np.fft.ifftn(power).real[0,0]
        mom.append(flux.sum())
    ratio = 8*np.pi*12*(green[12]-green[24])/np.dot(mom,mom)
    assert .94 < ratio < 1.04 and abs(overlap[24]/overlap[0]) < 1e-4
    print(f"Positive-band Weyl packet: momentum {np.round(mom,6)}, contact fraction "
          f"at r=24 {overlap[24]/overlap[0]:.3g}, normalized Coulomb difference {ratio:.5f}")


if __name__ == "__main__":
    cross_site()
    reference_frame()
    charged_beams()
