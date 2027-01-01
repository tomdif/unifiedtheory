"""Two-cut and multiple-cut completions of XX clock modes from the filled sea."""

import numpy as np


def ring(length, sheets):
    if length % (4*sheets):
        raise ValueError("Each folded chain needs a multiple of four sites.")
    j = np.arange(-length//2,length//2)
    p = 2*np.pi*(j+.5)/length
    edge = np.pi/2
    filled = abs(p)<edge
    k = 2*np.pi*sheets/length
    residue = j%sheets-(sheets-1)/2
    bare = -np.cos(p+k/2)
    repaired = -np.cos(p+k/2-2*np.pi*residue/length)
    return j,p,filled,bare,repaired


def directed(amplitudes, step):
    return np.roll(np.diag(amplitudes), step, axis=0)


def finite_vacuum(length, sheets):
    j,p,filled,bare,repaired = ring(length,sheets)
    size = length//sheets
    q = 2*np.pi/size
    across = filled!=np.roll(filled,-sheets)
    assert across.sum()==2*sheets
    np.testing.assert_allclose(repaired[across],0,atol=5.e-16)
    maximum_error = np.max(abs(repaired-bare))
    assert maximum_error <= np.pi*(sheets-1)/length
    idx = np.where(j==length//4-1)[0][0]
    coefficient = length*(repaired[idx]-bare[idx])/(4*np.pi)
    expected = -length*np.sin(np.pi*(sheets-1)/length)/(4*np.pi)
    np.testing.assert_allclose(coefficient,expected,atol=1.e-14)

    fourier = np.exp(1j*np.outer(np.arange(length),p))/np.sqrt(length)
    projector = (fourier*filled)@fourier.conj().T
    raw = directed(repaired,sheets)
    phase = np.exp(1j*(q/2-np.pi/2))
    cut_mode = (phase*raw+(phase*raw).conj().T)/2
    position = fourier@cut_mode@fourier.conj().T
    region = np.arange(length)%size < size//2
    assert np.max(abs(position[np.ix_(region,~region)]))<3.e-14
    cut = position[np.ix_(region,region)]
    cov = projector[np.ix_(region,region)]
    np.testing.assert_allclose(cov@cut,cut@cov,atol=1.5e-14)
    delta = np.arange(length)[:,None]-np.arange(length)
    support = (delta-1)%size==0
    support |= (delta+1)%size==0
    assert np.max(abs(position[~support]))<3.e-14
    direct = (delta-1)%length==0
    direct |= (delta+1)%length==0
    remote = np.max(abs(position[support&~direct]))
    assert remote>.05/length

    # The entire correlation matrix unfolds to identical half-filled fermion rings.
    # The columns map the folded position labels (sector, site on one sheet)
    # to the modes of the ring, including each sector's own boundary twist.
    folded_p = 2*np.pi*(np.arange(-size//2,size//2)+.5)/size
    small_fourier = np.exp(1j*np.outer(np.arange(size),folded_p))/np.sqrt(size)
    unfold = np.zeros((length,length),dtype=complex)
    for s in range(sheets):
        unfold[:,s*size:(s+1)*size] = fourier[:,j%sheets==s]@small_fourier.conj().T
    np.testing.assert_allclose(unfold.conj().T@unfold,np.eye(length),atol=2.e-14)
    copies = np.kron(np.eye(sheets),(small_fourier*(abs(folded_p)<np.pi/2))@small_fourier.conj().T)
    np.testing.assert_allclose(unfold.conj().T@projector@unfold,copies,atol=2.e-14)
    np.testing.assert_allclose(np.diag(region)@unfold,unfold@np.diag(np.tile(region[:size],sheets)),
                               atol=2.e-14)
    print(f"L={length}, n={sheets}: bare witness repair {coefficient:.8f}; "
          f"scaled remote hop {length*remote:.8f}")


def soft_commutator(length, n, t):
    # Exact diagonal of [T†, T] in the low-energy right edge of the one-body space.
    j,p,filled,bare,amplitude = ring(length,n)
    scale = length/(2*np.pi)
    up = scale*amplitude
    down = np.roll(up,n)
    at = np.where(j==length//4+t)[0][0]
    return up[at]**2-down[at]**2


def particle_hole_bracket():
    for n in (2,3,4):
        # Right-moving neutral particle-hole state, p=pF+π/L, h=pF−π/L.
        # The exact uniform circle energy of this excitation tends to one.
        values = []
        for length in (256*n,1024*n,4096*n):
            particle = soft_commutator(length,n,0)
            hole = soft_commutator(length,n,-1)
            uniform = length*np.sin(np.pi/length)/np.pi
            values.append(particle-hole-2*n*uniform)
        expected = 2*n*(n-1)
        assert abs(values[-1]-expected)<1.e-4
        print(f"Neutral probe n={n}: spatial zero-mode bracket mismatch "
              f"{values[-1]:.7f}; limit {expected}")


if __name__=="__main__":
    for n in (2,3,4):
        finite_vacuum(24*n,n)
    particle_hole_bracket()
