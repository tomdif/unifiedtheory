"""Closed vacuum wave constraints, their periodic completion and the finite translation projector."""

import numpy as np
from scipy.special import i0e


def derivative(array):
    n = array.shape[0]
    wavenumber = np.fft.fftfreq(n) * n
    multiplier = (1j*wavenumber).reshape((n,) + (1,)*(array.ndim-1))
    return np.fft.ifft(np.fft.fft(array, axis=0)*multiplier, axis=0).real


def primitive(values):
    wavenumber = np.fft.fftfreq(len(values))*len(values)
    multiplier = np.zeros(len(values), complex)
    mask = wavenumber != 0
    multiplier[mask] = 1/(1j*wavenumber[mask])
    return np.fft.ifft(np.fft.fft(values)*multiplier).real


def dot(a, b):
    return np.einsum("nij,nji->n", a, b)


def exponential(h, amplitude):
    scale = amplitude*np.sqrt(dot(h,h)/2)
    ratio = np.ones_like(scale)
    np.divide(np.sinh(scale), scale, out=ratio, where=scale!=0)
    return (np.cosh(scale)[:,None,None]*np.eye(2) +
            amplitude*ratio[:,None,None]*h)


def constraints(q, mixed):
    # Coordinate Christoffels and divergence, independently of the axial reduction.
    n = len(q)
    inverse = np.linalg.inv(q)
    dq = np.zeros((n,3,3,3))
    dq[:,0] = derivative(q)
    gamma = np.zeros_like(dq)
    for i in range(3):
        for j in range(3):
            for k in range(3):
                for l in range(3):
                    gamma[:,i,j,k] += inverse[:,i,l]*(
                        dq[:,j,l,k]+dq[:,k,l,j]-dq[:,l,j,k])/2
    trace_gamma = np.einsum("nkkj->nj", gamma)
    ricci = derivative(gamma[:,0,:,:])
    ricci[:,:,0] -= derivative(trace_gamma)
    ricci += (np.einsum("nl,nlij->nij",trace_gamma,gamma) -
              np.einsum("nkjl,nlik->nij",gamma,gamma))
    curvature = dot(inverse,ricci)
    trace_k = np.trace(mixed, axis1=1, axis2=2)
    momentum = derivative(mixed[:,0,:]) + np.einsum("nk,nki->ni", trace_gamma, mixed)
    momentum -= np.einsum("nkji,njk->ni", gamma, mixed)
    momentum[:,0] -= derivative(trace_k)
    return curvature, curvature + trace_k**2 - dot(mixed,mixed), momentum


def check_exact_family():
    n=128
    x=2*np.pi*np.arange(n)/n
    plus=np.diag([1.,-1.])
    cross=np.array([[0.,1.],[1.,0.]])
    def polar(f,g):
        return f[:,None,None]*plus+g[:,None,None]*cross
    h=polar(.7*np.cos(x)+.18*np.sin(2*x),.4*np.sin(2*x)-.21*np.cos(3*x))
    hp=derivative(h)
    seed=polar(np.cos(x)+.22*np.sin(x),.4*np.sin(x)+.31*np.cos(2*x))
    seed -= np.mean(dot(seed,hp))/np.mean(dot(hp,hp))*hp
    assert abs(np.mean(dot(seed,hp))) < 1e-14
    b1=np.sqrt(np.mean(dot(hp,hp)/4+dot(seed,seed))/6)
    for amp in [.12,.06,.03]:
        g=exponential(h,amp)
        plus_half=exponential(h,amp/2)
        minus_half=exponential(h,-amp/2)
        a_star=minus_half@derivative(g)@minus_half/2
        uncorrected=np.mean(dot(a_star,amp*seed))
        coefficient=uncorrected/np.mean(dot(a_star,a_star))
        s_star=amp*seed-coefficient*a_star
        assert abs(np.mean(dot(a_star,s_star))) < 6e-16
        mixed_s=minus_half@s_star@plus_half
        b=amp*b1-primitive(dot(a_star,s_star))/2
        long=(dot(a_star,a_star)+dot(s_star,s_star)-2*b**2)/(4*b)
        q=np.zeros((n,3,3))
        q[:,0,0]=1
        q[:,1:,1:]=g
        k=np.zeros_like(q)
        k[:,0,0]=long
        k[:,1:,1:]=b[:,None,None]*np.eye(2)+mixed_s
        curvature, scalar, momentum=constraints(q,k)
        assert abs(uncorrected)>1e-10
        assert abs(coefficient)<amp**2
        assert np.max(abs(curvature+dot(a_star,a_star)))<3e-11
        assert np.max(abs(scalar))<3e-11 and np.max(abs(momentum))<1e-12
        print(f"amplitude {amp:.3f}, nonlinear constant-mode repair {coefficient:.9g}, "
              f"scalar and momentum residuals {np.max(abs(scalar)):.3g}, {np.max(abs(momentum)):.3g}")


def check_traveling_flux():
    n=128
    x=2*np.pi*np.arange(n)/n
    right=np.sin(x) + .31*np.sin(3*x)
    left=.52*np.cos(2*x)
    left*=np.linalg.norm(right)/np.linalg.norm(left)
    # Relative normalization is arbitrary, and the two fields can overlap.
    for gain in [0., .4, 1.]:
        strain=right+gain*left
        extrinsic=(right-gain*left)/2
        energy=np.mean(extrinsic**2+strain**2/4)
        momentum=np.mean(extrinsic*strain)
        expected=np.mean(right**2)/2
        np.testing.assert_allclose([energy,momentum],[(1+gain**2)*expected,
                                                       (1-gain**2)*expected],atol=2e-15)
        print(f"left amplitude {gain:g}, E/E_right {energy/expected:.3f}, "
              f"P/E_right {momentum/expected:.3f}")
    # Independent constant-lapse and shift corrections leave the vector zero unchanged.
    assert abs(momentum) < 2e-15


def check_translation_projection():
    # One lattice period is n translations for the low primitive traveling mode.
    n=97
    phase=np.exp(2j*np.pi*np.arange(n)/n)
    assert max(abs(phase.mean()),abs(phase.conj().mean())) < 2e-15
    na, nb=2.3,1.4
    discrete=np.mean(np.exp(na*(phase-1)+nb*(phase.conj()-1))).real
    continuum=np.exp(-(np.sqrt(na)-np.sqrt(nb))**2)*i0e(2*np.sqrt(na*nb))
    assert abs(discrete-continuum)<3e-15
    print(f"paired coherent translation projection probability {discrete:.9f}")


if __name__=="__main__":
    check_exact_family()
    check_traveling_flux()
    check_translation_projection()
