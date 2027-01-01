"""Quantum normal-clock brackets of the two-screen signed curvature readout.

The two physical screen orientations differ by pi/4. A unit soft trace is a
member of the same family and supplies the reference wave ground state.
"""
import numpy as np
from tensor_packet_radiative_clock import fold
from tensor_spin_lapse_curvature_vertex import direct_cubic


def calibrated_spring(k,l,r,n,second_tag):
    a = 2*np.pi/n
    assert np.all((k-l-r)%n==0)
    dk,dl = 2*np.sin(a*k/2)/a,2*np.sin(a*l/2)/a
    c = np.cos(a*r/2)
    phase = (-1.)**((l+r-k)//n)
    four_sites = (3*c-c**3)/2
    spring = phase*dk*dl*four_sites
    kr, ki, kj = [-4*np.sin(a*v/2)**2 for v in (r,k,l)]
    for g,w in ((1.,37/24),(second_tag,-13/24)):
        delta = 1+g*g
        mix = delta/(16*g)+(1-a*a)*g/4
        rod = 1/(8*g)+(1-a*a)*g/2
        # The a^{-2} part in kr*ki*kj has canceled over orientations/gains.
        plus = -3*a**6*g*mix*kr*ki*kj+a*(mix*(kr**2+ki**2+kj**2)
                                            +rod*(ki*kj-kr*(ki+kj)))
        cross = -a**6*delta/16*kr*ki*kj+a*(mix*kr**2+delta/(16*g)*(ki**2+kj**2)
                                              +ki*kj/(8*g)-(1-a*a)*g*kr*(ki+kj)/4)
        spring += (w/2)*(plus+cross)
    return spring


def true_clock_norms(n,r,s,second_tag,initial=5):
    a = 2*np.pi/n
    gain = (a**5*(29-11*a*a)/48 if second_tag>0
            else a**5*(67-42*a*a)/32)
    def freq(k):
        d = 2*np.sin(a*k/2)/a
        w2 = calibrated_spring(k,k,0,n,second_tag)
        np.testing.assert_allclose(w2,d*d*(1+gain*d*d),atol=3e-12,rtol=5e-15)
        return np.sqrt(w2)
    def drift(l):
        return (calibrated_spring(fold(l+r,n),l,r,n,second_tag)
                -calibrated_spring(fold(l+s,n),l,s,n,second_tag))
    k = np.arange(-(n//2),n//2+1)
    l = fold(r+s-k,n)
    ok = (k!=0)&(l!=0)
    k,l = k[ok],l[ok]
    ratio = np.sqrt(freq(k)/freq(l))
    pair = ratio*drift(-l)+drift(-k)/ratio
    ref = np.sqrt(abs(k/l))
    continuum = np.where(k+l==r+s, -(r-s)*(ref*l+k/ref), 0.)
    delta = pair-continuum
    vac2 = np.dot(delta,delta)/8
    target = fold(initial+r+s,n)
    rat = np.sqrt(freq(target)/freq(initial))
    elastic = (rat*drift(initial)-drift(-target)/rat)/2
    ref = np.sqrt(abs(target/initial))
    predicted = (r-s)*(initial*ref+target/ref)/2
    return np.sqrt(2*vac2), np.sqrt(vac2+np.sum(delta[k==initial]**2)/4+(elastic-predicted)**2)


def check_read_to_matrix(second_tag):
    rng = np.random.default_rng(71)
    for n in (13,29):
        a = 2*np.pi/n
        z = np.arange(n)*a
        rho = 1.+.46*np.cos(2*z)-.32*np.sin(3*z)
        waves = rng.normal(size=(n,2))
        # Compare full doubly projected energy of both measured ports.
        observed = 0.
        for g,weight in ((1.,37/24),(second_tag,-13/24)):
            for orientation in (waves,np.column_stack((waves[:,1],-waves[:,0]))):
                h = .002
                d = (4*direct_cubic(rho,orientation,a,h/2,g)-
                     direct_cubic(rho,orientation,a,h,g))/3
                observed += .5*weight*d
        fourier = np.fft.fft(waves,axis=0)/n
        modes = np.arange(-(n//2),n//2+1)
        expected = 0j
        for r in (0,-3,-2,2,3):
            k = fold(modes+r,n)
            soft = np.fft.fft(rho)[r]/n
            expected += soft*np.sum(np.conj(fourier[k])*fourier[modes]*
                                    calibrated_spring(k,modes,r,n,second_tag)[:,None])
        print(f"n={n} native signed rotated readings minus independently assembled Fourier energy: "
              f"{observed-expected.real:.3g}")
        np.testing.assert_allclose(observed,expected,atol=1e-6,rtol=3e-8)


def check_active_spin_turn():
    # The extreme-weight vectors of the real quintet are four parallel spins.
    eye = np.eye(16)
    plus, minus = eye[0], eye[-1]
    s = (plus+minus)/np.sqrt(2)
    t = (plus-minus)/(1j*np.sqrt(2))
    singlet = np.array([0,1,-1,0])/np.sqrt(2)
    vacuum = np.kron(singlet,singlet)
    q = lambda state: np.outer(vacuum,state.conj())+np.outer(state,vacuum.conj())
    zturn = np.diag(np.exp(-1j*np.array([1,-1])*np.pi/8))
    turn = np.kron(np.kron(zturn,zturn),np.kron(zturn,zturn))
    np.testing.assert_allclose(turn @ vacuum,vacuum,atol=1e-15)
    np.testing.assert_allclose(turn @ q(s) @ turn.conj().T,q(t),atol=1e-15)
    np.testing.assert_allclose(turn @ q(t) @ turn.conj().T,-q(s),atol=1e-15)
    # Every m_z=0 component of the transverse trace is invariant.
    for index in (3,5,6,9,10,12):
        np.testing.assert_allclose(turn @ eye[index],eye[index],atol=1e-15)
    print("The four-qubit active rotation swaps the two shear controls and fixes the trace.")


if __name__=='__main__':
    check_active_spin_turn()
    tags = np.array([1,-2])
    counts = np.array([74,13])
    assert counts @ tags == 48
    assert 5*(counts @ tags)+8*(counts @ tags**3) == 0
    for tag in (2.,-2.):
        check_read_to_matrix(tag)
        for n in (33,65,129,257,513,1025,2049):
            vac,_ = true_clock_norms(n,0,3,tag)
            _,one = true_clock_norms(n,1,2,tag)
            print(f"second tag={tag:+.0f} n={n}, two-polarization vacuum error {vac:.8f}, "
                  f"one-quantum mixed-lapse error {one:.8f}")
        assert vac < .004 and one < .0007
