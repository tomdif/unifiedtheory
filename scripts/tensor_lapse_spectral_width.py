"""Ground-state frequency moments and true local energy brackets in interacting chains."""

import numpy as np
from scipy.linalg import eigh


def oscillator(cutoff, frequency):
    # Keep polynomial outputs before compression so the top row has the true diagonal.
    extended = cutoff + 4
    lower = np.diag(np.sqrt(np.arange(1,extended)), 1)
    coordinate = (lower + lower.T) / np.sqrt(2 * frequency)
    momentum = 1j * (lower.T - lower) * np.sqrt(frequency / 2)
    powers = [np.linalg.matrix_power(coordinate, n)[:cutoff,:cutoff] for n in (1,2,4)]
    return *powers, (momentum @ momentum).real[:cutoff,:cutoff]


def spectral_measure(hamiltonian, coordinate):
    energies, states = eigh(hamiltonian)
    ground = states[:,0]
    gaps = energies - energies[0]
    weight = 2*gaps*np.abs(states.T.conj() @ (coordinate @ ground))**2
    assert abs(weight.sum()-1) < 2e-8
    mean = np.sum(weight*gaps**2)
    width = np.sum(weight*(gaps**2-mean)**2)
    return ground, mean, width


def check_spin_stiffness():
    mass, c0, c1 = 1.1, .82, .37
    n = 38
    q, q2, _, p2 = oscillator(n, np.sqrt(mass**2+4*c0))
    identity = np.eye(2)
    x = np.array([[0.,1.],[1.,0.]])
    z = np.diag([1.,-1.])
    flips = np.kron(x,identity)+np.kron(identity,x)
    orientations = np.kron(z,identity)+np.kron(identity,z)
    stiffness = (mass**2+4*c0)*np.eye(4)+2*c1*orientations
    tensor_q = np.kron(np.eye(4),q)
    for delta in (0., .25, 1., 3.):
        h = (np.kron(np.eye(4),p2) + np.kron(stiffness,q2))/2
        h += delta/2 * np.kron(2*np.eye(4)-flips, np.eye(n))
        ground, mean, width = spectral_measure(h, tensor_q)
        expected_mean = ground @ np.kron(stiffness,np.eye(n)) @ ground
        static = ground @ np.kron(stiffness@stiffness, np.eye(n)) @ ground-expected_mean**2
        active = 8*delta*c1**2*(ground @ np.kron(flips,q2) @ ground)
        np.testing.assert_allclose([mean,width], [expected_mean,static+active], atol=2e-9)
        if delta:
            assert min(static,active)>1e-4
            z0 = ground @ np.kron(np.kron(z,identity),np.eye(n)) @ ground
            neighbor = ground @ np.kron(np.kron(z,z),np.eye(n)) @ ground
            flip_strain = 2*ground @ np.kron(np.kron(x,identity),q2) @ ground
            # pi mode on the two-site ring: khat^2=4, cos(k)=-1.
            measured_delta = (width/(8*c1**2)-(1-z0*z0)-(neighbor-z0*z0))/flip_strain
            assert abs(measured_delta-delta)<3e-9
        print(f"spin rate {delta:.2f}, mean squared frequency {mean:.8f}, variance "
              f"{width:.8f} = stiffness variance {static:.8f} + flip term {active:.8f}")


def check_true_quartic_ground():
    n, c, mass, quartic = 22, .48, 1.2, .25
    identity = np.eye(n)
    q, q2, q4, p2 = oscillator(n, np.sqrt(mass**2+2*c))
    def site_sum(local):
        return np.kron(local,identity)+np.kron(identity,local)
    h = site_sum((p2+mass**2*q2)/2+quartic*q4/4+c*q2)-2*c*np.kron(q,q)
    for sign in (1.,-1.):
        probe = (np.kron(q,identity)+sign*np.kron(identity,q))/np.sqrt(2)
        ground, mean, width = spectral_measure(h,probe)
        moment2 = ground @ np.kron(q2,identity) @ ground
        moment4 = ground @ np.kron(q4,identity) @ ground
        expected = mass**2+2*c*(1-sign)+3*quartic*moment2
        force_variance = 9*quartic**2*(moment4-moment2**2)
        np.testing.assert_allclose([mean,width], [expected,force_variance], rtol=1e-6)
        print(f"quartic momentum {'zero' if sign==1 else 'pi'}, mean {mean:.8f}, "
              f"variance {width:.8f}, coordinate-moment prediction {force_variance:.8f}")


def check_ordinary_lapse_bracket():
    # V_i and the local spin flip live at the same anchor, including two distinct periodic bonds.
    n = 4
    one = np.eye(n)
    q, q2, q4, p2 = oscillator(n,1.6)
    bond = np.kron(q2,one)+np.kron(one,q2)-2*np.kron(q,q)
    spin = np.eye(2)
    x = np.array([[0.,1.],[1.,0.]])
    z = np.diag([1.,-1.])
    anchors = [.7,-.4],[-.23,.61]
    def commutator(quartic, delta):
        local = []
        for site in (0,1):
            mk = lambda op, unit: np.kron(op,unit) if site==0 else np.kron(unit,op)
            density = np.kron(np.eye(4), mk((p2+q2)/2+quartic*q4/4,one))
            density += np.kron(mk(.82*spin+.37*z,spin), bond)/2
            density += np.kron(mk(delta*(spin-x)/2,spin), np.eye(n*n))
            local.append(density)
        a,b = (weights[0]*local[0]+weights[1]*local[1] for weights in anchors)
        return a@b-b@a
    # Projection of noncommuting coordinate polynomials produces an artificial boundary
    # in a hard cutoff. Use inputs and outputs of degree <= 1 at each scalar site.
    ids = [s*n*n+i*n+j for s in range(4) for i in (0,1) for j in (0,1)]
    base = commutator(0.,0.)[np.ix_(ids,ids)]
    assert np.linalg.norm(base)>.1
    for quartic,delta in ((.42,0.),(0.,.9),(.21,.66)):
        probe = commutator(quartic,delta)[np.ix_(ids,ids)]
        np.testing.assert_allclose(probe,base,atol=2e-12)
    print("nonzero finite-basis compressed current commutator is identical for all tested gains")


def check_born_infeld():
    length=128
    spacing=2*np.pi/length
    x=np.arange(length)*spacing
    n,m=np.cos(x)+.2*np.sin(2*x),np.sin(x)+.31*np.cos(3*x)
    q=.27*np.cos(x)+.19*np.sin(2*x)
    p=.3*np.cos(2*x)+.14*np.sin(3*x)
    s=(np.roll(q,-1)-q)/spacing
    hp=p*np.sqrt((1+s*s)/(1+p*p))
    hs=s*np.sqrt((1+p*p)/(1+s*s))
    np.testing.assert_allclose(hp*hs,p*s,atol=2e-15)
    def gradients(lapse):
        return np.roll(lapse*hs,1)-lapse*hs, spacing*lapse*hp
    nq,np_ = gradients(n)
    mq,mp=gradients(m)
    exact=np.sum(nq*mp-np_*mq)/spacing
    current=np.sum((n*np.roll(m,-1)-m*np.roll(n,-1))*hs*np.roll(hp,-1))
    np.testing.assert_allclose(exact,current,atol=2e-14)
    # The true linearization of the autonomous lattice equations around p=1,s=0.
    p0=np.ones(length)
    mode=np.cos(4*x)
    def equations(q,p):
        s=(np.roll(q,-1)-q)/spacing
        hp=p*np.sqrt((1+s*s)/(1+p*p))
        hs=s*np.sqrt((1+p*p)/(1+s*s))
        return hp,(hs-np.roll(hs,1))/spacing
    eps=1e-5
    velocity=(equations(np.zeros(length),p0+eps*mode)[0]-
              equations(np.zeros(length),p0-eps*mode)[0])/(2*eps)
    force=(equations(eps*mode,p0)[1]-equations(-eps*mode,p0)[1])/(2*eps)
    omega=np.sqrt(-np.dot(velocity,mode)*np.dot(force,mode))/np.dot(mode,mode)
    slope=omega/(2*np.sin(4*spacing/2)/spacing)
    assert abs(slope-1/np.sqrt(2))<2e-9
    print(f"Born-Infeld true tangent speed at p=1 is {slope:.9f}; "
          f"finite-lattice energy bracket residual {abs(exact-current):.2g}")


if __name__ == "__main__":
    check_ordinary_lapse_bracket()
    check_spin_stiffness()
    check_true_quartic_ground()
    check_born_infeld()
