"""Direct filled-band and scalar-vacuum checks with two local frame clocks."""

from itertools import product

import numpy as np


PAULI = np.array([[[0,1],[1,0]], [[0,-1j],[1j,0]], [[1,0],[0,-1]]])
IDENTITY = np.eye(2)


def vacuum(momenta, frame, lapse, shifts, mass, mass_clock):
    na,nb = lapse
    mu = mass*mass_clock(na,nb)
    total, occupied, analytic = 0.,[],0.
    for d in momenta:
        pvec = frame @ d
        p = np.linalg.norm(pvec)
        ba,bb = shifts @ d
        assert p==0 or max(abs(ba)/na,abs(bb)/nb) < p
        helicity = np.einsum("i,ijk->jk",pvec,PAULI)
        h = np.block([[na*helicity+ba*IDENTITY,mu*IDENTITY],
                      [mu*IDENTITY,-nb*helicity+bb*IDENTITY]])
        energies,v = np.linalg.eigh(h)
        assert energies[1] < 0 < energies[2]
        occupied.append(v[:,:2]@v[:,:2].conj().T)
        scalar = (na+nb)*np.hypot(p,mass)
        total += scalar+energies[:2].sum()
        analytic += scalar+ba+bb-sum(np.hypot(mu,(na+nb)*p/2+s*(ba-bb)/2)
                                     for s in (-1,1))
    assert abs(total-analytic) < 3e-12
    return total,np.array(occupied)


def main():
    size = 5
    momenta = np.sin(2*np.pi*np.array(list(product(range(size),repeat=3)))/size)
    frame = np.array([[1.,.14,.12],[0.,.9,-.09],[.08,0.,1.07]])
    mass = .68
    arithmetic = lambda a,b:(a+b)/2
    geometric = lambda a,b:np.sqrt(a*b)
    shifts = np.array([[.13,-.07,.04]]*2)
    vacuum0,projector = vacuum(momenta,frame,[1.,1.],shifts,mass,arithmetic)
    assert abs(vacuum0) < 1e-12
    raw,other = vacuum(momenta,frame,[.65,1.35],shifts,mass,arithmetic)
    assert abs(raw) < 1e-12
    assert np.max(abs(other-projector)) < 2e-15
    curved,_ = vacuum(momenta,frame,[.65,1.35],shifts,mass,geometric)
    assert curved > 0
    velocity = np.array([.21,-.055,.11])
    perturbed = np.array([velocity,-velocity])
    energy,_ = vacuum(momenta,frame,[1.,1.],shifts+perturbed,mass,arithmetic)
    assert energy < 0
    p = np.linalg.norm(momenta@frame.T,axis=1)
    coefficient = -np.sum(mass**2*(momenta@velocity)**2/np.hypot(p,mass)**3)
    estimates = [vacuum(momenta,frame,[1.,1.],shifts+t*perturbed,mass,arithmetic)[0]/t**2
                 for t in (.08,.04)]
    observed = (4*estimates[1]-estimates[0])/3
    assert abs(observed-coefficient) < 2e-8
    print(f"relative-lapse costs: arithmetic {raw:.3g}, geometric {curved:.9f}; "
          f"max arithmetic projector error {np.max(abs(other-projector)):.3g}")
    print(f"relative-shift cost {energy:.9f}; measured quadratic coefficient "
          f"{observed:.9f}, pair matrix prediction {coefficient:.9f}")


if __name__ == "__main__":
    main()
