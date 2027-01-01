"""Phase-sensitive tests on the original 784-dimensional collective parent."""
import numpy as np
import scipy.linalg as la

from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators


def main():
    constraint=thin_carrier_constraint()
    fast,wave,states=finite_parent(2,constraint)
    basis,lower=finite_operators(12,6,2,4)
    assert basis==states
    h=4*fast+wave
    energies,vec=la.eigh(h)
    energies-=energies[0]
    vacuum=vec[:,0]
    def evolve(x,t):
        return vec@(np.exp(-1j*t*energies)*(vec.T@x))
    q=[(a+a.T)/np.sqrt(2) for a in lower]
    cross=(q[5]-q[11])/np.sqrt(2)
    plus=(q[0]-q[2]-q[6]+q[8])/2
    detector=(q[0]+.28*q[5]+q[6])
    def at(op,time,x):
        return evolve(op@evolve(x,time),-time)
    def a(x): return at(plus,.17,x)
    def o(x): return at(detector,.53,x)
    b=lambda x:cross@x
    nested=np.vdot(vacuum,o(a(b(vacuum)))-a(o(b(vacuum)))-b(o(a(vacuum)))+b(a(o(vacuum))))
    bb=cross@vacuum
    # Use simultaneous input creation for the four diagonal amplitudes.
    aa=plus@vacuum
    pair=(plus@(cross@vacuum)+cross@(plus@vacuum))/2
    waves=[s/la.norm(s) for s in (vacuum,aa,bb,pair)]
    z=[np.vdot(s,evolve(s,.43)) for s in waves]
    determinant=z[0]*z[3]-z[1]*z[2]
    assert abs(nested)<3e-12
    print(f'native states {len(states)}: odd retarded response {abs(nested):.3g}, '
          f'four-amplitude defect at capacity two {abs(determinant):.7g}')


if __name__=='__main__':
    main()
