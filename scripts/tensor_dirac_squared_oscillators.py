#!/usr/bin/env python3
"""Ground energy of real local oscillators and two positive Dirac flavor assignments."""
import numpy as np
import scipy.linalg as la

from tensor_dirac_flavor_contrast import samples


def realify(matrix):
    return np.block([[matrix.real, -matrix.imag], [matrix.imag, matrix.real]])


def native_frame(shape, strain, lapse_amplitude):
    pauli = [np.array([[0,1],[1,0]]), np.array([[0,-1j],[1j,0]]), np.diag([1,-1])]
    alpha = [np.kron(pauli[0],p) for p in pauli]
    beta = np.kron(pauli[2],np.eye(2))
    coordinates = np.stack(np.indices(shape), axis=-1).reshape(-1,3)
    num = len(coordinates)
    p = 2*np.pi*coordinates/np.asarray(shape)
    h = strain*np.cos(p[:,2])
    rates = 1+lapse_amplitude*(np.cos(p[:,0])+.3*np.sin(p[:,2]))
    shift_matrices = []
    for direction, velo in enumerate([np.exp(-h),np.exp(h),np.ones(num)]):
        neighbor = np.ravel_multi_index(((coordinates+np.eye(3,dtype=int)[direction])%shape).T,shape)
        shift = np.eye(num)[neighbor]
        diff = (shift-shift.T)/(2j)
        shift_matrices.append(np.kron(velo[:,None]*diff,alpha[direction]))
    dist = abs(coordinates[:,None]-coordinates[None,:])
    far = np.minimum(dist,np.asarray(shape)-dist).sum(axis=2)>2
    block_far = far.repeat(4,axis=0).repeat(4,axis=1)
    return sum(shift_matrices),np.kron(np.eye(num),beta),np.repeat(rates,4),block_far


def finite_comparison(strain, lapse_amplitude):
    flat,mass,rates,far = native_frame((3,3,4),strain,lapse_amplitude)
    counts=[32,-64,42,-11,1]
    sqrt_rates = np.sqrt(rates)
    real_rates = np.r_[rates,rates]
    energies=[]
    for prescription in ("symmetric","sandwich"):
        ground = contrast = 0.
        for i,count in enumerate(counts):
            base = flat+.41*np.sqrt(2.**i)*mass
            h = ((rates[:,None]+rates[None,:])*base/2 if prescription=="symmetric"
                 else sqrt_rates[:,None]*base*sqrt_rates)
            np.testing.assert_allclose(np.trace(h),0,atol=2e-13)
            fermionic_levels = la.eigvalsh(h)
            sea = sum(fermionic_levels[fermionic_levels<0])
            assert min(abs(fermionic_levels)) > .05
            if count>0:
                ground += 2*count*sea
            else:
                if prescription=="symmetric":
                    r = realify(h)
                    stiffness = r.T @ r
                    omega2 = stiffness
                else:
                    r = realify(base)
                    stiffness = r.T @ (real_rates[:,None]*r)
                    s = np.sqrt(real_rates)
                    omega2 = s[:,None]*stiffness*s
                real_far = np.tile(far,(2,2))
                assert max(abs(stiffness[real_far])) < 1e-14
                bosonic_levels = np.sqrt(la.eigvalsh(omega2))
                np.testing.assert_allclose(bosonic_levels,
                                           np.sort(np.repeat(abs(fermionic_levels), 2)),atol=3e-13)
                ground += -count*bosonic_levels.sum()/2
            contrast += 2*count*sea
        np.testing.assert_allclose(ground,contrast,atol=2e-9,rtol=0)
        energies.append((ground,contrast))
    return energies


def inertia_check():
    # The Hessian convention is Gamma(iw)-Gamma(0)=I*w²+O(w⁴), with h a
    # homogeneous strain. Each ordinary momentum is a four-component Dirac block.
    pauli = [np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
    x,y,z,mu=.43,-.67,.36,.39
    alpha=[np.kron(pauli[0],v) for v in pauli]
    H=sum(k*a for k,a in zip([x,y,z],alpha))+mu*np.kron(pauli[2],np.eye(2))
    V=-x*alpha[0]+y*alpha[1]
    eig,U=la.eigh(H)
    transitions=(U.conj().T @ V @ U)[:2,2:]
    If2=4*np.sum(abs(transitions)**2/(eig[None,2:]-eig[:2,None])**3)
    r=realify(H)
    prime=realify(V)
    K=r.T @ r
    Kprime=prime.T @ r + r.T @ prime
    evals,U=la.eigh(K)
    w=np.sqrt(evals)
    Ib=.25*np.sum(abs(U.T @ Kprime @ U)**2 /
                  (w[:,None]*w[None,:]*(w[:,None]+w[None,:])**3))
    b,c=x*x+y*y,y*y-x*x
    e=np.sqrt(b+z*z+mu*mu)
    np.testing.assert_allclose([If2,Ib,If2+Ib],
                               [(b-c*c/e**2)/e**3,c*c/e**5,b/e**3],rtol=1e-13)
    print(f"one momentum, two-sea/oscillator inertia {If2:.9f}, {Ib:.9f}")

    masses2=2.**np.arange(5)
    counts=[32,-64,42,-11,1]
    for am in (.08,.02,.005):
        full=limit=0.
        for momenta,weight in samples(22):
            x,y,z=momenta
            b,c=x*x+y*y,y*y-x*x
            e02=b+z*z
            lim=b/e02**1.5
            val=0.
            for m2,num in zip(masses2,counts):
                e2=e02+am*am*m2
                val+=(num*(b-c*c/e2)/e2**1.5 if num>0 else -num*c*c/e2**2.5)
            limit+=np.sum(weight*lim)
            full+=np.sum(weight*val)/75
        print(f"am={am:g}, dimensionless inertia per matched flavor {full:.9f}, limit {limit:.9f}")
    assert 0 < limit and abs(full/limit-1)<.001


if __name__=="__main__":
    for amp,rates in [(0.,0.),(.17,0.),(.17,.23)]:
        print(f"strain={amp}, lapse amplitude={rates}, (actual, doubled contrast) for each prescription")
        print(finite_comparison(amp,rates))
    inertia_check()
