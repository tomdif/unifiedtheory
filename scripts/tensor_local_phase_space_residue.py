"""Local phase-space readouts and a proper-time gate on the Gaussian spin wave."""

import numpy as np
from scipy.linalg import eigh
from scipy.special import sinc


def vacuum_regression_test():
    size = 15
    lower = np.diag(np.sqrt(np.arange(1,size)),1)
    identity = np.eye(size)
    vacuum = np.eye(size**2)[:,0]
    lowering = [np.kron(lower,identity),np.kron(identity,lower)]
    frequency = [.72,1.64]
    q = sum((b+b.T)/(2*np.sqrt(w)) for b,w in zip(lowering,frequency))
    p = sum((b-b.T)*np.sqrt(w)/(2j) for b,w in zip(lowering,frequency))
    first = [1,size]
    local = np.column_stack([(x@vacuum)[first] for x in (q,p)])
    covariance = (local.conj().T@local).real
    target = np.array([1.+.4j,-.2+.8j])
    target /= np.linalg.norm(target)
    target_row = target.conj()@local
    gram = np.outer(target_row.conj(),target_row).real
    values, directions = eigh(gram,covariance)
    best = values[-1]

    def apply(x,f):
        v,u = eigh(x)
        return (u*f(v))@u.conj().T
    a = apply(q,lambda x: np.sin(.69*x))
    b = apply(p,lambda x: np.cos(.44*x+.31))
    read = (a@b+b@a)/2+.2j*(a@b-b@a)
    output = read@vacuum
    output -= vacuum*np.vdot(vacuum,output)
    realified = np.vstack((local.real,local.imag))
    y = output[first]
    residual = np.linalg.norm(realified@np.linalg.lstsq(
        realified,np.r_[y.real,y.imag],rcond=None)[0]-np.r_[y.real,y.imag])
    variance = np.vdot(output,output).real
    strength = abs(np.vdot(target,y))**2/variance
    assert residual < 1e-11 and strength <= best
    ray = local@directions[:,-1]
    np.testing.assert_allclose(abs(np.vdot(target,ray))**2/np.vdot(ray,ray).real,best)
    print(f'Noncommuting nonlinear readout: real-span residual {residual:.2g}, strength {strength:.6f}, sharp optimum {best:.6f}')


def response(frequency):
    # Integral of sin(2πt) exp(i frequency t) over 0≤t≤1, including resonance.
    def harmonic(x):
        return np.exp(.5j*x)*sinc(x/(2*np.pi))
    return (harmonic(frequency+2*np.pi)-harmonic(frequency-2*np.pi))/(2j)


def finite_time_gate(n):
    axis = 2*np.pi*np.fft.fftfreq(n)
    variance = 0.
    smallest_normal = np.inf
    for x in axis:
        y,z = np.meshgrid(axis,axis,indexing='ij')
        q = np.stack((np.full_like(y,x),y,z),axis=-1)
        d = 2*np.sin(q/2)
        ell = (d*d).sum(axis=-1)
        normal = ell>0
        safe = np.where(normal,ell,1)
        screen = np.eye(3) - d[..., :,None]*d[...,None,:]/safe[...,None,None]
        shear = np.exp(-1j*q)*np.array([0.,1.,-1.])/np.sqrt(2)
        transverse = (screen*shear[...,None,:])@screen
        transverse -= np.trace(transverse,axis1=-2,axis2=-1)[...,None,None]*screen/2
        weight = np.sum(abs(transverse)**2,axis=(-1,-2))
        # Zero momentum carries all six oscillators.
        weight = np.where(normal,weight,1.)
        energy = n*np.sqrt(n**-4+ell)
        variance += np.sum(weight*abs(response(energy))**2/(2*energy))
        smallest_normal = min(smallest_normal,np.min(np.minimum(2*ell[normal],2*ell[normal]**2)))
    # In the full Gaussian oscillator Hamiltonian Γ(CB)†(CB) the normal
    # frequencies are ≥Γ λ and their Q covariance is ≤1 on these meshes.
    lower = n**9*smallest_normal
    cutoff_error = n**2*(4*np.pi/(lower**2-(2*np.pi)**2))**2
    resonant = n*np.sqrt(n**-4+4*np.sin(np.pi/n)**2)
    residue = np.exp(-variance)*abs(response(resonant))**2
    print(f'L={n:3d}: pulse variance {variance:.7f}, normal-mode error ≤{cutoff_error:.2g}, residue {residue:.7f}')
    return variance,residue


def continuum_gate(cut):
    axis = np.arange(-cut,cut+1)
    variance = 0.
    for x in axis:
        y,z = np.meshgrid(axis,axis,indexing='ij')
        m = np.stack((np.full_like(y,x),y,z),axis=-1)
        length = np.linalg.norm(m,axis=-1)
        keep = (length>0)&(length<=cut)
        direction = m[keep]/length[keep,None]
        screen = np.eye(3)-direction[..., :,None]*direction[...,None,:]
        shear = np.diag([0,1.,-1])/np.sqrt(2)
        transverse = screen@shear@screen
        transverse -= np.trace(transverse,axis1=-2,axis2=-1)[...,None,None]*screen/2
        weight = (transverse*transverse).sum(axis=(-1,-2))
        energy = 2*np.pi*length[keep]
        variance += np.sum(weight*abs(response(energy))**2/(2*energy))
    return variance,np.exp(-variance)/4


if __name__ == '__main__':
    vacuum_regression_test()
    reference, residue = continuum_gate(48)
    for n in (8,16,32,64):
        last, strength = finite_time_gate(n)
    print(f'Continuum through |m|≤48: variance {reference:.7f}, residue {residue:.7f}')
    np.testing.assert_allclose(strength,residue,rtol=.01)
