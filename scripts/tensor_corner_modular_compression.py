"""Open modular correlations of a noncommuting quantum subsystem and its boost."""

import numpy as np
from scipy.linalg import expm, norm


def generate():
    rng = np.random.default_rng(261134924)
    full,_ = np.linalg.qr(rng.normal(size=(6,6))+1j*rng.normal(size=(6,6)))
    p = np.array([.72,.165,.073,.034,.006,.002])
    rho = (full*p)@full.conj().T
    reduced = np.trace(rho.reshape(3,2,3,2),axis1=1,axis2=3)
    local,frame = np.linalg.eigh(reduced)
    columns = []
    for a in range(3):
        for b in range(3):
            x = np.outer(frame[:,a],frame[:,b].conj())/np.sqrt(local[b])
            embedded = full.conj().T@np.kron(x,np.eye(2))@full
            columns.append((embedded*np.sqrt(p)).ravel())
    v = np.stack(columns,axis=1)
    d = (p[:,None]/p).ravel()
    endpoint = np.diag((local[:,None]/local).ravel())
    return d,v,endpoint


def hermitian(a):
    return (a+a.conj().T)/2


def quadrature(count):
    nodes,weights = np.polynomial.legendre.leggauss(count)
    return zip((nodes+1)/2,weights/2)


def main():
    d,v,end = generate()
    vd = v.conj().T
    physical = -np.log(d)/(2*np.pi)
    target = -np.diag(np.log(np.diag(end)))/(2*np.pi)
    np.testing.assert_allclose(vd@v,np.eye(len(end)),atol=3e-14)
    np.testing.assert_allclose((vd*d)@v,end,atol=5e-14)
    def gram(s):
        return hermitian((vd*d**s)@v)
    noncomm = norm(gram(.25)@gram(.8)-gram(.8)@gram(.25),2)
    assert noncomm>.001
    initial = hermitian((vd*physical)@v)
    # Construct the isometry from its two positive quadratures. Each block is
    # a weighted copy of the original physical frequency space.
    blocks = []
    naive = np.zeros_like(target,dtype=complex)
    for s,ds in quadrature(26):
        raw = d[:,None]**(.5*s)*v
        eigen,basis = np.linalg.eigh(gram(s))
        normalized = raw@(basis/np.sqrt(eigen))@basis.conj().T
        naive += ds*(normalized.conj().T*physical)@normalized
        for x,dx in quadrature(36):
            t = x/(1-x)
            resolvent = (basis/(eigen+t))@basis.conj().T
            blocks.append(np.sqrt(ds*dx)/(1-x)*raw@resolvent)
    w = np.concatenate(blocks)
    energies = np.tile(physical,len(blocks))
    ident = w.conj().T@w
    effective = (w.conj().T*energies)@w
    np.testing.assert_allclose(ident,np.eye(len(end)),atol=5e-13)
    np.testing.assert_allclose(effective,target,atol=5e-13)
    print(f'  open Gram commutator {noncomm:.6g}, bare-generator error {norm(initial-target,2):.6g}, '
          f'pointwise normalization error {norm(naive-target,2):.6g}')
    print(f'  full isometry error {norm(ident-np.eye(len(end)),2):.3g}, '
          f'logarithmic generator error {norm(effective-target,2):.3g}')
    eta = 1.6
    errors = []
    for steps in (4,16,64,256):
        one = (w.conj().T*np.exp(1j*eta*energies/steps))@w
        error = norm(np.linalg.matrix_power(one,steps)-expm(1j*eta*target),2)
        errors.append(error)
    assert all(3.6<a/b<4.1 for a,b in zip(errors,errors[1:]))
    print('  finite-subdivision real-time errors:',np.array(errors))


if __name__=='__main__':
    main()
