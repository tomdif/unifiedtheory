"""True spin projectors and direct covariant TT hopping test in three dimensions."""
from itertools import product

import numpy as np
import scipy.linalg as la
import sympy as sp

from tensor_spin_self_source_helicity import dot, fixed_background


def angular_momentum_test():
    # Derive the three ranges from the independent total angular momentum Casimir
    # acting on vector ⊗ STF, then compare on an arbitrary real tensor first jet.
    eye = np.eye(3)
    stf = [np.diag([1.,-1.,0.])/np.sqrt(2), np.diag([1.,1.,-2.])/np.sqrt(6)]
    for i,j in [(0,1),(0,2),(1,2)]:
        stf.append((np.outer(eye[i],eye[j])+np.outer(eye[j],eye[i]))/np.sqrt(2))
    stf = np.array(stf)
    casimir = np.zeros((15,15))
    for axis in eye:
        j1 = np.cross(axis,eye).T
        j2 = np.array([[np.sum(x*(j1@y-y@j1)) for y in stf] for x in stf])
        rotation = np.kron(j1,np.eye(5))+np.kron(eye,j2)
        casimir -= rotation@rotation
    values, modes = la.eigh(casimir)
    assert list(np.rint(values).astype(int)) == [2]*3+[6]*5+[12]*7
    rng = np.random.default_rng(23)
    errors = []
    for _ in range(15):
        coord = rng.normal(size=(3,5))
        t = np.einsum('ia,ajk->ijk',coord, stf)
        x = np.einsum('ijk,jik',t,t)
        i0 = np.sum(t*t)
        v2 = np.linalg.norm(np.einsum('iik->k',t))**2
        target = [3*v2/5,2*i0/3-2*x/3-v2/3,i0/3+2*x/3-4*v2/15]
        observed = [np.linalg.norm(modes[:,abs(values-s)<.01].T@coord.ravel())**2
                    for s in [2,6,12]]
        errors.append(max(abs(a-b) for a,b in zip(target, observed)))
    assert max(errors) < 1e-12
    print(f"Spin-1,2,3 Casimir multiplicities 3,5,7; projection error {max(errors):.2e}")


idx = list(product(range(3), repeat=3))
delta = lambda i,j: int(i==j)


def split(t):
    """Orthogonal projections using raw covariant tensor components."""
    v = [sum(t[i,i,k] for i in range(3)) for k in range(3)]
    spin1 = {(i,j,k): sp.Rational(3,10)*(delta(i,j)*v[k]+delta(i,k)*v[j]
                                            -sp.Rational(2,3)*delta(j,k)*v[i])
             for i,j,k in idx}
    spin3 = {(i,j,k): (t[i,j,k]+t[j,k,i]+t[k,i,j])/3
                      -sp.Rational(2,15)*(delta(i,j)*v[k]+delta(i,k)*v[j]+delta(j,k)*v[i])
             for i,j,k in idx}
    spin2 = {p: t[p]-spin1[p]-spin3[p] for p in idx}
    return [spin1,spin2,spin3]


def raw_gradient(k,e):
    return {(m,a,b): sp.I*k[m]*e[a]*e[b] for m,a,b in idx}


def perturbed_gradient(bigk,bige,k,e):
    big, probe = bige*bige.T, e*e.T
    pieces = []
    for m in range(3):
        omega = sp.I*(big[:,m]*bigk.T-bigk*big[:,m].T)/2
        pieces.append(-sp.I*(big*k)[m]*probe/2+omega*probe-probe*omega)
    return {(m,a,b): pieces[m][a,b] for m,a,b in idx}


def marked_energy(ks,es,i):
    j,l = [q for q in range(3) if q!=i]
    modes = [0,0,0]
    for b,c in [(j,l),(l,j)]:
        u = split(raw_gradient(ks[b],es[b]))
        d = split(perturbed_gradient(ks[i],es[i],ks[c],es[c]))
        for spin in range(3):
            modes[spin] += sum(u[spin][q]*d[spin][q] for q in idx)
    return tuple(map(sp.simplify,modes))


def physical_vertex_test():
    energies = [sp.Integer(x) for x in (1,1,-2)]
    transverse = [sp.Integer(x) for x in (0,1,-1)]
    ks = [sp.Matrix([t,sp.I*t,w]) for t,w in zip(transverse,energies)]
    es = [sp.Matrix([1-r*r,-sp.I*(1+r*r),-2*r])
          for r in [t/w for t,w in zip(transverse,energies)]]
    plus = sp.Matrix([1,sp.I,0])
    for pols in [es, [plus,es[1],es[2]], [es[0],es[1],plus]]:
        result = []
        for i in range(3):
            grad = marked_energy(ks,pols,i)
            principal,connection,tidal = fixed_background(ks,pols,i)
            # Fixed flat speed requires w2=3/2 on pure curl and w3=3 on pure spin 3.
            assert grad[0] == 0
            curl = 3*grad[1]/2
            symmetric = 3*grad[2]
            assert sp.simplify(curl-(principal+connection-sp.Rational(3,4)*tidal)) == 0
            assert sp.simplify(symmetric-(principal+connection+sp.Rational(3,2)*tidal)) == 0
            result.append(curl)
        if pols == es:
            print("True spin-2 curl on the three equal-helicity background choices:",result)
            assert result == [sp.Rational(1,4),sp.Rational(1,4),1]


if __name__ == "__main__":
    angular_momentum_test()
    physical_vertex_test()
