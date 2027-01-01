"""Four-wave diagrams from the stationary-ring Hamiltonian in temporal gauge."""
from itertools import combinations

import numpy as np
from flint import fmpq, fmpq_mat
import sympy as sy

from tensor_flux_four_wave import legs


def homogeneous(h,dh,order):
    # e=1+t h, det e and inverse frame through the required order.
    unit = np.eye(3,dtype=int)
    inverse = [unit,-h,h@h][:order-1]
    volume = [1,np.trace(h),(np.trace(h)**2-np.trace(h@h))/2]
    curl = dh[1:].swapaxes(0,1)-dh[1:].transpose(1,2,0)
    extrinsic,rotation,trace = [],[],[]
    for m,inv in enumerate(inverse):
        rate = dh[0]@inv
        extrinsic.append((rate+rate.T)/2)
        torsion = sum(inverse[j].T@curl@inverse[m-j] for j in range(m+1))
        omega = (torsion+torsion.transpose(2,0,1)-torsion.transpose(1,2,0))/2
        rotation.append(omega)
        trace.append(np.trace(omega,axis1=1,axis2=2))
    value = 0
    for a,k in enumerate(extrinsic):
        for b in range(order-1-a):
            l = extrinsic[b]
            kinetic = np.sum(k*l)-np.trace(k)*np.trace(l)
            comm = -trace[a]@trace[b]-np.sum(rotation[a]*rotation[b].transpose(2,0,1))
            value += volume[order-2-a-b]*(kinetic-comm)
    # Two Fourier derivatives give i^2. The normalization is 2 sqrt(-g) R.
    return -2*value


def vertex(momenta,fields):
    order = len(fields)
    half_fields = np.asarray(fields)/2
    jet = np.asarray(momenta)[:,:,None,None]*half_fields[:,None]
    result = 0
    for m in range(1,order+1):
        for subset in combinations(range(order),m):
            idx = list(subset)
            result += (-1)**(order-m)*homogeneous(half_fields[idx].sum(axis=0),jet[idx].sum(axis=0),order)
    return result


def cartesian_basis(one):
    basis = []
    for a,b in ((0,0),(1,1),(2,2),(0,1),(0,2),(1,2)):
        mat = np.full((3,3),one*0)
        mat[a,b] = mat[b,a] = one
        basis.append(mat)
    return basis


def propagators(p,basis,exact):
    inverses = []
    for i in (1,2,3):
        k = p[0]+p[i]
        assert k[0] != 0
        hessian = [[vertex([k,-k],[a,b]) for b in basis] for a in basis]
        inv = fmpq_mat(hessian).inv() if exact else np.linalg.inv(hessian)
        inverses.append(inv)
    return inverses


def diagrams(p,fields,basis,inverses,exact):
    answer = vertex(p,fields)
    for i,inv in zip((1,2,3),inverses):
        j,k = [n for n in (1,2,3) if n!=i]
        def current(a,b):
            mom = [p[a],p[b],-p[a]-p[b]]
            return [vertex(mom,[fields[a],fields[b],f]) for f in basis]
        left,right = current(0,i),current(j,k)
        if exact:
            answer -= (fmpq_mat([left])*inv*fmpq_mat([right]).transpose())[0,0]
        else:
            answer -= np.array(left)@inv@right
    return answer


def rational(x):
    a,b = sy.Rational(x).as_numer_denom()
    return fmpq(int(a),int(b))


def pole_polynomial():
    omega,wave = sy.symbols('omega k')
    momentum = np.array([omega,0,0,wave],dtype=object)
    basis = cartesian_basis(sy.Integer(1))
    hessian = sy.Matrix([[sy.expand(vertex([momentum,-momentum],[a,b]))
                          for b in basis] for a in basis])
    det = sy.factor(hessian.det())
    assert sy.expand(det+16*omega**8*(omega**2-wave**2)**2)==0
    print("Temporal gauge Hessian determinant:",det)


def exact_planar(cos,sine,speed,out):
    external = legs(cos,sine,speed,out)
    p = np.array([[rational(w) for w in leg[0]] for leg in external])
    real = np.array([[[rational(sy.re(x)) for x in row] for row in leg[1].tolist()] for leg in external])
    imag = np.array([[[rational(sy.im(x)) for x in row] for row in leg[1].tolist()] for leg in external])
    basis = cartesian_basis(fmpq(1))
    inv = propagators(p,basis,True)
    # The real answer at u=i follows by interpolating its degree-four
    # polynomial in u. Reflection of y prohibits odd powers for this frame.
    data = [diagrams(p,real+u*imag,basis,inv,True) for u in (0,1,-1,2,-2)]
    a,b,c,d,e = data
    assert b==c and d==e
    return (15*a-10*b+d)/6


def oblique():
    rng = np.random.default_rng(1804)
    basis = cartesian_basis(1.)
    cases = ((.16,-.27,.34),(-.21,.31,-.15))
    for speed in cases:
        v = np.array(speed)
        gamma = 1/np.sqrt(1-v@v)
        boost = np.eye(4)
        boost[0,0],boost[0,1:],boost[1:,0] = gamma,gamma*v,gamma*v
        boost[1:,1:] += gamma**2*np.outer(v,v)/(1+gamma)
        rotation = np.linalg.qr(rng.normal(size=(3,3)))[0]
        x,y,z = rotation.T
        for cos in (-.38,.71):
            sine = np.sqrt(1-cos*cos)
            normals = (z,-z,sine*x+cos*z,-sine*x-cos*z)
            p = np.array([s*boost@np.r_[1,n] for s,n in zip((1,1,-1,-1),normals)])
            inv = propagators(p,basis,False)
            for out in ((1,1),(-1,-1),(1,-1)):
                fields = []
                for i,helicity in enumerate((1,1,*out)):
                    tangent = x if i<2 else cos*x-sine*z
                    sign = 1 if i<2 else -1
                    vector = boost@np.r_[0,tangent+1j*sign*(-1)**i*helicity*y]
                    vector -= p[i]*vector[0]/p[i,0]
                    fields.append(np.outer(vector[1:],vector[1:])/2)
                val = diagrams(p,fields,basis,inv,False)
                target = 4/(1-cos*cos) if out==(1,1) else 0.
                np.testing.assert_allclose(abs(val),target,atol=1e-7,rtol=1e-8)
    print("Oblique transfers: two angles, two boosts and all three helicity classes agree")


if __name__ == '__main__':
    pole_polynomial()
    cos,sine = sy.Rational(4,5),sy.Rational(3,5)
    for speed in (sy.Rational(3,5),sy.Rational(5,13)):
        for out in ((1,1),(-1,-1),(1,-1)):
            value = exact_planar(cos,sine,speed,out)
            target = fmpq(100,9) if out==(1,1) else 0
            print("Exact ring continuum tree:",speed,out,value,flush=True)
            assert abs(value)==target
    oblique()
