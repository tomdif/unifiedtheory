"""Inverse conformal metric chart, local polynomial rows and square factors."""

import numpy as np
import sympy as sp
from scipy import linalg

from reduced_tensor_hamiltonian_audit import christoffel_lower


def check_canonical_chart():
    a,b,c,d,e = sp.symbols('a b c d e')
    coords = (a,b,c,d,e)
    last = (1+a*e**2+d*c**2-2*b*c*e)/(a*d-b**2)
    inverse = sp.Matrix([[a,b,c],[b,d,e],[c,e,last]])
    assert sp.cancel(inverse.det()-1)==0
    # Rational non-diagonal metrics, arbitrary tangent velocities and all
    # five independent (symbolic) momentum components in each example.
    p = sp.symbols('p0:5')
    P = sp.Matrix([[p[0],p[1]/2,p[2]/2],[p[1]/2,p[3],p[4]/2],[p[2]/2,p[4]/2,0]])
    for vals in ((2,1,3,2,1),(3,2,1,2,-2),(1,0,0,1,0)):
        point = dict(zip(coords,vals))
        A = inverse.subs(point)
        metric = A.adjugate()
        assert A.det()==1
        trace = sp.trace(A*P)
        t = -A*P*A+trace*A/3
        assert sp.expand(sp.trace(metric*t))==0
        for i,coordinate in enumerate(coords):
            dmetric = -metric*inverse.diff(coordinate).subs(point)*metric
            assert sp.expand(sp.trace(t*dmetric)-p[i])==0
        stress = sp.trace(A*P*A*P)-trace**2/3
        assert sp.expand(sp.trace(metric*t*metric*t)-stress)==0
    print('Inverse metric: exact determinant, five cotangent components, trace and kinetic norm at three rational charts.')


def curvature_gram(A,jets):
    # For det A=1 this cofactor matrix uses only products and sums of A.
    metric = np.array([np.cross(A[1],A[2]),np.cross(A[2],A[0]),np.cross(A[0],A[1])]).T
    derivatives = metric@jets@metric
    christoffels = np.einsum('ij,njkl->nikl',A,christoffel_lower(derivatives))
    bulk = np.einsum('ij,nkil,mljk->nm',A,christoffels,christoffels)
    crossed = np.einsum('nlik,mkil->nm',jets,jets)
    gram = -bulk+crossed/2
    return (gram+gram.T)/2


def squared_rows(gram,vector):
    # These are the actual quadratic residuals L_ik L_jk - gram_ij
    # summed over k, one per independent entry, in lower-triangular order.
    size = len(gram)
    factor = np.zeros_like(gram)
    pivots = []
    for i in range(size):
        for j in range(i+1):
            rhs = gram[i,j]-factor[i,:j]@factor[j,:j]
            if i==j:
                assert rhs>0
                factor[i,j] = np.sqrt(rhs)
                pivots.append(2*factor[i,j])
            else:
                factor[i,j] = rhs/factor[j,j]
                pivots.append(factor[j,j])
    defect = linalg.norm(factor@factor.T-gram,ord=np.inf)
    assert defect<2e-14 and min(pivots)>0.25
    energy_rows = factor.T@vector
    return energy_rows@energy_rows


def check_quartic_rows():
    rng = np.random.default_rng(339)
    symmetric = []
    for i,j in zip(*np.triu_indices(3)):
        m = np.zeros((3,3))
        m[i,j]=m[j,i]=1
        symmetric.append(m)
    basis = np.array([axis[:,None,None]*m for axis in np.eye(3) for m in symmetric])
    euclidean = np.einsum('naij,maij->nm',basis,basis)
    assert np.allclose(curvature_gram(np.eye(3),basis),euclidean/4)
    worst = 0.
    for _ in range(10):
        h = rng.normal(size=(3,3))
        h = (h+h.T)/2 - np.trace(h)*np.eye(3)/3
        A = linalg.expm(h*np.log(19/18)/(7*linalg.norm(h,2)))
        metric = linalg.inv(A)
        jet = rng.normal(size=18)
        dw = rng.normal(size=3)
        gram = curvature_gram(A,basis)
        assert min(linalg.eigvalsh(gram,euclidean))>=1/8
        rows = squared_rows(gram,jet)+squared_rows(8*A-2*A@A,dw)
        D = np.einsum('n,naij->aij',jet,basis)
        connection = np.einsum('ij,jkl->ikl',A,christoffel_lower(metric@D@metric))
        B = np.einsum('ij,kil,ljk->',A,connection,connection)
        direct = -B+np.einsum('lik,kil->',D,D)/2+8*dw@A@dw-2*linalg.norm(A@dw)**2
        worst = max(worst,abs(rows-direct))
    assert worst<1e-12
    print(f'Quartic gate residuals: 171 curvature and six conformal triangular equations per sample, largest energy discrepancy {worst:.2g}.')


def check_quantum_registers():
    # Compute a positive square root followed by a division on two independent
    # registers. Both equations are quadratic before taking positive squares.
    for capacity in (5,9,15):
        n = capacity+1
        eye = np.eye(n)
        shift = np.diag(np.ones(capacity),1)
        raising = np.diag(np.arange(1,n),-1)
        generator = raising-raising.T
        root_register = np.kron(eye+0.35*shift,eye)
        ratio_register = np.kron(eye,0.45*shift)
        unit = np.eye(n*n)
        def register_state(q):
            f = np.sqrt(1+q)
            alpha,beta = (f-1)/0.35,q/(f*0.45)
            state = np.kron(alpha**np.arange(n),beta**np.arange(n))
            return state/linalg.norm(state)
        q = -0.13
        f = np.sqrt(1+q)
        alpha,beta = (f-1)/0.35,q/(f*0.45)
        first = root_register@root_register-(1+q)*unit
        second = root_register@ratio_register-q*unit
        state = register_state(q)
        residual = np.hypot(linalg.norm(first@state),linalg.norm(second@state))
        excitation = linalg.eigvalsh(first.T@first+second.T@second,subset_by_index=[1,1])[0]
        assert excitation>0.075
        measured = linalg.norm(ratio_register@state)**2
        assert abs(measured-(q/f)**2) < 2*max(abs(alpha),abs(beta))**(2*capacity)
        tiny = 1e-6
        derivative = (register_state(q+tiny)-register_state(q-tiny))/(2*tiny)
        r1 = 1/(0.7*f*(1-alpha**2))
        r2 = (1+q/2)/(0.45*f**3*(1-beta**2))
        transport = r1*np.kron(generator,eye)+r2*np.kron(eye,generator)
        transport_error = linalg.norm(derivative-transport@state)
        assert residual < 2*max(abs(alpha),abs(beta))**n
        assert transport_error < 8*n*max(abs(alpha),abs(beta))**n
        if capacity==15:
            assert residual<2e-8 and transport_error<2e-6
        print(f'Quantum root and quotient: cap {capacity:2d}, residual {residual:.2g}, first excitation {excitation:.6f}, transport error {transport_error:.2g}.')


def check_elliptic_registers():
    n,s = 14,0.2
    eye = np.eye(n)
    shift = np.diag(np.ones(n-1),1)
    y = eye+s*shift
    ys = (np.kron(y,eye),np.kron(eye,y))
    unit = np.eye(n*n)
    lap = 8*np.array([[2.,-1.],[-1.,2.]])
    boundary = np.full(2,8.)
    for potential,stress in (([0.21,0.35],[0.,0.]),([0.,0.],[0.08,0.11])):
        L = lap-np.diag(potential)
        S = np.array(stress)
        w = np.ones(2)
        for _ in range(12):
            error = L@w-boundary-S*w**-7
            w -= linalg.solve(L+np.diag(7*S*w**-8),error)
        alpha = (w-1)/s
        state = np.kron(alpha[0]**np.arange(n),alpha[1]**np.arange(n))
        state /= linalg.norm(state)
        rows = [sum(L[i,j]*ys[j] for j in range(2))-boundary[i]*unit-S[i]*np.linalg.matrix_power(ys[i],-7) for i in range(2)]
        residual = linalg.norm([linalg.norm(row@state) for row in rows])
        c = min(linalg.svdvals(L))-7*max(S)/(1-s)**8
        bound = (c*s*(1-max(abs(alpha))))**2
        assert c>0 and residual<5e-10
        second = linalg.eigvalsh(sum(row.T@row for row in rows),subset_by_index=[1,1])[0]
        assert second>=bound-1e-8
        flux = 8*(ys[0]+ys[1]-2*unit)
        assert abs(state@flux@state-8*sum(w-1))<1e-12
        print(f'Elliptic register: max source {max(S):.2f}, flux {state@flux@state:.8f}, row residual {residual:.2g}, first excitation {second:.6f}.')


if __name__ == '__main__':
    check_canonical_chart()
    check_quartic_rows()
    check_quantum_registers()
    check_elliptic_registers()
