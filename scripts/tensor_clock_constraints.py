"""Ten local scalar constraint measurements on one quantized metric history."""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement

import numpy as np
import sympy as sp

from tensor_interval_curvature import SKEW, independent_clock_frames


ETA = np.diag([-1,1,1,1])
SLOTS = list(combinations_with_replacement(range(4),2))


def gauss_constraint(frame,h,read):
    # Columns are integer lattice displacements in the chosen clock frame.
    def g(x):
        return frame.T@read(tuple(x))@frame
    axes = frame.T
    center = g(np.zeros(4,dtype=int))
    plus = np.array([g(a) for a in axes])
    minus = np.array([g(-a) for a in axes])
    first = (plus-minus)/(2*h)
    second = np.zeros((3,3,3,3))
    for i in range(3):
        second[i,i] = (plus[i+1]+minus[i+1]-2*center)[1:,1:]/h**2
    for i,j in combinations(range(3),2):
        a,b = axes[i+1],axes[j+1]
        second[i,j] = second[j,i] = (g(a+b)-g(a-b)-g(b-a)+g(-a-b))[1:,1:]/(4*h*h)
    gamma = center[1:,1:]
    inverse = np.linalg.inv(gamma)
    def lower(d):
        return (d.transpose(2,0,1)+d.transpose(2,1,0)-d)/2
    dgamma = first[1:,1:,1:]
    connection = np.einsum('ij,jab->iab',inverse,lower(dgamma))
    derivative = np.array([
        np.einsum('ij,jab->iab',inverse,lower(second[k]))
        -np.einsum('ij,jab->iab',inverse@dgamma[k],connection)
        for k in range(3)])
    ricci = (np.einsum('kkab->ab',derivative)-np.einsum('bkak->ab',derivative)
             +np.einsum('kkl,lab->ab',connection,connection)-np.einsum('kbl,lak->ab',connection,connection))
    gi = np.linalg.inv(center)
    lapse = np.sqrt(-1/gi[0,0])
    dbeta = first[1:,0,1:]
    K = (first[0,1:,1:]-dbeta-dbeta.T+2*np.einsum('kab,k->ab',connection,center[0,1:]))/(2*lapse)
    shape = inverse@K
    normal = -frame@gi[:,0]*lapse
    return (np.sum(inverse*ricci)+np.trace(shape)**2-np.trace(shape@shape))/2,normal


def verify(curved):
    # Use a nonlinear coordinate system even for the exactly flat control.
    # Its mixed time components exercise the lapse and covariant shift terms.
    linear = np.eye(4)+0.08*(SKEW-np.eye(4))
    first = np.array([0.1,-0.08,0.06,0.09])*curved
    second = np.array([[4,3,1,2],[3,-2,-1,4],[1,-1,5,-3],[2,4,-3,1]])*0.035*curved
    physical = -2*second+2*np.outer(first,first)+ETA*(2*np.sum(ETA*second)+first@ETA@first)
    target = linear.T@physical@linear
    def metric(x):
        y = linear@x
        previous = np.roll(y,1)
        point = y+0.07*y*previous
        jac = (np.eye(4)+0.07*(np.diag(previous)+np.diag(y)@np.roll(np.eye(4),1,axis=0)))@linear
        scale = np.exp(2*first@point+point@second@point)
        return scale*(jac.T@ETA@jac)
    frames,_ = independent_clock_frames()
    errors = []
    for h in (1/16,1/32,1/64,1/128):
        @lru_cache(None)
        def read(index):
            spacing = h**4/64
            return np.rint(metric(h*np.asarray(index))/spacing)*spacing
        rows,values = [],[]
        for frame in frames:
            scalar,normal = gauss_constraint(frame,h,read)
            values.append(scalar)
            rows.append([normal[i]*normal[j]*(1 if i==j else 2) for i,j in SLOTS])
        measured = np.linalg.solve(rows,values)
        error = max(abs(measured-np.array([target[i,j] for i,j in SLOTS])))
        errors.append(error)
        assert error<2*h**2
        print(f'Curved={curved}, h={h:.6f}, max Einstein error {error:.8g}, shared events {read.cache_info().currsize}')
    assert errors[-1]<errors[0]/18


def lapse_primitive_and_transfer():
    lapse = sp.Symbol('N',positive=True)
    R,U = sp.symbols('R U',real=True)
    # U is the trace-squared minus Frobenius-squared of half the covariant
    # metric velocity. Its sign need not be fixed for the lapse identity.
    assert sp.simplify(sp.diff(lapse*R-U/lapse,lapse)-(R+U/lapse**2))==0
    time_step,frequency = 0.25,1.3
    target = 2*np.arcsinh(time_step*frequency/2)/time_step
    for bins in (65,129):
        points = np.linspace(-7,7,bins)
        step = points[1]-points[0]
        left,right = np.meshgrid(points,points,indexing='ij')
        kernel = step/np.sqrt(2*np.pi*time_step)*np.exp(
            -(left-right)**2/(2*time_step)-time_step*frequency**2*(left**2+right**2)/4)
        eigen = np.linalg.eigvalsh(kernel)
        assert eigen[0]>-1e-14
        gap = -np.log(eigen[-2]/eigen[-1])/time_step
        assert abs(gap-target)<1e-11
        print(f'Physical TT transfer, {bins} spin levels: gap {gap:.10f}, lattice prediction {target:.10f}')


def clock_symbol():
    covector = np.array([1,0,0,0])
    boosted = np.array([3,2,2,0])
    signature = np.diag(ETA)
    assert signature@(boosted**2-covector**2)==0
    assert -signature@(boosted**4-covector**4)==48
    for h in (1/8,1/16,1/32):
        delta = signature@(4*(np.sin(h*boosted/2)**2-np.sin(h*covector/2)**2))/h**2
        assert abs(delta/h**2-4)<3*h*h
        print(f'Integer-clock wave symbol, h={h:.5f}, clock difference / h^2 = {delta/h**2:.8f}')


if __name__=='__main__':
    verify(0)
    verify(1)
    a,b,k = sp.symbols('a b k',positive=True)
    determinant = (1+2*k*a)*(1+2*k*b)-(1+k*(a+b))**2
    assert sp.factor(determinant)==-k**2*(a-b)**2
    print('Squared TT history, reflected two-time determinant after positive factors:',sp.factor(determinant))
    lapse_primitive_and_transfer()
    clock_symbol()
