"""Check the isotropic first-jet actions on the six tensor polarizations."""
import numpy as np
import scipy.integrate as integrate
import scipy.linalg as la
import sympy as sp


I = sp.eye(3)
matrix_units = []
for i in range(3):
    for j in range(3):
        unit = sp.zeros(3)
        unit[i, j] = 1
        matrix_units.append(unit)
symmetric_units = [a for a in matrix_units if a == a.T]
symmetric_units.extend(matrix_units[3*i+j] + matrix_units[3*j+i]
                       for i, j in [(0,1), (0,2), (1,2)])


def comm(a, b):
    return a*b - b*a


def stf(a):
    return a - sp.trace(a)*I/3


def weight_action(jet, tensor, c, sign):
    alpha = sp.trace(jet)/3
    x = stf((jet + jet.T)/2)
    k = (jet - jet.T)/2
    y = stf(tensor)
    return (comm(k, tensor) + alpha*c*tensor + c*sp.trace(tensor)*x/3
            + 4*sp.trace(x*y)*I/(3*c) + sign*stf(x*y+y*x))


def matrix_column(tensor):
    return sp.Matrix([tensor[i, j] for i,j in
                      [(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]])


def affine_matrix(jet, c, sign):
    cols = [matrix_column(weight_action(jet, tensor, c, sign))
            for tensor in symmetric_units]
    cols.append(matrix_column(jet + jet.T))
    return sp.Matrix.hstack(*cols).col_join(sp.zeros(1, 7))


def exact_tests():
    # Exhaust the 81 pairs of matrix units. The three spatial transport terms
    # cancel by the product rule, leaving exactly this affine representation.
    for c, sign in [(sp.Integer(2), 1), (sp.Integer(-2), -1),
                    (sp.Rational(7,3), 1), (sp.Rational(7,3), -1)]:
        reps = [affine_matrix(a, c, sign) for a in matrix_units]
        for i,a in enumerate(matrix_units):
            for j,b in enumerate(matrix_units):
                ab = comm(a, b)
                image = sum((ab[n]*reps[n] for n in range(9)), sp.zeros(7))
                assert comm(reps[i], reps[j]) == image
    c, d, s = sp.symbols("c d s")
    def shear(x, z):
        y = stf(z)
        return c*sp.trace(z)*x/3 + d*sp.trace(x*y)*I + s*stf(x*y+y*x)
    def shear_defect(x, y, z):
        return (shear(x, shear(y, z)) - shear(y, shear(x, z))
                - comm(comm(x, y), z))
    x, y = sp.diag(1,-1,0), sp.diag(1,1,-2)
    v = symmetric_units[3]  # xy
    z = symmetric_units[4]  # xz
    assert sp.expand(shear_defect(x,y,y)[0,0]) == 6*c*d - 8*s**2
    assert sp.expand(shear_defect(x,v,z)[1,2]) == 2 - 2*s**2
    print("324 exact affine bracket tests pass; shear defects = 6cd−8s² and 2−2s².")


def chart_tests():
    metric = np.array([[1.2,0.13,-0.04],[0.13,1.10,0.09],[-0.04,0.09,1.32]])
    generator = np.array([[.7,.2,.3],[-.1,-.2,.04],[.08,.03,.15]])
    trans = la.expm(.3*generator)
    pushed = trans @ metric @ trans.T
    worst = 0.
    for sign, c in [(1,2.), (-1,-2.), (1,-.8), (-1,1.25)]:
        w = (c - 2*sign)/3
        def encode(g):
            return sign * np.linalg.det(g)**(w/2) * np.linalg.matrix_power(g,sign)
        def decode(signed):
            h = sign*signed
            return np.linalg.matrix_power(h*np.linalg.det(h)**(-w/c),sign)
        rep = trans if sign == 1 else la.inv(trans).T
        encoded_push = np.linalg.det(trans)**w * rep @ encode(metric) @ rep.T
        worst = max(worst,np.max(abs(encoded_push-encode(pushed))),
                    np.max(abs(decode(encoded_push)-pushed)))
    assert worst < 1e-12
    print(f"Finite metric transport and inverse-chart residual {worst:.2e}.")

    z = np.array([[.3,-.2,.15],[-.2,-.4,.1],[.15,.1,.07]])
    shear = np.diag([1.,-1.,0.])
    bracket = lambda a,b: a@b-b@a
    def log_generator(gain):
        delta = 1e-5
        q = la.expm(gain*z)
        def advance(t):
            v = la.expm(t*gain*shear)
            return la.logm(v@q@v.T)/gain
        return (advance(delta)-advance(-delta))/(2*delta)
    errors = []
    for gain in [0.5,0.25,0.125]:
        target = 2*shear + gain**2*bracket(z,bracket(z,shear))/6
        errors.append(la.norm(log_generator(gain)-target))
    assert all(12 < a/b < 20 for a,b in zip(errors,errors[1:]))
    print(f"Log-metric quartic errors {', '.join(f'{v:.3e}' for v in errors)}.")


def nonlinear_orbit():
    """Transport the logarithmic coordinates through three noncommuting flows."""
    jets = [np.array([[.4,.6,.1],[-.2,-.3,.14],[.18,0.,.12]]),
            np.array([[-.22,.1,.04],[.45,.4,.9],[0.,.1,-.28]]),
            np.array([[.11,-.31,.65],[.32,.3,-.6],[-.09,.2,-.25]])]
    y = np.zeros((3,3))
    group = np.eye(3)
    for a in jets:
        rot, strain = (a-a.T)/2, (a+a.T)/2
        def velocity(t, flat):
            y = flat.reshape(3,3)
            ev, vec = la.eigh(y)
            gaps = ev[:,None]-ev[None,:]
            factor = np.full((3,3),2.)
            nz = abs(gaps) > 1e-10
            factor[nz] = gaps[nz]/np.tanh(gaps[nz]/2)
            v = rot@y-y@rot + vec@(factor*(vec.T@strain@vec))@vec.T
            return v.ravel()
        result = integrate.solve_ivp(velocity, (0.,0.7), y.ravel(),
                                     method="DOP853", atol=1e-13,rtol=1e-12)
        assert result.success
        y = result.y[:,-1].reshape(3,3)
        group = la.expm(.7*a) @ group
    residual = la.norm(la.expm(y)-group@group.T)
    assert residual < 2e-11
    print(f"Three noncommuting local metric flows, orbit residual {residual:.2e}.")


if __name__ == "__main__":
    exact_tests()
    chart_tests()
    nonlinear_orbit()
