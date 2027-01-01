"""Three independent four-dimensional curvature gradients on a regular vacuum slice.

Use signature (-,+,+,+), E=Ric(q) on the time-symmetric vacuum slice,
I=C_abcd C^abcd/8 and J the real cubic Weyl invariant normalized to tr(E^3)
when the magnetic Weyl tensor vanishes. K=grad(I).grad(I). Time reflection
sets the normal derivatives of these three spacetime scalars to zero here.
No lapse or future evolution is used to compute their spatial gradients.
"""
import sympy as sp


def main():
    x, y, z = coords = sp.symbols("x y z", real=True)
    origin = dict.fromkeys(coords, 0)
    psi = (1 + (x**2-z**2)/2
           + (x**3-3*x*z**2+3*x**2*y+3*y*z**2-2*y**3)/6
           + (x**3*z-x*z**3)/6)
    hess = sp.hessian(psi, coords)
    assert sp.expand(sp.trace(hess)) == 0
    assert psi.subs(origin) == 1
    dpsi = sp.Matrix([psi.diff(s) for s in coords])
    # Mixed Ricci matrix for q_ij=psi^4 delta_ij with Delta psi=0.
    electric = (-2*hess/psi**5
                + (6*dpsi*dpsi.T-2*dpsi.dot(dpsi)*sp.eye(3))/psi**6)
    e0 = electric.subs(origin)
    de = [electric.diff(i).subs(origin) for i in coords]
    assert e0 == sp.diag(-2, 0, 2)
    grad_i = sp.Matrix([2*sp.trace(e0*d) for d in de])
    grad_j = sp.Matrix([3*sp.trace(e0**2*d) for d in de])
    hess_i = sp.Matrix(3, 3, lambda i,j: 2*sp.trace(
        de[i]*de[j] + e0*electric.diff(coords[i], coords[j]).subs(origin)))
    # d[psi^-4 |grad_flat(I)|^2] at psi=1; the time derivative of I is zero.
    grad_k = 2*hess_i*grad_i - 4*dpsi.subs(origin)*grad_i.dot(grad_i)
    jac = sp.Matrix.hstack(grad_i, grad_j, grad_k).T
    assert jac[0,:] == sp.Matrix([[16,0,0]])
    assert jac[1,:] == sp.Matrix([[0,-48,0]])
    assert jac[2,2] == 512
    assert jac.det() == -393216
    print("psi =", psi)
    print("Mixed electric eigenvalues at the origin:", list(e0.diagonal()))
    print("Rows dI, dJ, dK in (x,y,z):", jac.tolist())
    print("Jacobian determinant:", jac.det())


if __name__ == "__main__":
    main()
