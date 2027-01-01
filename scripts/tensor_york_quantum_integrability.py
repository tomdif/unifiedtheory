"""Exact necessary quantum integrability test on a shared noncommuting shape register."""
from itertools import product

import sympy as sp


def main():
    eye = sp.eye(2)
    # The two clocks each compare a different spin component of the shared rod.
    az = sp.diag(1,sp.Rational(1,2))
    ax = sp.Matrix([[3,1],[1,3]])/4
    assert az*ax != ax*az
    norm, m0, m1 = (sp.zeros(2) for _ in range(3))
    for i,j in product((0,1),repeat=2):
        # At uniform T with b*T²/9=ln 2, the scalar bias is 2^{-(V0+V1)}.
        # Drop the common 2^-2 factor, which leaves the isometric encoding unchanged.
        f = (ax**j)*(az**i)/2**(i+j)
        effect = f.T*f
        norm += effect
        m0 += sp.Rational(4,3)*(1+i)*effect
        m1 += sp.Rational(4,3)*(1+j)*effect
    # [S0,S1]=Z^-1/2 D Z^-1/2, so all manipulations can use exact rationals.
    difference = m0*norm.inv()*m1-m1*norm.inv()*m0
    assert difference == -difference.T and difference.det() > 0
    comm_det = sp.factor(difference.det()/norm.det())
    print("Unnormalized skew entry:",difference[0,1])
    print("Determinant of the compressed volume commutator:",comm_det)
    print("Magnitude of either eigenvalue of the Hermitian bracket:",
          float(sp.sqrt(comm_det)))
    print("Common clock-compatible states at the calibrated uniform profile: 0")
    # On the uniform-T line the loop generator is real skew 2x2. Its covariant
    # derivative has an independent imaginary symmetric component precisely
    # when S0+S1 is nonscalar. Congruence with Z^1/2 gives this rational test.
    sum_matrix = m0+m1
    proportionality_test = sp.factor(sum_matrix[0,0]*norm[1,1]-sum_matrix[1,1]*norm[0,0])
    assert proportionality_test != 0
    print("Uniform-clock sum nonscalarity witness:",proportionality_test)
    print("Parallel states after conjugate doubling: 1")
    singlet = sp.Matrix([1,0,0,1])
    for matrix in (az,ax):
        assert (sp.kronecker_product(matrix,eye)
                -sp.kronecker_product(eye,matrix.T))*singlet == sp.zeros(4,1)


if __name__=="__main__":
    main()
