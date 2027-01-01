"""Match lower-order Einstein data with mixed virtual triplets and test the next jets."""
from itertools import product
import sympy as s


def bond_quadratic(u):
    # The 13 unoriented cubic-lattice bonds, evaluated directly on the
    # transverse radial and angular strain matrices in the z-propagation plane.
    ht = s.diag(1,-1,0)/s.sqrt(2)
    hx = s.Matrix([[0,1,0],[1,0,0],[0,0,0]])/s.sqrt(2)
    a = 2/s.sqrt(3)
    weights = {1:s.Rational(2,21),2:s.Rational(8,105),3:s.Rational(9,140)}
    radial,angular = 0,0
    for raw in product((-1,0,1),repeat=3):
        if next((x for x in raw if x),0)!=1:
            continue
        size = sum(x*x for x in raw)
        d = s.Matrix(raw)/s.sqrt(size)
        w = d*d.T+u*s.eye(3)
        for which,v in enumerate((a*(ht*w-w*ht),ht*w*hx-hx*w*ht)):
            contribution = weights[size]*d[2]**2*s.trace(v.T*v)/4
            if which==0:
                radial += contribution
            else:
                angular += contribution
    return s.simplify(radial),s.factor(angular)


if __name__ == '__main__':
    u,k,x = s.symbols('u k x',real=True)
    radial,angular = bond_quadratic(u)
    assert radial==s.Rational(2,63)
    lam = s.factor(angular/radial)
    mean = -s.Rational(4,7)
    spread = s.symbols('spread',real=True)
    mixed = s.factor((lam.subs(u,mean+spread)+lam.subs(u,mean-spread))/2)
    assert mixed.expand()==s.Rational(57,70)+s.Rational(21,4)*spread**2
    # A physical negative Schur gain can match the cubic and origin curvature.
    gain = -1
    var = s.Rational(4,63)*(s.Rational(109,70)+s.Rational(6,25)*gain)
    matched = mixed.subs(spread**2,var)
    assert gain*(4-3*matched)==-s.Rational(6,25)*gain**2
    print(f'13-bond radial gain {radial}, curvature matching variance at k=-1: {var}')

    target = -6*k**2/25
    selected = (4-target/k)/3
    a = 1-k+k/(1+x)**2
    b = 1-k+k*(1+selected*x)/(1+x)**2
    defect = s.Poly(s.cancel(((b+x*b.diff(x))**2-a*b*(1-target*x*b))*(1+x)**6),x)
    assert defect.nth(0)==0 and defect.nth(1)==0
    first = s.factor(-5625*defect.nth(2)/(4*k))
    second = s.factor(-46875*defect.nth(3)/(2*k))
    assert s.gcd(first,second)==1
    strength = float([v for v in s.nroots(first) if v<0][0])
    print(f'k killing the next curvature coefficient: {strength:.9f}; '
          f'following first-integral coefficient {float(defect.nth(3).subs(k,strength)):.8f}')
