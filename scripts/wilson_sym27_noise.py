"""Check the sharp 1/18 coefficient of the sym27 curvature stencil."""
import json
from pathlib import Path
from math import prod
import sys
sys.dont_write_bytecode = True
from wilson_sym27_stiffness import R, y, I, bernstein, scalar, even, check


def test():
    u,w = [1-x for x in y],[1+x for x in y]
    v = [u[i]*w[i] for i in I]
    p = [1-x for x in y]
    a = [prod(w[j] for j in I if i!=j) for i in I]

    def b(i,j):
        if i == j:
            return R.zero
        x,z = [u[k] for k in I if k not in (i,j)]
        return 12-3*(x+z)+x*z

    def gram(i,j):
        return sum(u[k]*b(k,i)*b(k,j) for k in I)

    def diag(i):
        return 9*w[i]*a[i]**2+v[i]*gram(i,i)

    def off(i,j):
        return 3*(a[i]+a[j])*b(i,j)+gram(i,j)

    def envelope(f):
        degree = tuple(map(int,f.degrees()))
        return sum(abs(c)*prod(y[i]**j*p[i]**(degree[i]-j) for i,j in enumerate(t))
                   for t,c in bernstein(f,degree).items())

    m = 1152**2
    shift = (35*m)//1296
    check(shift*1296 == 35*m,"exact shift")
    x = 16*even(diag(0)*diag(1)-v[0]*v[1]*off(0,1)**2)
    x += shift*(p[2]+p[3])
    y_charge = sum((p[j]+p[k])*envelope(
        16*even(diag(i)*off(j,k)-v[i]*off(i,j)*off(i,k))-shift)
        for i,j in ((0,1),(1,0)) for k in (2,3))
    y_charge += (p[0]*p[1]+p[2]*p[3])*envelope(
        16*even(off(0,2)*off(1,3)-off(0,3)*off(1,2)))
    pol = 18*(m-x)-4*m*sum(p)-9*y_charge
    check(pol(0,0,0,0) == 0 and pol(1,1,1,1) == 0,"saturated corners")
    check(9*x(0,0,0,0) == m and y_charge(0,0,0,0) == 0,"corrected diagonal")
    check(18*shift <= 4*m,"closed and transverse split")
    return dict(scale=m,shift=shift,coefficients=scalar(pol,2),
                residual=sorted((list(t),int(c)) for t,c in bernstein(pol,2).items() if c))


if __name__ == "__main__":
    record = json.dumps(test(),sort_keys=True,indent=2)+"\n"
    if sys.argv[1:] == ["--write"]:
        (Path(__file__).resolve().parents[1]/"data/wilson_sym27_noise.json").write_text(record)
    elif sys.argv[1:]:
        raise SystemExit("optional argument --write")
    print(record,end="")
