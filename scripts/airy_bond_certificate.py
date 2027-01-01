"""Ball certificate for one local link chart in the Airy clock attack.

Run python3 scripts/airy_bond_certificate.py with python-flint. No floating
finite differences are used here. See AIRY_CLOCK_ATTACK.md for the choice
of path, norm conventions and the independent-motion obstruction.
"""
from itertools import product, combinations
import json
import flint
from flint import acb, arb, acb_mat, arb_mat, ctx

TRIPLET = [4,2,1]
REF = [(0,0,0),(4,-4,-4),(1,4,4),(1,3,3),(-4,1,1),(2,4,4)]
# In the return operator all six nodes are held fixed. In the outward
# operator change these triples at nodes 1..4. First five even under B,C,
# last four odd. Units are actual qubit rotation parameters, not quarters.
ACTIVE = [(1,(1,0,0)),(3,(1,0,0)),(1,(0,1,1)),(2,(0,1,1)),(3,(0,1,1))] + [
    (k,(0,1,-1)) for k in range(1,5)]
D = range(3)


def ensure(condition, message):
    if not condition:
        raise ArithmeticError(message)


def star(m):
    return m.conjugate().transpose()


def unit(n=3):
    return acb_mat([[int(i==j) for j in range(n)] for i in range(n)])


def square_norm(m):
    return sum(abs(z)**2 for z in m.entries())


def positive(m):
    # The true matrix is Hermitian. Strict leading minors certify positivity.
    for j in range(1,m.nrows()+1):
        h=acb_mat([[m[k,l] for l in range(j)] for k in range(j)])
        z=h.det()
        ensure(z.imag.contains(0) and z.real>0,'unresolved Hermitian minor')


def root(m,frame):
    """Enclose positive sqrt by running the matrix Newton iteration in balls.
    At exact inputs it commutes with m. Its positive eigenvalues r satisfy
    |r - sqrt(x)|^2 <= |r^2 - x|. Bound each entry by the operator norm,
    and the spectral residual by the Frobenius residual.
    """
    positive(m-unit()*arb('1/16'))
    y=unit()
    for _ in range(11):
        y=(y + m*y.inv())/2
    eps=arb(2)**(-420 if frame else -120)
    ensure(square_norm(y*y-m)<eps**4,'root residual too large')
    e=arb(0,eps)
    return y+acb_mat([[acb(e,e) for _ in D] for _ in D])


def polar_data(m,frame=False):
    h=root(star(m)*m,frame)
    inv=h.inv()
    q=m*inv
    # Sylvester operator dH -> H dH + dH H on all complex matrices.
    ij=list(product(D,repeat=2))
    sy=acb_mat([[h[i,k]*int(l==j)+h[l,j]*int(k==i) for k,l in ij] for i,j in ij])
    syinv=sy.inv()
    def diff(dm):
        f=star(dm)*m+star(m)*dm
        flat=syinv*acb_mat([[f[i,j]] for i,j in ij])
        dh=acb_mat(3,3,flat.entries())
        return (dm-q*dh)*inv
    return q,diff


def rotation(t,x):
    """R=exp(t i sigma_x + x i sigma_y), and dR/dx."""
    r=(t*t+x*x).sqrt()
    si,co=r.sin(),r.cos()
    a=acb_mat([[0,acb(x,t)],[acb(-x,t),0]])
    y=acb_mat([[0,1],[-1,0]])
    return (unit(2)*co+a*(si/r),
            unit(2)*(-si*x/r)+a*(x*(r*co-si)/r**3)+y*(si/r))


def ket(mats):
    def entry(i,j):
        y=acb(1)
        for k,m in enumerate(mats):
            y=y*m[(i>>(2-k))&1,(j>>(2-k))&1]
        return y*((arb(3)/2).sqrt() if i in [0,7] else 1)
    return acb_mat([[entry(i,j) for j in TRIPLET] for i in range(8)])


def frame_data(x,t):
    r,dr=zip(*(rotation(t,arb(k)/4) for k in x))
    q,d=polar_data(ket(r),frame=True)
    def diff(v):
        return d(sum((ket([a if k!=j else dr[k] for k,a in enumerate(r)])*c
                      for j,c in enumerate(v) if c),acb_mat(8,3)))
    return q,diff


def coords(z):
    return [z[j,j].imag for j in D]+[v for i,j in combinations(D,2)
                                       for v in (z[i,j].real,z[i,j].imag)]


def interval(z,digits=12):
    mul=10**digits
    # Test the printed rational endpoints against the actual balls.
    n=int(float(z.mid())*mul)
    lo,hi=n-2,n+2
    ensure(z>arb(lo)/mul and z<arb(hi)/mul,'decimal enclosure')
    return [str(lo)+'/'+str(mul),str(hi)+'/'+str(mul)]


def certificate(bits=1536):
    ctx.prec=bits
    t=arb(1)/4
    q,dq=zip(*(frame_data(r,t) for r in REF))
    u,du=zip(*(polar_data(star(v)*w) for w,v in zip(q,q[1:])))
    prefix=[unit()]
    for l in u:
        prefix.append(l*prefix[-1])
    ensure(square_norm(star(prefix[-1])*prefix[-1]-unit())<arb(2)**-160,'baseline')
    def deriv(j,v):
        d=dq[j](v)
        before=du[j-1](star(d)*q[j-1])
        after=du[j](star(q[j+1])*d)
        # Fixed reverse product times displaced forward product.
        z=star(prefix[j+1])*(after*u[j-1]+u[j]*before)*prefix[j-1]
        ensure(square_norm(star(z)+z)<arb(2)**-150,'skew derivative')
        return z
    zs=[deriv(k,v) for k,v in ACTIVE]
    # Rows are the nine tangent vectors written in real coordinates.
    jac=arb_mat([coords(z) for z in zs])
    det=jac.det()
    ensure(det>6 and det<7,'full rank')
    positive(acb_mat(jac*jac.transpose())-unit(9)*arb('2/5'))
    positive(unit(9)*arb(9)-acb_mat(jac*jac.transpose()))
    # Frobenius row metric. Traces vanish on the last four matrices
    # by reflection parity. Orthogonality on this block is necessary
    # for any independent per-station mobility to be colour blind.
    odd=zs[-4:]
    gram=arb_mat([[(star(x)*y).trace().real for y in odd] for x in odd])
    positive(acb_mat(gram))
    ensure(not gram[0,1].contains(0),'nonorthogonality')
    inner=[[(star(x)*y).trace().real for y in zs] for x in zs]
    # pi_su(X)=X - tr(X) I/3. Remove each control in turn and find
    # a subset that spans the eight-dimensional traceless component.
    su=[z-unit()*(z.trace()/3) for z in zs]
    omit=next(k for k in range(5) if arb_mat([[(star(x)*y).trace().real
        for j,y in enumerate(su) if j!=k] for i,x in enumerate(su) if i!=k]).det()>0)
    phase0=zs[0].trace().imag
    ensure(phase0>arb(1)/8,'phase adjustment for det=1')
    return dict(det_phase_derivative0_enclosure=interval(phase0),
                scope="Local chart at one marked spatial bond. No microscopic selection claim.",
                flint=flint.__version__,precision_bits=bits,clock="1/4",
                outward_quarter_units=REF,active=ACTIVE,reverse="fixed reverse of reference path",
                min_singular_value_all_frame_and_link_inputs_gt="1/4",
                tangent_row_coordinates="imag diagonals, then real and imag 01 02 12",
                determinant_enclosure=interval(det),jac_singular_values_squared_in=["2/5","9"],
                odd_inner_product_1_2_enclosure=interval(gram[0,1]),
                odd_gram_approx=[[float(gram[i,j].mid()) for j in range(4)] for i in range(4)],
                omit_zero_based_for_special_unitary_normalized_chart=omit,
                kinematic_gram_approx=[[float(a.mid()) for a in row] for row in inner])


if __name__=='__main__':
    print(json.dumps(certificate(),indent=2))
