"""Fixed-volume compound-Poisson and centered tangent limits of the squeezed Lorentz port."""

import numpy as np
from scipy.linalg import eigvalsh, expm

from tensor_lorentz_packet_transport import IDENTITY, PAULI, left_matrix, real_coordinates, rod
from tensor_packet_intrinsic_band import basis


AXES = np.eye(4)
CYCLIC = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
MATRICES = np.array([IDENTITY, *PAULI])/np.sqrt(2)
FRAME = np.column_stack([real_coordinates(m) for m in [*MATRICES, *(1j*MATRICES)]])


def coords(u, v):
    q = FRAME.T @ real_coordinates(rod(u))
    p = FRAME.T @ real_coordinates(1j*rod(v, dual=True))
    return q[:4], p[4:]


def real_left(matrix):
    return FRAME.T @ left_matrix(matrix) @ FRAME


def describe(u, v, link, a):
    q, p = coords(u, v)
    scale = np.r_[np.ones(4)/np.sqrt(a), np.ones(4)*np.sqrt(a)]
    normalized = real_left(link) * (scale[None, :]/scale[:, None])
    inv = np.linalg.inv(normalized)
    return inv.T @ inv, normalized @ np.r_[q, np.zeros(4)], inv.T @ np.r_[np.zeros(4), p]


def overlap(left, right):
    a, q, p = left
    b, r, t = right
    total = a+b
    center = np.linalg.solve(total, a@q+b@r)
    momentum = t-p
    log_abs = (4*np.log(2)-np.linalg.slogdet(total)[1]/2
               - ((center-q)@a@(center-q)+(center-r)@b@(center-r)
                  + momentum@np.linalg.solve(total, momentum))/2)
    return np.exp(log_abs + 1j*momentum@center)


def tagged(left, right, a):
    return 1+a**3*(overlap(left,right)-1)


def port_ground(u, v, loop, a):
    base, transported = [describe(u,v,g,a) for g in (IDENTITY, loop)]
    inc = overlap(base, transported)-1
    w = a**3
    c = 1+w*inc
    var = max(0., w*(-2*inc.real-w*abs(inc)**2))
    d, h2 = w*inc.imag/a, var/(4*a*a)
    sep = a**-4-d
    mixing = 2*h2/(sep + np.hypot(sep, 2*np.sqrt(h2)))
    lower = d-mixing
    t = 1/(2*a*(a**-4-lower))
    norm = np.sqrt(1+t*t*var)
    return [((1-1j*t*c)/norm, base), (1j*t/norm, transported)], lower, mixing


def cell(x, a):
    h, k = [np.einsum("i,ijk->jk", row, basis()) for row in np.split(x,2)]
    triad = np.column_stack((np.zeros(3), np.eye(3)+h))
    algebra = [np.einsum("i,ijk->jk",row,PAULI)/2 for row in k]
    if a is None:
        result = []
        for i,j,l in CYCLIC:
            shear = real_left(algebra[i])[4:, :4]
            result.extend([(*coords(triad[j],triad[l]),shear),
                           (*coords(triad[j],triad[l]),np.zeros((4,4))),
                           (*coords(AXES[0],triad[i]),np.zeros((4,4)))])
        return result
    links = [expm(a*g) for g in algebra]
    result = []
    for i,j,l in CYCLIC:
        loop = links[j] @ links[l] @ np.linalg.inv(links[j]) @ np.linalg.inv(links[l])
        result.extend([[(1,describe(triad[j],triad[l],links[i],a))],
                       [(1,describe(triad[j],triad[l],IDENTITY,a))],
                       port_ground(AXES[0],triad[i],loop,a)[0]])
    return result


def log_product(left, right, a):
    acc = 0j
    for l, r in zip(left,right):
        ret = sum(z.conjugate()*t*tagged(f,g,a) for z,f in l for t,g in r)
        acc += np.log(ret)/a**3
    return acc


def mark(left, right):
    q,p,b = left
    r,t,c = right
    d = c-b
    center = (q+r)/2
    wave = d.T @ ((p+t)/2)
    precision = np.eye(4)+d.T@d/4
    rhs = center-1j*wave/2
    return np.exp(-np.linalg.norm(q-r)**2/4-np.linalg.norm(p-t)**2/4
                  -center@center+rhs@np.linalg.solve(precision,rhs)
                  -np.linalg.slogdet(precision)[1]/2)


def poisson_log(left, right):
    return sum(mark(l,r)-1 for l,r in zip(left,right))


def check_overlap():
    x = np.array([.15,-.25,.32,-.16,.06,.22,.53,-.62,.11,.32,-.55,.28])
    y = np.array([-.23,.05,.06,.27,.27,-.33,.32,.26,-.46,.24,.01,-.38])
    expected = poisson_log(cell(x,None), cell(y,None))
    print(f"Exact fixed-volume log overlap {expected.real:.9f}{expected.imag:+.9f}i")
    errors = []
    for n in (8,16,32,64):
        a = 1/n
        result = log_product(cell(x,a),cell(y,a),a)
        errors.append(abs(result-expected))
        print(f"a=1/{n:g} true product log discrepancy {errors[-1]:.7g}")
    assert errors[-1] < errors[0]/7


def check_energy():
    u = np.array([1.,.19,-.24,.12])
    v = np.array([.18,-.2,.37,1.1])
    boost = np.array([.28,-.49,.36])
    rotation = np.array([-.36,.29,.51])
    x = np.einsum("i,ijk->jk",boost-1j*rotation,PAULI)/2
    b = rotation@(u[0]*v[1:]-v[0]*u[1:])-boost@np.cross(u[1:],v[1:])
    errors = []
    for a in (.2,.1,.05,.025):
        _, lower, mixing = port_ground(u,v,expm(a*a*x),a)
        errors.append(abs(lower/a**3+b))
        print(f"a={a:g} signed curvature {lower/a**3:.8f} (limit {-b:.8f}), "
              f"mixing/a^7 {mixing/a**7:.7f}")
    assert errors[-1] < errors[0]/30


def check_occupation_tail():
    origin = np.zeros(12)
    origin[0] = -.9*np.sqrt(3)   # positive coframe 0.1 I
    base = cell(origin,None)
    samples = []
    for radius in (60,120,240):
        shifted = origin.copy()
        shifted[6] = np.sqrt(3)*radius
        other = cell(shifted,None)
        marks = np.array([mark(base[i],other[i]) for i in (0,3,6)])
        one = np.prod(np.expm1(marks)/np.expm1(1.))
        two = np.prod((np.expm1(marks)-marks)/(np.expm1(1.)-1))
        samples.append([one.real*float(radius)**6,two.real*float(radius)**12])
    np.testing.assert_allclose(samples[-1],samples[-2],rtol=.006)
    print("Conditional radial kernels times r^6 and r^12", np.round(samples[-1],4))


def check_tangent():
    zero = cell(np.zeros(12),None)
    step = .001
    dirs = [(cell(step*e,None),cell(-step*e,None)) for e in np.eye(12)]
    gram = np.zeros((12,12),complex)
    for i,(p,m) in enumerate(dirs):
        for j,(r,s) in enumerate(dirs):
            gram[i,j] = (poisson_log(p,r)-poisson_log(p,s)-poisson_log(m,r)+poisson_log(m,s))/(4*step*step)
    g, flux = gram.real,-2*gram.imag
    expected_g = np.diag([5.]*6+[13/8]*3+[3/8]*3)
    off = np.diag([-2.,1.,1.,1.,1.,1.])
    expected_f = np.block([[np.zeros((6,6)),off],[-off,np.zeros((6,6))]])
    np.testing.assert_allclose(g,expected_g,atol=2e-5)
    np.testing.assert_allclose(flux,expected_f,atol=2e-5)
    strengths = eigvalsh(1j*expected_f,expected_g)[6:]
    print("Centered tangent symplectic strengths",np.round(strengths,7),
          "normalized transverse gap",2*strengths.min()/(2+strengths.min()))
    x = np.array([.15,-.25,.32,-.16,.06,.22,.53,-.62,.11,.32,-.55,.28])
    y = np.array([-.23,.05,.06,.27,.27,-.33,.32,.26,-.46,.24,.01,-.38])
    target = np.array([-.5*(x-y)@expected_g@(x-y), -.5*x@expected_f@y])
    for copies in (64,1024,16384):
        l,r = [cell(v/np.sqrt(copies),None) for v in (x,y)]
        lr = poisson_log(l,r)
        observed = copies*np.array([lr.real,(poisson_log(zero,l)+lr+poisson_log(r,zero)).imag])
        print(f"{copies} centered copies, log modulus and triangle phase {np.round(observed,7)}")
    np.testing.assert_allclose(observed,target,atol=.002)


def check_fock_embedding():
    g, h = .8+.35j, -.45+.23j
    expected = np.exp(-.5+h.conjugate()-g)
    expected_return = np.exp(np.exp(-.93j)-1)
    errors = []
    for cells in (8,64,512,4096):
        v = 1/cells
        old = -v/(1+np.sqrt(1-v))
        ratio = 1+np.exp(-v*h.conjugate()*g)*(
            old*(1+v*h.conjugate()*g)+v*(h.conjugate()-g))
        coherent_matrix_element_ratio = ratio**cells
        fast_return = (1+v*np.expm1(-.93j))**cells
        errors.append(max(abs(coherent_matrix_element_ratio-expected),
                          abs(fast_return-expected_return)))
    print("Fixed Fock coherent rotation / pin unitary errors",np.round(errors,8))
    assert errors[-1] < errors[0]/450


def check_transport_contraction():
    x, y = PAULI[:2]/2
    bracket = real_left(x@y-y@x)
    target = np.zeros((8,8))
    target[4:,:4] = bracket[4:,:4]
    errors = []
    for a in (.2,.1,.05,.025):
        scale = np.r_[np.ones(4)/np.sqrt(a),np.ones(4)*np.sqrt(a)]
        u,v = [a*real_left(unit)*scale[None,:]/scale[:,None] for unit in (x,y)]
        commutator = (u@v-v@u)/a
        errors.append(np.linalg.norm(commutator-target))
    assert np.linalg.norm(target) > .2 and errors[-1] < errors[0]/7
    print("Lorentz commutator divided by a, errors",np.round(errors,7))
    x = np.zeros(12)
    y = x.copy()
    y[6] = .8
    displacement = x.copy()
    displacement[0] = .4
    logs = [poisson_log(cell(x+t*displacement,None),cell(y+t*displacement,None)).real
            for t in (0,1)]
    assert abs(logs[1]-logs[0]) > .01
    print("Unscaled equal coframe shifts change boost-pair log fidelities",np.round(logs,6))


def sample_potential(lengths, boosts, rng, samples=160000, intensity=5.):
    rods, momenta = [], []
    for i in range(3):
        n = rng.poisson(intensity,samples)
        rods.append((lengths[i]*n+np.sqrt(n)*rng.normal(size=samples)/2)/intensity)
        n = rng.poisson(intensity,samples)
        sh, sz, szh = np.zeros((3,samples))
        for tag in range(n.max()):
            present = n > tag
            h = np.sqrt(2)*lengths[(i+1)%3]+rng.normal(size=samples)/np.sqrt(2)
            z = boosts[i]*h/2+rng.normal(size=samples)/np.sqrt(2)
            sh += present*h
            sz += present*z
            szh += present*z*h
        momenta.append(4*(n*szh-sh*sz)/intensity**2)
    return sum(rods[i]*momenta[j]*momenta[k] for i,j,k in CYCLIC)


def check_nonlinear_operator():
    rng = np.random.default_rng(73091)
    lengths, boosts = np.array([.85,1.2,1.1]), np.array([.55,-.45,.8])
    result = sample_potential(lengths,boosts,rng)
    exact = sum(lengths[i]*boosts[j]*boosts[k] for i,j,k in CYCLIC)
    stderr = result.std()/np.sqrt(len(result))
    assert abs(result.mean()-exact) < 4*stderr
    flat = sample_potential(np.ones(3),np.zeros(3),rng)
    lam = 5.
    variance = 3*(1+5/(4*lam))*(4/lam+8/lam**2)**2
    print(f"Volume-one nonlinear energy mean {result.mean():.5f} ± {stderr:.5f} "
          f"(exact {exact:.5f}), flat variance {flat.var():.5f} (exact {variance:.5f})")
    assert abs(flat.var()/variance-1) < .05


if __name__ == "__main__":
    check_overlap()
    check_energy()
    check_occupation_tail()
    check_tangent()
    check_fock_embedding()
    check_transport_contraction()
    check_nonlinear_operator()
