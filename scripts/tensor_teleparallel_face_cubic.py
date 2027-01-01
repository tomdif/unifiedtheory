"""Cofactor face kinetics and the positive torsion action, to exact cubic order."""
from itertools import permutations

import numpy as np
import sympy as sp
import scipy.sparse as sparse

from tensor_spin_self_source_helicity import dot, fixed_background, vertex


def cross_matrix(k):
    return sp.Matrix([[0,-k[2],k[1]],[k[2],0,-k[0]],[-k[1],k[0],0]])


def inner(a,b):
    return sp.trace(a.T*b)


def cofactor(e):
    # Polynomial even where e is singular. Tensor rows are spatial indices.
    return e.cofactor_matrix()


def raw_self_cubic(legs, pols, spacing=0):
    eye = sp.eye(3)
    hs = [e*e.T for e in pols]
    ws,ks = zip(*legs)
    def gradient(k,direction):
        if not spacing:
            return sp.I*k
        return sp.Matrix([complex(np.expm1(direction*1j*spacing*complex(z))/
                                  (direction*spacing)) for z in k])
    pairs = [(i,j) for i in range(3) for j in range(i+1,3)]
    # Direct finite extraction of cofactor derivatives from its homogeneous
    # quadratic polynomial. All components here follow directly from B=*e.
    bs = [(cofactor(eye+h)-cofactor(eye-h))/2 for h in hs]
    bb = {(i,j):cofactor(hs[i]+hs[j])-cofactor(hs[i])-cofactor(hs[j])
          for i,j in pairs}
    metric = [h+h.T-sp.trace(h)*eye for h in hs]
    de = [cross_matrix(gradient(k,+1))*h for k,h in zip(ks,hs)]
    div = [gradient(k,-1).T*b for k,b in zip(ks,bs)]
    time = [-sp.I*w*b for w,b in zip(ws,bs)]
    torsion = time_metric = 0
    for i,j,k in permutations(range(3)):
        torsion += inner(de[j],metric[i]*de[k])/2
        time_metric -= inner(time[j],metric[i]*time[k])/2
        torsion -= sp.trace(hs[i])*inner(div[j],div[k])/2
    time_cofactor = div_cofactor = 0
    for i,j in pairs:
        k = 3-i-j
        time_cofactor -= inner(time[k],-sp.I*(ws[i]+ws[j])*bb[i,j])
        div_cofactor += inner(div[k],gradient(ks[i]+ks[j],-1).T*bb[i,j])
    return [sp.expand(v) for v in (torsion,div_cofactor,time_metric,time_cofactor)]


def native_spin_transition():
    # Work on two adjacent sites in the xx-polarization three-creation
    # matrix element. Other native flavors cannot appear among its three
    # creators. At either site B_R|n>=sqrt(n(1−(n−1)/R)) |n−1>.
    for capacity in [2,4,8,16]:
        n = np.arange(1,capacity+1)
        lowering = sparse.diags(np.sqrt(n*(1-(n-1)/capacity)),1)
        q = (lowering+lowering.T)/np.sqrt(2)
        p = (lowering-lowering.T)/(1j*np.sqrt(2))
        identity = sparse.eye(capacity+1)
        coords = [sparse.kron(q,identity).tocsr(),sparse.kron(identity,q).tocsr()]
        momenta = [sparse.kron(p,identity).tocsr(),sparse.kron(identity,p).tocsr()]
        ports = []
        for j,x in enumerate(coords):
            y = coords[1-j]
            diff, diff2 = y-x, y@y-x@x
            ports.append((momenta[j],-.75*x@momenta[j]))
            ports.append((.5*diff,.375*diff2-.125*x@diff))
            ports.append((.5*diff,.125*diff2+.375*x@diff))
        derivative = sum((d.getH()@v+v.getH()@d)/2 for v,d in ports)
        row = 2*(capacity+1)+1
        element = derivative[row,0]
        assert np.isclose(element,-5*np.sqrt(1-1/capacity)/16,atol=1e-13)
        gain = .2
        positive = sum((v+gain*d).getH()@(v+gain*d)/2 for v,d in ports)
        lower = np.linalg.eigvalsh(positive.toarray())[0]
        assert lower > -1e-10
        print(f"R={capacity:2}, finite-spin three-creation transition {element.real:+.9f}, "
              f"lowest compressed energy {lower:.6g}")


def independent_probe_time(legs, pols, marked, degree):
    # Hold orthonormal h fixed. The coordinate one-form probe e*h has variation
    # +H h/2; the dual-coordinate face flux (det e)e^{-1}h has -H h/2.
    # Use the exact derivative of each flux amplitude and its metric norm,
    # before time integration by parts or imposing the Weyl dispersion.
    ws,ks = zip(*legs)
    hs = [e*e.T for e in pols]
    sign = 1 if degree == 1 else -1
    i = marked
    j,k = [q for q in range(3) if q != i]
    time = [-sp.I*w*h for w,h in zip(ws,hs)]
    response = sign*inner(time[j],hs[i]*time[k])
    for a,b in [(j,k),(k,j)]:
        response -= inner(time[a],-sp.I*(ws[i]+ws[b])*sign*hs[i]*hs[b]/2)
    tidal = fixed_background(ks,pols,i)[-1]
    assert sp.expand(response-sign*tidal/4) == 0
    return response


def cases():
    ws = [sp.Integer(x) for x in (1,1,-2)]
    tx = [sp.Integer(x) for x in (0,1,-1)]
    k = [sp.Matrix([t, sp.I*t,w]) for t,w in zip(tx,ws)]
    es = [sp.Matrix([1-r*r,-sp.I*(1+r*r),-2*r])
          for r in [t/w for t,w in zip(tx,ws)]]
    plus = sp.Matrix([1,sp.I,0])
    legs = list(zip(ws,k))
    for mask in range(8):
        yield legs,[plus if mask & (1<<i) else es[i] for i in range(3)]
    n,em = k[2]/ws[2], es[2]
    right_legs = [(-ws[2],-k[2]),(-1,-n-em),(-1,-n+em)]
    for mask in range(8):
        varied = [plus,plus-2*n-em,plus+2*n-em]
        yield right_legs,[varied[i] if mask & (1<<i) else em for i in range(3)]


if __name__ == "__main__":
    all_cases = list(cases())
    for legs,pols in all_cases:
        a,scalar,einstein = vertex(legs,pols)
        pieces = raw_self_cubic(legs,pols)
        assert sp.simplify(sum(pieces)+2*einstein) == 0
        for i in range(3):
            for degree in [1,2]:
                independent_probe_time(legs,pols,i,degree)
    print("Exact standalone cofactor cubic: 16 helicity/pole tests, all equal −2A².")
    print("96 independent degree-one versus degree-two electric marked vertices pass.")
    legs,pols = all_cases[4]
    continuum = sum(raw_self_cubic(legs,pols))
    vals = [complex(sum(raw_self_cubic(legs,pols,a))) for a in (.1,.05,.025,.0125)]
    errors = [abs(v-complex(continuum)) for v in vals]
    assert all(errors[i+1] < .55*errors[i] for i in range(3))
    print(f"Nearest-link flat-connection energy, target {continuum}, "
          f"errors {[float(f'{err:.5g}') for err in errors]}")

    native_spin_transition()
