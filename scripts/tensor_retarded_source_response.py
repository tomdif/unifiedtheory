"""Driven spin constraints, conserved-source exchange, and the energy-only control."""
from itertools import product

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import spsolve
import sympy as sy

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import finite_operators, symbol_functions
from tensor_staggered_spin_curl import COMPONENTS


def symbol_data(evaluate, k, spacing):
    d = 2*np.sin(k/2)/spacing
    rows = evaluate(k)[2].copy()
    rows[:3] /= spacing
    rows[3] /= spacing**2
    phase = np.array([np.exp(0.5j*(k[i]+k[j])) for i,j in COMPONENTS])
    return d, rows, phase


def stress(d, frequency, rng):
    size = np.linalg.norm(d)
    axis = d/size
    plane = np.eye(3)-np.outer(axis,axis)
    ratio = frequency/size
    rho = rng.normal()
    transverse = plane @ rng.normal(size=3)
    raw = rng.normal(size=(3,3))
    spatial = plane @ ((raw+raw.T)/2) @ plane
    spatial += ratio*(np.outer(axis, transverse)+np.outer(transverse,axis))
    spatial += ratio**2*rho*np.outer(axis,axis)
    current = transverse+ratio*rho*axis
    return np.block([[np.array([[rho]]), current[None,:]], [current[:,None], spatial]])


def source_vectors(d, phase, tensor):
    size = np.linalg.norm(d)
    axis = d/size
    longitudinal = np.outer(axis,axis)
    rho, current, spatial = tensor[0,0], tensor[0,1:], tensor[1:,1:]
    q = rho*(np.eye(3)-longitudinal)/(4*size**2)
    p = 1j*(np.outer(axis,current)+np.outer(current,axis)
            -(axis@current)*longitudinal)/size
    force = spatial+np.eye(3)*(5*rho/8+np.trace(spatial)/2)
    def pack(matrix):
        return phase*np.array([matrix[i,j]*(1 if i==j else np.sqrt(2))
                               for i,j in COMPONENTS])
    return tuple(pack(matrix) for matrix in (q,p,force))


def covariant(d, frequency, left, right):
    metric = np.diag([-1., 1., 1., 1.])
    return (np.sum((metric@left@metric)*right)
            -np.trace(metric@left)*np.trace(metric@right)/2)/(d@d-frequency**2)


def forces(normal, source):
    q,p,force = source
    return np.r_[normal@q+force, normal@p]


def contact(normal, left, right):
    return sum(np.vdot(a,normal@b) for a,b in zip(left[:2],right[:2]))


def response(d, rows, stiffness, frequency, left, right):
    normal = stiffness*(rows.conj().T@rows)
    unit = np.eye(len(normal))
    inverse = np.block([[(d@d)*unit+normal, -1j*frequency*unit],
                        [1j*frequency*unit, unit+normal]])
    return (np.vdot(forces(normal,left),np.linalg.solve(inverse,forces(normal,right)))
            -contact(normal,left,right))


def coefficient_checks():
    a,u,v,h,g,w = sy.symbols('a u v h g w')
    # a is the trace displacement; h and g subtract squared position
    # and momentum traces. The three equations test independent stress data.
    equations = [a*(1+2*v)-1, 1-g-2*a*v-sy.Rational(1,2),
                 a**2*(sy.Rational(1,2)-h)-2*a*u+sy.Rational(1,2)]
    native = sy.solve([e.subs({g:0,h:0}) for e in equations], [a,u,v], dict=True)
    assert native == [{a:sy.Rational(1,2), u:sy.Rational(5,8), v:sy.Rational(1,2)}]
    family = {v:(1-a)/(2*a),u:(a*a*(sy.Rational(1,2)-h)+sy.Rational(1,2))/(2*a)}
    assert all(sy.cancel(e.subs(family).subs(a,g+sy.Rational(1,2)))==0 for e in equations)
    scalar = (1+w)**4/(16*(1-w))+(1-w)**4/(16*(1+w))
    assert sy.cancel(2/(1-w*w)-scalar-(15+5*w*w)/8) == 0


def tensor_wave_checks():
    # Rational half-angle chart. Each TT plane wave is a product e_i e_j.
    # The three transverse columns individually satisfy Maxwell's equations.
    z = sy.symbols('z', real=True)
    x = (1-z**2)/(1+z**2)
    sine = 2*z/(1+z**2)
    y = sy.Matrix([0,1,0])
    normals = [sy.Matrix([0,0,1]),sy.Matrix([0,0,-1]),
               sy.Matrix([sine,0,x]),sy.Matrix([-sine,0,-x])]
    tangent = [sy.Matrix([1,0,0])]*2+[sy.Matrix([x,0,-sine])]*2
    def clean(matrix):
        return matrix.applyfunc(sy.factor)
    def field(i,helicity):
        sign = 1 if i<2 else -1
        side = (-1)**i
        e = (tangent[i]+sy.I*sign*side*helicity*y)/sy.sqrt(2)
        tensor = e*e.T
        return sy.I*sign*tensor,helicity*tensor
    def build(a,b):
        e,mag = a
        f,h = b
        flux = sum((e[:,i].cross(h[:,i])+f[:,i].cross(mag[:,i])
                    for i in range(3)),sy.zeros(3,1))
        rho = sy.factor((e*f.T+mag*h.T).trace())
        space = rho*sy.eye(3)-(e*f.T+f*e.T+mag*h.T+h*mag.T)
        return clean(sy.Matrix.vstack(sy.Matrix([[rho]]).row_join(flux.T),
                                      flux.row_join(space)))
    metric = sy.diag(-1,1,1,1)
    for flips in ((1,1),(1,-1),(-1,-1)):
        fields = [field(i,h) for i,h in enumerate((1,1,*flips))]
        assert build(fields[0],fields[1]) == sy.zeros(4)
        channels = []
        for j,k in ((2,3),(3,2)):
            left,right = build(fields[0],fields[j]),build(fields[1],fields[k])
            transfer = normals[0]-normals[j]
            assert clean(left*sy.Matrix([0,*transfer])) == sy.zeros(4,1)
            numerator = (metric*left*metric*right).trace()
            channels.append(sy.factor(numerator/transfer.dot(transfer)))
        if flips == (1,1):
            normalized = sy.factor(sum(channels) / sy.limit((1-x)*channels[0],z,0))
            expected = (1+x)**2/(4*(1-x)) + (1-x)**2/(4*(1+x))
            assert sy.factor(normalized-expected) == 0
            assert sy.factor(2/(1-x**2)-normalized) == sy.Rational(3,2)
        else:
            assert channels == [0,0]
    print("Two TT waves, conserved column stress: flip zero and normalized Einstein deficit 3/2 at every COM angle")


def complex_pole_check():
    metric = sy.diag(-1,1,1,1)
    def dot(left,right):
        return (left.T*metric*right)[0]
    def four(time,three):
        return sy.Matrix([time,*three])
    z = sy.Matrix([0,0,1])
    null = sy.Matrix([1,sy.I,0])
    upper = null/sy.sqrt(2)
    lower = upper.conjugate()
    generator = null*z.T-z*null.T
    rotation = sy.eye(3)+generator+generator**2/2
    assert rotation.T*rotation == sy.eye(3)
    p = [four(1,w) for w in (z,-z,rotation*z,-rotation*z)]
    e = [four(0,w) for w in (upper,lower,rotation*lower,rotation*upper)]
    assert all(dot(k,k)==0 and dot(k,v)==0 and dot(v,v)==0 for k,v in zip(p,e))
    assert p[0]+p[1] == p[2]+p[3]
    assert dot(p[0]-p[2],p[0]-p[2])==0 and p[0]!=p[2]
    def faraday(k,v):
        return k*v.T-v*k.T
    def photon_pair(f,h):
        return -f*metric*h-h*metric*f+metric*(f*metric*h*metric).trace()/2
    def numerator(polar):
        fields = [faraday(k,v) for k,v in zip(p,polar)]
        first,second = photon_pair(fields[0],fields[2]),photon_pair(fields[1],fields[3])
        photon = (metric*first*metric*second).trace()
        return sy.simplify(photon*dot(polar[0],polar[2])*dot(polar[1],polar[3]))
    original = numerator(e)
    assert original != 0
    velocity = sy.symbols('v', real=True)
    observer = sy.Matrix([1,velocity,0,0])
    shifted = [v-k*dot(observer,v)/dot(observer,k) for k,v in zip(p,e)]
    assert all((faraday(k,v)-faraday(k,w)).applyfunc(sy.cancel)==sy.zeros(4)
               for k,v,w in zip(p,e,shifted))
    ratio = sy.factor(numerator(shifted)/original)
    assert sy.cancel(ratio-(1-velocity)/(1+velocity)) == 0
    print("Same complex transfer pole, temporal-frame velocity 3/5: residue ratio",
          ratio.subs(velocity,sy.Rational(3,5)))


def identical_wave_vertex():
    metric = sy.diag(-1,1,1,1)
    def dot(a,b):
        return (a.T*metric*b)[0]
    def momentum(a,b):
        bispinor = sy.Matrix(a)*sy.Matrix(b).T
        aa,ab,ba,bb = tuple(bispinor)
        return sy.Matrix([aa+bb,ab+ba,sy.I*(ab-ba),aa-bb])/2
    def test(p,e):
        assert sum(p,sy.zeros(4,1)) == sy.zeros(4,1)
        for i in range(3):
            assert dot(p[i],p[i]) == dot(p[i],e[i]) == dot(e[i],e[i]) == 0
        fields = [k*v.T-v*k.T for k,v in zip(p,e)]
        actual = 0
        ym = 0
        for i in range(3):
            j,k = (i+1)%3,(i+2)%3
            stress = -fields[j]*metric*fields[k]-fields[k]*metric*fields[j]
            actual += dot(e[j],e[k])*(e[i].T*metric*stress*metric*e[i])[0]
            ym += dot(e[i],p[j])*dot(e[j],e[k])
        assert sy.simplify(actual+2*ym**2) == 0
        return sy.simplify(actual)
    spinors = [(1,1),(2,-1),(-3,0)]
    common = (2,1)
    for branch in (0,1):
        pairs = [(s,common) if branch else (common,s) for s in spinors]
        p = [momentum(l,r) for l,r in pairs]
        nonzero = 0
        for helicities in product((-1,1),repeat=3):
            e = [momentum((1,-3),r) if h==1 else momentum(l,(1,4))
                 for (l,r),h in zip(pairs,helicities)]
            unshifted = test(p,e)
            # Testing a temporal gauge also checks the actual E/B vertex.
            temporal = [v-k*v[0]/k[0] for k,v in zip(p,e)]
            assert test(p,temporal) == unshifted
            q = [v[1:,:]*v[1:,:].T for v in temporal]
            electric = [sy.I*k[0]*h for k,h in zip(p,q)]
            magnetic = [sy.I*k[1:,:].cross(v[1:,:])*v[1:,:].T for k,v in zip(p,temporal)]
            local = 0
            for i in range(3):
                j,k = (i+1)%3,(i+2)%3
                local += sum((q[i]*(f[j]*f[k].T+f[k]*f[j].T)).trace()
                             for f in (electric,magnetic))
            # The derivative factors i reverse both field-strength signs.
            assert sy.simplify(local-unshifted) == 0
            nonzero += int(unshifted != 0)
        assert nonzero == 3
    print("Identical tensor vertex from electric and curl energies: both three-point branches, all helicities and Ward shifts")


def lattice_checks(evaluate):
    rng = np.random.default_rng(9262)
    errors = np.zeros(3)
    for k in ([0.6,1.1,-0.8], [1.2,-0.9,0.8], [-1.1,0.7,1.4]):
        d,rows,phase = symbol_data(evaluate,np.array(k),1.)
        for ratio in (0., .37, -.65, 1.32):
            frequency = ratio*np.linalg.norm(d)
            left,right = (stress(d,frequency,rng) for _ in range(2))
            a,b = (source_vectors(d,phase,tensor) for tensor in (left,right))
            np.testing.assert_allclose(rows[:3]@a[0],0,atol=1e-13)
            np.testing.assert_allclose(rows[3]@a[0],-left[0,0]/2,atol=1e-13)
            np.testing.assert_allclose(rows[3]@a[1],0,atol=1e-13)
            target = covariant(d,frequency,left,right)
            for i,stiffness in enumerate((100.,1000.,10000.)):
                measured = response(d,rows,stiffness,frequency,a,b)
                errors[i] = max(errors[i],abs(measured-target)/(1+abs(target)))
    assert errors[-1] < 0.0004
    assert max(errors[1:]/errors[:-1]) < .11
    print("Worst normalized driven-stencil errors at b=100,1000,10000:", errors)


def block_check(evaluate):
    # With spacing two the antiperiodic one-block transfer has |d|=1.
    d,rows,phase = symbol_data(evaluate,np.array([np.pi,0.,0.]),2.)
    rows = np.real_if_close(rows)
    rng = np.random.default_rng(624)
    maximum = 0.
    for capacity in (1,2,3):
        states,ann = finite_operators(6,6,capacity,capacity)
        total = np.sum(states,axis=1)
        vacuum = np.asarray(total==0,dtype=complex)
        ident = sparse.eye(len(total),format='csr')
        q = [(op+op.T)/np.sqrt(2) for op in ann]
        p = [(op-op.T)/(1j*np.sqrt(2)) for op in ann]
        for stiffness,frequency in product((2.,12.),(.3,1.35)):
            normal = stiffness*rows.T@rows
            hamiltonian = sparse.diags(total,format='csr')+sum(
                normal[i,j]*(ann[i].T@ann[j]) for i,j in zip(*np.nonzero(normal)))
            def insert(source):
                coeff = forces(normal,source)
                return sum(weight*(op@vacuum) for weight,op in zip(coeff,q+p))
            a,b = (source_vectors(d,phase,stress(d,frequency,rng)) for _ in range(2))
            def reverse(source):
                return tuple(s.conj() for s in source)
            plus = np.vdot(insert(a),spsolve(hamiltonian-frequency*ident,insert(b)))
            minus = np.vdot(insert(reverse(b)),
                            spsolve(hamiltonian+frequency*ident,insert(reverse(a))))
            measured = plus+minus-contact(normal,a,b)
            expected = response(d,rows,stiffness,frequency,a,b)
            maximum = max(maximum,abs(measured-expected))
    assert maximum < 1e-11
    print(f"Finite-spin retarded resolvents, R=1,2,3, worst error {maximum:.3g}")


def local_cubic_check():
    # This vacuum-to-three derivative visits at most three occupations,
    # so the reduced matrix calculation is exact at each physical cap.
    for capacity in (3,6,48):
        states,ann = finite_operators(6,6,capacity,3)
        vacuum = np.asarray([sum(s)==0 for s in states],dtype=complex)
        end = states.index((0,0,0,1,1,1))
        q,p = {},{}
        for (i,j),op in zip(COMPONENTS,ann):
            norm = np.sqrt(2) if i==j else 2
            q[i,j] = q[j,i] = (op+op.T)/norm
            p[i,j] = p[j,i] = (op-op.T)/(1j*norm)
        transition = sum((p[i,a] @ (q[i,j] @ (p[j,a] @ vacuum)))[end]
                         for i,j,a in product(range(3),repeat=3))
        factor = np.sqrt((1-1/capacity)*(1-2/capacity))
        np.testing.assert_allclose(transition,-.75*factor,atol=1e-14)
        print(f"R={capacity}: local vacuum-to-three kinetic vertex {transition.real:.9f}")


if __name__ == '__main__':
    evaluate = symbol_functions(stencil_symbols()[0])
    coefficient_checks()
    tensor_wave_checks()
    complex_pole_check()
    identical_wave_vertex()
    lattice_checks(evaluate)
    block_check(evaluate)
    local_cubic_check()
