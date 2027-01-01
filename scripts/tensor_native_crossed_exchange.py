"""Signed ADM kinetic phases from five equal four-spin exchanges.

With A=(1,2) and B=(3,4) in their Cartesian triplet bases, a symmetric
3 by 3 tensor labels the trace singlet Omega and the traceless quintet.
The other singlet eta is available as a coherent reference. Take five
ordinary antiferromagnetic bonds, omitting 34. The Hamiltonian is
J (Jtot^2 - B^2 - 3/2)/2. Omega is its unique ground state. Relative to
the freely rotating eta the symmetric tensor gaps are -J for the trace
and +2J for shear. After dividing by 2J its quadratic form is exactly
tr(A†A)-|tr A|²/2. These gaps can also be obtained as differences of
actual spectral lines J and 3J above the ground state.

For multiple noninteracting cells prepared in the same pure state, use
the real eta section and write the six complex tensor amplitudes as
z=c q+i d p. Its Berry form differs from 2cd p.dq by a total derivative.
At t=(c/d)tau/J exact spin precession consequently gives the autonomous
Hamiltonian p.D.p+(c/d)^2 q.D.q, D=diag(-1/2,1,...,1). With d→0, c/d→0
and R c²→∞ for R independent cells, bounded canonical data are allowed
and the intensive real and imaginary quadrature errors go to zero.
The macroscopic time here is an amplified short physical-time interval.

For the two amplitudes (trace and a single shear) set T=sqrt(2)q0,
X=q1 on T>|X|. The positive Minkowski radius squared V=T²-X² and
b=sqrt(8/3)atanh(X/T) transform the limiting Hamiltonian exactly to
(8/3) p_b²/V - 4 V p_V². This is the homogeneous one-shear metric
Hamiltonian in proper lapse up to one overall coefficient. The formula
uses a specified relational rod/volume identification. No independent
count varying with V and no imposed time-dependent stiffness are used.
The script checks the exact finite-spin phases, full projectors and the
proper-volume Kasner trajectory. The original polynomial seed with
K>mu has a different ordering and gives one sign in eta coordinates.
"""

from itertools import combinations

import numpy as np
from scipy.integrate import quad
from scipy.linalg import expm
from scipy.special import i0e

from microscopic_spin_two_audit import exact_cell


def build_native_levels():
    cell, _ = exact_cell()
    eye = np.eye(16)
    interactions = []
    edges = list(combinations(range(4), 2))
    for i, j in edges:
        swap = eye.reshape([2]*8).swapaxes(i, j).reshape(16,16)
        interactions.append(swap/2-eye/4)
    omega = cell["omega"]
    single = np.array([0., 1., -1., 0.])/np.sqrt(2)
    eta = np.kron(single, single)
    tensors = np.column_stack((omega, cell["states"]))
    assert np.linalg.norm(tensors.conj().T@tensors-np.eye(6)) < 2e-14
    assert np.linalg.norm(tensors.conj().T@eta) < 2e-14
    selected = []
    for length in range(1, 7):
        for used in combinations(range(6), length):
            h = sum(interactions[i] for i in used)
            ref = eta@h@eta
            diff = h-ref*eye
            shear = np.vdot(tensors[:,1], diff@tensors[:,1]).real
            signature = shear*np.array([-.5]+[1]*5)
            if (shear > 1e-8 and np.linalg.norm(diff@eta) < 1e-13 and
                    np.linalg.norm(diff@tensors - tensors*signature) < 1e-13):
                selected.append(set(edges).difference(edges[i] for i in used))
    assert len(selected) == 2 and {(0,1)} in selected and {(2,3)} in selected
    h = sum(interactions[:-1])
    ref = eta@h@eta
    eigen = np.linalg.eigvalsh(h)
    ground_energy = np.vdot(omega, h@omega).real
    assert abs(ground_energy-eigen[0]) < 1e-13 and eigen[1]-eigen[0] > .99
    assert abs(ref-ground_energy-1) < 1e-13
    assert np.linalg.norm(h@tensors-tensors*(ref+np.array([-1]+[2]*5))) < 2e-13
    print("five equal bonds: ground-to-clock gap 1, ground-to-quintet gap 3; "
          "two equivalent omissions among all 63 nonempty graphs")
    return h, eta, tensors


def check_inverse_kinetic():
    # Direct cotangent pullback for arbitrary momenta, including off-shell data.
    radius, rapidity = 1.73, -.37
    V = radius**2
    T, X = radius*np.cosh(rapidity), radius*np.sinh(rapidity)
    dV = np.array([2*T, -2*X])
    db = np.sqrt(8/3)*np.array([-X,T])/V
    for p_volume, p_shape in ((.37,-.62),(-.21,.73),(0.,1.)):
        pT,pX = p_volume*dV+p_shape*db
        native = pX**2-pT**2
        reduced = (8/3)*p_shape**2/V - 4*V*p_volume**2
        assert abs(native-reduced) < 5e-15


def kasner_history(h, eta, tensors):
    T, X = 1.8,.25
    tau = .71
    q = np.array([T/np.sqrt(2),X,0,0,0,0])
    velocity = .4
    p = np.array([-velocity/np.sqrt(2),velocity/2,0,0,0,0])
    assert abs(p[1]**2-.5*p[0]**2) < 1e-15
    weights = np.array([1,1,-2])/np.sqrt(6)
    powers = 1/3 + np.sqrt(2/3)*weights

    def read_lengths(T,X):
        V = T*T-X*X
        b = np.sqrt(8/3)*np.arctanh(X/T)
        return V,np.log(V)/3+b*weights

    initial_volume, initial_lengths = read_lengths(T,X)
    target_volume = initial_volume+2*velocity*(T-X)*tau
    target_lengths = initial_lengths+powers*np.log(target_volume/initial_volume)
    errs = []
    for ratio in (.2,.1,.05,.025):
        d = np.sqrt(ratio)
        c = ratio*d
        z = c*q+1j*d*p
        initial = np.sqrt(1-np.vdot(z,z).real)*eta+tensors@z
        outgoing = expm(-1j*ratio*tau*h)@initial
        ref = np.vdot(eta,outgoing)
        from_spin = tensors.conj().T@outgoing*np.conj(ref)/abs(ref)
        qr = from_spin.real/c
        measured_volume, lengths = read_lengths(np.sqrt(2)*qr[0],qr[1])
        errs.append(max(abs(lengths-target_lengths)))
    assert errs[-1] < errs[0]/50 and errs[-1] < 5e-4
    print(f"proper-lapse vacuum history: volume {measured_volume:.7f} vs {target_volume:.7f}, "
          f"largest log-length error {errs[0]:.2g} -> {errs[-1]:.2g}")


def check_two_shear_embedding():
    # In light-front variables r=T-Z, z=Z, y=ru, the ambient quadratic
    # line element is -dr²-2 dr dz+dy². The lift uses z=r|u|²/2.
    r = 1.43
    u = np.array([.34,-.19])
    du = np.array([.27,.13])
    dr = r*np.linalg.norm(du)
    z = r*(u@u)/2
    dz = dr*(u@u)/2+r*(u@du)
    y, dy = r*u, dr*u+r*du
    assert abs(-dr**2-2*dr*dz+dy@dy) < 1e-14
    for t in (.03,.21,.63):
        leak = 2*(r+t*dr)*(z+t*dz)-(y+t*dy)@(y+t*dy)
        assert abs(leak+r**2*(du@du)*t**2) < 1e-14
    # At finite spin rotation time, try the analogous two-copy singlet
    # amplitude relation. The trace-shear and shear-shear amplitudes
    # precess at distinct native frequencies even for initially real data.
    T = r+z
    t = .27
    T_after = T*np.exp(1j*t)
    z_after, y_after = z*np.exp(-2j*t), y*np.exp(-2j*t)
    complex_defect = 2*(T_after-z_after)*z_after-y_after@y_after
    predicted = 2*T*z*(np.exp(-1j*t)-np.exp(-4j*t))
    assert abs(complex_defect-predicted) < 2e-14 and abs(complex_defect) > .02
    print(f"two commuting shears: null tangent left the lifted surface by {leak:.7f}; "
          f"finite-time bilinear spin constraint defect {abs(complex_defect):.7f}")


def check_spatial_seed():
    # Exact three-state-per-cell invariant sector (Omega, eta, one quintet).
    eye = np.eye(3)
    eta = np.diag([0.,1.,0.])
    n = np.diag([0.,0.,1.])
    b = np.zeros((3,3))
    b[0,2] = 1.
    bond = np.kron(n,eye)+np.kron(eye,n)-np.kron(b.T,b)-np.kron(b,b.T)
    assert np.linalg.norm(bond@np.kron(eta,eye)-np.kron(eta,eye)@bond) < 1e-14
    # In the eta clock frame the on-site energies are (-J,0,2J).
    cell = np.diag([-1.,0.,2.])
    h = sum(np.kron(np.kron(cell if i==0 else eye, cell if i==1 else eye),
                    cell if i==2 else eye) for i in range(3))
    g = .43
    h += g*(np.kron(bond,eye)+np.kron(eye,bond))
    def index(a,b,c):
        return 9*a+3*b+c
    center = index(1,2,1)
    assert abs(h[center,center]-2-2*g) < 1e-14
    assert np.linalg.norm(np.delete(h[:,center],center)) < 1e-14
    u = expm(-1j*1.23*h)
    held = abs(u[index(0,1,2),index(2,1,0)])
    open_path = abs(u[index(0,0,2),index(2,0,0)])
    assert held < 1e-14 and open_path > .05
    print(f"existing spatial seed: transfer through eta {held:.2g}, through Omega "
          f"{open_path:.7f}, single shear gap among eta cells {h[center,center]:.4f}")
    # Full Heisenberg amplitude of an unmeasured coherent singlet preparation.
    a = .72
    ref = np.sqrt([a,1-a,0.])
    product = np.kron(np.kron(ref,ref),ref)
    begin = np.kron(np.kron(b.T,eye),eye)
    end = np.kron(np.kron(eye,eye),b)
    direct = np.vdot(u@product,end@u@begin@product)
    graph = np.array([[1,-1,0],[-1,2,-1],[0,-1,1]])
    # Endpoints and the one intermediate site must all be active to transmit.
    sector = a**3*expm(-1j*1.23*(3*np.eye(3)+g*graph))[2,0]
    assert abs(sector-direct) < 2e-14


def check_clock_mixture_threshold():
    # Enumerate every active subset of a grounded eight-site interval. Keep
    # the full original bond diagonal even when a neighbor is closed.
    n,g,delta,a = 8,.62,.015,.73
    adjacency = np.eye(n,k=1)+np.eye(n,k=-1)
    clean = (2*g+delta)*np.eye(n)-g*adjacency
    averaged = np.zeros((n,n))
    for mask in range(1,1<<n):
        sites = [i for i in range(n) if mask & (1<<i)]
        ix = np.ix_(sites,sites)
        weight = a**len(sites)*(1-a)**(n-len(sites))
        averaged[ix] += weight*np.linalg.inv(clean[ix])
    i,j = np.indices(clean.shape)
    bound = a**(abs(i-j)+1)*np.linalg.inv(clean)
    assert np.min(averaged) >= 0 and np.max(averaged-bound) < 1e-13
    ratio = averaged[0,-1]/np.linalg.inv(clean)[0,-1]
    assert abs(ratio-a**n) < 2e-14
    print(f"coherent singlet background: exact eight-site endpoint susceptibility "
          f"fraction {ratio:.7f}, path bound {a**n:.7f}")


def check_shape_sectionals():
    # Extract the sectional curvature of the ADM shape metric from geodesic
    # distances on SPD(3) at unit determinant. The commuting and noncommuting
    # planes have equal Ricci sectionals, so this difference also detects Weyl.
    c = 3/32
    x = np.diag([1.,-1.,0.])/np.sqrt(2)
    y_diag = np.diag([1.,1.,-2.])/np.sqrt(6)
    y_mix = np.array([[0.,1.,0.],[1.,0.,0.],[0.,0.,0.]])/np.sqrt(2)
    curves = []
    for y in (y_diag,y_mix):
        eps = .042
        half = expm(-eps*x/2)
        logs = np.log(np.linalg.eigvalsh(half@expm(eps*y)@half))
        dist2 = c*np.dot(logs,logs)
        section = -3*(dist2-2*c*eps**2)/(c**2*eps**4)
        expected = -np.linalg.norm(x@y-y@x)**2/(4*c)
        assert abs(section-expected) < .002
        curves.append(section)
    print(f"SPD(3) geodesic-distance sectionals: commuting {curves[0]:.5f}, "
          f"noncommuting {curves[1]:.5f} (exact -16/3)")


def check_critical_clock_density():
    # The jump chain has unit exponential holding rate in the integral
    # for its return Green function. gamma is its escape probability.
    gamma = 1/quad(lambda t: i0e(t/3)**3,0,np.inf,epsabs=1e-12)[0]
    g, time, base, contrast, k = .8,.45,.72,.31,1.7
    rate = 6*g*gamma
    modes = np.arange(-12,13)
    continuum = np.diag(-g*(k*modes)**2-rate*base)
    continuum -= rate*contrast*(np.eye(len(modes),k=1)+np.eye(len(modes),k=-1))/2
    target = (expm(time*continuum)@np.eye(len(modes))[:,len(modes)//2]).sum()
    rng = np.random.default_rng(581307)
    steps = np.vstack((np.eye(3,dtype=int),-np.eye(3,dtype=int)))
    errors = []
    for h in (.18,.065,.023):
        weighted = []
        for _ in range(540):
            count = rng.poisson(6*g*time/h**2)
            walk = np.vstack((np.zeros(3,dtype=int),
                              np.cumsum(steps[rng.integers(0,6,count)],axis=0)))
            stride = 2*count+3
            key = walk[:,0]+stride*(walk[:,1]+stride*walk[:,2])
            first = np.unique(key,return_index=True)[1]
            density = base+contrast*np.cos(k*h*walk[first,0])
            weighted.append(np.exp(np.log1p(-h**2*density).sum()))
        mean = np.mean(weighted)
        err = np.std(weighted,ddof=1)/np.sqrt(len(weighted))
        errors.append(abs(mean-target))
    assert errors[-1] < .015+3*err and errors[-1] < .4*errors[0]+3*err
    print(f"critical clock dilution: native survival {mean:.6f} (sampling SE {err:.5f}), "
          f"continuum potential {target:.6f}, first-to-last errors {errors[0]:.3g} "
          f"-> {errors[-1]:.3g}, escape probability {gamma:.6f}")


if __name__ == "__main__":
    graph, reference, tensor_basis = build_native_levels()
    check_inverse_kinetic()
    kasner_history(graph, reference, tensor_basis)
    check_two_shear_embedding()
    check_spatial_seed()
    check_clock_mixture_threshold()
    check_shape_sectionals()
    check_critical_clock_density()
