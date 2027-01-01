"""Local vacuum response to Lorentz frame pulses and its four-wave test."""
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache

import numpy as np
import sympy as sy
from flint import fmpq
from scipy.linalg import expm

from tensor_flux_four_wave import legs

ETA = np.diag([-1, 1, 1, 1])
PAIRS = list(combinations_with_replacement(range(4), 2))


def frame_generators():
    for i,j in combinations(range(4), 2):
        a = np.zeros((4,4), dtype=int)
        a[i,j], a[j,i] = 1, -ETA[i,i]*ETA[j,j]
        yield a


def exact_frame_identity():
    ric = sy.zeros(4)
    for (i,j), x in zip(PAIRS, sy.symbols('r:10')):
        ric[i,j] = ric[j,i] = x
    eta = sy.Matrix(ETA)
    tracefree = ric-eta*(eta*ric).trace()/4
    readings = []
    for gen in frame_generators():
        a = sy.Matrix(gen)
        readings.extend(a.T*ric+ric*a)
    assert sy.expand(sum(x*x for x in readings)-8*sum(x*x for x in tracefree)) == 0
    print("Exact six-pulse identity: total squared amplitude = 8 times tracefree Ricci norm squared")


def minimal_frame_pair():
    # All transformations, tensor entries, and ranks are exact rationals.
    boost_x = sy.eye(4)
    boost_x[:2,:2] = sy.Matrix([[5,4],[4,5]])/3
    quarter = sy.eye(4)
    quarter[2:4,2:4] = sy.Matrix([[0,-1],[1,0]])
    boost_y = sy.eye(4)
    boost_y[0,0]=boost_y[2,2]=sy.Rational(5,3)
    boost_y[0,2]=boost_y[2,0]=sy.Rational(4,3)
    matrices = [boost_x*quarter,boost_y]
    responses = []
    for rot in matrices:
        assert rot.T*sy.Matrix(ETA)*rot==sy.Matrix(ETA) and rot.det()==1
        columns = []
        for a,b in PAIRS:
            basis = sy.zeros(4)
            basis[a,b]=basis[b,a]=1
            value = rot.T*basis*rot-basis
            columns.append([value[i,j] for i,j in PAIRS])
        responses.append(sy.Matrix(columns).T)
    together = responses[0].col_join(responses[1])
    assert responses[0].rank()==8 and together.rank()==9
    kernel, = together.nullspace()
    assert list(kernel)==[ETA[a,b] for a,b in PAIRS]
    print("Mixed frame pulse rank 8, two-pulse rank 9, exact kernel is the metric")


@lru_cache(None)
def stencil():
    # We record only independent lower-index components. Each output row has
    # its own normalized analyzer. All spatial and time offsets are integers.
    origin = (0,)*4
    entries = [dict() for _ in PAIRS]
    def difference(row, c, d, mu, nu, factor):
        if c==d:
            shifts = [(0,-2.), (-1,1.), (1,1.)]
            offsets = [(tuple(v if i==c else 0 for i in range(4)), w) for v,w in shifts]
        else:
            offsets = [(tuple(x*int(i==c)+y*int(i==d) for i in range(4)), x*y/4)
                       for x,y in product((-1,1), repeat=2)]
        for offset, weight in offsets:
            key = (offset,tuple(sorted((mu,nu))))
            row[key] = row.get(key,0.) + factor*weight
    for row,(a,b) in zip(entries, PAIRS):
        for c in range(4):
            weight = ETA[c,c]/2
            difference(row,a,c,b,c,weight)
            difference(row,b,c,a,c,weight)
            difference(row,c,c,a,b,-weight)
            difference(row,a,b,c,c,-weight)
    keys = sorted({key for row in entries for key,value in row.items() if value})
    assert any(key[0]==origin for key in keys)
    matrix = np.array([[row.get(k,0.) for k in keys] for row in entries])
    return keys,matrix


def detector_spectrum():
    keys, rows = stencil()
    positions = np.array(sorted({key[0] for key in keys}), float)
    indices = {tuple(x):i for i,x in enumerate(positions)}
    selector = tuple(np.array(c) for c in zip(*[(indices[offset],a,b) for offset,(a,b) in keys]))
    multiplicity = np.array([1 if i==j else 2 for i,j in PAIRS])
    norms = np.linalg.norm(rows,axis=1)
    normalized = rows/norms[:,None]
    null = np.array([1.,0.,0.,-1.])
    def metric(points, source):
        t,x,y,z = points.T
        shape = np.cos(t-z)*(x*x-y*y) + source*(x*x+y*y)
        return ETA + shape[:,None,None]*np.outer(null,null)
    def read(a, source):
        total = 0.
        for gen in frame_generators():
            # Pull back the measured metric at the rotated sample events.
            epsilon = .0001
            def pull(sign):
                rot = expm(sign*epsilon*gen)
                return rot.T @ metric((a*positions)@rot.T, source) @ rot
            record = ((pull(1)-pull(-1))/(2*epsilon))[selector]
            parallel = normalized@record
            length2 = record@record
            perp = np.sqrt(np.maximum(length2-parallel**2,0.))
            # Exact lowest eigenvalue of each single-excitation pin. Use the
            # factored characteristic equation to avoid loss near a dark state.
            energy = parallel**2/2
            for _ in range(12):
                energy = parallel**2/2/(1+perp**2/(1-energy)
                                           +parallel**2/(2*(2-energy)))
            matrices = np.zeros((len(rows),3,3))
            matrices[:,0,0], matrices[:,1,1], matrices[:,2,2] = length2,1.,2.
            matrices[:,0,1] = matrices[:,1,0] = -perp
            matrices[:,0,2] = matrices[:,2,0] = -parallel
            np.testing.assert_allclose(energy,np.linalg.eigvalsh(matrices)[:,0],atol=4e-15)
            total += (2*norms**2*multiplicity)@energy
        return total/a**4
    sizes = (.12,.06,.03,.015)
    selected = np.array([read(a,0.) for a in sizes])
    q = .3
    deformed = np.array([read(a,q) for a in sizes])
    assert selected[-1] < 2e-5 and np.max(selected[1:]/selected[:-1]) < .09
    assert abs(deformed[-1]-128*q*q) < .005
    print("Plane-wave vacuum readings at four spacings", selected)
    print("Sourced readings at the same spacings", deformed, "target",128*q*q)


def spectral_rows(record, rows, spacing, bias=.7):
    """Extract signed responses from biased absolute ground energies."""
    norms = np.linalg.norm(rows, axis=1)
    parallel = (rows@record)/norms
    perp2 = np.maximum(record@record-parallel**2,0.)
    def levels(sign):
        shifted2 = (parallel+sign*bias*spacing**2/norms)**2
        energy = shifted2/2
        for _ in range(10):
            energy = shifted2/2/(1+perp2/(1-energy)+shifted2/(2*(2-energy)))
        return 2*norms**2*energy/spacing**4
    return (levels(1)-levels(-1))/(4*bias)


@lru_cache(None)
def finite_frame_analyzers():
    # Finite Cayley rotations and boosts avoid a small difference of pulse angles.
    rotations = [np.linalg.solve(np.eye(4)-.35*a,np.eye(4)+.35*a) for a in frame_generators()]
    columns = []
    for i,j in PAIRS:
        basis = np.zeros((4,4))
        basis[i,j] = basis[j,i] = 1.
        col = []
        for rot in rotations:
            response = rot.T@basis@rot-basis
            col.extend(response[a,b] for a,b in PAIRS)
        columns.append(col+[np.sum(ETA*basis)])
    matrix = np.array(columns).T
    assert np.linalg.matrix_rank(matrix[:-1])==9 and np.linalg.matrix_rank(matrix)==10
    return rotations, np.linalg.pinv(matrix)


def metric_readout(g, dg, dd, spacing):
    """Recover the local frame readings and reference-coordinate gauge correction."""
    keys, rows = stencil()
    sites = np.array(sorted({o for o,_ in keys}), float)*spacing
    index = {tuple(x):i for i,x in enumerate(sorted({o for o,_ in keys}))}
    select = tuple(np.array(c) for c in zip(*[(index[o],a,b) for o,(a,b) in keys]))
    def trial(z):
        return g+np.einsum('...a,aij->...ij',z,dg)+.5*np.einsum('...a,...b,abij->...ij',z,z,dd)
    def connection(z):
        grad = dg+np.tensordot(z,dd,axes=1)
        lower = (grad.transpose(1,0,2)+grad.transpose(1,2,0)-grad)/2
        inv = np.linalg.inv(trial(z))
        return np.tensordot(inv,lower,axes=1), lower.reshape(4,16)@inv.ravel()
    zero = np.zeros(4)
    gamma, coord = connection(zero)
    frame = np.zeros((4,4))
    shift = np.linalg.solve(g[1:,1:],g[1:,0])
    frame[:,0] = np.r_[1.,-shift]/np.sqrt(-g[0,0]+shift@g[1:,0])
    frame[1:,1:] = np.linalg.inv(np.linalg.cholesky(g[1:,1:]).T)
    np.testing.assert_allclose(frame.T@g@frame,ETA,atol=2e-12)
    chart = -np.einsum('ijk,ja,kb->iab',gamma,frame,frame)
    def read_metric(y):
        x = y@frame.T+.5*np.einsum('iab,sa,sb->si',chart,y,y)
        jac = frame+np.einsum('iab,sb->sia',chart,y)
        return jac.transpose(0,2,1)@trial(x)@jac
    reference = read_metric(sites)-ETA
    rotations, decoder = finite_frame_analyzers()
    numbers = []
    for rot in rotations:
        record = (rot.T@(read_metric(sites@rot.T)-ETA)@rot-reference)[select]
        numbers.extend(spectral_rows(record, rows, spacing))
    trace_row = sum(ETA[a,a]*rows[PAIRS.index((a,a))] for a in range(4))
    trace, = spectral_rows(reference[select], trace_row[None,:],spacing)
    recovered = decoder@np.r_[numbers,trace]
    curvature_reading = np.zeros((4,4))
    for (a,b),val in zip(PAIRS,recovered):
        curvature_reading[a,b]=curvature_reading[b,a]=val
    inverse_frame = np.linalg.inv(frame)
    curvature_reading = inverse_frame.T@curvature_reading@inverse_frame
    # Reference-coordinate acceleration fixes the otherwise undetermined clock labels.
    delta = 1e-5
    dc = np.stack([(connection(delta*axis)[1]-connection(-delta*axis)[1])/(2*delta)
                   for axis in np.eye(4)])
    gauge = (dc+dc.T)/2-np.tensordot(coord,gamma,axes=1)
    return curvature_reading,gauge


def vacuum_acceleration(g, dg, dd, spacing, lam):
    """Predict the unknown time-time jet from a local trial and the spin spectra."""
    assert not np.any(dd[0,0])
    curvature_reading,gauge = metric_readout(g,dg,dd,spacing)
    return 2*(curvature_reading-gauge-lam*g)/np.linalg.inv(g)[0,0]


def held_out_accelerations():
    null = np.array([1.,0.,0.,-1.])
    def wave(x):
        t,a,b,z = x
        return ETA+.37*np.cos(1.2*(t-z))*(a*a-b*b)*np.outer(null,null)
    def kasner(x):
        rates = np.array([1.,-2/7,3/7,6/7])
        return ETA@np.diag(np.exp(2*rates*x[0]))
    def expanding(x):
        a = (1-.9*x[0])**(-1/3)
        return np.diag([-a**6,a*a,a*a,a*a])
    center = np.array([.13,.43,.18,-.21])
    h = .00025
    axes = np.eye(4)
    for name, metric, lam in [('wave',wave,0.),('Kasner',kasner,0.),('de Sitter',expanding,.27)]:
        g = metric(center)
        dg = np.array([(metric(center+h*e)-metric(center-h*e))/(2*h) for e in axes])
        dd = np.array([[(metric(center+h*(e+f))+metric(center-h*(e+f))
                         -metric(center+h*(e-f))-metric(center-h*(e-f)))/(4*h*h)
                        for e in axes] for f in axes])
        wanted = dd[0,0].copy()
        dd[0,0] = 0.
        errs = [np.max(abs(vacuum_acceleration(g,dg,dd,a,lam)-wanted))
                for a in (.03,.015,.0075,.00375)]
        assert errs[-1]<.0007 and errs[-1]<errs[0]/25, (name,errs)
        print(name,"held-out metric acceleration, max error at four spacings",errs)


def instantaneous_spin_generator():
    # The coincident energy row must read only spatial rods at one instant.
    keys, rows = stencil()
    combined = sum(rows[PAIRS.index((i,i))] for i in range(4))
    keep = np.flatnonzero(combined)
    row = combined[keep]
    labels = [keys[j] for j in keep]
    assert all(o[0]==0 and a>0 and b>0 for o,(a,b) in labels)
    offsets = sorted({o[1:] for o,_ in labels})
    locations = {o:i for i,o in enumerate(offsets)}
    at = tuple(np.array(c) for c in zip(*[(locations[o[1:]],i-1,j-1) for o,(i,j) in labels]))
    sigma = .17
    grad = np.array([.27,-.12,.16])
    hess = np.array([[.11,.16,-.03],[.16,-.07,.04],[-.03,.04,.19]])
    unit = np.eye(3)
    scale = np.exp(2*sigma)
    def metric(x):
        phi = sigma+x@grad+.5*np.einsum('si,ij,sj->s',x,hess,x)
        return np.exp(2*phi)[:,None,None]*unit
    extrinsic = np.array([[.43,.12,-.29],[.12,-.31,.07],[-.29,.07,.21]])
    frame = unit/np.sqrt(scale)
    k = frame.T@extrinsic@frame
    spatial_christoffel = (np.einsum('ij,k->ijk',unit,grad)+np.einsum('ik,j->ijk',unit,grad)
                           -np.einsum('jk,i->ijk',unit,grad))
    chart = -np.einsum('ijk,ja,kb->iab',spatial_christoffel,frame,frame)
    intrinsic = (-4*np.trace(hess)-2*(grad@grad))/scale
    wanted = intrinsic+np.trace(k)**2-np.sum(k*k)
    readings = []
    controls = []
    for h in (.1,.05,.025,.0125):
        y = h*np.array(offsets)
        x = y@frame.T+.5*np.einsum('iab,sa,sb->si',chart,y,y)
        jac = frame+np.einsum('iab,sb->sia',chart,y)
        for sync, result in [(1.,readings),(0.,controls)]:
            time = -sync*np.einsum('si,ij,sj->s',y,k,y)/2
            dt = -sync*y@k
            observed = jac.transpose(0,2,1)@(metric(x)+2*time[:,None,None]*extrinsic)@jac
            observed -= np.einsum('si,sj->sij',dt,dt)
            record = (observed-unit)[at]
            result.append(spectral_rows(record,row[None,:],h)[0])
    assert abs(readings[-1]-wanted)<.0002 and abs(controls[-1]-intrinsic)<.0002
    assert abs(wanted-intrinsic)>.1
    print("Spatial rod energies",readings,"target",wanted,
          "unsynchronized control",controls[-1],"intrinsic curvature",intrinsic)

    # An operator-valued record measures a slow Hamiltonian by unitary
    # low-band evolution. Noncommuting entries exercise the ordering.
    a = np.array([[.62,.31+.27j],[.31-.27j,-.42]])
    b = np.array([[.13,-.35j],[.35j,.77]])
    assert np.linalg.norm(a@b-b@a)>.1
    analyzer = np.array([.6,-.8])
    target = analyzer[0]*a+analyzer[1]*b
    ident = np.eye(2)
    mid = np.kron(np.eye(2)+np.outer(analyzer,analyzer),ident)
    errs = []
    for gain in (.1,.05,.025,.0125):
        control = np.vstack([gain*r*ident+gain**2*v for r,v in zip(analyzer,(a,b))])
        h = np.block([[control.conj().T@control,-control.conj().T],[-control,mid]])
        # Shift the scalar ground energy for a blank record. The same
        # subtraction works for every slow state, including superpositions.
        blank = np.linalg.eigvalsh([[gain**2,-gain],[-gain,2.]])[0]
        values,vectors = np.linalg.eigh(h)
        u = (vectors*np.exp(-.7j*(values-blank)/gain**3))@vectors.conj().T
        errs.append(np.linalg.norm(u[:2,:2]-expm(-.7j*target),ord=2))
    assert errs[-1]<.01 and max(np.array(errs[1:])/errs[:-1])<.7
    print("Full microscopic propagator errors for a noncommuting slow doublet",errs)


def subsets(mask):
    """All ordered decompositions of a square-free coefficient into two factors."""
    part = mask
    while True:
        yield part, mask ^ part
        if part==0:
            return
        part = (part-1)&mask


def curvature(metric, momenta, eta):
    # Dictionary keys are subsets of external plane waves. Derivatives on a
    # product multiply by its summed covector (the common i is suppressed).
    inverse, lowered, connection, gauge = {},{},{},{}
    masks = sorted(momenta, key=lambda subset: bin(subset).count("1"))
    for m in masks:
        inverse[m] = eta if m==0 else -sum((eta@metric[i]@inverse[j]
                                            for i,j in subsets(m) if i in metric and i), eta*0)
        if m in metric:
            dg = momenta[m][:,None,None]*metric[m]
            # First index lowered, remaining pair symmetric.
            lowered[m] = (dg.transpose(1,0,2)+dg.transpose(1,2,0)-dg)/2
        connection[m] = sum((np.tensordot(inverse[i],lowered[j],axes=1)
                             for i,j in subsets(m) if j in lowered), eta[None,:,:]*0)
        gauge[m] = sum((lowered[j].reshape(4,16)@inverse[i].ravel()
                        for i,j in subsets(m) if j in lowered), momenta[m]*0)
    m = masks[-1]
    k, gamma = momenta[m], connection[m]
    ric = np.tensordot(k,gamma,axes=1)-np.outer(np.trace(gamma,axis1=0,axis2=2),k)
    reduced_extra = -(np.outer(k,gauge[m])+np.outer(gauge[m],k))/2
    for i,j in subsets(m):
        if not i or not j:
            continue
        g1,g2 = connection[i],connection[j]
        ric += np.tensordot(np.trace(g1,axis1=0,axis2=1),g2,axes=1)
        ric -= g1.transpose(1,0,2).reshape(4,16)@g2.transpose(1,2,0).reshape(4,16).T
        reduced_extra += np.tensordot(gauge[i],g2,axes=1)
    return ric, ric+reduced_extra


def response(p, waves, eta, check_intermediate=False):
    # External momenta are covectors and the metric perturbations have two
    # lower indices. Invert only the linear wave operator on the internal leg.
    count = len(waves)-1
    full = (1<<count)-1
    metric = {0:eta, **{1<<i:waves[i] for i in range(count)}}
    for m in sorted(range(1,full+1), key=lambda subset: bin(subset).count("1")):
        if not m&(m-1):
            continue
        k = {i:sum((p[j] for j in range(count) if i&(1<<j)),p[0]*0)
             for i,_ in subsets(m)}
        raw,reduced = curvature(metric,k,eta)
        if m==full:
            # Inverse free pole has slope -1/2. This fixes the amputation factor.
            return 2*np.sum((eta@waves[-1]@eta)*raw)
        metric[m] = 2*reduced/(k[m]@eta@k[m])
        if check_intermediate:
            ric,_ = curvature(metric,k,eta)
            np.testing.assert_allclose(ric, 0.,atol=2e-12)


def spectral_collision():
    """Recover exchanged waves and the outgoing source using only ground-energy readings."""
    eta = ETA.astype(float)
    def run(external, spacing, amplitude, z):
        p = [eta@np.array(leg[0],float).ravel() for leg in external]
        momenta = {mask:sum((p[i] for i in range(3) if mask&(1<<i)),np.zeros(4))
                   for mask in range(1,8)}
        fields = []
        for _,q,_,_ in external:
            field = np.zeros((4,4))
            a = np.array(q,complex)
            field[1:,1:] = a.real+z*a.imag
            fields.append(field)
        modes = {1<<i:fields[i] for i in range(3)}
        def coefficient(mask):
            indices = [i for i in range(3) if mask&(1<<i)]
            total = np.zeros((4,4))
            for signs in product((-1,1),repeat=len(indices)):
                scales = dict(zip(indices,np.array(signs)*amplitude))
                g, dg, dd = eta.copy(),np.zeros((4,4,4)),np.zeros((4,4,4,4))
                for part,field in modes.items():
                    if part&mask != part:
                        continue
                    h = field*np.prod([scales[i] for i in indices if part&(1<<i)])
                    k = momenta[part]
                    g += h
                    dg += np.einsum('a,ij->aij',k,h)
                    dd += np.einsum('a,b,ij->abij',k,k,h)
                actual = dd[0,0].copy()
                dd[0,0] = 0.
                predicted = vacuum_acceleration(g,dg,dd,spacing,0.)
                total -= np.prod(signs)*np.linalg.inv(g)[0,0]*(actual-predicted)/2
            return total/(2*amplitude)**len(indices)
        for mask in (3,5,6):
            k = momenta[mask]
            modes[mask] = 2*coefficient(mask)/(k@eta@k)
        return 2*np.sum((eta@fields[3]@eta)*coefficient(7))
    # Finite amplitudes add higher powers. Extrapolate the even error in
    # their size, retaining the same spectral probes in every evaluation.
    for out in [(1,1),(-1,-1)]:
        external = legs(0,1,sy.Rational(0),out)
        results = []
        for spacing,amplitude in [(.05,.035),(.025,.0175),(.0125,.00875)]:
            data = [run(external,spacing,amplitude,z) for z in (0.,1.,-1.,2.,-2.)]
            a,b,c,d,e = data
            results.append((15*a-5*(b+c)+(d+e)/2)/6)
        extrapolated = (4*results[-1]-results[-2])/3
        target = 4. if out==(1,1) else 0.
        print("Ground-spectrum right-angle response",out,results,"extrapolated",extrapolated)
        assert abs(abs(extrapolated)-target)<.004
        assert abs(abs(results[-1])-target)<.015


def collision():
    def fraction(x):
        n,d = sy.Rational(x).as_numer_denom()
        return fmpq(int(n),int(d))
    eta = np.array([[fmpq(v) for v in row] for row in ETA.tolist()])
    for cos,sine,speed in [(0,1,sy.Rational(3,5)),
                           (sy.Rational(4,5),sy.Rational(3,5),sy.Rational(5,13))]:
        for out in [(1,1),(-1,-1),(1,-1)]:
            external = legs(cos,sine,speed,out)
            p = [eta@np.array([fraction(x) for x in v[0]]) for v in external]
            parts = []
            for _,q,_,_ in external:
                field = sy.zeros(4)
                field[1:4,1:4] = q
                parts.append([np.array([[fraction(fn(x)) for x in row] for row in field.tolist()])
                              for fn in (sy.re,sy.im)])
            vals = [response(p,[re+z*im for re,im in parts],eta) for z in (-2,-1,0,1,2)]
            # For these planar kinematics reflection y -> -y kills odd powers.
            assert vals[0]==vals[4] and vals[1]==vals[3]
            computed = (15*vals[2]-10*vals[3]+vals[4])/6
            target = fraction(4/(1-sy.sympify(cos)**2)) if out==(1,1) else 0
            assert abs(computed)==target, (cos,out,computed,target)
            print("Exact four-wave response",cos,out,computed)

    # Generic noncoplanar coordinate frame; test independent pure-gauge
    # shifts on each internal-source and analyzer leg.
    external = legs(sy.Rational(7,25),sy.Rational(24,25),sy.Rational(3,5),(1,1))
    rot = np.linalg.qr(np.random.default_rng(603).normal(size=(3,3)))[0]
    transform = np.eye(4)
    transform[1:,1:] = rot
    p,fields = [],[]
    for k,q,_,_ in external:
        field = np.zeros((4,4),complex)
        field[1:,1:] = np.array(q,complex)
        fields.append(transform@field@transform.T)
        p.append(ETA@transform@np.array(k,float).ravel())
    original = response(p,fields,ETA.astype(float),True)
    np.testing.assert_allclose(abs(original),4/(1-(7/25)**2),rtol=1e-12)
    for a in range(4):
        vec = np.array([0., .2, -.4, .7])
        vec[0] = (vec[1:]@p[a][1:])/p[a][0]
        changed = list(fields)
        changed[a] = np.outer(p[a],vec)+np.outer(vec,p[a])
        np.testing.assert_allclose(response(p,changed,ETA.astype(float)),0,atol=4e-12)
    print("Internal two-wave Ricci residuals and four external gauge substitutions passed")


def hodges_magnitude(momentum):
    # Comparison only. No spinor brackets enter the metric recursion.
    spinors, conjugates = [], []
    for k in momentum:
        sign = np.sign(k[0])
        e,x,y,z = sign*k
        if z>=0:
            root = np.sqrt(e+z)
            lam = np.array([root,(x+1j*y)/root])
        else:
            root = np.sqrt(e-z)
            lam = np.array([(x-1j*y)/root,root])
        spinors.append(lam)
        conjugates.append(sign*lam.conj())
    def bracket(a):
        m = np.array(a)
        return np.outer(m[:,0],m[:,1])-np.outer(m[:,1],m[:,0])
    ang, square = bracket(spinors),bracket(conjugates)
    n = len(momentum)
    phi = np.zeros((n,n),complex)
    for i in range(2,n):
        for j in range(n):
            if i!=j:
                phi[i,j] = square[i,j]/ang[i,j]
        phi[i,i] = -sum(phi[i,j]*ang[j,0]*ang[j,1] for j in range(n))/(ang[i,0]*ang[i,1])
    triangle = ang[0,1]*ang[1,2]*ang[2,0]
    return abs(ang[0,1]**8*np.linalg.det(phi[3:,3:])/triangle**2)/2**(n-2)


def soft_emission():
    eta = ETA.astype(float)
    for soft in (.36,.04,.002,.0001):
        e = 1-soft/2
        momenta = [np.array(p) for p in ((1.,0.,0.,1.),(1.,0.,0.,-1.),
                  (-e,-np.sqrt(1-soft),soft/2,0.),(-e,np.sqrt(1-soft),soft/2,0.),
                  (-soft,0.,-soft,0.))]
        np.testing.assert_allclose(sum(momenta),0,atol=2e-15)
        p = [eta@k for k in momenta]
        fields = []
        for k in momenta:
            n = k[1:]/k[0]
            tangent = np.array([1.,0.,0.]) if abs(n[2])>.9 else np.array([0.,0.,1.])
            pol = np.r_[0.,tangent+1j*np.sign(k[0])*np.cross(n,tangent)]
            fields.append(np.outer(pol,pol)/2)
        value = response(p,fields,eta)
        target = hodges_magnitude(momenta)
        np.testing.assert_allclose(abs(value),target,rtol=2e-10)
        print(f"Soft five-wave energy {soft:g}, magnitude {abs(value):.10f}, soft ratio {abs(value)*soft/4:.9f}")
        if soft==.36:
            # Repeat with a hard wave amputated and the emitted crest incoming to the recursion.
            order = [1,2,3,4,0]
            permuted = response([p[i] for i in order],[fields[i] for i in order],eta)
            np.testing.assert_allclose(permuted,value,rtol=1e-12)
        if soft==.0001:
            assert abs(abs(value)*soft/4-1)<.001


def transverse_final_states():
    eta = ETA.astype(float)
    # Antipodal pairs need not have the same energies as other pairs.
    energies = np.array([.24,.76,.24,.76])
    for m in (2,3,4,5,6):
        angles = 2*np.pi*np.arange(m)/m+.17
        rates = energies if m==4 else np.full(m,2./m)
        ns = [np.array([0.,0.,1.]),np.array([0.,0.,-1.])]
        ns.extend(np.c_[np.cos(angles),np.sin(angles),np.zeros(m)])
        momenta = [energy*np.r_[1.,n] for energy,n in zip([1,1,*(-rates)],ns)]
        np.testing.assert_allclose(sum(momenta),0.,atol=1e-14)
        fields = []
        for i,n in enumerate(ns):
            tangent = np.array([1.,0.,0.]) if i<2 else np.array([0.,0.,1.])
            e = np.r_[0.,tangent+1j*(1 if i<2 else -1)*np.cross(n,tangent)]
            fields.append(np.outer(e,e)/2)
        want = 4/np.prod(rates)
        actual = response([eta@p for p in momenta],fields,eta)
        np.testing.assert_allclose(abs(actual),want,rtol=5e-11)
        np.testing.assert_allclose(hodges_magnitude(momenta),want,rtol=5e-12)
        print(f"Two waves into {m} transverse waves, tree magnitude {abs(actual):.9f}")


def electromagnetic_clock():
    # Exact local ranks for all 21 energy Hessian entries, including arbitrary
    # magnetoelectric response. Twenty-one coherent sources polarize the form.
    params = sy.symbols("v:21")
    alpha,beta = sy.zeros(3),sy.zeros(3)
    for k,(i,j) in enumerate(combinations_with_replacement(range(3),2)):
        alpha[i,j]=alpha[j,i]=params[k]
        beta[i,j]=beta[j,i]=params[k+6]
    mixing = sy.Matrix(3,3,params[12:])
    coordinates = [sy.eye(6)[:,i] for i in range(6)]
    preparations = coordinates + [coordinates[i]+coordinates[j] for i,j in combinations(range(6),2)]
    equations = []
    for v in preparations:
        d,b = v[:3,:],v[3:,:]
        equations.extend((alpha*d+mixing*b).cross(b)+d.cross(mixing.T*d+beta*b))
    rank = sy.Matrix(equations).jacobian(params).rank()
    assert rank==19
    d,b = sy.Matrix(sy.symbols('D:3')),sy.Matrix(sy.symbols('B:3'))
    a,c = sy.symbols('a c',nonzero=True)
    e = a*(d+c*b)
    response = c*e+b/a
    assert (e.cross(response)-d.cross(b)).applyfunc(sy.simplify)==sy.zeros(3,1)
    print("Electromagnetic two-clock response: 21 unknowns, exact rank",rank)

    def read(n,wrong):
        h = 2*np.pi/n
        x = h*np.arange(n)
        derivative = lambda f:(np.roll(f,-1,axis=0)-np.roll(f,1,axis=0))/(2*h)
        def curl(f):
            v = derivative(f)
            return np.stack([0*v[:,0],-v[:,2],v[:,1]],axis=1)
        d = np.column_stack((0*x,np.cos(x),0*x))
        b = curl(np.column_stack((0*x,np.sin(x),0*x)))
        a,c = 1.7,-.4
        e = a*(d+c*b)
        magnetic = c*e+b/a
        magnetic[:,2] += wrong*b[:,2]/a
        n1 = np.ones(n)[:,None]
        n2 = np.sin(2*x)[:,None]
        current = np.mean(np.sum(e*(n2*curl(n1*magnetic)-n1*curl(n2*magnetic)),axis=1))
        translation = np.mean(2*np.cos(2*x)*np.cross(d,b)[:,0])
        return current,translation
    errors = []
    for n in (32,64,128,256):
        observed,translation = read(n,0.)
        errors.append(abs(observed-translation))
    assert np.max(np.array(errors[1:])/errors[:-1])<.26 and errors[-1]<.0001
    wrong,translation = read(256,.4)
    assert abs(wrong-translation)>.15
    print("Photon clock and rod translation at 256 sites",observed,translation,
          "anisotropic control",wrong)


def magnetic_backreaction():
    # Pull the Melvin magnetic universe into a moving coordinate chart so
    # that the momentum density is nonzero as well as the energy density.
    strength, radius = .85,.7
    chart = expm(.27*next(frame_generators()))
    def geometry(x):
        r = radius+(chart@x)[1]
        factor = 1+(strength*r)**2/4
        return chart.T@np.diag([-factor**2,factor**2,factor**2,(r/factor)**2])@chart
    h = .00015
    axes,zero = np.eye(4),np.zeros(4)
    g = geometry(zero)
    dg = np.stack([(geometry(h*e)-geometry(-h*e))/(2*h) for e in axes])
    dd = np.array([[(geometry(h*(e+f))+geometry(-h*(e+f))
                    -geometry(h*(e-f))-geometry(-h*(e-f)))/(4*h*h)
                   for e in axes] for f in axes])
    field = np.zeros((4,4))
    field[1,3] = strength*radius/(1+(strength*radius)**2/4)**2
    field[3,1] = -field[1,3]
    field = chart.T@field@chart
    inv = np.linalg.inv(g)
    stress = field@inv@field.T - g*np.sum(field*(inv@field@inv))/4
    assert abs(stress[0,1])>.1 and abs(np.sum(stress*inv))<1e-15
    errors = [np.max(abs(metric_readout(g,dg,dd,a)[0]-2*stress))
              for a in (.025,.0125,.00625,.003125)]
    assert errors[-1]<.0002 and errors[-1]<errors[0]/40
    print("Moving magnetic universe, all ten sourced curvature readings",errors,
          "predicted mixed source",2*stress[0,1])


if __name__ == '__main__':
    exact_frame_identity()
    minimal_frame_pair()
    detector_spectrum()
    held_out_accelerations()
    instantaneous_spin_generator()
    collision()
    soft_emission()
    transverse_final_states()
    electromagnetic_clock()
    magnetic_backreaction()
    spectral_collision()
