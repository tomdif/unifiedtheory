"""Five-graviton tree from the local positive energy, with an independent KLT benchmark."""

from itertools import combinations

import numpy as np

from reduced_tensor_hamiltonian_audit import christoffel_lower
from tensor_quartic_exchange import cubic_source_twice


class WaveCoefficients:
    """Coefficients of plane waves carrying distinct external labels, with each label nilpotent."""

    def __init__(self, momenta):
        self.count = 1 << len(momenta)
        self.subsets = []
        self.degrees = [bin(mask).count("1") for mask in range(self.count)]
        self.momenta = np.zeros((self.count, 4), dtype=np.asarray(momenta).dtype)
        for mask in range(self.count):
            left = np.array([j for j in range(mask+1) if j & mask == j])
            self.subsets.append((left, mask ^ left))
            for i, wave in enumerate(momenta):
                if mask & (1 << i):
                    self.momenta[mask] += wave
        self.k = self.momenta[:, 1:]

    dtype = complex
    imaginary = 1j
    einsum = staticmethod(np.einsum)

    def zeros(self, *shape):
        return np.zeros((self.count, *shape), dtype=self.dtype)

    def product(self, pattern, left, right):
        # s labels all disjoint splittings of this output coefficient.
        return np.array([self.einsum(pattern, left[a], right[b]) for a, b in self.subsets])

    def mm(self, left, right):
        return self.product("sij,sjk->ik", left, right)

    def scale(self, scalar, tensor):
        return self.product("s,s...->...", scalar, tensor)

    def scalar_series(self, field, coefficients):
        power = self.zeros()
        power[0] = self.imaginary*0+1
        total = power*coefficients[0]
        for c in coefficients[1:]:
            power = self.scale(power, field)
            total += power*c
        return total

    def matrix_exp(self, field):
        power = self.zeros(3, 3)
        power[0] = np.eye(3, dtype=int)*(self.imaginary*0+1)
        total = power.copy()
        for degree in range(1, self.count.bit_length()):
            power = self.mm(power, field)/degree
            total += power
        return total

    def grad(self, field):
        return self.k.reshape((self.count, 3) + (1,)*(field.ndim-1))*field[:, None]*self.imaginary

    def commute(self, field, tensor):
        return self.mm(field, tensor)-self.mm(tensor, field)

    def check_residual(self, residual):
        assert np.max(abs(residual[1:-1])) < 1e-9

    def longitudinal_response(self, k, residual):
        k2 = k @ k
        v = (residual - k*(k@residual)/(4*k2))/k2
        return (np.outer(k,v)+np.outer(v,k)-np.eye(3, dtype=int)*(k@v)*2/3)*self.imaginary


def external_waves(boost, four=False):
    # Two incoming beams and three outgoing rays. A boost keeps the spatial
    # inverse Laplacian regular even in the channel of the two beams.
    raw = [[-1.5, 0, 0, -1.5], [-1.5, 0, 0, 1.5]]
    if four:
        raw += [[1.5, sign*1.5*np.cos(0.2), sign*1.5*np.sin(0.2), 0] for sign in (1, -1)]
    else:
        raw += [[1, np.cos(a), np.sin(a), 0] for a in (0.2, 0.2+2*np.pi/3, 0.2+4*np.pi/3)]
    gamma = 1/np.sqrt(1-boost@boost)
    waves = []
    for wave in np.array(raw):
        e, k = wave[0], wave[1:]
        waves.append(np.r_[gamma*(e+boost@k), k+(gamma*e+(gamma-1)*(boost@k)/(boost@boost))*boost])
    assert np.max(abs(np.sum(waves, axis=0))) < 2e-14
    return np.array(waves)


def spinors_and_tensors(waves, helicities):
    lams, tensors = [], []
    for (energy, x, y, z), helicity in zip(waves, helicities):
        root = np.sqrt(complex(energy+z))
        lam, dotted = np.array([root, (x+1j*y)/root]), np.array([root, (x-1j*y)/root])
        ref = np.array([0.3+0.2j, 1])
        angle = lambda a, b: a[0]*b[1]-a[1]*b[0]
        pol = (np.outer(ref, dotted)/angle(ref, lam) if helicity > 0
               else np.outer(lam, ref)/angle(dotted, ref))*np.sqrt(2)
        spatial = np.array([pol[0, 1]+pol[1, 0], (pol[1, 0]-pol[0, 1])/1j, pol[0, 0]-pol[1, 1]])/2
        spatial -= np.trace(pol)*np.array([x, y, z])/(2*energy)
        assert abs(spatial@spatial) < 1e-12 and abs(spatial@[x,y,z]) < 1e-12
        lams.append(lam)
        tensors.append(np.outer(spatial, spatial))
    return np.array(lams), tensors


def second_order(w, tensors):
    q, p = w.zeros(3, 3), w.zeros(3, 3)
    for i, tensor in enumerate(tensors):
        q[1 << i] = tensor
    for i, j in combinations(range(len(tensors)), 2):
        a, b = 1 << i, 1 << j
        mask = a | b
        energy, k = w.momenta[mask, 0], w.k[mask]
        projector = np.eye(3, dtype=int) - np.outer(k, k)/(k@k)
        source = np.asarray(cubic_source_twice(w.k[a], w.k[b], tensors[i], tensors[j]), dtype=w.dtype)/2
        transverse = projector @ source @ projector
        transverse -= projector*np.trace(transverse)/2
        q[mask] = -transverse/(k@k-energy**2)
    p[:] = -w.momenta[:, 0, None, None]*q*w.imaginary
    return q, p


def reduced_energy(w, q, p):
    h, dh = 2*q, w.grad(2*q)
    unit = w.imaginary*0+1
    metric, inverse, half_inverse = (w.matrix_exp(h*c) for c in (1, -1, -unit/2))
    connection = w.product("skl,slij->kij", inverse, christoffel_lower(w.grad(metric)))
    contracted_pair = w.product("skil,sljk->ij", connection, connection)
    bulk = w.product("sij,sij->", inverse, contracted_pair)
    vector = w.product("sij,skij->k", inverse, connection)
    curvature = bulk + w.einsum("sk,sk->s", w.k, vector)*w.imaginary
    log_momentum = p.copy()
    for degree in range(1, 6):
        twice = w.commute(h, w.commute(h, log_momentum))
        orthogonal = log_momentum - twice/24 + w.commute(h, w.commute(h, twice))*7/5760
        raised = w.mm(w.mm(half_inverse, orthogonal), half_inverse)
        residual = w.einsum("sj,sij->si", w.k, raised)*w.imaginary + w.product("sijk,sjk->i", connection, raised)
        for mask in range(1, w.count-1):
            if w.degrees[mask] != degree:
                continue
            log_momentum[mask] += w.longitudinal_response(w.k[mask], residual[mask])
    w.check_residual(residual)
    stress = w.product("sij,sij->", orthogonal, orthogonal)
    phi = w.zeros()  # phi = psi - 1
    one = w.zeros()
    one[0] = unit
    for degree in range(1, 6):
        laplace = w.einsum("si,si->s", w.k, w.product("sij,sj->i", inverse, w.grad(phi)))*w.imaginary
        psi_m7 = w.scalar_series(phi, [1, -7, 28, -84, 210, -462])
        residual = -8*laplace + w.scale(curvature, one+phi) - w.scale(stress, psi_m7)
        for mask in range(1, w.count-1):
            if w.degrees[mask] == degree:
                phi[mask] -= residual[mask]/(8*(w.k[mask]@w.k[mask]))
    w.check_residual(residual)
    psi_m8 = w.scalar_series(phi, [1, -8, 36, -120, 330, -792])
    log_psi = w.scalar_series(phi, [0, 1, -unit/2, unit/3, -unit/4, unit/5])
    grad = w.grad(log_psi)
    conformal = w.product("si,si->", grad, w.product("sij,sj->i", inverse, grad))
    crossed = w.product("slik,skil->", dh, dh)
    return (w.scale(psi_m8, stress) + 8*conformal - bulk + crossed/2)/2


def klt(waves, spinors, helicities):
    negative = np.flatnonzero(np.array(helicities) < 0)
    if len(negative) < 2:
        return 0j
    assert len(negative) == 2  # MHV benchmark for the chosen tests
    def angle(i, j):
        return spinors[i, 0]*spinors[j, 1]-spinors[i, 1]*spinors[j, 0]
    def gauge(order):
        return angle(*negative)**4 / np.prod([angle(order[i-1], order[i]) for i in range(5)])
    def invariant(i, j):
        v = waves[i]+waves[j]
        return v[0]**2 - v[1:]@v[1:]
    return (invariant(0,1)*invariant(2,3)*gauge([0,1,2,3,4])*gauge([1,0,3,2,4])
            + invariant(0,2)*invariant(1,3)*gauge([0,2,1,3,4])*gauge([2,0,3,1,4]))


def spatial_row_terms(w,q,d):
    """Strain, quartic bulk and quintic cross term of the original spatial square."""
    def norm(a, b):
        return w.product("si,si->", a.reshape(w.count, -1), b.reshape(w.count, -1))

    def strain(jet):
        mixed = w.product("sia,simb->mab", q, jet)
        return -w.product("smi,siab->mab", q, jet) + mixed + mixed.swapaxes(2, 3)

    def quartic(jet):
        # Fourth total-degree coefficient of -8 B(exp(q)), treating jet as dq.
        q2 = w.mm(q, q)
        times = lambda a, j: w.product("sij,sajk->aik", a, j)
        right = lambda j, a: w.product("saij,sjk->aik", j, a)
        raise_index = lambda a, c: w.product("ski,sijl->kjl", a, c)
        first = christoffel_lower(jet)
        second_lower = christoffel_lower((times(q, jet)+right(jet, q))/2)
        second = second_lower-raise_index(q, first)
        third_lower = christoffel_lower((times(q2, jet)+times(q,right(jet,q))+right(jet,q2))/6)
        third = third_lower-raise_index(q, second_lower)+raise_index(q2, first)/2
        pair = lambda l, r: w.product("skil,sljk->ij", l, r)
        flat_pair = 2*pair(first, third)+pair(second, second)
        return -8*(np.trace(flat_pair, axis1=1, axis2=2) - 2*norm(q, pair(first,second))
                   + norm(q2, pair(first,first))/2)

    correction = strain(d)
    v4 = quartic(d)
    # K:M is the polarization of V4(D)-|K(D)|^2/2 in the arguments D,K.
    cross = (quartic(d+correction)-v4-norm(correction, strain(correction)))/2
    return correction,v4,cross


def polynomial_energy(w, q, p, integrated_five=False):
    """Original finite polynomial, keeping every term contributing through degree five."""
    d = w.grad(q)
    y = p.copy()
    for degree in (range(2,4) if integrated_five else range(1,6)):
        residual = w.einsum("sj,sij->si", w.k, y-w.commute(y, q))*w.imaginary
        residual -= w.product("sab,siab->i", y, d)
        for mask in range(1, w.count-1):
            if w.degrees[mask] != degree:
                continue
            y[mask] += w.longitudinal_response(w.k[mask], residual[mask])
    if not integrated_five:
        w.check_residual(residual)
    def norm(a, b):
        return w.product("si,si->", a.reshape(w.count, -1), b.reshape(w.count, -1))
    phi = w.zeros()
    if integrated_five:
        # A fourth-order longitudinal momentum can only meet a transverse
        # external leg in the integrated fifth-order energy. A scalar source
        # needs at least two more legs. Avoid the unused zero transfers.
        assert w.count == 32
        selected = np.isin(w.degrees,(2,3))
    else:
        selected = slice(1,-1)
    phi[selected] = (norm(y,y)+norm(d,d))[selected]/(4*np.sum(w.k[selected]**2, axis=1))
    kinetic_row = y - 7*w.scale(phi, y)/4 - w.commute(q, w.commute(q, y))/6

    correction,v4,cross = spatial_row_terms(w,q,d)
    spatial = (norm(d,d)/2 + norm(d,correction) + v4 + cross
               + w.scale(phi, norm(d,d)+norm(d,correction))/4)
    return norm(kinetic_row, kinetic_row)/2 + spatial


def object_contraction(pattern, first, second):
    """Bilinear Einstein sum over an exact field, using NumPy object broadcasting."""
    inputs, output = pattern.split("->")
    left, right = inputs.split(",")
    if "..." in pattern:
        # Only scalar multiplication uses ellipses.
        assert pattern == "s,s...->..."
        return np.sum(first.reshape((-1,) + (1,)*(second.ndim-1))*second, axis=0)
    labels = output+"".join(c for c in dict.fromkeys(left+right) if c not in output)

    def align(values, names):
        order = [names.index(c) for c in labels if c in names]
        shape = [values.shape[names.index(c)] if c in names else 1 for c in labels]
        return values.transpose(order).reshape(shape)

    product = align(first, left) * align(second, right)
    return np.sum(product, axis=tuple(range(len(output), len(labels))))


class ExactWaveCoefficients(WaveCoefficients):
    dtype = object
    einsum = staticmethod(object_contraction)

    def __init__(self, waves, imaginary):
        super().__init__(waves)
        self.imaginary = imaginary

    def zeros(self, *shape):
        return np.full((self.count, *shape), self.imaginary*0, dtype=object)

    def check_residual(self, residual):
        assert np.all(residual[1:-1] == self.imaginary*0)


def all_plus_witness(field, imaginary, geometric=False):
    # Integer null momenta after a rational boost and a common rescaling.
    raw = [(-6,0,0,-6), (-6,0,0,6), (3,3,0,0), (4,0,4,0), (5,-3,-4,0)]
    waves = np.array([[field(v) for v in (5*e+3*x, 3*e+5*x, 4*y, 4*z)]
                      for e, x, y, z in raw], dtype=object)
    w = ExactWaveCoefficients(waves, imaginary)
    assert np.all(w.momenta[-1] == field(0))
    tensors = []
    for wave in waves:
        e, x, y, z = wave
        assert e*e == x*x+y*y+z*z
        dotted = (x-imaginary*y)/(e+z)
        vector = np.array([field(1), -imaginary, -dotted]) - wave[1:]*dotted/e
        assert vector@vector == vector@wave[1:] == field(0)
        tensors.append(np.outer(vector, vector))
    q, p = second_order(w, tensors)
    if geometric:
        return -reduced_energy(w, q, p)[-1]
    return -polynomial_energy(w, q, p)[-1]


def check_exact_witness():
    from sympy import GF, QQ_I
    phase = QQ_I(0, 1)
    expected = (QQ_I(1866142502766602720009216) / 348985450338987109375) * (QQ_I(1)+phase*24/7)
    assert all_plus_witness(QQ_I, phase) == expected
    assert all_plus_witness(QQ_I, phase, geometric=True) == QQ_I(0)
    print("Exact all-plus amplitude in Q(i): original", expected, "geometric 0")
    for prime, certified in ((1009, 444), (1013, 599)):
        field = GF(prime)
        imaginary = field(next(k for k in range(2, prime) if (k*k+1) % prime == 0))
        result = all_plus_witness(field, imaginary)
        assert result == certified
        assert all_plus_witness(field, imaginary, geometric=True) == 0
        print(f"Exact witness modulo {prime}, i -> {imaginary}: original {result}, geometric 0")


def main():
    control = external_waves(np.array([0.17,-0.21,0.13]), four=True)
    w = WaveCoefficients(control)
    for helicities, expected in (((-1,-1,1,1), 36), ((1,1,1,1), 0)):
        _, tensors = spinors_and_tensors(control, helicities)
        q, p = second_order(w, tensors)
        berry = w.product("sij,sij->", p, -1j*w.momenta[:,0,None,None]*q)
        original = (berry-polynomial_energy(w,q,p))[-1]
        geometric = (berry-reduced_energy(w,q,p))[-1]
        assert abs(original-geometric) < 1e-9 and abs(abs(original)-expected) < 1e-9
    print("Four-point controls: both energies agree at the complex-amplitude level.")
    for boost in ([0.17,-0.21,0.13], [-0.23,0.16,0.22]):
        waves = external_waves(np.array(boost))
        w = WaveCoefficients(waves)
        assert np.min(np.linalg.norm(w.k[1:-1], axis=1)) > 0.1
        for helicities in ((-1,-1,1,1,1), (1,-1,1,-1,1), (-1,1,1,1,1), (1,1,1,1,1)):
            spinors, tensors = spinors_and_tensors(waves, helicities)
            q, p = second_order(w, tensors)
            # P:dQ is at most fourth order on this stationary second-order
            # solution, so the fifth-order action is the negative energy coefficient.
            amplitude = -reduced_energy(w, q, p)[-1]
            reference = klt(waves, spinors, helicities)
            original = -polynomial_energy(w, q, p)[-1]
            linear = np.asarray(w.degrees) == 1
            free_q = q * linear[:, None, None]
            free_p = p * linear[:, None, None]
            contact_shift = (polynomial_energy(w, free_q, free_p)-reduced_energy(w, free_q, free_p))[-1]
            assert abs(amplitude-original-contact_shift) < 1e-9
            print(helicities, "original", abs(original), "geometric", abs(amplitude),
                  "KLT", abs(reference), "complex geometric error", abs(amplitude-reference))
            assert abs(amplitude-reference) < 1e-9*(1+abs(reference))
            if all(h == 1 for h in helicities):
                assert abs(original) > 10
    check_exact_witness()


if __name__ == "__main__":
    main()
