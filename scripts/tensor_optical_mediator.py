"""Retarded acoustic poles in a strained, positive harmonic lattice with an internal triplet."""
import numpy as np
from scipy.linalg import eigh_tridiagonal


def spectrum(k, background):
    derivative = np.expm1(1j*k)
    matrix = np.zeros((4, 4), complex)
    matrix[0, 0] = 2*np.vdot(derivative, derivative).real
    matrix[1:, 0] = derivative
    matrix[0, 1:] = derivative.conjugate()
    matrix[1:, 1:] = np.eye(3)-2*background
    eigenvalues, vectors = np.linalg.eigh(matrix)
    return eigenvalues, abs(vectors[0])**2


def check():
    basis = np.eye(3)
    length = .0005

    def speeds(shear):
        background = np.diag([shear, -shear, 0])
        poles = [spectrum(length*axis, background) for axis in basis]
        assert min(weights[0] for _, weights in poles) > .999998
        return np.sqrt([values[0] for values, _ in poles])/length

    positive = speeds(.1)
    product_ratio = positive[0]*positive[1]/positive[2]**2
    assert abs(product_ratio-np.sqrt(.84/.96)) < 2e-6
    shear = .0001
    log_ratio = lambda s: np.log(speeds(s)[0]/speeds(s)[1])
    slope = (log_ratio(shear)-log_ratio(-shear))/(2*shear)
    assert abs(slope+2) < 3e-6

    rng = np.random.default_rng(92)
    axes, _ = np.linalg.qr(rng.normal(size=(3, 3)))
    background = axes @ np.diag([.12, -.04, -.08]) @ axes.T
    fast = np.eye(3)-2*background
    effective = 2*np.eye(3)-np.linalg.inv(fast)
    error = 0.
    for _ in range(32):
        n = rng.normal(size=3)
        n /= np.linalg.norm(n)
        values, weights = spectrum(length*n, background)
        error = max(error, abs(values[0]/length**2 - n @ effective @ n))
        assert weights[0] > .999998 and min(values[1:]) > .7
    assert error < 1e-6
    print(f"Soft shear slope {slope:.8f}, clock-independent speed product at shear .1 {product_ratio:.8f}")
    print(f"Rotated-background acoustic stiffness maximum error {error:.3g}")


def strain_chain(stages, strain, momentum):
    """Each internal coordinate is linked to the previous one by a strained spring."""
    factor = 1-strain/stages
    stiffness = stages**2
    derivative = 2*np.sin(momentum/2)
    diagonal = np.full(stages+1, stiffness*(1+factor**2))
    diagonal[0] = stiffness*(factor*derivative)**2
    diagonal[-1] = stiffness+1
    bonds = np.full(stages, -stiffness*factor)
    bonds[0] *= derivative
    values, vectors = eigh_tridiagonal(diagonal, bonds, select="i", select_range=(0, 1))
    effective = factor**(2*stages)/(1+sum(factor**(2*j) for j in range(stages))/stiffness)
    assert values[1] > 1
    return np.sqrt(values[0])/derivative, vectors[0, 0]**2, np.sqrt(effective)


def chain_check():
    shear = .3
    target = np.exp(-2*shear)
    records = []
    for stages in (8, 16, 32, 64, 128):
        readings = [strain_chain(stages, s, 1/stages) for s in (shear, -shear, 0.)]
        speed, residue, static = np.array(readings).T
        records.append([speed[0]/speed[1], speed[0]*speed[1]/speed[2]**2, min(residue)])
        assert np.max(abs(static/np.exp(-np.array([shear, -shear, 0.]))-1)) < 1/stages
    records = np.array(records)
    assert np.all(np.diff(abs(records[:, 0]-target)) < 0)
    assert np.all(np.diff(records[:, 2]) > 0)
    assert abs(records[-1, 0]-target) < .004 and abs(records[-1, 1]-1) < .003
    assert records[-1, 2] > .985
    print("Strain-chain speed ratio, reciprocal speed product, smallest acoustic residue")
    print(records)
    print(f"Continuum targets {target:.8f}, 1, 1")


def internal_nuclear_norm(stages, strain):
    factor = 1-strain/stages
    diagonal = np.full(stages, stages**2*(1+factor**2))
    diagonal[-1] = stages**2+1
    off = np.full(stages-1, -stages**2*factor)
    return np.sqrt(eigh_tridiagonal(diagonal, off, eigvals_only=True)).sum()


def vacuum_shear_check():
    strain = .4
    counts = (16, 32, 64, 128, 256, 512, 1024)
    excesses = []
    for stages in counts:
        plus = internal_nuclear_norm(stages, strain)
        minus = internal_nuclear_norm(stages, -strain)
        flat = internal_nuclear_norm(stages, 0.)
        excesses.append((plus+minus)/2-flat)
        edges = np.arange(stages)+.5
        for index in range(1, stages//2, 2):
            theta = np.pi*(2*index-1)/(2*stages+1)
            other = theta+2*np.pi/(2*stages+1)
            skew = 4/(2*stages+1)*np.sum(
                np.cos(edges*theta)*np.sin((edges+.5)*other)
                - np.cos(edges*other)*np.sin((edges+.5)*theta))
            assert skew > .5
    assert min(np.diff(excesses)) > .012
    print("Transverse internal zero-point cost for paired opposite shears", np.array(excesses))


def paired_spring(stages, strain, k, pin=0.):
    flip = np.array([[0., 1.], [1., 0.]])
    sign = np.diag([1., -1.])
    spin = np.eye(4)
    ports = np.hstack([np.kron(flip, np.eye(2)), np.kron(sign, flip), np.kron(sign, sign)])
    shift = np.eye(3)-strain/stages
    d = np.kron((1j*np.sin(k))[:, None], spin)
    wilson = np.sum(1-np.cos(k))+pin
    size = 4+12*stages
    spring = np.zeros((size, size), complex)
    for j in range(stages):
        row = slice(12*j, 12*(j+1))
        col = slice(4+12*j, 4+12*(j+1))
        spring[row, col] = stages*np.eye(12)
        backward = -stages*np.kron(shift, spin)
        if j == 0:
            spring[row, :4] = backward @ d
        else:
            spring[row, 4+12*(j-1):4+12*j] = backward
    spring[-4:, -12:] = ports
    spring[-4:, :4] = wilson*spin
    compliance = sum(np.trace(np.linalg.matrix_power(shift, 2*j)) for j in range(stages))/stages**2
    ray = np.linalg.matrix_power(shift, stages) @ np.sin(k)
    static = (wilson**2 + ray@ray)/(1+compliance)
    return spring, static


def paired_check():
    axes, _ = np.linalg.qr(np.array([[2., -1., .2], [-.1, .8, 1.], [1., .2, 1.]]))
    strain = axes @ np.diag([.3, -.23, -.07]) @ axes.T
    largest_residual, largest_stiffness_error = 0., 0.
    for k in (np.array([.25, -.39, -.21]), np.array([np.pi, 0, 0]), np.full(3, np.pi)):
        spring, static = paired_spring(4, strain, k)
        force = spring.conj().T @ spring
        schur = force[:4, :4]-force[:4, 4:] @ np.linalg.solve(force[4:, 4:], force[4:, :4])
        largest_stiffness_error = max(largest_stiffness_error, np.max(abs(schur-static*np.eye(4))))
        bosons = np.linalg.eigvalsh(force)
        assert min(bosons) > .01
        zero = np.zeros_like(spring)
        majorana = 1j*np.block([[zero, spring], [-spring.conj().T, zero]])
        fermions = np.linalg.eigvalsh(majorana)
        combined = (sum(np.sqrt(bosons))+sum(fermions[fermions < 0]))/2
        largest_residual = max(largest_residual, abs(combined))
    assert largest_residual < 1e-11 and largest_stiffness_error < 1e-12
    for pin, nullity in [(0., 4), (.02, 0)]:
        spring, _ = paired_spring(3, strain, np.zeros(3), pin)
        assert np.count_nonzero(np.linalg.svd(spring, compute_uv=False) < 1e-10) == nullity
    print(f"Paired vacuum energy residual {largest_residual:.3g}, static stiffness error {largest_stiffness_error:.3g}")


if __name__ == "__main__":
    check()
    chain_check()
    vacuum_shear_check()
    paired_check()
