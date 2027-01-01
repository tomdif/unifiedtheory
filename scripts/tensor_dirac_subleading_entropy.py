"""Entanglement mass logarithm from actual sine-Dirac half-chain spectra."""

import numpy as np
from scipy.linalg import eigh
from scipy.special import ellipk, ellipkm1, expit, xlogy


def one_interface(mass):
    """Two orbitals per native site, including both staggered-chain sectors."""
    mass = np.asarray(mass, dtype=float)
    complementary_parameter = mass**2/(1+mass**2)
    spacing = 4*np.pi*ellipk(complementary_parameter)/ellipkm1(complementary_parameter)
    count = int(np.ceil(55/np.min(spacing)))+2
    entropy = np.zeros_like(mass)
    for site in range(-count, count+1):
        level = abs(site-.25)*spacing
        entropy += np.log1p(np.exp(-level))+level*expit(-level)
    return 2*entropy


def shifted_interface(mass, offset):
    """Exact Hardy-space change of variable reducing the shifted sine symbol."""
    discriminant=np.hypot((1-offset**2-mass**2), 2*mass)
    u=-2*offset/(1+offset**2+mass**2+discriminant)
    effective=mass*(1-u*u)/((1+offset*u)**2+(mass*u)**2)
    return one_interface(effective)


def direct_block(mass, half, periodic):
    # The underlying matrix is the original sine hopping before onsite rotations.
    length = 2*half
    shift = np.diag(np.ones(length-1), 1)
    if periodic:
        shift[-1,0] = 1.
    derivative = (shift-shift.T)/(2j)
    pauli_x = np.array([[0,1], [1,0]])
    pauli_z = np.diag([1,-1])
    h = np.kron(derivative, pauli_x)+mass*np.kron(np.eye(length),pauli_z)
    energy, modes = eigh(h)
    occupied = modes[:2*half, energy<0]
    levels = np.clip(np.linalg.eigvalsh(occupied@occupied.conj().T),0,1)
    return -np.sum(xlogy(levels,levels)+xlogy(1-levels,1-levels))


def check_half_chains():
    for mass in [.16,.51,1.2]:
        exact = one_interface(mass)
        open_value = direct_block(mass, 70, False)
        ring = direct_block(mass, 70, True)
        assert abs(open_value-exact)<3e-9 and abs(ring-2*exact)<3e-9
        print(f"µ={mass:g}, one-cut spectrum {exact:.9f}, "
              f"open/one-cut {open_value/exact:.9f}, ring/one-cut {ring/exact:.9f}")
    masses = np.array([.03,.01,.003,.001])
    errors = abs(one_interface(masses) - np.log(4/masses)/3)
    assert np.all(errors < masses**2 * abs(np.log(masses))) and errors[-1] < 2e-6


def offset_open_entropy(mass, offset, half):
    """Exact finite open-chain covariance with sin(k) replaced by sin(k)+offset."""
    length = 2*half
    angle = np.pi*np.arange(1,length+1)/(length+1)
    # The common onsite phase from sine to real cosine hopping preserves the cut.
    waves = np.sqrt(2/(length+1))*np.sin(np.arange(1,half+1)[:,None]*angle)
    normal = np.cos(angle)+offset
    frequency = np.hypot(normal,mass)
    diagonal = (waves*(mass/frequency))@waves.T
    off_diagonal = (waves*(normal/frequency))@waves.T
    block = np.block([[np.eye(half)-diagonal, -off_diagonal],
                      [-off_diagonal, np.eye(half)+diagonal]])/2
    levels = np.clip(np.linalg.eigvalsh(block),0,1)
    return -np.sum(xlogy(levels,levels)+xlogy(1-levels,1-levels))


def check_normal_offset():
    slopes=[]
    for mass in [.24,.12,.06,.04]:
        half=int(np.ceil(10/mass))
        step=.001
        slope=(offset_open_entropy(mass,.19+step,half)
               -offset_open_entropy(mass,.19-step,half))/(2*step)
        slopes.append(slope)
    assert np.max(abs(np.array(slopes))) < .4 and abs(slopes[-1]-slopes[-2])<.02
    print("skew normal-offset finite differences at µ=.24,.12,.06,.04:",
          *(f"{value:.6f}" for value in slopes))
    errors = []
    for m, b in [(.16,.6), (.11,-.82), (.15,1.), (.22,1.3)]:
        errors.append(abs(offset_open_entropy(m,b,100)-shifted_interface(m,b)))
    assert max(errors) < 2e-9
    print(f"exact offset reduction versus direct finite chain, worst error {max(errors):.3g}")


def cut_cell_combination(normal_speed, tangential, delta, ratio, order, normal_cross=(0., 0.)):
    """Two cutoff-independent mass comparisons. The four transverse zeros remain."""
    nodes, weights = np.polynomial.legendre.leggauss(order)
    radii = np.r_[0., 10.**np.arange(-7,0), 1.]
    total = np.zeros(2)
    # Fold each component modulo pi. In the remaining square use eight radial octants;
    # both signs of the cross-term enter if the tangential metric is skew.
    for offset in range(8):
        angles = (offset + (nodes+1)/2) * np.pi/4
        dx, dy = np.cos(angles), np.sin(angles)
        outer = np.pi/(2*np.maximum(abs(dx),abs(dy)))
        for j, first in enumerate(radii):
            last = radii[j+1] if j+1 < len(radii) else outer
            width = np.broadcast_to(last-first, outer.shape)[:,None]
            r = first+width*(nodes+1)/2
            px,py = np.sin(dx[:,None]*r), np.sin(dy[:,None]*r)
            t = tangential[0,0]*px**2+2*tangential[0,1]*px*py+tangential[1,1]*py**2
            offset=normal_cross[0]*px+normal_cross[1]*py
            def entropy(d):
                # Two equivalent irreducible Clifford pairs at each transverse momentum.
                return 2*shifted_interface(np.sqrt(t+d)/normal_speed,offset)
            zero, one, two, four = [entropy(x) for x in [0.,delta,ratio**2*delta,ratio**4*delta]]
            with_zero = (two-zero)/ratio**2 - (one-zero)
            positive_only = (four-(1+ratio**2)*two+ratio**2*one)/(ratio**2*(ratio**2-1))
            radial_weight=weights[:,None]*weights[None,:]*width*r
            total += np.array([np.sum(radial_weight*d) for d in [with_zero,positive_only]])*np.pi/16
    # The full Brillouin zone has four tiles equivalent upon reflecting the sine variables.
    return total/(np.pi**2*delta*np.log(ratio))


def check_area():
    cases=[(.83,np.array([[1.42,.29],[.29,.78]]),(0,0)),
           (1.77,np.diag([.64,2.25]),(0,0)),
           (.83,np.array([[1.42,.29],[.29,.78]]),(.48,-.67))]
    for normal_speed, transverse, normal_cross in cases:
        area = 1/np.sqrt(np.linalg.det(transverse))
        exact = 2*area/(3*np.pi)
        estimates=np.array([cut_cell_combination(normal_speed, transverse, delta, 2., 14, normal_cross)
                            for delta in [1e-3,1e-4,1e-5]])
        audit = cut_cell_combination(normal_speed, transverse, 1e-5, 2., 20, normal_cross)
        errors=abs(np.asarray(estimates)/exact-1)
        assert np.max(errors[1:]/errors[:-1]) < .3 and np.max(errors[-1]) < .001
        difference=np.max(abs(estimates[-1]-audit))
        assert difference<2e-8
        print(f"face density {area:.8f}, normal cross {normal_cross}, zero/positive mass comparisons",
              *(f"{a:.8f}/{b:.8f}" for a,b in estimates),
              f"target {exact:.8f}, quadrature delta {difference:.2g}")


if __name__ == "__main__":
    check_half_chains()
    check_normal_offset()
    check_area()
