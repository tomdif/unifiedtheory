"""Two independent computations of the phase curvature on marked Gowdy slices."""

import numpy as np
from numpy.polynomial.legendre import leggauss


POINTS = 256
Z = 2*np.pi*np.arange(POINTS)/POINTS
K = np.fft.fftfreq(POINTS, 1/POINTS)
ZERO_FREQUENCY = 1.0
NODES, WEIGHTS = leggauss(10)
NODES = (NODES + 1)/2
WEIGHTS = WEIGHTS/2


def derivative(field, degree=1):
    return np.fft.ifft((1j*K)**degree * np.fft.fft(field)).real


def coefficients(graph, velocity):
    slope = derivative(graph)
    assert np.max(abs(slope)) < 1 and np.min(graph) > 0
    a = velocity/(1 - slope**2)
    return a, -slope*a, velocity/(4*graph**2)


def local_curvature(graph, v, w):
    av, bv, wv = coefficients(graph, v)
    aw, bw, ww = coefficients(graph, w)
    result = -(av*derivative(bw, 3) + bv*derivative(aw, 3))/6
    result += (ZERO_FREQUENCY/2 - 1/6)*(av*derivative(bw) + bv*derivative(aw))
    result -= (wv*derivative(bw) + bv*derivative(ww))/2
    return result.mean()


def pair_kernel(graph, velocity, cutoff):
    j = np.arange(-cutoff, cutoff+1)
    frequency = np.abs(j).astype(float)
    frequency[cutoff] = ZERO_FREQUENCY
    m, n = j[:, None], j[None, :]
    wm, wn = frequency[:, None], frequency[None, :]
    a, b, w = [np.fft.fft(field)/POINTS for field in coefficients(graph, velocity)]
    indices = (m+n) % POINTS
    return (-(wm*wn + m*n)*a[indices] + (wm*n+wn*m)*b[indices]
            + w[indices])/(2*np.sqrt(wm*wn))


def primitive(graph, velocity):
    base = np.ones_like(graph)
    delta = graph-base
    return sum(weight*t*local_curvature(base+t*delta, delta, velocity)
               for t, weight in zip(NODES, WEIGHTS))


def path_phase(base, v, w, width, height):
    surface = sum(wa*wb*local_curvature(base+a*width*v+b*height*w, v, w)
                  for a, wa in zip(NODES, WEIGHTS) for b, wb in zip(NODES, WEIGHTS))
    surface *= width*height
    horizontal = base+width*v
    vertical = base+height*w
    edges = [(base, width*v), (horizontal, height*w),
             (horizontal+height*w, -width*v), (vertical, -height*w)]
    path = sum(weight*primitive(start+x*step, step)
               for start, step in edges for x, weight in zip(NODES, WEIGHTS))
    return surface, path


def local_phase_density(graph):
    slope = derivative(graph)
    bending = derivative(graph, 2)
    right, left = 1/(1-slope), 1/(1+slope)
    return ((ZERO_FREQUENCY/8-1/24)*(right+left-2)
            + np.log1p(-slope**2)/(16*graph**2)
            - (right*derivative(right*bending)-left*derivative(left*bending))/24)


def spin_loop(graphs, spatial_indices):
    # An onsite zero-energy spinor implements the signed phase as a Berry phase.
    count = len(spatial_indices)
    dark = []
    for graph in graphs:
        density = local_phase_density(graph)[spatial_indices]
        probability = (1 + density)/2
        assert np.all((probability > 0) & (probability < 1))
        spin_phase = 2*graph[spatial_indices]/count
        dark.append(np.stack([np.sqrt(1-probability),
                              np.sqrt(probability)*np.exp(1j*spin_phase)], axis=1))
    dark = np.asarray(dark)
    overlap = np.sum(dark.conj()*np.roll(dark, 1, axis=0), axis=2)
    return np.angle(overlap).sum()


def lattice_spinors(graph):
    spacing = 2*np.pi / graph.shape[-1]
    def shift(field, offset):
        return np.roll(field, -offset, axis=-1)
    def slope(field):
        return (shift(field, -2)-8*shift(field, -1)+8*shift(field, 1)
                -shift(field, 2))/(12*spacing)
    b = slope(graph)
    bending = (-shift(graph, 2)+16*shift(graph, 1)-30*graph
               +16*shift(graph, -1)-shift(graph, -2))/(12*spacing**2)
    right, left = 1/(1-b), 1/(1+b)
    density = ((ZERO_FREQUENCY/8-1/24)*(right+left-2)
               + np.log1p(-b*b)/(16*graph**2)
               - (right*slope(right*bending)-left*slope(left*bending))/24)
    probability = (1 + density)/2
    assert np.min(probability)>0 and np.max(probability)<1
    return np.stack([np.sqrt(1-probability),
                     np.sqrt(probability)*np.exp(2j*graph/graph.shape[-1])], axis=-1)


def unitary_spin_echo(graph, v, w, reference, a, b):
    # Phase difference for forward/reverse paths suppresses the leading
    # finite-speed scalar phase. Ground return follows direct unitary evolution.
    graph, v, w = graph[::4], v[::4], w[::4]
    steps = 4800
    initial = lattice_spinors(graph+a*v)
    angles = 2*np.pi*(np.arange(steps)+.5)/steps
    for gap in (40.7, 130.7, 420.7, 800.7):
        phases = []
        leakage = 0.
        amplitude = np.expm1(-1j*gap*2*np.pi/steps)
        for orientation in (1, -1):
            points = (graph + a*np.cos(angles)[:, None]*v
                      + orientation*b*np.sin(angles)[:, None]*w)
            state = initial.copy()
            for dark in lattice_spinors(points):
                overlap = np.sum(dark.conj()*state, axis=-1, keepdims=True)
                state += amplitude*(state-dark*overlap)
            final = np.sum(initial.conj()*state, axis=-1)
            leakage = max(leakage, -np.expm1(np.log(abs(final)**2).sum()))
            phases.append(np.angle(final).sum())
        phase = (phases[0]-phases[1])/2
        print(f"64 spins, gap {gap:g}: unitary echo angle {phase:.12g}, "
              f"target { -reference:.12g}, ground leakage {leakage:.3e}")
    assert abs(phase + reference) < .005*abs(reference) and leakage < 2e-8


def spin_phase_check(graph, v, w):
    # Smooth closed ellipse in graph space. This phase is independent of the
    # radial primitive's gauge and of the uniform offset in each spin's probability.
    a, b = .16, .12
    times, gauss = leggauss(36)
    angle = np.pi*(times+1)
    reference = 0.
    for t, weight in zip(angle, np.pi*gauss):
        point = graph + a*np.cos(t)*v + b*np.sin(t)*w
        tangent = -a*np.sin(t)*v + b*np.cos(t)*w
        reference += weight*primitive(point, tangent)
    assert abs(reference)>1e-5
    errors = []
    for steps in (64, 128, 256):
        angles = np.arange(steps)*2*np.pi/steps
        graphs = graph + a*np.cos(angles)[:, None]*v + b*np.sin(angles)[:, None]*w
        phase = spin_loop(graphs, np.arange(0, POINTS, 8))
        errors.append(abs(phase+reference))
        print(f"{steps} ground projections, 32 local spins, phase {phase:.12g}, "
              f"remaining angle {phase+reference:.2e}")
    assert errors[0]/errors[-1] > 15 and errors[-1]/abs(reference) < .0002
    unitary_spin_echo(graph, v, w, reference, a, b)


def empty_rod_baseline(graph, velocity):
    slope = derivative(graph)
    return 2*np.pi*np.mean(2*velocity*derivative(graph, 2)/(1-slope**2)**2)


def empty_rod_endpoint(graph):
    slope = derivative(graph)
    return -2*np.pi*np.mean(slope*np.arctanh(slope))


def main():
    base = np.ones_like(Z)
    w = np.sin(2*Z)
    for amplitude in (.01, .003, .001):
        graph = base + amplitude*w
        direct = np.vdot(pair_kernel(graph, base, 48), pair_kernel(graph, w, 48)).imag
        local = local_curvature(graph, base, w)
        print(f"tilt {amplitude:.3f}: pair curvature / tilt {direct/amplitude:.9f}, "
              f"local error {abs(direct-local):.2e}")
        np.testing.assert_allclose(direct, local, atol=3e-13)
    assert abs(local/amplitude + 7/4) < 2e-5
    graph = base+.13*np.sin(Z)+.03*np.cos(3*Z)
    v = base + .19*np.cos(2*Z)
    w = base + .30*np.sin(2*Z)
    eps = 2e-5
    central_difference = (empty_rod_endpoint(graph+eps*w)-empty_rod_endpoint(graph-eps*w))/(2*eps)
    np.testing.assert_allclose(central_difference, empty_rod_baseline(graph, w), atol=2e-9)
    for start in (base, graph):
        phase, correction = path_phase(start, v, w, .08, .06)
        print(f"raw closed-loop angle {phase:.12g}, corrected angle {phase-correction:.3e}")
        assert abs(phase)>1.e-6
        np.testing.assert_allclose(phase, correction, atol=2e-13)
    spin_phase_check(graph, v, w)
    def explicit(f, x):
        return np.mean(local_phase_density(f)*x)
    explicit_curl = (explicit(graph+eps*v, w)-explicit(graph-eps*v, w)
                     -explicit(graph+eps*w, v)+explicit(graph-eps*w, v))/(2*eps)
    np.testing.assert_allclose(explicit_curl, local_curvature(graph, v, w), atol=2e-9)
    # Test the local primitive on a two-plane transverse to its radial path.
    curl = (primitive(graph+eps*v, w)-primitive(graph-eps*v, w)
            -primitive(graph+eps*w, v)+primitive(graph-eps*w, v))/(2*eps)
    np.testing.assert_allclose(curl, local_curvature(graph, v, w), atol=2e-9)


if __name__ == "__main__":
    main()
