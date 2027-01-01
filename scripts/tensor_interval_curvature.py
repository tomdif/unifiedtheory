"""Recover the four-dimensional Lorentzian Riemann tensor from signed intervals."""

from itertools import combinations, combinations_with_replacement, permutations

import numpy as np
import sympy as sp


E = np.eye(4,dtype=int)
PAIRS = list(combinations(range(4),2))
SLOTS = list(combinations_with_replacement(range(6),2))
BIANCHI = (0,5),(1,4),(2,3)


def sectional_probes():
    directions = list(E)+[E[i]+E[j] for i,j in PAIRS]
    probes = []
    rows = []
    for u,v in combinations(directions,2):
        b = [u[i]*v[j]-u[j]*v[i] for i,j in PAIRS]
        rows.append([int(b[i]*b[j])*(1 if i==j else 2) for i,j in SLOTS])
        probes.append((u,v))
    matrix = sp.Matrix(rows)
    _,pivot = matrix.T.rref()
    assert len(pivot)==20
    bianchi = [int(slot==BIANCHI[0])-int(slot==BIANCHI[1])+int(slot==BIANCHI[2]) for slot in SLOTS]
    selected = sp.Matrix([rows[i] for i in pivot]+[bianchi])
    assert selected.det()!=0
    result = []
    for i in pivot:
        u,v = probes[i]
        for a,b in combinations(E,2):
            frame = np.array([u,v,a,b])
            if abs(np.linalg.det(frame))>0.5:
                result.append(np.vstack([frame,u+v]))
                break
    return np.array(result),np.array(selected.inv(),dtype=float)


PROBES,INVERSE = sectional_probes()


def gram(points,interval):
    radii = interval(np.zeros(4),points)
    mutual = interval(points[...,None,:],points[...,None,:,:])
    return (radii[...,None]+radii[...,None,:]-mutual)/2


def curvature(h,interval):
    def section(step):
        inner = gram(step*PROBES,interval)
        frame = inner[...,:4,:4]
        cross = inner[...,:4,4,None]
        defect = inner[...,4,4]-(cross.swapaxes(-1,-2)@np.linalg.solve(frame,cross))[...,0,0]
        return -3*defect/step**4
    sections = (section(h)+section(-h))/2
    values = np.concatenate([sections,np.zeros_like(sections[...,:1])],axis=-1)@INVERSE.T
    riemann = np.zeros(values.shape[:-1]+(6,6),dtype=values.dtype)
    for index,(i,j) in enumerate(SLOTS):
        riemann[...,i,j] = riemann[...,j,i] = values[...,index]
    metric = (gram(h*E,interval)+gram(-h*E,interval))/(2*h*h)
    inverse = np.linalg.inv(metric)
    wedge = exterior_metric(inverse)
    return 2*np.sum(riemann*wedge,axis=(-1,-2)),riemann,metric


def exterior_metric(metric):
    return np.stack([np.stack([metric[...,i,k]*metric[...,j,l]-metric[...,i,l]*metric[...,j,k]
                              for k,l in PAIRS],axis=-1) for i,j in PAIRS],axis=-2)


SKEW = np.array([[1,0.12,-0.08,0.04],[0.07,1,0.11,-0.06],
                 [-0.09,0.05,1,0.13],[0.03,-0.14,0.02,1]])


def chart(x):
    y = x@SKEW.T
    return y+0.07*y*np.roll(y,1,axis=-1)


def flat(first,second):
    d = chart(first)-chart(second)
    return np.sum(d[...,1:]**2,axis=-1)-d[...,0]**2


def de_sitter(first,second,H=0.7):
    p,q = chart(first),chart(second)
    t,u = p[...,0],q[...,0]
    xyz = np.sum((p[...,1:]-q[...,1:])**2,axis=-1)
    diff = 2*np.sinh(H*(t-u)/2)**2-H**2*np.exp(H*(t+u))*xyz/2
    # Squared arccos of 1+diff continued across zero to timelike intervals.
    return np.where(diff>=0,-4*np.arcsinh(np.sqrt(np.maximum(diff,0)/2))**2,
                    4*np.arcsin(np.sqrt(np.maximum(-diff,0)/2))**2)/H**2


def sphere_times_minkowski(first,second,K=0.63):
    # Product of flat (t,x) with a two-sphere. Input (y,z) are geodesic
    # normal coordinates at its north pole with metric diag(1,1) there.
    def embedding(x):
        y = x[...,2:]
        r = np.linalg.norm(y,axis=-1,keepdims=True)
        return np.concatenate([np.sqrt(K)*np.sinc(np.sqrt(K)*r/np.pi)*y,np.cos(np.sqrt(K)*r)],axis=-1)
    p,q = chart(first),chart(second)
    chord = np.linalg.norm(embedding(p)-embedding(q),axis=-1)
    return -(p[...,0]-q[...,0])**2+(p[...,1]-q[...,1])**2+4*np.arcsin(chord/2)**2/K


def metric_action(temporal,spatial,mixed=None,extra_x=None):
    """Use cubic interpolation of homogeneous site metrics for all shared edges."""
    n = len(temporal)
    h = 2*np.pi/n
    # Nodes relative to the midpoint are -1,0,1,2 for integer midpoints
    # and -1.5,-0.5,0.5,1.5 for half-integers. These are Lagrange jets.
    kernels = []
    for shift in (0,0.5):
        offsets = np.arange(-1,3)-shift
        vandermonde = np.vander(offsets,4,increasing=True).T
        kernels.append(np.linalg.solve(vandermonde,np.diag([1.,1/h,2/h**2,0]))[:,:3])
    kernels = np.array(kernels)

    def interval(first,second):
        displacement = second-first
        tau = displacement[...,0]
        space2 = np.sum(displacement[...,1:]**2,axis=-1)
        mid2 = np.rint((first[...,0]+second[...,0])/h).astype(int)
        central = mid2//2
        indices = central[...,None]+np.arange(-1,3)
        where = (np.arange(n).reshape((n,)+(1,)*indices.ndim)+indices)%n
        coeff = kernels[mid2%2]
        def jet(samples):
            return np.einsum('n...k,...kj->jn...',samples[where],coeff)
        A,dA,ddA = jet(temporal)
        B,dB,ddB = jet(spatial)
        # Lowered Christoffel contraction on the chord displacement.
        energy = A*tau**2+B*space2
        correction = ddA*tau**2+ddB*space2
        c0 = (dA*tau**2-dB*space2)/2
        if mixed is None:
            norm = c0**2/A+dB**2*tau**2*space2/B
        else:
            C,dC,ddC = jet(mixed)
            X,dX,ddX = jet(extra_x)
            dx = displacement[...,1]
            energy = energy+2*C*tau*dx+X*dx**2
            correction = correction+2*ddC*tau*dx+ddX*dx**2
            c0 = c0-dX*dx**2/2
            cx = dC*tau**2+(dB+dX)*tau*dx
            norm = ((B+X)*c0**2-2*C*c0*cx+A*cx**2)/(A*(B+X)-C**2)
            norm += dB**2*tau**2*(space2-dx**2)/B
        return energy+tau**2*correction/24-norm/12

    scalar,_,metric = curvature(h,interval)
    # The fixed polynomial works also for infinitesimal imaginary variations.
    # It avoids LAPACK complex pivoting on diagonal backgrounds.
    determinant = np.zeros(n,dtype=metric.dtype)
    for perm in permutations(range(4)):
        inversions = sum(perm[i]>perm[j] for i,j in PAIRS)
        determinant += (-1)**inversions*np.prod(metric[:,range(4),perm],axis=-1)
    return np.mean(np.sqrt(-determinant)*scalar)


def sampled_flrw(n,b,lapse_amplitude):
    times = np.arange(n)*2*np.pi/n
    return metric_action(-(1+lapse_amplitude*np.cos(2*times))**2,(1+b*np.cos(times))**2)


def rounded_lapse_response(n,b):
    h = 2*np.pi/n
    spacing = h**4
    times = np.arange(n)*h
    spatial = np.rint((1+b*np.cos(times))**2/spacing)*spacing
    temporal = np.full(n,round(-1/spacing)*spacing)
    # The sites sharing this time are equivalent by spatial translation.
    # For the action per spacetime volume, n converts a single-layer
    # derivative to the site derivative per cell volume.
    index = n//6
    temporal[index] += spacing
    positive = metric_action(temporal,spatial)
    temporal[index] -= 2*spacing
    negative = metric_action(temporal,spatial)
    return n*(positive-negative)/(2*spacing)


def tidal_frame_test():
    # One real Lorentz boost of a single tidal plane fixes the relative
    # weights of temporal and spatial sections after signed permutations.
    boost = sp.eye(4)
    boost[0,0] = boost[1,1] = sp.Rational(5,3)
    boost[0,1] = boost[1,0] = sp.Rational(4,3)
    plane = [boost[0,i]*boost[2,j]-boost[0,j]*boost[2,i] for i,j in PAIRS]
    electric = sum(plane[k]**2 for k,pair in enumerate(PAIRS) if 0 in pair)
    spatial = sum(plane[k]**2 for k,pair in enumerate(PAIRS) if 0 not in pair)
    assert (electric,spatial)==(sp.Rational(25,9),sp.Rational(16,9))
    print('Boost of one unit temporal sectional curvature: temporal and spatial sums',electric,spatial)


def three_spatial_variations(n):
    # A periodic extension of the flat dust FLRW jet at time zero, where
    # all spatial Einstein components vanish but G00=4/3. Only one spatial
    # strain in each of three clock frames is varied on this layer.
    times = np.arange(n)*2*np.pi/n
    spatial = (1+np.sin(2*times)/3-(1-np.cos(2*times))/18)**2
    rates = []
    for sine,cosine in ((0,1),(4/3,5/3),(-4/3,5/3)):
        variation = np.zeros(n,dtype=complex)
        variation[0] = 1e-16j
        action = metric_action(-1+sine**2*variation,spatial,
                               -sine*cosine*variation,cosine**2*variation)
        rates.append(n*action.imag/1e-16)
    return np.array(rates)


def independent_clock_frames():
    # These change the lattice clock by unimodular, time-oriented Lorentz
    # matrices. All clocks read the same signed integer event lattice.
    frames = [np.eye(4,dtype=int)]
    for i,j in combinations(range(3),2):
        for a in (-2,2):
            for b in (-2,2):
                p = np.zeros(3,dtype=int)
                p[i],p[j] = a,b
                frame = np.eye(4,dtype=int)
                frame[0,0] = 3
                frame[0,1:] = frame[1:,0] = p
                frame[1:,1:] += np.outer(p,p)//4
                frames.append(frame)
    eta = np.diag([-1,1,1,1])
    slots = list(combinations_with_replacement(range(4),2))
    rows = []
    for frame in frames:
        assert np.array_equal(frame.T@eta@frame,eta) and sp.Matrix(frame).det()==1
        n = frame[:,0]
        rows.append([int(n[i]*n[j])*(1 if i==j else 2) for i,j in slots])
    rows = sp.Matrix(rows)
    _,pivot = rows.T.rref()
    chosen = rows[list(pivot),:]
    assert len(pivot)==10 and chosen.det()!=0
    return np.array(frames)[list(pivot)],chosen


def integer_clock_constraints():
    frames,chosen = independent_clock_frames()
    print('Ten integer clocks, absolute reconstruction determinant',abs(chosen.det()))
    inverse = np.asarray(chosen.inv(),dtype=float)
    eta = np.diag([-1,1,1,1])
    slots = list(combinations_with_replacement(range(4),2))
    wave = np.array([[1,2,0,-1],[0,1,-1,2],[2,-1,1,0],[1,1,-2,1],[2,0,1,1]])
    sine = np.array([0.07,-0.04,0.06,0.025,-0.035])
    cosine = np.array([-0.02,0.08,-0.03,0.045,0.015])
    first = sine@wave
    second = wave.T@(cosine[:,None]*wave)
    einstein = -2*second+2*np.outer(first,first)+eta*(2*np.sum(eta*second)+first@eta@first)
    target = np.array([einstein[i,j] for i,j in slots])
    previous = np.inf
    for h in (1/12,1/24,1/48,1/96):
        def read(indices):
            phase = h*indices@wave.T
            f = np.sin(phase)@sine+(1-np.cos(phase))@cosine
            step = h**4/64
            return np.rint(f/step)*step
        plus,minus = read(frames.transpose(0,2,1)),read(-frames.transpose(0,2,1))
        derivative = (plus-minus)/(2*h)
        spatial_laplacian = np.sum((plus+minus)[:,1:],axis=1)/h**2
        constraints = -2*spatial_laplacian-np.sum(derivative[:,1:]**2,axis=1)+3*derivative[:,0]**2
        error = max(abs(inverse@constraints-target))
        assert error<0.35*previous
        previous = error
        print(f'One conformal spin history, h={h:.6f}: ten-component Einstein error {error:.8g}')


def main():
    tidal_frame_test()
    integer_clock_constraints()
    eta = np.diag([-1,1,1,1])
    g = SKEW.T@eta@SKEW
    flat_scalar,flat_tensor,_ = curvature(0.1,flat)
    assert abs(flat_scalar)<2e-10 and np.max(abs(flat_tensor))<2e-10
    spatial_area = np.array([SKEW[2,i]*SKEW[3,j]-SKEW[2,j]*SKEW[3,i] for i,j in PAIRS])
    print('20 independent sectional probes. Flat nonlinear chart, largest tensor residual:',np.max(abs(flat_tensor)))
    for model,source,expected,scalar in (
        ('de Sitter',de_sitter,0.7**2*exterior_metric(g),12*0.7**2),
        ('two-sphere times Minkowski plane',sphere_times_minkowski,0.63*np.outer(spatial_area,spatial_area),2*0.63)
    ):
        previous = float('inf')
        for h in (0.12,0.06,0.03,0.015):
            result,tensor,metric = curvature(h,source)
            error = max(np.max(abs(tensor-expected)),np.max(abs(metric-g)),abs(result-scalar))
            assert error<0.27*previous
            previous = error
            print(f'{model}, h={h:.3f}, scalar {result:.9f}, largest error {error:.3g}')
    b = 0.17
    exact = np.array([-3*b*b,-6*b,-1.5*b*b])
    previous = np.full(3,np.inf)
    for n in (24,48,96,192):
        value = sampled_flrw(n,b,0)
        db = sampled_flrw(n,b+1e-16j,0).imag/1e-16
        du = sampled_flrw(n,b,1e-16j).imag/1e-16
        errors = np.abs(np.array([value,db,du])-exact)
        assert np.all(errors<0.32*previous)
        previous = errors
        print(f'Metric spins, {n:3d} time nodes: mean action {value:.8f}, scale variation {db:.8f}, lapse variation {du:.8f}')
    local = -3*(1+b/2)*3*b*b/4
    errors = []
    for n in (48,96,192):
        response = rounded_lapse_response(n,b)
        errors.append(abs(response-local))
        print(f'Rounded spins, n={n:3d}: single-site temporal response {response:.8f}, continuum {local:.8f}')
    assert errors[-1]<errors[0]/8
    target = np.array([0,-64/27,-64/27])
    previous = np.inf
    for n in (48,96,192):
        rates = three_spatial_variations(n)
        error = max(abs(rates-target))
        assert error<0.3*previous
        previous = error
        print(f'Three spatial strain variations, n={n:3d}:',np.round(rates,7))


if __name__=='__main__':
    main()
