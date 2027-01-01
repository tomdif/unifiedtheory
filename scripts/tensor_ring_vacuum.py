"""Stationary four-site vacuum, frame commutators and the spatial clock response."""
from itertools import combinations, product

import numpy as np
from scipy.linalg import expm
from scipy.optimize import root
import sympy as sy


PIN = 47/21
CURRENT = 42/589


def hopping_ring(edges,polar,pin):
    """Four hopping matrices with a spin pin on site zero."""
    width = len(edges[0])
    external = width//4
    result = np.zeros((4*width,4*width),complex)
    for i,edge in enumerate(edges):
        j = (i+1)%4
        first,second = slice(i*width,(i+1)*width),slice(j*width,(j+1)*width)
        result[first,second] = -edge
        result[second,first] = -edge.conj().T
    result[:width,:width] -= pin*np.kron(np.outer(polar,polar.conj()),np.eye(external))
    return result


def molecule(a,b,angle,polar,flux):
    ua,ub = expm(angle*a),expm(angle*b)
    return hopping_ring((ua,ub,ua.conj().T,np.exp(1j*flux)*ub.conj().T),polar,PIN)


def pin_test():
    energy,flux,d = sy.symbols('E theta d',real=True)
    matrix = sy.zeros(4)
    for i in range(3):
        matrix[i,i+1] = matrix[i+1,i] = -1
    matrix[3,0],matrix[0,3] = -sy.exp(sy.I*flux),-sy.exp(-sy.I*flux)
    matrix[0,0] = -d
    polynomial = energy**4-4*energy**2+2-2*sy.cos(flux)+d*(energy**3-2*energy)
    assert sy.simplify(matrix.charpoly(energy).as_expr().subs(
        matrix.charpoly(energy).gen,energy)-polynomial) == 0
    point = {energy:-3,flux:sy.pi/2,d:sy.Rational(47,21)}
    assert polynomial.subs(point)==0
    assert (-sy.diff(polynomial,flux)/sy.diff(polynomial,energy)).subs(point)==sy.Rational(42,589)
    unbiased = {energy:-3,flux:0,d:sy.Rational(15,7)}
    assert polynomial.subs(unbiased)==0 and sy.diff(polynomial,flux).subs(unbiased)==0
    half_curvature = -sy.diff(polynomial,flux,2)/(2*sy.diff(polynomial,energy))
    assert half_curvature.subs(unbiased)==sy.Rational(7,213)


def bands():
    rng = np.random.default_rng(748)
    def skew():
        m = rng.normal(size=(4,4))
        return (m-m.T)/2
    v = (np.eye(4)[0]+1j*np.eye(4)[2])/np.sqrt(2)
    a,b = skew(),skew()
    target = CURRENT*(a@b-b@a)[0,2]
    errors = []
    for angle in (.08,.04,.02,.01):
        shifts = [np.linalg.eigvalsh(molecule(a,b,x,v,np.pi/2))[0]+3
                  for x in (angle,-angle)]
        errors.append(abs(sum(shifts)/(2*angle**2)-target))
    assert max(np.array(errors[1:])/errors[:-1]) < .26
    print(f"Absolute spin-ring susceptibility {target:.9f}, final error {errors[-1]:.3g}")

    # Opposite chiral pins and fluxes cancel the slow-operator commutator piece.
    x,z = np.array([[0,1],[1,0]]),np.diag([1,-1])
    aa = np.kron(a,x)+np.kron(skew(),z/2)
    bb = np.kron(b,z)+np.kron(skew(),np.eye(2)+x/3)
    zero = np.zeros_like(aa)
    def compression(polar,sign):
        h0 = molecule(zero,zero,0.,polar,sign*np.pi/2)
        vals,basis = np.linalg.eigh(h0)
        high = basis[:,2:]
        pin_orbital = -np.diag([PIN,0.,0.,0.]).astype(complex)
        for i in range(3):
            pin_orbital[i,i+1] = pin_orbital[i+1,i] = -1
        pin_orbital[3,0],pin_orbital[0,3] = -1j*sign,1j*sign
        orb = np.linalg.eigh(pin_orbital)[1][:,0]
        embed = np.kron(np.kron(orb,polar)[:,None],np.eye(2))
        np.testing.assert_allclose(h0@embed,-3*embed,atol=3e-14)
        resolvent = (high/(vals[2:]+3))@high.conj().T
        # Taylor coefficients of the original four bonds, before changing frame.
        coeffs = [np.zeros_like(h0),np.zeros_like(h0)]
        for i,gen in enumerate((aa,bb,-aa,-bb)):
            j = (i+1)%4
            sl,sr = slice(8*i,8*i+8),slice(8*j,8*j+8)
            twist = 1 if i<3 else 1j*sign
            for matrix,term in zip(coeffs,(gen,gen@gen/2)):
                matrix[sl,sr] = -twist*term
                matrix[sr,sl] = matrix[sl,sr].conj().T
        first,second = coeffs
        np.testing.assert_allclose(embed.conj().T@first@embed,0,atol=1e-14)
        actual = embed.conj().T@(second-first@resolvent@first)@embed
        spin = np.kron(polar[:,None],np.eye(2))
        expected = -1j*sign*CURRENT*spin.conj().T@(aa@bb-bb@aa)@spin
        np.testing.assert_allclose(actual,expected,atol=2e-14)
        return actual
    avg = (compression(v,1)+compression(v.conj(),-1))/2
    bracket = (aa@bb-bb@aa).reshape(4,2,4,2)
    sym_product = CURRENT*(bracket[0,:,2,:]-bracket[2,:,0,:])/2
    np.testing.assert_allclose(avg,sym_product,atol=2e-14)
    print("Noncommuting slow doublet: direct excited-state elimination reproduces the symmetrized operator")


def closure(coframe,derivative):
    """derivative[...,mu,a,nu] is the coordinate derivative of e^a_nu."""
    inv = np.linalg.inv(coframe)
    curl = derivative.swapaxes(-2,-3)-derivative.transpose(
        *range(derivative.ndim-3),derivative.ndim-2,derivative.ndim-1,derivative.ndim-3)
    t = np.einsum('...mb,...nc,...amn->...abc',inv,inv,curl,optimize=True)
    leading = list(range(t.ndim-3))
    i,j,k = range(t.ndim-3,t.ndim)
    omega = (t+t.transpose(*leading,k,i,j)-t.transpose(*leading,j,k,i))/2
    np.testing.assert_allclose(omega+omega.swapaxes(-3,-2),0,atol=1e-12)
    np.testing.assert_allclose(omega-omega.swapaxes(-2,-1),t,atol=1e-12)
    return np.moveaxis(omega,-1,-3)


def contraction(omega):
    result = 0.
    for a,b in combinations(range(4),2):
        first,second = omega[...,a,:,:],omega[...,b,:,:]
        result += 2*np.sum(first[...,a,:]*second[..., :,b]-second[...,a,:]*first[..., :,b],axis=-1)
    return result


def commutator_word(u,v):
    return u@v@u.conj().T@v.conj().T


def signed_plane_word(first,second,angle):
    """Signed permutations of the 01 plane project the leading link onto its oriented component."""
    external = len(first)//4
    word = commutator_word(expm(angle*first/np.sqrt(8)),expm(angle*second/np.sqrt(8)))
    link = np.eye(len(first))
    for swap,sign0,sign1 in product((False,True),(-1,1),(-1,1)):
        frame = np.diag([sign0,sign1,1,1])
        if swap:
            frame = frame[[1,0,2,3]]
        frame = np.kron(frame,np.eye(external))
        orientation = (-1 if swap else 1)*sign0*sign1
        link = link@frame@(word if orientation==1 else word.conj().T)@frame.T
    return link


def squares():
    eye = np.eye(4)
    polar = (eye[0]+1j*eye[1])/np.sqrt(2)
    def generator(i,j):
        pair = np.outer(eye[i],eye[j])
        return pair-pair.T
    a = generator(0,2)+.3*generator(0,3)
    b = generator(2,1)+.7*generator(0,2)
    c = generator(0,3)+.2*generator(1,2)
    d = -.4*generator(3,1)+.25*generator(2,3)
    density = (a@b-b@a+c@d-d@c)[0,1]
    target = (7/213)*density**2
    errors = []
    for angle in (.24,.12,.06):
        values = []
        for s in (angle,-angle):
            link = signed_plane_word(a,b,s)@signed_plane_word(c,d,s)
            h = hopping_ring((eye,eye,eye,link),polar,15/7)
            values.append((np.linalg.eigvalsh(h)[0]+3)/s**4)
        errors.append(abs(np.mean(values)-target))
    assert max(np.array(errors[1:])/errors[:-1]) < .31
    print(f"Local scalar square: susceptibility {target:.9f}, final error {errors[-1]:.3g}")

    # The second commutator uses two incompatible slow readings. Measure its
    # square directly in the low doublet of a 32-dimensional unbiased ring.
    x,z = np.array([[0,1],[1,0]]),np.diag([1,-1])
    u,v = generator(0,2),generator(2,1)
    def comparator(s,slow):
        return signed_plane_word(np.kron(u,slow),np.kron(v,np.eye(2)),s)
    unit = np.eye(8)
    errors = []
    for s in (.45,.34,.26):
        link = commutator_word(comparator(s,x),comparator(s,z))
        h = hopping_ring((unit,unit,unit,link),polar,15/7)
        values = (np.linalg.eigvalsh(h)[:2]+3)/s**8
        errors.append(np.max(abs(values-4*7/213)))
    assert max(np.array(errors[1:])/errors[:-1]) < .65
    print(f"Nested commutator square: doublet susceptibility {28/213:.9f}, final error {errors[-1]:.3g}")


def spatial_clock():
    errors = []
    local_errors = []
    for n in (14,28,56):
        spacing = 2*np.pi/n
        x,y = np.meshgrid(np.arange(n)*spacing,np.arange(n)*spacing,indexing='ij')
        f = .21*np.cos(x)+.14*np.cos(y)+.08*np.sin(x+y)
        lap = -.21*np.cos(x)-.14*np.cos(y)-.16*np.sin(x+y)
        grad2 = (-.21*np.sin(x)+.08*np.cos(x+y))**2+(-.14*np.sin(y)+.08*np.cos(x+y))**2
        lapse = 1.15+.27*np.cos(x)+.08*np.sin(2*y)
        # A different orientation of the orthonormal rods at each point.
        def rot(theta,i,j):
            field = np.broadcast_to(np.eye(3),(*x.shape,3,3)).copy()
            field[...,i,i] = field[...,j,j] = np.cos(theta)
            field[...,i,j],field[...,j,i] = -np.sin(theta),np.sin(theta)
            return field
        triad = (rot(.32*np.sin(x+y),0,1)@rot(.25*np.cos(2*y-x),1,2))*np.exp(f)[...,None,None]
        coframe = np.zeros((*x.shape,4,4))
        coframe[...,0,0],coframe[...,1:,1:] = lapse,triad
        derivative = np.zeros((*x.shape,4,4,4))
        for a in (0,1):
            derivative[...,a+1,:,:] = (np.roll(coframe,-1,axis=a)-np.roll(coframe,1,axis=a))/(2*spacing)
        gamma = closure(coframe,derivative)
        velocity = np.zeros_like(gamma)
        shear = np.array([[.1,.2,0],[.2,-.1,.05],[0,.05,.15]])*np.cos(x)[...,None,None]
        velocity[...,1:,0,1:],velocity[...,1:,1:,0] = shear,-shear
        volume = np.linalg.det(coframe)
        ring = volume*(contraction(gamma+velocity)+contraction(gamma-velocity))/2
        extrinsic = np.trace(shear@shear,axis1=-2,axis2=-1)-np.trace(shear,axis1=-2,axis2=-1)**2
        scalar = np.exp(-2*f)*(-4*lap-2*grad2)
        goal = volume*(extrinsic-scalar)
        spatial = gamma.copy()
        spatial[...,0,:,:] = 0
        spatial_volume = volume/lapse
        local = spatial_volume*(contraction(spatial)+extrinsic)
        omega = spatial[...,1:,1:,1:]
        divergence_flux = 2*spatial_volume[...,None]*np.einsum(
            '...ij,...ljl->...i',np.linalg.inv(triad),omega)
        for axis in (0,1):
            component = divergence_flux[...,axis]
            local -= (np.roll(component,-1,axis)-np.roll(component,1,axis))/(2*spacing)
        np.testing.assert_allclose(np.mean(ring),np.mean(lapse*local),atol=2e-14)
        local_errors.append(np.sqrt(np.mean((local-goal/lapse)**2)))
        error = abs(np.mean(ring-goal))
        errors.append(error)
        if n==56:
            only_space = gamma.copy()
            only_space[...,0,:,:] = 0
            missing_clock = abs(np.mean(volume*(contraction(only_space)+extrinsic)-goal))
            assert missing_clock > 30*error
    assert max(np.array(errors[1:])/errors[:-1]) < .28
    assert local_errors[1] < .4*local_errors[0] and local_errors[2] < .29*local_errors[1]
    print("Variable clock and rotated coframe: errors",errors,"omitting the clock connection:",missing_clock)
    print("Local scalar density RMS errors",local_errors)


def lapse_bracket():
    """Differentiate the ring potential itself; compare its bracket to a spatial pullback."""
    errors = []
    for n in (18,36,72):
        spacing = 2*np.pi/n
        x,y = np.meshgrid(np.arange(n)*spacing,np.arange(n)*spacing,indexing='ij')
        def derivative(field,axis):
            return (np.roll(field,-1,axis=axis)-np.roll(field,1,axis=axis))/(2*spacing)
        triad = np.broadcast_to(np.eye(3),(*x.shape,3,3)).copy()
        triad[...,0,0] += .16*np.cos(x)
        triad[...,1,1] -= .12*np.sin(x+y)
        triad[...,2,2] += .13*np.cos(y)
        triad[...,1,0] = .11*np.cos(y-x)
        extrinsic = np.zeros_like(triad)
        extrinsic[...,0,0] = .13*np.sin(x+y)
        extrinsic[...,1,1] = .17*np.cos(x)
        extrinsic[...,2,2] = -.25*np.cos(x)
        extrinsic[...,0,1] = extrinsic[...,1,0] = .12*np.cos(y)
        lapse = 1+.2*np.cos(x)+.09*np.sin(y)
        other = 1+.25*np.sin(x)+.19*np.cos(y-x)
        def potential(e,clock):
            coframe = np.zeros((*x.shape,4,4),dtype=e.dtype)
            coframe[...,0,0],coframe[...,1:,1:] = clock,e
            jet = np.zeros((*x.shape,4,4,4),dtype=e.dtype)
            for axis in (0,1):
                jet[...,axis+1,:,:] = derivative(coframe,axis)
            volume = np.sum(e[...,0,:]*np.cross(e[...,1,:],e[...,2,:]),axis=-1)
            return np.mean(clock*volume*contraction(closure(coframe,jet)))
        delta = extrinsic@triad
        step = 1e-18
        bracket = (potential(triad+1j*step*other[...,None,None]*delta,lapse).imag
                   -potential(triad+1j*step*lapse[...,None,None]*delta,other).imag)/step

        def transpose(m):
            return m.swapaxes(-2,-1)
        metric = transpose(triad)@triad
        inv = np.linalg.inv(triad)
        trace = np.trace(extrinsic,axis1=-2,axis2=-1)
        momentum = np.linalg.det(triad)[...,None,None]*(
            inv@(extrinsic-trace[...,None,None]*np.eye(3))@transpose(inv))
        one_form = np.stack([lapse*derivative(other,a)-other*derivative(lapse,a)
                             for a in (0,1)]+[np.zeros_like(x)],axis=-1)
        shift = np.einsum('...ij,...j->...i',np.linalg.inv(metric),one_form)
        lie = np.zeros_like(metric)
        for axis in (0,1):
            lie += shift[...,axis,None,None]*derivative(metric,axis)
            change = np.einsum('...i,...ij->...j',derivative(shift,axis),metric)
            lie[...,axis,:] += change
            lie[...,:,axis] += change
        target = np.mean(np.sum(momentum*lie,axis=(-2,-1)))
        errors.append(abs(bracket-target))
    assert abs(target) > .003
    assert max(np.array(errors[1:])/errors[:-1]) < .30
    print("Two variable lapses: bracket, spatial pullback, errors",bracket,target,errors)


def edge_comparison():
    """Test the zero-energy alternating mode and the local oriented-edge replacement."""
    n = 8
    spacing = 2*np.pi/n
    indices = np.indices((n,n,n))
    x,y,z = spacing*indices
    clock = 1+.23*np.cos(x)+.08*np.sin(y+z)
    alternating = 1+.15*(-1.)**indices.sum(axis=0)
    for factor in (alternating,alternating+.09*np.sin(x-y)+.1*np.cos(z)):
        coframe = factor[...,None,None]*np.eye(4)
        coframe[...,0,0] = clock
        readings = []
        for orientation in (None,*product((-1,1),repeat=3)):
            jet = np.zeros((*x.shape,4,4,4))
            for axis in range(3):
                if orientation is None:
                    slope = (np.roll(coframe,-1,axis)-np.roll(coframe,1,axis))/(2*spacing)
                else:
                    sign = orientation[axis]
                    slope = sign*(np.roll(coframe,-sign,axis)-coframe)/spacing
                jet[...,axis+1,:,:] = slope
            reading = np.mean(clock*factor**3*contraction(closure(coframe,jet)))
            readings.append(reading)
        lap = sum((np.roll(factor,1,i)+np.roll(factor,-1,i)-2*factor)/spacing**2
                  for i in range(3))
        grad2 = sum(((np.roll(factor,sign,i)-factor)/spacing)**2
                    for i in range(3) for sign in (-1,1))/2
        density = 4*lap-2*grad2/factor
        np.testing.assert_allclose(np.mean(readings[1:]),np.mean(clock*density),atol=5e-14)
        if factor is alternating:
            assert abs(readings[0]) < 1e-14 and np.mean(density)<-.5
            print("Alternating coframe, centered and oriented-edge responses:",
                  readings[0],np.mean(readings[1:]))


def endpoint_vacuum():
    """Recover all 24 connection angles by equalizing the two paths to each corner."""
    planes = tuple(combinations(range(4),2))
    def rods(point):
        _,x,y,z = point
        e = np.diag([1.1+.2*np.cos(x),1.+.19*np.sin(y),1.,1.+.13*np.cos(x-z)])
        e[1,2],e[2,3] = .27*np.sin(z+y),.16*np.cos(x)
        angle = .22*np.sin(x+z)
        turn = np.eye(4,dtype=e.dtype)
        turn[1,1] = turn[2,2] = np.cos(angle)
        turn[1,2],turn[2,1] = -np.sin(angle),np.sin(angle)
        return turn@e
    point = np.array([0.,.31,-.22,.47])
    e = rods(point)
    eye = np.eye(4)
    derivative = np.array([rods(point+1e-18j*d).imag/1e-18 for d in eye])
    target = np.einsum('cm,cab->mab',e,closure(e,derivative))
    def generators(coefficients):
        angles = np.zeros((4,4,4))
        for j,(a,b) in enumerate(planes):
            angles[:,a,b] = coefficients.reshape(4,6)[:,j]
            angles[:,b,a] = -angles[:,a,b]
        return angles
    errors = []
    for h in (.12,.06,.03,.015):
        neighbors = [rods(point+h*d) for d in eye]
        def mismatch(coefficients):
            turns = expm(h*generators(coefficients))
            endpoints = [e[:,m]+turns[m]@neighbors[m][:,n]
                         -e[:,n]-turns[n]@neighbors[n][:,m] for m,n in planes]
            return np.concatenate(endpoints)/h
        fit = root(mismatch,np.zeros(24),tol=1e-10)
        assert fit.success and max(abs(mismatch(fit.x)))<2e-13
        errors.append(np.linalg.norm(generators(fit.x)-target))
    assert max(np.array(errors[1:])/errors[:-1]) < .52
    print("Six oscillator endpoint comparisons: connection errors",errors)


def positive_clock():
    """Check the exact ground-state transform and endpoint selection of a finite clock."""
    rng = np.random.default_rng(813)
    def unitary(width):
        matrix = rng.normal(size=(width,width))+1j*rng.normal(size=(width,width))
        return np.linalg.qr(matrix)[0]
    edges = [unitary(8) for _ in range(4)]
    polar = np.array([1,1j,0,0])/np.sqrt(2)
    pin = np.kron(np.outer(polar,polar.conj()),np.eye(2))
    weights = [7,3,2,3]
    exact = np.zeros((32,32),complex)
    for i,u in enumerate(edges):
        j = (i+1)%4
        gradient = np.zeros((8,32),complex)
        gradient[:,8*i:8*(i+1)] = np.eye(8)/weights[i]
        gradient[:,8*j:8*(j+1)] = -u/weights[j]
        exact += weights[i]*weights[j]*gradient.conj().T@gradient
    exact[:8,:8] += (15/7)*(np.eye(8)-pin)
    np.testing.assert_allclose(exact,hopping_ring(edges,polar,15/7)+3*np.eye(32),atol=3e-14)

    # Two noncommuting zero-flux holonomies, with a positive irreducible
    # minimum. Input and vacuum evolve together along the path.
    slow = np.eye(2)
    generators = [np.diag([0.,.9]),np.array([[.23,.18],[.18,-.37]])]
    defect = np.zeros((2,2),complex)
    for reading in generators:
        jump = expm(1j*reading)-slow
        defect += jump.conj().T@jump
    readouts,basis = np.linalg.eigh(defect)
    assert readouts[0]>.04
    length = 9
    clock = np.zeros((2*length,2*length),complex)
    transport = [slow]
    for n in range(length-1):
        link = unitary(2)
        transport.append(link@transport[-1])
        change = np.zeros((2,2*length),complex)
        change[:,2*n:2*n+2] = -link
        change[:,2*n+2:2*n+4] = slow
        clock += change.conj().T@change
    clock[:2,:2] += length*defect
    spectrum,states = np.linalg.eigh(clock)
    lap = np.diff(np.eye(length),axis=0)
    endpoint = np.diag([length]+[0]*(length-1))
    predicted = np.concatenate([np.linalg.eigvalsh(lap.T@lap+mu*endpoint) for mu in readouts])
    np.testing.assert_allclose(spectrum,np.sort(predicted),atol=2e-14)
    for state,u in zip(states[:,0].reshape(length,2),transport):
        overlap = abs(np.vdot(state/np.linalg.norm(state),u@basis[:,0]))
        np.testing.assert_allclose(overlap,1.,atol=2e-13)
    print("Unbiased ring positive-square identity and all nine conditional clock vacua verified")


if __name__ == '__main__':
    pin_test()
    bands()
    squares()
    spatial_clock()
    lapse_bracket()
    edge_comparison()
    endpoint_vacuum()
    positive_clock()
