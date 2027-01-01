"""Static and real-time TT coefficients of a single positive Gaussian transfer."""

import numpy as np
from scipy.optimize import brentq


def model(side, mass):
    axis = np.arange(side)*2*np.pi/side
    u, v = np.meshgrid(axis, axis, indexing='ij')
    bonds = np.array([1-np.cos(u),1-np.cos(v),1-np.cos(v-u)])
    directions = np.array([[1.,0.],[.5,np.sqrt(3)/2],[-.5,np.sqrt(3)/2]])
    plus = np.diag([1.,-1.])/np.sqrt(2)
    cross = np.array([[0.,1.],[1.,0.]])/np.sqrt(2)
    def vertex(h,order):
        weight = np.einsum('ri,ij,rj->r',directions,h,directions)
        return 4/3*np.einsum('r,rij->ij',(-2*weight)**order,bonds)[:,:,None]
    stiffness = mass**2+4/3*bonds.sum(axis=0)
    return (stiffness[:,:,None]+2*(1-np.cos(axis)), [vertex(h,1) for h in (plus,cross)],
            [vertex(h,2) for h in (plus,cross)],axis)


def coefficients(stiffness, vertex, axis, step):
    omega = np.sqrt(stiffness)
    s2 = (step*omega/2)**2
    energy = 2*np.arcsinh(step*omega/2)/step if step else omega
    # Inertia from the physical ground Gaussian width omega/sqrt(1+s2).
    inertia_density = vertex**2/(64*stiffness**2*(1+s2)**2*energy)
    inertia = np.mean(inertia_density)
    sampled = np.mean(inertia_density*(step*energy)/np.tanh(step*energy)) if step else inertia
    third = (3+8*s2+8*s2*s2)/(16*omega**5*(1+s2)**2.5)
    spatial = np.mean(vertex**2*np.cos(axis)*third)/12
    return np.array([inertia,spatial,sampled])


def scalar_speed2(mass, step):
    if not step or not mass:
        return 1.
    s = step*mass/2
    return np.arcsinh(s)/(s*np.sqrt(1+s*s))


def check_static_perturbation():
    # Fix transverse momentum and compare exact finite-volume vacuum energies.
    side, eps, step = 16,.002,.7
    axial = np.arange(side)*2*np.pi/side
    t = np.roll(np.eye(side),1,axis=0)
    a0 = 2.3*np.eye(side)-t-t.T
    h = np.diag(np.cos(2*axial))
    def f(a):
        return np.arcsinh(step*np.sqrt(a)/2)/step
    def fp(a):
        return 1/(4*np.sqrt(a)*np.sqrt(1+step**2*a/4))
    vals, basis = np.linalg.eigh(a0)
    gap = vals[:,None]-vals[None,:]
    divided = np.zeros_like(gap)
    mask = abs(gap)>1e-10
    divided[mask] = ((fp(vals)[:,None]-fp(vals)[None,:])[mask]/gap[mask])
    c = step**2/4
    second = -(1+2*c*vals)/(8*(vals+c*vals**2)**1.5)
    divided[~mask] = np.broadcast_to(second[:,None],gap.shape)[~mask]
    hessian = np.sum(divided*abs(basis.T@h@basis)**2)
    direct = (sum(f(np.linalg.eigvalsh(a0+eps*h)))+sum(f(np.linalg.eigvalsh(a0-eps*h)))
              -2*sum(f(vals)))/eps**2
    np.testing.assert_allclose(direct,hessian,rtol=6e-6)


def check_transfer_width():
    # An independent finite oscillator matrix computes the true T ground
    # eigenvector, gap, and derivative response without a path integral.
    from scipy.linalg import expm
    dim, stiffness, step = 42,2.3,.74
    lower = np.diag(np.sqrt(np.arange(1,dim)),1)
    x = (lower+lower.T)/np.sqrt(2)
    p = (lower-lower.T)/(1j*np.sqrt(2))
    free_half = expm(-step*(p@p)/4)
    def solve(b):
        t = free_half@expm(-step*b*(x@x)/2)@free_half
        vals,basis = np.linalg.eigh(t)
        return vals[::-1],basis[:,::-1]
    vals,v = solve(stiffness)
    energy = 2*np.arcsinh(step*np.sqrt(stiffness)/2)/step
    width = np.sqrt(stiffness/(1+step**2*stiffness/4))
    np.testing.assert_allclose(-np.log(vals[1:3]/vals[0])/step,[energy,2*energy],rtol=1e-10)
    np.testing.assert_allclose(np.vdot(v[:,0],x@x@v[:,0]),1/(2*width),rtol=1e-10)
    eps = 1e-5
    ground = []
    for b in (stiffness-eps,stiffness+eps):
        _,modes = solve(b)
        phase = np.vdot(v[:,0],modes[:,0])
        ground.append(modes[:,0]*np.conj(phase)/abs(phase))
    matrix_inertia = abs(np.vdot(v[:,2],(ground[1]-ground[0])/(2*eps)))**2/(2*energy)
    exact = 1/(64*stiffness**2*(1+step**2*stiffness/4)**2*energy)
    np.testing.assert_allclose(matrix_inertia,exact,rtol=1e-8)


def run(side, mass):
    stiffness, vertices, contacts, axial = model(side,mass)
    # Fourier sums per transverse primitive cell, with both polarizations normalized to one.
    def first(step):
        return coefficients(stiffness,vertices[0],axial,step)
    def mismatch(step):
        inertia, space, _ = first(step)
        return space/inertia-scalar_speed2(mass,step)
    root = brentq(mismatch,0,1)
    for step in (0.,root,1.):
        measured = first(step)
        other = coefficients(stiffness,vertices[1],axial,step)
        np.testing.assert_allclose(measured,other,atol=4e-15)
        inertia, space, sampled = measured
        if step==0:
            assert space < inertia
        elif step==1:
            np.testing.assert_allclose(space,sampled,rtol=2e-5)
            assert sampled>inertia
        else:
            np.testing.assert_allclose(space/inertia,scalar_speed2(mass,step),rtol=1e-12)
        print(f'{side}³ m={mass} dt={step:.8f}: I={inertia:.9f}, S={space:.9f}, '
              f'I_sample={sampled:.9f}, c_T²={space/inertia:.7f}, c_scalar²={scalar_speed2(mass,step):.7f}')
    c = root**2/4
    g = stiffness*(1+c*stiffness)
    fp = 1/(4*np.sqrt(g))
    fpp = -(1+2*c*stiffness)/(8*g**1.5)
    hessians = [np.mean(fpp*v*v+fp*w) for v,w in zip(vertices,contacts)]
    np.testing.assert_allclose(hessians,[.280810985]*2,rtol=2e-7)
    print(f'At matching step, per-cell homogeneous shear Hessian {hessians[0]:.9f}')
    return root


if __name__=='__main__':
    check_static_perturbation()
    check_transfer_width()
    coarse = run(40,.4)
    fine = run(64,.4)
    assert abs(coarse-fine)<2e-6
