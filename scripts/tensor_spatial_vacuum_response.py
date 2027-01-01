"""Signed curvature response of a spatial oscillator and its canonical time evolution."""
from itertools import product

import numpy as np
import scipy.linalg as la
import torch

torch.set_default_dtype(torch.float64)
torch.set_num_threads(1)


def contact_density(area, width):
    """Probability density at the origin, for isotropic Gaussian detector blur."""
    root = np.asarray(la.sqrtm(area.T @ area), dtype=float)
    return np.sqrt(la.det(area) / la.det(np.eye(3) + width**2 * root))


def oscillator_readout():
    # Numerically integrate a normalized non-diagonal Gaussian, using its
    # sampled values and the detector window. The continuum normalization
    # and all powers of pi cancel in the ratio at fixed Cartesian resolution.
    area = np.array([[1.05,.12,.02],[-.05,1.18,-.08],[.04,.06,.91]])
    insertion = np.array([[.24,-.14,.03],[.01,-.2,.06],[-.04,.11,.17]])
    width = .32
    grid = np.arange(-6.,6.001,.12)
    points = np.stack(np.meshgrid(grid,grid,grid,indexing='ij'),axis=-1).reshape(-1,3)
    detector = np.exp(-np.sum(points**2,axis=1)/width**2)/width**3
    def sampled(a):
        # Euclidean imaginary-time Riccati flow for the oscillator width,
        # starting at unit width. No determinant or frequency enters the readout.
        q = np.eye(3)
        stiffness = a.T@a
        dt = .015
        for _ in range(650):
            mid = q + dt*(stiffness-q@q)/2
            q = q + dt*(stiffness-mid@mid)
        density = np.exp(-np.einsum('ni,ij,nj->n',points,q,points))
        return np.dot(detector,density)/np.sum(density)
    eta = .002
    observed=(sampled(area+eta*insertion)-sampled(area-eta*insertion))/eta
    expected=(contact_density(area+eta*insertion,width)-contact_density(area-eta*insertion,width))/eta
    np.testing.assert_allclose(observed,expected,rtol=2e-7)
    limit = np.sqrt(la.det(area))*np.trace(la.solve(area,insertion))
    estimates=[(contact_density(area+eta*insertion,w)-contact_density(area-eta*insertion,w))/eta
               for w in (.12,.06,.03)]
    assert abs(estimates[-1]-limit)<abs(estimates[0]-limit)/14
    print(f'oscillator signed contact {observed:.9f}, blurred analytic {expected:.9f}, sharp limit {limit:.9f}')


def microscopic_spins():
    """Exact finite spin blocks, including the remote pole of the spin sphere."""
    frequencies=np.array([.83,1.22,1.08])
    perturbation=np.array([.13,-.07,.21])
    eta,width=.004,.48
    reference=(contact_density(np.diag(frequencies+eta*perturbation),width)
               -contact_density(np.diag(frequencies-eta*perturbation),width))/eta
    errors=[]
    for r in (24,48,96,192):
        n=np.arange(r+1)
        lower=np.diag(np.sqrt(n[1:]*(1-(n[1:]-1)/r)),1)
        q=(lower+lower.T)/np.sqrt(2)
        p_im=(lower-lower.T)/np.sqrt(2)
        q2,p2=q@q,-p_im@p_im
        positions,axes=la.eigh(q)
        # The measured quantity is the same finite quadrature window
        # in both arms; the spin Hamiltonian receives the face stiffness.
        weights=np.exp(-(positions/width)**2)/width
        def response(gains):
            total=1.
            for gain in gains:
                h=(p2+gain**2*q2)/2+np.diag(n**2/r)
                _,vec=la.eigh(h,subset_by_index=(0,0))
                total*=weights@abs(axes.T@vec[:,0])**2
            return total
        measurement=(response(frequencies+eta*perturbation)-response(frequencies-eta*perturbation))/eta
        errors.append(abs(measurement-reference))
        print(f'finite spin capacity {r}: measured {measurement:.7f}, limit {reference:.7f}')
    assert errors[-1]<errors[0]/5


def lorentz_plaquette():
    """Orient a physical boost/rotation loop in the real four-vector representation."""
    eye=np.eye(3)
    j=np.zeros((3,4,4))
    boosts=np.zeros_like(j)
    for i in range(3):
        j[i,1:,1:]=np.cross(eye[i],eye).T
        boosts[i,0,1:]=boosts[i,1:,0]=eye[i]
    rng=np.random.default_rng(471)
    g,k,gx,kx=rng.normal(0,.28,(4,3,3))
    def link(point,a,h):
        rg=g[a]+np.sin((a+2)*point.sum())*gx[a]
        bk=k[a]+np.sin((a+1)*point.sum())*kx[a]
        return la.expm(h*(np.einsum('i,ijk->jk',rg,j)+np.einsum('i,ijk->jk',bk,boosts)))
    m,n=0,1
    expected=(n+2)*gx[n]-(m+2)*gx[m]+np.cross(g[m],g[n])-np.cross(k[m],k[n])
    errors=[]
    for h in (.04,.02,.01,.005):
        def edge(x,a):
            return link(x+h*eye[a]/2,a,h)
        face=edge(0,m)@edge(h*eye[m],n)@la.inv(edge(h*eye[n],m))@la.inv(edge(0,n))
        difference=(face-la.inv(face))/(2*h**2)
        measured=np.array([difference[3,2],difference[1,3],difference[2,1]])
        errors.append(la.norm(measured-expected))
    assert errors[-1]<errors[0]/7
    print(f'Lorentz plaquette errors: {errors}')


def deriv(f, axis, h):
    return (torch.roll(f,-1,axis)-torch.roll(f,1,axis))/(2*h)


def curl_rows(f, h):
    return torch.stack([deriv(f[..., (a+2)%3,:],(a+1)%3,h)-
                        deriv(f[..., (a+1)%3,:],(a+2)%3,h) for a in range(3)],dim=-2)


def cof(f):
    return torch.stack([torch.linalg.cross(f[...,(a+1)%3,:],f[...,(a+2)%3,:])
                        for a in range(3)],dim=-2)


def matrix_trace(f):
    return f.diagonal(dim1=-2,dim2=-1).sum(-1)


def rotation_flux(area, h):
    volume=torch.sqrt(torch.linalg.det(area))
    coframe=volume[...,None,None]*torch.linalg.inv(area).mT
    y=torch.linalg.solve(area,-curl_rows(coframe,h))
    gamma=coframe@(matrix_trace(y)[...,None,None]*torch.eye(3)/2-y.mT)
    return curl_rows(gamma,h)+cof(gamma)


def contact_action(area, boost, lapse, h, eta, boost_gain=1.):
    insertion=rotation_flux(area,h)-boost_gain**2*cof(boost)
    upper=torch.sqrt(torch.linalg.det(area+eta*insertion))
    lower=torch.sqrt(torch.linalg.det(area-eta*insertion))
    return (lapse*(upper-lower)).sum()*h**3/eta


def bracket_trial(n, boost_gain=1.):
    h=2*np.pi/n
    x,y,z=torch.meshgrid(*(torch.arange(n)*h for _ in range(3)),indexing='ij')
    s,c=torch.sin,torch.cos
    coframe=torch.eye(3).expand(n,n,n,3,3).clone()
    coframe[...,0,0]+=.06*s(x+z)
    coframe[...,1,1]+=.08*c(z-y)
    coframe[...,2,2]+=.04*s(y)
    coframe[...,0,1]+=.07*c(x-y)
    coframe[...,2,1]+=.03*s(x+z)
    area=cof(coframe).requires_grad_()
    k=torch.zeros_like(coframe)
    k[...,0,0]=.18*s(y)+.09*c(z)
    k[...,1,1]=.17*c(x)+.08*s(z)
    k[...,2,2]=.11*c(y)+.11*c(x)
    k[...,0,1]=k[...,1,0]=.09*s(x+y)
    k[...,1,2]=k[...,2,1]=.1*c(x-z)
    boost=(k@torch.linalg.inv(coframe).mT).requires_grad_()
    lapse=1+.12*s(y+z)+.09*c(x-z)
    other=.7+.21*c(x)+.11*c(y-z)
    def gradients(smear):
        action=contact_action(area,boost,smear,h,.0003,boost_gain)
        return torch.autograd.grad(action,(area,boost))
    ne,nk=gradients(lapse)
    me,mk=gradients(other)
    bracket=(nk*me-ne*mk).sum()/h**3
    derivative=lambda field:torch.stack([deriv(field,i,h) for i in range(3)],dim=-1)
    inverse=torch.linalg.inv(coframe@coframe.mT)
    vector=(inverse@(lapse[...,None]*derivative(other)-other[...,None]*derivative(lapse))[...,None])[...,0]
    dv=derivative(vector)
    lie=matrix_trace(dv)[...,None,None]*area-dv@area
    for i in range(3):
        lie=lie+vector[...,i,None,None]*deriv(area,i,h)
    target=-(boost*lie).sum()*h**3
    return bracket.item(),target.item()


def diagonal_flow(area, boost, h, eta):
    # Translational symmetry in x,y is imposed after defining the connection.
    # In this chart the compatible link has gamma_x=(0,a'/c,0),
    # gamma_y=(-b'/c,0,0). All three scale factors remain dynamical.
    v=torch.sqrt(torch.prod(area,dim=-1))
    scale=v[:,None]/area
    a,b,c=scale.T
    ga=deriv(a,0,h)/c
    gb=deriv(b,0,h)/c
    rot=torch.stack([deriv(gb,0,h),deriv(ga,0,h),ga*gb],dim=-1)
    bend=torch.roll(boost,1,-1)*torch.roll(boost,-1,-1)
    insert=rot-bend
    upper=torch.sqrt(torch.prod(area+eta*insert,dim=-1))
    lower=torch.sqrt(torch.prod(area-eta*insert,dim=-1))
    energy=(upper-lower).sum()*h/eta
    de,dk=torch.autograd.grad(energy,(area,boost),create_graph=True)
    return -dk/h,de/h


def collision_tide(n, left, right, eta):
    h=2*np.pi/n
    z=torch.arange(n)*h
    # Incoming unit-slope sine profiles. The scalar constraint fixes
    # the area second derivative at the event to -(left^2+right^2)/4.
    slope=right-left
    velocity=right+left
    p=slope*torch.sin(z)
    s=-(left**2+right**2)*(1-torch.cos(z))/4
    scale=torch.stack([torch.exp(s+p/2),torch.exp(s-p/2),torch.ones_like(z)],dim=-1)
    area=(torch.roll(scale,1,-1)*torch.roll(scale,-1,-1)).requires_grad_()
    # Momentum constraint fixes the derivative of the common expansion at zero.
    common=-slope*velocity*torch.sin(z)/4
    shape_velocity=velocity*torch.cos(z)/2
    kshape=torch.stack([common+shape_velocity,common-shape_velocity,torch.zeros_like(z)],dim=-1)
    boost=(scale*kshape).requires_grad_()
    def metric(e,k):
        scales=torch.sqrt(torch.prod(e,dim=-1))[:,None]/e
        return scales**2
    def rhs(e,k):
        return diagonal_flow(e,k,h,eta)
    inputs=area,boost
    de,dk=rhs(*inputs)
    def velocity(e,k):
        tangents=rhs(e,k)
        return torch.autograd.functional.jvp(metric,(e,k),tangents,create_graph=True)[1]
    q=metric(*inputs).detach()
    qt,qtt=torch.autograd.functional.jvp(velocity,inputs,(de,dk))
    # Riemann at the event from the generated metric, in synchronous time.
    # R_titi=-q_tt/2+q_t^2/(4q). K_ij=q_t/2. The coordinate x ray has
    # unit speed at the event. Spatial sectional curvatures are those of
    # the diagonal warped metric dz^2+a^2 dx^2+b^2 dy^2 on the input slice.
    ax,by=scale[:,0],scale[:,1]
    rx_y= -deriv(ax,0,h)[0]*deriv(by,0,h)[0] + qt[0,0]*qt[0,1]/4
    rx_z= -deriv(deriv(ax,0,h),0,h)[0]+qt[0,0]*qt[0,2]/4
    electric=-qtt[0]/2+qt[0]**2/(4*q[0])
    return np.array([float(electric[1]+rx_y),float(electric[2]+rx_z)])


def matter_clocks():
    # Fourier-conjugate windows in the same exact finite-spin vacuum.
    gains=(1.4,1.25,1.04)
    v=np.sqrt(np.prod(gains))
    for r in (64,192,384):
        n=np.arange(r+1)
        lower=np.diag(np.sqrt(n[1:]*(1-(n[1:]-1)/r)),1)
        q=(lower+lower.T)/np.sqrt(2)
        p=(lower-lower.T)/np.sqrt(2)
        x,basis=la.eigh(q)
        width=.34
        weight=np.exp(-(x/width)**2)/width
        pair=np.ones(2)
        for a in gains:
            _,ground=la.eigh((-p@p+a*a*q@q)/2+np.diag(n**2/r),subset_by_index=(0,0))
            state=ground[:,0]
            pair*=np.array([weight@abs(basis.T@state)**2,
                            weight@abs(basis.T@((1j)**n*state))**2])
    blur_q=v/np.sqrt(np.prod(1+width**2*np.array(gains)))
    blur_p=1/v/np.sqrt(np.prod(1+width**2/np.array(gains)))
    np.testing.assert_allclose(pair,[blur_q,blur_p],rtol=.003)
    # A detector with checkerboard lapse exercises an exact obstruction to
    # imposing the pointwise continuum bracket on every lattice mode.
    n=32
    z=2*np.pi*np.arange(n)/n
    h=2*np.pi/n
    alt=(-1.)**np.arange(n)
    derivative=lambda x:(np.roll(x,-1)-np.roll(x,1))/(2*h)
    chi=np.sin(2*z)
    dchi=derivative(chi)
    vector=derivative(alt)
    actual=derivative(alt*dchi)-alt*derivative(dchi)
    assert np.max(abs(vector))==0 and np.linalg.norm(actual)>10
    np.testing.assert_allclose(actual,-2*alt*derivative(dchi))
    print(f'same-vacuum matter windows {pair}, calibrated windows {[blur_q,blur_p]}; '
          f'checkerboard bracket defect {np.max(abs(actual)):.5f}')


def checks():
    oscillator_readout()
    microscopic_spins()
    lorentz_plaquette()
    matter_clocks()
    errors=[]
    for n in (8,16,32):
        value,target=bracket_trial(n)
        errors.append(abs(value-target))
        print(f'3D lapse bracket n={n}: measured {value:.7f}, geometric {target:.7f}, error {errors[-1]:.3g}')
    assert abs(target)>.5 and errors[-1]<errors[0]/10
    wrong,geometric=bracket_trial(20,boost_gain=.8)
    assert abs(wrong/geometric-.64)<.035
    target=np.array([-1.5,1.5])
    errors=[]
    strength=.026
    for n in (32,64,128):
        mixed=sum(l*r*collision_tide(n,l*strength,r*strength,.002)
                  for l,r in product((1,-1),repeat=2))/(4*strength**2)
        errors.append(la.norm(mixed-target))
        print(f'autonomous wave crossing n={n}: {mixed}, error {errors[-1]:.3g}')
    assert errors[-1]<.015 and errors[-1]<errors[0]/10


if __name__=='__main__':
    checks()
