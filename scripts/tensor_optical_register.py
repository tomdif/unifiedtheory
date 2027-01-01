"""Test optical focusing from swap fluctuations and collisions of two null spin records."""
import numpy as np
import scipy.linalg as la
from scipy.integrate import solve_ivp

from tensor_squeezed_plane import precision, shear


def optical_channel():
    def curve(u):
        return .28*np.sin(np.pi*u)**4*np.exp(1j*(2.6*u+.1))
    def potential(u):
        sn, cs = np.sin(np.pi*u), np.cos(np.pi*u)
        derivative = .28*(4*np.pi*sn**3*cs+2.6j*sn**4)
        return abs(derivative)**2/(1-abs(curve(u))**2)**2
    sol = solve_ivp(lambda u, y: [y[1],-potential(u)*y[0]], (0,1), [1.,0.],
                    rtol=2e-12, atol=2e-14, dense_output=True)
    assert sol.success
    target = sol.y[:,-1]
    assert target[0] > .5 and target[1] < -.1

    def stats(n, replicas):
        h = 1/n
        z = curve(np.linspace(0,1,n+1))
        delta = abs(np.diff(z))**2/((1-abs(z[:-1])**2)*(1-abs(z[1:])**2))
        loss = delta/(1+delta)
        mean = np.array([1.,0.])
        second = np.outer(mean,mean)
        noise_direction = np.outer([h,1.], [h,1.])
        for off in loss:
            a, variance = off/h, off*(2-off)/(replicas*h*h)
            drift = np.array([[1-h*a,h],[-a,1.]])
            second = drift@second@drift.T + variance*second[0,0]*noise_direction
            mean = drift@mean
        width = np.sqrt(max(0., second[1,1]-mean[1]**2))
        no_kick = np.exp(replicas*np.sum(np.log1p(-loss/2)))
        return mean, width, no_kick

    print(f'nonaligned single-wave target radius and exit slope {target}')
    for n in (32,128,512):
        fixed, critical, dense = [stats(n,q) for q in (4,n,n*n)]
        print(f'  {n} cells, velocity widths {fixed[1]:.6f}, {critical[1]:.6f}, '
              f'{dense[1]:.6f}; no-kick probabilities {fixed[2]:.5f}, {critical[2]:.5f}')
    assert la.norm(dense[0]-target)<.002
    assert fixed[2]>.995 and .70<critical[2]<.99
    assert dense[1]<critical[1]/17

    # Independent Ricci curvature from the actual transverse 2x2 matrix jet.
    # The only possible nonzero component in this Rosen chart is R_uu.
    at = .43
    def optical_ricci(multiplier):
        competitor = solve_ivp(lambda u, y: [y[1], -multiplier*potential(u)*y[0]],
                               (0,1), [1.,0.], rtol=1e-13, atol=1e-15, dense_output=True)
        def transverse(u):
            z = curve(u)
            return competitor.sol(u)[0]**2*precision(shear(z.real,z.imag))
        h = .0002
        m, g, p = [transverse(at+offset) for offset in (-h,0,h)]
        tangent = la.solve(g,(p-m)/(2*h))
        return -.5*np.trace(la.solve(g,(p-2*g+m)/h**2))+.25*np.trace(tangent@tangent)
    assert abs(optical_ricci(1))<2e-5
    assert abs(optical_ricci(.5)+potential(at))<2e-5


def characteristic_data(grid, side, optical_strength):
    """Two different input polarizations, radius evolved only by local comparisons."""
    u = grid
    if side == 0:
        p, q = .22*(1-np.cos(np.pi*u)), .11*np.sin(np.pi*u)**2
    else:
        p, q = -.13*np.sin(np.pi*u)**2, .24*(1-np.cos(np.pi*u))
    s = np.zeros((len(u),2,2))
    s[:,0,0], s[:,0,1], s[:,1,0] = np.exp(p), np.exp(p)*q, np.exp(p)*q
    s[:,1,1] = np.exp(-p)+np.exp(p)*q*q
    overlap = 4/np.linalg.det(s[:-1]+s[1:])
    h = u[1]-u[0]
    position, velocity = 1., 0.
    radius = [position]
    for k in overlap:
        position += h*velocity/2
        velocity -= optical_strength*(1-k)*position/h
        position += h*velocity/2
        radius.append(position)
    area = np.array(radius)**2
    return area, np.column_stack([p,q,-.5*np.log(area)])


def collision(n, strength=1., homogeneous_phase=0.):
    grid = np.linspace(0,1,n+1)
    h = 1/n
    a, left = characteristic_data(grid,0,strength)
    b, right = characteristic_data(grid,1,strength)
    rho = a[:,None]+b[None,:]-1
    assert rho.min()>.6
    # A free left-moving change in conjugate phase is a diagnostic control.
    left[:,2] += homogeneous_phase*grid
    state = np.zeros((n+1,n+1,3))
    state[:,0] = left
    state[0,:] = right
    for diagonal in range(2,2*n+1):
        i = np.arange(max(1,diagonal-n),min(n,diagonal-1)+1)
        j = diagonal-i
        sw, se, nw = state[i-1,j-1], state[i,j-1], state[i-1,j]
        free = se+nw-sw
        ne = free.copy()
        density = (rho[i,j]+rho[i-1,j-1])/2
        du = (a[i]-a[i-1])/h
        dv = (b[j]-b[j-1])/h
        for _ in range(6):
            pu,qu = ((se+ne-sw-nw)[:,:2]/(2*h)).T
            pv,qv = ((nw+ne-sw-se)[:,:2]/(2*h)).T
            e = np.exp((ne[:,0]+se[:,0]+nw[:,0]+sw[:,0])/2)
            f = np.column_stack([e*qu*qv-(du*pv+dv*pu)/(2*density),
                -pu*qv-pv*qu-(du*qv+dv*qu)/(2*density),
                (pu*pv+e*qu*qv)/2])
            ne = free+h*h*f
        state[i,j] = ne

    p,q,chi = state.transpose(2,0,1)
    g = np.zeros((n+1,n+1,4,4))
    g[:,:,0,1] = g[:,:,1,0] = -np.exp(-chi)/np.sqrt(rho)
    g[:,:,2,2] = rho*np.exp(p)
    g[:,:,2,3] = g[:,:,3,2] = g[:,:,2,2]*q
    g[:,:,3,3] = rho*np.exp(-p)+g[:,:,2,2]*q*q

    def residual(i,j):
        inv = la.inv(g[i,j])
        dg = np.zeros((4,4,4))
        dd = np.zeros((4,4,4,4))
        dg[0], dg[1] = (g[i+1,j]-g[i-1,j])/(2*h), (g[i,j+1]-g[i,j-1])/(2*h)
        dd[0,0], dd[1,1] = (g[i+1,j]-2*g[i,j]+g[i-1,j])/h**2, (g[i,j+1]-2*g[i,j]+g[i,j-1])/h**2
        dd[0,1] = dd[1,0] = (g[i+1,j+1]+g[i-1,j-1]-g[i-1,j+1]-g[i+1,j-1])/(4*h*h)
        def christoffel(a, d):
            return .5*np.einsum('hl,ijl->hij', a, d+d.swapaxes(0,1)-d.transpose(1,2,0))
        symbols = christoffel(inv,dg)
        ds = np.stack([christoffel(-inv@dg[k]@inv,dg)+christoffel(inv,dd[k]) for k in range(4)])
        return (np.einsum('kkij->ij',ds)-np.einsum('jkik->ij',ds)
                +np.einsum('kkl,lij->ij',symbols,symbols)-np.einsum('kjl,lik->ij',symbols,symbols))
    sites = [(3*n//8,5*n//8),(n//2,n//2),(3*n//4,n//4)]
    return max(np.max(abs(residual(i,j))) for i,j in sites)


def optical_collision():
    errors = [collision(n) for n in (32,64,128)]
    wrong_spring = collision(128,.5)
    incoming_phase = collision(128,homogeneous_phase=.3)
    print(f'crossing two-polarization waves, max Ricci at three interior points {errors}, '
          f'half-strength spring {wrong_spring:.7f}, independent phase {incoming_phase:.7f}')
    assert errors[-1]<errors[0]/12 and errors[-1]<.002
    assert min(wrong_spring,incoming_phase)>15*errors[-1]


if __name__ == '__main__':
    optical_channel()
    optical_collision()
