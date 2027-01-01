"""Time-domain flux clock for interacting cylindrical wave-map polarizations.

Units have base wave speed one. The target metric is dP²+exp(2P)dQ²,
X=P+ln(r)=2 psi, and the recorded phase is Omega=gamma-X/2. We evolve
on r in [1,7] with fixed flat-background fields at both ends. Through
t=1.125 the continuum signal has not reached either boundary. The
radial constraint preloads gamma at t=0. The stored phase subsequently
uses only the local current, and the second reading uses a spatial
integral on the final slice.
"""
import numpy as np
from scipy.integrate import cumulative_trapezoid


def null_link_probability(p0, q0, p1, q1):
    """Antisymmetric SWAP probability of the two normalized Gaussian markers."""
    excess = 2*np.sinh((p0-p1)/2)**2 + .5*np.exp(p0+p1)*(q0-q1)**2
    return excess/(2*(2+excess))


def pulse(r, center, amplitude):
    width = .50
    x = (r-center)/width
    profile = np.maximum(1-x*x, 0.)
    return amplitude*profile**6, -12*amplitude*x*profile**5/width


def spatial(field, h):
    return np.gradient(field, h, edge_order=2)


def gamma_density(r, state, h):
    x,q,u,v = state[:4]
    xr,qr = spatial(x,h),spatial(q,h)
    return r/4*(u*u+xr*xr+np.exp(2*x)/r**2*(v*v+qr*qr))


def evolve(intervals, incoming=True, outgoing=True, measure=True):
    """Regular flat exterior data on a finite annulus, before boundary contact."""
    radius = np.linspace(1.,7.,intervals+1)
    h = 6/intervals
    dt = h/4
    finish = 1.125
    x,xr = pulse(radius,2.75,.23*float(outgoing))
    q,qr = pulse(radius,4.50,.72*float(incoming))
    # Right-moving plus and left-moving cross initial characteristics.
    state = np.array([x,q,-xr,qr,np.zeros_like(x)])
    gamma0 = cumulative_trapezoid(gamma_density(radius,state,h),radius,initial=0.)
    state[4] = gamma0
    initial_omega = gamma0-x/2
    interior = np.arange(2,intervals,2)
    radial_count = np.rint(radius[interior]/(2*h)).astype(int)
    assert np.max(abs(2*h*radial_count-radius[interior])) < 1e-10
    comparison_copies = round(1/h)**2
    loop = np.expm1(1j*radial_count/comparison_copies)
    comparison_log = np.zeros(len(interior), dtype=complex)
    old_p = x-np.log(radius)
    old_q = q.copy()
    images = []
    sample_step = round(.9375/dt)
    ri = round((3.625-radius[0])/h)

    def rhs(y):
        x,q,u,v,_ = y
        xr,qr = spatial(x,h),spatial(q,h)
        metric = np.exp(2*x)/radius**2
        dx = np.zeros_like(x)
        dq = np.zeros_like(q)
        dx[1:-1] = np.diff(x,2)/h**2
        dq[1:-1] = np.diff(q,2)/h**2
        # x=P+ln(r)=2 psi. This removes the flat logarithm exactly, including at rest.
        acc_x = dx+xr/radius+metric*(v*v-qr*qr)
        acc_q = dq-qr/radius-2*(u*v-xr*qr)
        # gamma=Omega+x/2. All updates are local in r, including this time-integrated clock.
        current = radius/2*(u*xr+metric*v*qr)
        update = np.array([u,v,acc_x,acc_q,current])
        update[:,[0,-1]]=0.
        return update

    def local_metric(y,gain):
        x,q,_,_,gamma = y
        sl = slice(ri-2,ri+3)
        # Change only the gain of the accumulated current; preload and linear strain stay fixed.
        omega = gamma0[sl]+gain*(gamma[sl]-gamma0[sl])-x[sl]/2
        ex = np.exp(x[sl])
        geom = np.zeros((5,4,4))
        geom[:,0,0] = -np.exp(2*omega)
        geom[:,1,1] = -geom[:,0,0]
        geom[:,2,2] = ex
        geom[:,2,3] = geom[:,3,2] = ex*q[sl]
        geom[:,3,3] = ex*q[sl]**2+radius[sl]**2/ex
        return geom

    max_area_form=0.
    collision=None
    for n in range(round(finish/dt)):
        if measure and abs(n-sample_step)<=2:
            images.append([local_metric(state,g) for g in (1.,1.25)])
        if n==sample_step:
            collision = state[:2].copy()
        if measure and n==sample_step:
            x,q,u,v,_=state
            area_form = np.exp(x)/radius*(u*spatial(q,h)-(spatial(x,h)-1/radius)*v)
            selection = (radius>3.45)&(radius<3.85)
            max_area_form = np.max(np.abs(area_form[selection]))
        k1=rhs(state)
        k2=rhs(state+dt*k1/2)
        k3=rhs(state+dt*k2/2)
        k4=rhs(state+dt*k3)
        state += dt*(k1+2*k2+2*k3+k4)/6
        if measure and (n+1)%8 == 0:
            # Each comparison spans 2h of time and radius, centered on the receiver.
            # Two neighboring receivers relay their readings with a common delay.
            p = state[0]-np.log(radius)
            q = state[1]
            left, right = interior-1, interior+1
            forward = null_link_probability(old_p[left],old_q[left],p[right],q[right])
            reverse = null_link_probability(old_p[right],old_q[right],p[left],q[left])
            comparison_log += comparison_copies*(np.log1p(forward*loop)
                                                   +np.log1p(reverse*loop.conj()))
            old_p, old_q = p, q.copy()

    if not measure:
        return collision
    radial_gamma = cumulative_trapezoid(gamma_density(radius,state,h),radius,initial=0.)
    # Subtracting x/2 from both routes gives the same difference for the physical base phase Omega.
    correct = np.max(np.abs(state[4]-radial_gamma))
    wrong = np.max(np.abs(gamma0+1.25*(state[4]-gamma0)-radial_gamma))
    curvature = [ricci(np.array(images)[:,index],dt,h) for index in (0,1)]
    observed = (radius[interior]>2)&(radius[interior]<5)
    omega_change = (state[4]-state[0]/2-initial_omega)[interior]
    swap_error = np.max(abs(comparison_log.imag-omega_change)[observed])
    visibility = np.exp(np.min(comparison_log.real[observed]))
    return collision, correct, wrong, curvature, max_area_form, swap_error, visibility


def ricci(metric, dt, dr):
    """Four-dimensional coordinate Ricci tensor from the metric only."""
    def connection(i,j):
        dg=np.zeros((4,4,4))
        dg[0]=(metric[i+1,j]-metric[i-1,j])/(2*dt)
        dg[1]=(metric[i,j+1]-metric[i,j-1])/(2*dr)
        inv = np.linalg.inv(metric[i,j])
        return .5*np.einsum('il,jlk->ijk',inv,dg+dg.swapaxes(0,2)-dg.swapaxes(0,1))

    ch = connection(2,2)
    dch = np.zeros((4,4,4,4))
    dch[0]=(connection(3,2)-connection(1,2))/(2*dt)
    dch[1]=(connection(2,3)-connection(2,1))/(2*dr)
    return (np.einsum('iijk->jk',dch)-np.einsum('kiji->jk',dch)
            +np.einsum('iil,ljk->jk',ch,ch)-np.einsum('ikl,lij->jk',ch,ch))


def main():
    previous=None
    for n in (192,384,768,1536,3072,6144):
        fields,good,bad,curves,area,swap_error,visibility=evolve(n)
        err,wrong=[np.max(np.abs(v)) for v in curves]
        scale=[np.nan]*3 if previous is None else np.array(previous)/[good,err,swap_error]
        print(f"{n:4d} intervals: phase-density error {good:.8f} (wrong gain {bad:.7f}); "
              f"max |Ricci| {err:.7f} (wrong {wrong:.7f}), "
              f"literal SWAP error {swap_error:.8f}, visibility {visibility:.7f}, ratios {scale}")
        if previous is not None:
            assert np.all(scale>3.3)
        previous=[good,err,swap_error]
    single_plus=evolve(n,incoming=False,measure=False)
    single_cross=evolve(n,outgoing=False,measure=False)
    difference=np.max(np.abs(fields-single_plus-single_cross),axis=1)
    print(f"Overlap target area form {area:.7f}; two-field interaction relative to "
          f"the two separately propagated pulses: {difference}")
    assert good<3e-5 and bad>.1
    assert swap_error < 1e-4 and visibility > .98
    assert err<wrong/25
    assert difference[0]>1e-5 and difference[1]>.01 and area>.1


if __name__=='__main__':
    main()
