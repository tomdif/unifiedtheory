"""Check Cartan holonomy of a sourced two-dimensional sheet of positive rods."""
import numpy as np
from scipy.linalg import expm, null_space
from scipy.sparse import diags, eye, kron
from scipy.sparse.linalg import spsolve
from scipy.optimize import minimize

J = np.array([[0., 0., 0.], [0., 0., 1.], [0., -1., 0.]])
B1 = np.array([[0., 1., 0.], [1., 0., 0.], [0., 0., 0.]])
B2 = np.array([[0., 0., 1.], [0., 0., 0.], [1., 0., 0.]])


def read_sheet(intervals):
    gain, inertia = .9, 1.3
    h = 1 / intervals
    n = intervals - 1
    line = np.linspace(0, 1, intervals + 1)
    x, y = np.meshgrid(line, line, indexing="ij")
    p = .36*np.sin(np.pi*x)*np.sin(np.pi*y) + .18*x
    px = .36*np.pi*np.cos(np.pi*x)*np.sin(np.pi*y) + .18
    py = .36*np.pi*np.sin(np.pi*x)*np.cos(np.pi*y)
    wave = 2*np.pi*x - .4*np.pi*y
    qx, qy = .52*np.pi*np.cos(wave), .15-.104*np.pi*np.cos(wave)
    m1 = .4+.6*np.cos(2*np.pi*x-.8*y)
    m2 = np.exp(-p)*(.2+.55*np.sin(1.4*x+2*np.pi*y))
    jx, jy = m1*px+m2*np.exp(p)*qx, m1*py+m2*np.exp(p)*qy
    f = gain*inertia*(px**2+py**2+np.exp(2*p)*(qx**2+qy**2))/2
    pi2 = m1**2+m2**2
    inner = np.s_[1:-1, 1:-1]
    stencil = diags([-np.ones(n-1), 2*np.ones(n), -np.ones(n-1)], [-1,0,1])
    lap = ((kron(stencil, eye(n))+kron(eye(n), stencil))/h**2).tocsc()

    def padded(v):
        return np.pad(np.asarray(v).reshape(n,n), 1)

    w = [padded(spsolve(lap, -gain*j[inner].ravel())) for j in (jx,jy)]
    wx_x, wx_y = np.gradient(w[0], h, edge_order=2)
    wy_x, wy_y = np.gradient(w[1], h, edge_order=2)
    ll, cross = wx_x-wy_y, wx_y+wy_x
    g = ll**2+cross**2+gain*pi2/(2*inertia)
    flat_f, flat_g = f[inner].ravel(), g[inner].ravel()
    def select_rods(boundary=0.0, momentum_gain=1.0):
        offset = np.zeros(n*n)
        for _ in range(10):
            source = momentum_gain**2*flat_g*np.exp(-2*(boundary+offset))
            residual = lap@offset-flat_f-source
            if np.max(np.abs(residual)) < 1e-10:
                break
            offset -= spsolve(lap+diags(2*source,format="csc"), residual)
        assert np.max(np.abs(residual)) < 1e-10
        flux_energy = h*h*np.sum(flat_f+source)/gain
        return boundary+offset, flux_energy

    sigma, _ = select_rods()
    reaction = 2*flat_g*np.exp(-2*sigma)
    lapse = 1-spsolve(lap+diags(reaction,format="csc"), reaction)
    assert np.min(lapse) > 0 and np.max(lapse) <= 1 + 1e-12
    if intervals==32:
        epsilon = 1e-4
        observed_lapse = (select_rods(boundary=epsilon)[0]-
                          select_rods(boundary=-epsilon)[0])/(2*epsilon)
        np.testing.assert_allclose(observed_lapse,lapse,atol=2e-9)
        observed_energy_gain = (select_rods(momentum_gain=1+epsilon)[1]-
                                select_rods(momentum_gain=1-epsilon)[1])/(2*epsilon)
        predicted_energy_gain = h*h*np.dot(lapse,reaction)/gain
        np.testing.assert_allclose(observed_energy_gain,predicted_energy_gain,atol=2e-8)
        print(f"32-cell boundary susceptibility min={min(lapse):.8f}, "
              f"flux-energy derivative={observed_energy_gain:.8f}")
    sigma = padded(sigma)
    sx, sy = np.gradient(sigma, h, edge_order=2)

    def connection(i,j,axis):
        scale = np.exp(sigma[i,j])
        mat = np.zeros((4,4))
        if axis==0:
            mat[:3,:3] = sy[i,j]*J+(ll[i,j]*B1+cross[i,j]*B2)/scale
            mat[1,3] = scale
        else:
            mat[:3,:3] = -sx[i,j]*J+(cross[i,j]*B1-ll[i,j]*B2)/scale
            mat[2,3] = scale
        return mat

    def measured_curvature(i,j):
        scale = np.exp(-sigma[i,j])
        return ((f[i,j]+gain*pi2[i,j]*scale**2/(2*inertia))*J
                +gain*scale*(jy[i,j]*B1-jx[i,j]*B2))

    def unit_edge(i,j,axis):
        right=(i+1,j) if axis==0 else (i,j+1)
        return expm((h/2)*(connection(i,j,axis)+connection(*right,axis)))

    i,j = intervals//4, intervals//4
    h1, h2 = unit_edge(i,j,0), unit_edge(i+1,j,1)
    h3, h4 = unit_edge(i,j+1,0), unit_edge(i,j,1)
    loop = (h1@h2)@np.linalg.inv(h4@h3)
    center = expm(h*(connection(i,j,0)+connection(i,j,1))/2)
    loop_at_center = np.linalg.solve(center,loop@center)
    curvature = (loop_at_center-np.eye(4))/h**2
    target = sum(measured_curvature(i+a,j+b) for a,b in
                 [(0,0),(1,0),(0,1),(1,1)])/4
    lorentz_error = np.linalg.norm(curvature[:3,:3]-target)
    torsion_error = np.linalg.norm(curvature[:3,3])
    first, second = connection(i,j,0)[:3,:3], connection(i,j,1)[:3,:3]
    commutator = np.linalg.norm(first@second-second@first)
    rank = abs(np.exp(p[i,j])*(px[i,j]*qy[i,j]-py[i,j]*qx[i,j]))
    def path(i,j,axis,count):
        answer = np.eye(4)
        for step in range(count):
            answer = answer @ unit_edge(i+(axis==0)*step, j+(axis==1)*step, axis)
        return answer

    def rectangle(i,j,nx,ny):
        bottom = path(i,j,0,nx)
        right = path(i+nx,j,1,ny)
        top = path(i,j+ny,0,nx)
        left = path(i,j,1,ny)
        return (bottom@right)@np.linalg.inv(left@top)

    span = intervals//4
    first_face = rectangle(i,j,span,span)
    comparison = path(i,j,0,span)
    second_face = comparison@rectangle(i+span,j,span,span)@np.linalg.inv(comparison)
    exterior = rectangle(i,j,2*span,span)
    np.testing.assert_allclose(second_face@first_face,exterior,rtol=2e-12,atol=2e-13)
    swapped_error = np.linalg.norm((first_face@second_face-exterior)[:3,:3])
    return lorentz_error, torsion_error, commutator, rank, swapped_error


def check_free_boundary_modes():
    """A separate finite sheet uses exactly adjoint strain and divergence rows."""
    n, kappa = 5, .9
    span = 1/(n+1)
    nx = n*n
    xs = span*np.arange(1,n+1)
    x,y = np.meshgrid(xs,xs,indexing="ij")
    line = np.diag(np.full(n,2.))-np.eye(n,k=1)-np.eye(n,k=-1)
    lap = (np.kron(line,np.eye(n))+np.kron(np.eye(n),line))/span**2
    inner = np.arange(nx).reshape(n,n)[1:-1,1:-1].ravel()
    # Edge entries also carry stress. The shift vanishes on the edge ring.
    dx_full = np.kron((np.eye(n,k=1)-np.eye(n,k=-1))/(2*span),np.eye(n))
    dy_full = np.kron(np.eye(n),(np.eye(n,k=1)-np.eye(n,k=-1))/(2*span))
    dx, dy = dx_full[:,inner],dy_full[:,inner]
    strain = np.block([[dx,-dy],[dy,dx]])
    divergence = -strain.T
    transverse = null_space(divergence)
    p=x*y
    px,py=y,x
    qx,qy=.3+np.cos(2*np.pi*x),.2+np.sin(2*np.pi*y)
    m1,m2=.4*np.cos(3*y), .3+.5*x
    jx,jy=m1*px+m2*np.exp(p)*qx,m1*py+m2*np.exp(p)*qy
    source=kappa*np.r_[jx.ravel()[inner],jy.ravel()[inner]]
    f=kappa*(px**2+py**2+np.exp(2*p)*(qx**2+qy**2)).ravel()/2
    mass=kappa*(m1**2+m2**2).ravel()/2
    particular=divergence.T@np.linalg.solve(divergence@divergence.T,source)

    def reduced(coords):
        field=particular+transverse@coords
        g=np.sum(field.reshape(2,nx)**2,axis=0)+mass
        sigma=np.zeros(nx)
        for _ in range(10):
            sink=g*np.exp(-2*sigma)
            error=lap@sigma-f-sink
            if np.linalg.norm(error)<1e-12:
                break
            sigma-=np.linalg.solve(lap+np.diag(2*sink),error)
        assert np.linalg.norm(error)<1e-12
        lapse=1-np.linalg.solve(lap+np.diag(2*sink),2*sink)
        dual=2*np.tile(lapse*np.exp(-2*sigma),2)*field
        return np.sum(f+sink),dual,field

    def energy_gain(coords):
        energy,dual,_=reduced(coords)
        return energy, transverse.T@dual

    zero=np.zeros(transverse.shape[1])
    before,dual0,_=reduced(zero)
    opt=minimize(energy_gain,zero,jac=True,method="BFGS",options={"gtol":2e-10})
    after,dual,field=reduced(opt.x)
    shift=np.linalg.lstsq(strain,-dual,rcond=None)[0]
    residual=np.linalg.norm(strain@shift+dual)
    raw=np.linalg.norm(transverse.T@dual0)
    assert np.max(np.abs(divergence@field-source))<1e-12
    assert after<before and raw>1e-4 and residual<2e-7
    print(f"free-boundary reduced flux {span**2*before/kappa:.10f} -> "
          f"{span**2*after/kappa:.10f}, shift residual {raw:.6g} -> {residual:.6g}")


def main():
    tests = [read_sheet(n) for n in (16,32,64,128)]
    print("cells    Lorentz error   torsion error    bracket norm    shape Jacobian   reversed faces")
    for n,row in zip((16,32,64,128),tests):
        print(f"{n:5d}  " + "  ".join(f"{x:14.7g}" for x in row))
    assert tests[-1][0] < tests[0][0]/20 and tests[-1][1] < tests[0][1]/20
    assert tests[-1][2] > .02 and tests[-1][3] > .1
    assert tests[-1][4] > 1e-5
    check_free_boundary_modes()


if __name__=="__main__":
    main()
