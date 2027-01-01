"""Off-shell hypersurface brackets and an optical test of the axial spin-clock limit."""

import numpy as np
from scipy.integrate import solve_ivp


def canonical_coefficients():
    # Six spatial spin components and an independent scalar matter probe.
    trace = np.array([1.,1.,1.,0.,0.,0.,0.])
    k = np.eye(7)-np.outer(trace,trace)/2
    grad = np.eye(7)-np.outer(trace,trace)
    ell = np.array([-1.,-1.,0.,0.,0.,0.,0.])
    b = k @ ell
    np.testing.assert_array_equal(k @ grad, np.eye(7))
    np.testing.assert_array_equal(ell @ b, 0.)
    return k, grad, ell, b


def offshell_brackets():
    k, grad, ell, b = canonical_coefficients()
    size = 192
    x = np.arange(size)*2*np.pi/size
    freq = np.fft.fftfreq(size)*size
    g = .71
    mass = .6
    rng = np.random.default_rng(892)
    def deriv(v):
        fs = 1j*freq.reshape((size,)+(1,)*(v.ndim-1))
        return np.fft.ifft(fs*np.fft.fft(v,axis=0),axis=0).real
    def random_field(channels, scale):
        modes = x[:,None]*np.arange(1,5)
        return scale*(np.cos(modes)@rng.normal(size=(4,channels))
                      +np.sin(modes)@rng.normal(size=(4,channels)))
    errors = []
    for _ in range(8):
        q, p = random_field(7,.12), random_field(7,.24)
        dq, dp = deriv(q), deriv(p)
        rod = np.exp(-g*q[:,2])
        n,m,v,w = random_field(4,.3).T
        n,m = 1+n, 1+m
        potential = rod**2*mass**2*q[:,6]**2/2
        energy = deriv(dq)@ell/g+np.sum(p*(p@k)+dq*(dq@grad),axis=1)/2+potential
        shift = dp@b/g+np.sum(p*dq,axis=1)

        def h(lapse):
            densitized = lapse/rod
            qgrad = (np.outer(deriv(deriv(densitized)),ell/g)
                     -deriv(densitized[:,None]*(dq@grad)))
            qgrad[:,2] += g*densitized*(energy-2*potential)
            qgrad[:,6] += densitized*rod**2*mass**2*q[:,6]
            return qgrad, densitized[:,None]*(p@k)
        def d(v):
            return -deriv(v[:,None]*p), v[:,None]*dq-np.outer(deriv(v),b/g)
        def pb(a, b):
            return np.mean(np.sum(a[0]*b[1]-a[1]*b[0],axis=1))
        tests = [(pb(h(n),h(m)), np.mean(shift*(n*deriv(m)-m*deriv(n))/rod**2)),
                 (pb(d(v),h(n)), np.mean(energy*v*deriv(n)/rod)),
                 (pb(d(v),d(w)), np.mean(shift*(v*deriv(w)-w*deriv(v))))]
        errors.extend([abs(measured-target) for measured,target in tests])
        if len(errors)==3:
            constant_rod_wrong = np.mean(shift*(n*deriv(m)-m*deriv(n)))
            assert abs(constant_rod_wrong-tests[0][0]) > .01
            print(f"Using a constant structure function changes the first bracket by "
                  f"{abs(constant_rod_wrong-tests[0][0]):.6g}")
    assert max(errors) < 2e-10
    print(f"Three off-shell axial brackets, eight fields: maximum error {max(errors):.3g}")


def pulse():
    # Set the longitudinal rod to one and prescribe the same compact shear in both models.
    amplitude = .085
    def rhs(u, y, sign):
        shear_rate = amplitude*4*np.pi*np.sin(np.pi*u)**3*np.cos(np.pi*u)
        return [y[1], sign*y[1]**2/2-2*shear_rate**2]
    data = []
    for sign in (1,-1):
        run = solve_ivp(rhs,(0,1),[0,0],args=(sign,),rtol=1e-12,atol=1e-14)
        assert run.success
        data.append(run.y[:,-1])
    assert data[1][1] < data[0][1] < 0
    print(f"Exit log-area rates: flat-target clock {data[0][1]:.9f}, Einstein {data[1][1]:.9f}")


def flat_coordinate_selection():
    import sympy as sp

    area, expansion, shear = sp.symbols("A expansion shear", positive=True)
    x = sp.Function("X")(area)
    aa, ss = sp.symbols("Gaa Gss")
    # Transverse scale factors are affine in the null coordinate in this flat metric.
    area_second = expansion**2/(2*area)-2*area*shear**2
    constraint = x.diff(area)*area_second + (x.diff(area,2)+aa)*expansion**2+ss*shear**2
    equations = sp.Poly(constraint,expansion,shear).coeffs()
    selected = sp.solve(equations, [aa,ss])
    assert sp.simplify(selected[aa]+x.diff(area,2)+x.diff(area)/(2*area))==0
    assert sp.simplify(selected[ss]-2*area*x.diff(area))==0
    # Milne rods give A=t and thus impose X''(A)=0 independently of shear.
    alpha = sp.symbols("alpha", positive=True)
    rho, s = sp.symbols("rho s", real=True)
    variables = [area,rho,s]
    metric = sp.Matrix([[-alpha/(2*area),-alpha,0],[-alpha,0,0],[0,0,2*alpha*area]])
    inverse = metric.inv()
    def connection(i,j,k):
        return sum(inverse[i,l]*(metric[l,k].diff(variables[j])+metric[l,j].diff(variables[k])
                                 -metric[j,k].diff(variables[l]))/2 for l in range(3))
    def curvature(i,j,k,l):
        return (connection(i,l,j).diff(variables[k])-connection(i,k,j).diff(variables[l])
                + sum(connection(i,k,m)*connection(m,l,j)-connection(i,l,m)*connection(m,k,j)
                      for m in range(3)))
    component = sp.simplify(sum(metric[0,j]*curvature(j,2,0,2) for j in range(3)))
    assert component==alpha/(2*area)
    print("Two flat metrics fix G_AA and G_ss; polarized target R_AsAs =",component)


def curved_shape_brackets():
    # A spatially varying area, longitudinal rod and two noncommuting shape coordinates.
    sites, alpha = 256, 1.3
    x = 2*np.pi*np.arange(sites)/sites
    freq = np.fft.fftfreq(sites)*sites
    def deriv(k):
        return np.fft.ifft(1j*freq.reshape((sites,)+(1,)*(k.ndim-1))*np.fft.fft(k,axis=0),
                            axis=0).real
    rng = np.random.default_rng(534)
    def fields(n, scale):
        modes = x[:,None]*np.arange(1,5)
        return scale*(np.cos(modes)@rng.normal(size=(4,n))+np.sin(modes)@rng.normal(size=(4,n)))
    errors = []
    for _ in range(7):
        y, p = fields(4,.1), fields(4,.3)
        y[:,0] = np.exp(y[:,0])
        area, rho, s, _ = y.T
        rod = np.exp(rho)
        spatial = deriv(y)
        metric = np.zeros((sites,4,4))
        metric[:,0,0], metric[:,0,1], metric[:,1,0] = -alpha/(2*area),-alpha,-alpha
        metric[:,2,2], metric[:,3,3] = 2*alpha*area,alpha*area*np.exp(4*s)/2
        velocity = np.linalg.solve(metric,p[:,:,None])[:,:,0]
        flux = (metric@spatial[:,:,None])[:,:,0]
        hd = alpha*deriv(deriv(area))+np.sum(p*velocity+spatial*flux,axis=1)/2
        dd = -deriv(p[:,1])+np.sum(spatial*p,axis=1)
        diff = spatial**2-velocity**2
        grad_area = alpha*diff[:,0]/(4*area**2)+alpha*diff[:,2]+metric[:,3,3]*diff[:,3]/(2*area)
        grad_s = 2*metric[:,3,3]*diff[:,3]
        def h(lapse):
            n = lapse/rod
            qgrad = -deriv(n[:,None]*flux)
            qgrad[:,0] += alpha*deriv(deriv(n))+n*grad_area
            qgrad[:,1] -= n*hd
            qgrad[:,2] += n*grad_s
            return qgrad,n[:,None]*velocity
        def d(v):
            pgrad = v[:,None]*spatial
            pgrad[:,1] += deriv(v)
            return -deriv(v[:,None]*p),pgrad
        def bracket(f,k):
            return np.mean(np.sum(f[0]*k[1]-f[1]*k[0],axis=1))
        n,m,v,w = fields(4,.4).T
        n,m = 1+n,1+m
        errors.extend([bracket(h(n),h(m))-np.mean(dd*(n*deriv(m)-m*deriv(n))/rod**2),
                       bracket(d(v),h(n))-np.mean(hd*v*deriv(n)/rod),
                       bracket(d(v),d(w))-np.mean(dd*(v*deriv(w)-w*deriv(v)))])
    assert np.max(np.abs(errors)) < 2e-10
    print(f"Selected curved target with both polarizations: bracket error {np.max(np.abs(errors)):.3g}")


def finite_chart_ordering():
    # At finite capacity nonproportional coordinate quadratures have a real anomaly.
    # Use the actual four-spin cell and the full trace-plus-quintet state vectors.
    from tensor_native_crossed_exchange import build_native_levels
    _, eta, levels = build_native_levels()
    rng = np.random.default_rng(426)
    u,v = rng.normal(size=(2,6))
    def q(weights):
        bare = np.outer(eta,(levels@weights).conj())
        return (bare+bare.conj().T)/np.sqrt(2)
    predicted = levels @ (np.outer(u,v)-np.outer(v,u)) @ levels.conj().T/2
    np.testing.assert_allclose(q(u)@q(v)-q(v)@q(u),predicted,atol=1e-13)
    assert np.linalg.norm(predicted)>1
    print(f"One-copy non-collinear curvature-quadrature commutator norm "
          f"{np.linalg.norm(predicted,2):.6g}")


if __name__=="__main__":
    offshell_brackets()
    pulse()
    flat_coordinate_selection()
    curved_shape_brackets()
    finite_chart_ordering()
