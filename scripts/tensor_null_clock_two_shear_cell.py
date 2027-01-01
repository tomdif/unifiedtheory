"""Check the nonlinear native potential, Darboux shift, and positive focusing cells."""

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import solve_ivp
from scipy.optimize import brentq


def bump(s, a, b):
    t = (s-a)/(b-a)
    keep = (t>0)&(t<1)
    h = np.zeros_like(t)
    hp = np.zeros_like(t)
    h[keep] = np.exp(4-1/(t[keep]*(1-t[keep])))
    hp[keep] = h[keep]*(1-2*t[keep])/((b-a)*(t[keep]*(1-t[keep]))**2)
    return h,hp


def ramp(t):
    u = np.clip(t,0,1)
    return u**3*(10-15*u+6*u*u), 30*u**2*(1-u)**2


def profiles():
    nodes,weights = leggauss(30)
    edges = [0,1/8,1/4,3/8,1/2,5/8,3/4,7/8,1]
    points = [(a+(b-a)*(nodes+1)/2, (b-a)*weights/2) for a,b in zip(edges,edges[1:])]
    s,ds = (np.concatenate(blocks) for blocks in zip(*points))
    up,dup = ramp(8*s-1)
    down,ddown = ramp(7-8*s)
    taper = up*down
    f = s*taper
    fp = taper+8*s*(dup*down-up*ddown)
    g,gp = bump(s,1/4,3/8)
    h,hp = bump(s,1/2,3/4)
    return s,ds,np.stack([f,g,h,s*h]),np.stack([fp,gp,hp,h+s*hp])


S,DS,BASE,DERIV = profiles()


def cell(left, width):
    w = np.exp(2*(left+width*S))
    f,g,h,k = BASE
    fp,gp,hp,kp = DERIV / width
    dx = DS*width
    c1 = np.dot(dx*w,fp*g-gp*f)
    c2 = np.dot(dx*w,hp*k-kp*h)

    def terms(r):
        q,p,Q,P = r
        t,tprime = q*f+p*g, q*fp+p*gp
        y,yprime = Q*h+P*k, Q*hp+P*kp
        dt = np.vstack([f,g,0*h,0*k])
        dy = np.vstack([0*f,0*g,h,k])
        potential = (tprime*dt+(yprime-tprime*y)*(dy-y*dt)) @ (w*dx)
        shift = np.dot(w*dx,0.5*fp*y*y-f*y*yprime+q*f*fp*y*y)
        u_prime = np.exp(-t)*(yprime-tprime*y)
        direct = np.dot(dx,tprime**2+np.exp(2*t)*u_prime**2)
        split = np.dot(dx,tprime**2+yprime**2+(q*fp*y)**2)
        return potential, shift, direct,split

    gram_groups = [np.array([fp,gp]),np.array([hp,kp])]
    floor = sum(np.sqrt(np.linalg.det((d*dx) @ d.T))/abs(c)
                for d,c in zip(gram_groups,[c1,c2]))/4
    return c1,c2,terms,floor


def main():
    rng = np.random.default_rng(304)
    cross = 0.
    symp_error = 0.
    energy_error = 0.
    for r in rng.normal(size=(12,4)):
        c1,c2,terms,_ = cell(-0.8,0.4)
        jac = np.array([terms(r+1j*1e-20*ei)[0].imag/1e-20 for ei in np.eye(4)])
        shift_grad = np.array([terms(r+1j*1e-20*ei)[1].imag/1e-20 for ei in np.eye(4)])
        omega = jac-jac.T
        darboux = np.zeros((4,4))
        darboux[0,1] = c1
        darboux[1,0],darboux[2,3],darboux[3,2] = -c1,c2,-c2
        change = np.eye(4)
        change[1] -= shift_grad/c1
        symp_error = max(symp_error,np.max(np.abs(omega-change.T@darboux@change)))
        bracket = np.linalg.inv(omega)
        assert abs(bracket[0,1]*c1+1)<1e-11 and abs(bracket[2,3]*c2+1)<1e-11
        assert np.linalg.norm(bracket[0,2:])<1e-11
        cross = max(cross,np.linalg.norm(bracket[1,2:]))
        _,_,direct,split = terms(r)
        energy_error = max(energy_error,abs(direct-split)/(1+abs(direct)))
    assert cross > 0.1 and symp_error<1e-11 and energy_error<1e-9
    print(f"Symplectic and focusing residuals {symp_error:.3g}, {energy_error:.3g}; "
          f"largest crossed momentum bracket {cross:.5g}")
    results = []
    for count in (1,4,16,64):
        width = 1/count
        lower = sum(cell(-1+j*width,width)[3] for j in range(count))
        results.append(lower/count**2)
    print("Proved lower bound / N² in the normalized example:",
          ", ".join(f"{y:.6f}" for y in results))
    assert min(results)>1


def area_tests():
    # Hyperbolic polar frame along a genuinely curved two-component background.
    def fields(s):
        radius = 0.46 + .11*np.cos(3*s)
        angular_rate = .55 + .17*np.cos(4*s)
        z = np.array([-.33*np.sin(3*s), np.sinh(radius)*angular_rate])
        u = np.array([.17+.09*np.sin(3*s), .14+.06*np.cos(5*s)])
        du = np.array([.27*np.cos(3*s), -.30*np.sin(5*s)])
        du += np.cosh(radius)*angular_rate * np.array([-u[1],u[0]])
        return z,u,du

    def kappa(s,t):
        z,u,du = fields(s)
        speed = np.linalg.norm(u)
        axis = u/speed
        perp = np.array([-axis[1],axis[0]])
        # Exact Jacobi field of the pointwise target exponential.
        ja = np.dot(axis,z+t*du)
        jb = np.cosh(t*speed)*np.dot(perp,z)+np.sinh(t*speed)/speed*np.dot(perp,du)
        return (ja*ja+jb*jb)/2

    def ode(rhs, span, start):
        return solve_ivp(rhs,span,start,dense_output=True,rtol=2e-12,
                         atol=2e-14,method="DOP853")

    def area(t):
        return ode(lambda s,x: [x[1],-kappa(s,t)*x[0]],(0,1),[1,.72])

    base = area(0)
    slope = base.y[1,-1]
    assert slope>.4
    back = ode(lambda s,x: [x[1],-kappa(s,0)*x[0]],(1,0),[1,0])
    def trace(s,x):
        z,u,du = fields(s)
        kd = np.dot(z,du)
        kdd = np.dot(du,du)+np.dot(z,z)*np.dot(u,u)-np.dot(z,u)**2
        b,h = base.sol(s)[0],back.sol(s)[0]
        return [b*b*kd, b*h/slope*kdd, 2*h*h*kd*x[0]/slope**2]
    _,jacobi,feedback = ode(trace,(0,1),[0,0,0]).y[:,-1]
    step=.002
    def xi(t):
        return np.log(.72/area(t).y[1,-1])
    observed = (xi(step)+xi(-step)-2*xi(0))/step**2
    print(f"Moving area focusing Hessian {observed:.9f}; Jacobi {jacobi:.9f}, "
          f"resolvent feedback {feedback:.9f}")
    assert feedback>0 and abs(observed-jacobi-feedback)<2e-7

    errors=[]
    for n in (48,96,192):
        points = (np.arange(n)+.5)/n
        kvals = np.array([kappa(x,0) for x in points])
        green = 1/.72 + np.minimum.outer(points,points)
        ak = green*np.sqrt(np.outer(kvals,kvals))/n
        eigs = np.linalg.eigvalsh(ak)
        assert eigs[0]>0 and eigs[-1]<1
        svec = np.sqrt(kvals/n)
        ad = ak-np.outer(svec,svec)/.72
        capacitance = svec @ np.linalg.solve(np.eye(n)-ad,svec)
        split_log = np.linalg.slogdet(np.eye(n)-ad)[1] + np.log1p(-capacitance/.72)
        assert abs(split_log-np.log1p(-eigs).sum()) < 2e-12
        errors.append(abs(-np.log1p(-eigs).sum()-xi(0)))
    print("Fredholm focusing errors:",", ".join(f"{v:.3g}" for v in errors))
    assert all(b<a*.35 for a,b in zip(errors,errors[1:]))

    cap = .82
    cap_area,cap_slope = base.sol(cap)
    def fixed_derivatives(target,terminal):
        tail = ode(lambda s,x:[x[1],-kappa(s,0)*x[0]],(cap,0),terminal)
        def flow(s,x):
            z,u,du = fields(s)
            kd = np.dot(z,du)
            kdd = np.dot(du,du)+np.dot(z,z)*np.dot(u,u)-np.dot(z,u)**2
            b,h = base.sol(s)[0],tail.sol(s)[0]
            return [b*b*kd,b*h/target*kd,
                    b*h/target*kdd+2*h*h*kd*x[0]/target**2]
        return ode(flow,(0,cap),[0,0,0]).y[1:,-1]

    fu,fuu = fixed_derivatives(cap_slope,[1,0])
    du,duu = fixed_derivatives(cap_area,[0,-1])
    q = kappa(cap,0)
    qprime = (kappa(cap+1e-5,0)-kappa(cap-1e-5,0))/(2e-5)
    z,u,cu = fields(cap)
    dq = np.dot(z,cu)
    ratio = cap_area/cap_slope
    tprime = du*ratio
    r = -q*ratio**2
    fut = dq*ratio+q*ratio*(fu-du)
    dut = (fu-du)/ratio
    ftt = qprime*ratio+q*(1+q*ratio**2)
    dtt = q+1/ratio**2
    prediction = fuu-r*duu+2*(fut-r*dut)*tprime+(ftt-r*dtt)*tprime**2
    def physical_cut(t):
        trajectory = area(t).sol
        tcap = brentq(lambda s:trajectory(s)[0]-cap_area,0,1)
        return np.log(.72/trajectory(tcap)[1])
    physical = (physical_cut(step)+physical_cut(-step)-2*physical_cut(0))/step**2
    print(f"Prescribed-area cut Hessian {physical:.9f}, Green formula {prediction:.9f}; "
          f"cap-motion correction {prediction-(fuu-r*duu):+.8f}")
    assert abs(physical-prediction)<2e-7 and fuu>0 and duu>0

    # Volterra impulse in a parallel screen frame, with an arbitrary smooth
    # developing velocity Z and area B obeying the same constrained ODE.
    def velocity(s):
        return np.array([.45+.12*np.sin(3*s), .27+.14*np.cos(4*s)])
    bkg = ode(lambda s,x:[x[1],-np.dot(velocity(s),velocity(s))*x[0]/2],
              (0,1),[1,.72])
    source = np.array([.6,-.32])
    pole=.43
    z0 = velocity(pole)
    b0 = bkg.sol(pole)[0]
    def impulse(s,x):
        z = velocity(s)
        b,bp = bkg.sol(s)
        y = -.5*np.dot(z0,source)*(s-pole)
        dw = (-z*y-bp*x[:2])/(2*b)
        return [dw[0],dw[1],x[3],np.dot(z,x[:2])]
    ray = ode(impulse,(pole,1),[*list(source/(2*b0)),0,0])
    expected = z0*np.dot(z0,source)/(4*b0)
    errors=[]
    for dist in (.01,.005,.0025,.00125):
        loc=pole+dist
        x=ray.sol(loc)
        u=x[:2]+x[2]*velocity(loc)/2
        reference=source/(2*np.sqrt(bkg.sol(loc)[0]*b0))
        errors.append(np.linalg.norm((u-reference)/dist**2-expected))
    print("Rank-one impulse coefficient errors:",", ".join(f"{v:.3g}" for v in errors))
    assert all(.35<b/a<.65 for a,b in zip(errors,errors[1:]))


if __name__=="__main__":
    main()
    area_tests()
