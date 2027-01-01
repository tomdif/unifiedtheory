"""Evolve an inhomogeneous polarized vacuum wave between nonuniform area readings."""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import jv, yv, jvp, yvp


def advances(z):
    return (.12*(1+np.cos(z)), -.12*np.sin(z)), (.105*(1+np.sin(2*z)), .21*np.cos(2*z))


def standing(z,t,b):
    value,dt,dz = 0.,0.,0.
    for n,amp,kind,derivative,spatial,gradient in (
            (2,.71,jv,jvp,np.cos(2*z),-2*np.sin(2*z)),
            (3,.23,yv,yvp,np.sin(3*z),3*np.cos(3*z))):
        radial = np.sqrt(t)*kind(0,n*t)
        rate = radial/(2*t)+np.sqrt(t)*n*derivative(0,n*t)
        value += amp*radial*spatial
        dt += amp*rate*spatial
        dz += amp*radial*gradient
    return np.array([value,dt+b*dz])


def two_orders():
    n = 55
    z = np.arange(n)*2*np.pi/n
    frequencies = np.fft.fftfreq(n)*n
    def derivative(values):
        return np.fft.ifft(1j*frequencies*np.fft.fft(values)).real
    A,B = advances(z)
    def path(order):
        base,tilt = np.ones(n),np.zeros(n)
        state = standing(z,base,tilt).ravel()
        for advance,gradient in order:
            def step(s,packet):
                t,b = base+s*advance,tilt+s*gradient
                field,momentum = packet.reshape(2,n)
                spatial = derivative(field)
                rate = advance/(1-b*b)
                return np.r_[rate*(momentum-b*spatial),
                             derivative(rate*(spatial-b*momentum))-advance*field/(4*t*t)]
            sol = solve_ivp(step,(0,1),state,method='DOP853',rtol=2e-12,atol=2e-14)
            assert sol.success
            state=sol.y[:,-1]
            base,tilt = base+advance,tilt+gradient
        return state
    ab,ba = path((A,B)),path((B,A))
    expected = standing(z,1+A[0]+B[0],A[1]+B[1]).ravel()
    errs = [np.max(abs(x-expected)) for x in (ab,ba)]
    assert max(errs)<1e-10
    print(f"Two paths to staggered readings: max order error {np.max(abs(ab-ba)):.3g}, "
          f"exact wave errors {[float(f'{v:.3g}') for v in errs]}")


def particle_creation():
    ngrid = 1024
    z = 2*np.pi*np.arange(ngrid)/ngrid
    a,b = advances(z)
    t,slope = 1+a[0]+b[0],a[1]+b[1]
    bound = 72
    modes = np.arange(-bound,bound+1)
    freq = np.maximum(1,abs(modes))
    # Each column is an exact positive-frequency input including the finite zero mode.
    negative = np.empty((len(modes),len(modes)),complex)
    initial_positive = np.empty_like(negative)
    for j,n in enumerate(modes):
        w = max(1,abs(n))
        f0 = 1/np.sqrt(2*w)
        if n==0:
            c2 = (-1j*w-.5)*f0
            f = np.sqrt(t)*(f0+c2*np.log(t))
            rate = f/(2*t)+c2/np.sqrt(t)
        else:
            bn = abs(n)
            seeds = np.array([[jv(0,bn),yv(0,bn)],
                              [.5*jv(0,bn)+bn*jvp(0,bn),.5*yv(0,bn)+bn*yvp(0,bn)]])
            c,d = np.linalg.solve(seeds,[f0,-1j*w*f0])
            f = np.sqrt(t)*(c*jv(0,bn*t)+d*yv(0,bn*t))
            rate = f/(2*t)+bn*np.sqrt(t)*(c*jvp(0,bn*t)+d*yvp(0,bn*t))
        wave = np.exp(1j*n*z)
        field = np.fft.fft(wave*f)[modes%ngrid]/ngrid
        momentum = np.fft.fft(wave*(rate+1j*n*slope*f))[modes%ngrid]/ngrid
        negative[:,j] = (np.sqrt(freq)*field-1j*momentum/np.sqrt(freq))/np.sqrt(2)
        initial_positive[:,j] = (np.sqrt(freq)*field+1j*momentum/np.sqrt(freq))/np.sqrt(2)
    # A complete set of outgoing low- and high-frequency modes is needed in
    # the symplectic identity; restrict input columns far from the spectral cutoff.
    keep = abs(modes)<=24
    alpha,beta = initial_positive[:,keep],negative[:,keep]
    metric_error = np.linalg.norm(alpha.conj().T@alpha-beta.conj().T@beta-np.eye(sum(keep)),2)
    assert metric_error<5e-12
    counts = [np.sum(abs(negative[np.ix_(abs(modes)<=c,abs(modes)<=c)])**2)
              for c in (12,24,48,72)]
    assert counts[-1]>counts[0]>0 and counts[-1]-counts[-2]<1e-4
    print(f"Bogoliubov particle-number partial sums {counts}; symplectic error {metric_error:.3g}")


def proper_normal_loop():
    # The longitudinal scale follows from the two standing waves and the area.
    quadrature,weights = np.polynomial.legendre.leggauss(10)
    def mode_values(t):
        return .71*jv(0,2*t), .23*yv(0,3*t), 1.42*jvp(0,2*t), .69*yvp(0,3*t)
    def conformal(t,z):
        a,b,ap,bp = mode_values(t)
        harmonic = t*((ap*a*np.cos(4*z)-bp*b*np.cos(6*z))/4
                      +(1.5*ap*b-bp*a)*np.sin(z)+(1.5*ap*b+bp*a)*np.sin(5*z)/5)
        sample = 1+(t[:,None]-1)*(1+quadrature)/2
        aa,bb,ad,bd = mode_values(sample)
        mean_rate = -1/(4*sample)+sample*(ad*ad+4*aa*aa+bd*bd+9*bb*bb)/4
        return harmonic+(t-1)*(mean_rate@weights)/2
    count = 129
    z=2*np.pi*np.arange(count)/count
    freq=np.fft.fftfreq(count)*count
    def diff(f):
        return np.fft.ifft(1j*freq*np.fft.fft(f)).real
    a,b=advances(z)
    base=np.array([1+a[0]+b[0],z])
    def tangent(x):
        return np.array([diff(x[0]),1+diff(x[1]-z)])
    def generator(x,rate):
        tt,zz=tangent(x)
        return rate*np.exp(-conformal(*x))*np.array([zz,tt])/np.sqrt(zz**2-tt**2)
    n,m=1+.32*np.sin(3*z), 1+.29*np.cos(2*z)
    gn,gm=generator(base,n),generator(base,m)
    step=3e-5
    bracket=(generator(base+step*gn,m)-generator(base-step*gn,m)
             -generator(base+step*gm,n)+generator(base-step*gm,n))/(2*step)
    tangent_x=tangent(base)
    area=tangent_x[1]**2-tangent_x[0]**2
    adv=(m*diff(n)-n*diff(m))*tangent_x/area
    target=np.exp(-2*conformal(*base))*adv
    fixed_background=np.sqrt(base[0])*adv
    residual=np.max(abs(bracket-target))
    wrong=np.max(abs(bracket-fixed_background))
    assert residual<2e-8 and wrong>.01
    print(f"Nonuniform proper-normal bracket error {residual:.3g}; "
          f"error dropping the wave contribution to longitudinal geometry {wrong:.6g}")


def vacuum_phase_loop():
    # Finite Fourier-Galerkin symplectic maps, with a common initial vacuum.
    # Real orthonormal modes allow the symplectic defect and squeezed states
    # to be computed without losing high-frequency states at a sharp projection.
    max_mode,samples = 4,65
    z = 2*np.pi*np.arange(samples)/samples
    basis = [np.ones(samples)]
    derivative = [np.zeros(samples)]
    freq = [1.]
    for n in range(1,max_mode+1):
        cos,sin = np.sqrt(2)*np.cos(n*z),np.sqrt(2)*np.sin(n*z)
        basis.extend([cos,sin])
        derivative.extend([-n*sin,n*cos])
        freq.extend([n,n])
    basis,derivative,freq=np.array(basis),np.array(derivative),np.array(freq)
    dim=len(freq)
    zero,eye=np.zeros((dim,dim)),np.eye(dim)
    skew=np.block([[zero,eye],[-eye,zero]])
    def squeeze(advance,tilt_rate):
        def ode(s,data):
            b=s*tilt_rate
            t=1+s*advance
            scale=advance/(1-b*b)
            pp=(basis*scale)@basis.T
            xx=(derivative*scale)@derivative.T+(basis*(advance/(4*t*t)))@basis.T
            px=-(basis*(scale*b))@derivative.T
            generator=skew@np.block([[xx,px.T],[px,pp]])/samples
            return (generator@data.reshape(2*dim,2*dim)).ravel()
        res=solve_ivp(ode,(0,1),np.eye(2*dim).ravel(),method='DOP853',rtol=4e-12,atol=4e-14)
        assert res.success
        transfer=res.y[:,-1].reshape(2*dim,2*dim)
        assert np.linalg.norm(transfer.T@skew@transfer-skew)<8e-10
        norm=np.r_[np.sqrt(freq),1/np.sqrt(freq)]
        transfer=norm[:,None]*transfer/norm[None,:]
        xx,xp,px,pp=(transfer[:dim,:dim],transfer[:dim,dim:],
                      transfer[dim:,:dim],transfer[dim:,dim:])
        alpha=(xx+pp+1j*(px-xp))/2
        beta=(xx-pp+1j*(px+xp))/2
        quadratic=-np.linalg.solve(alpha,beta)
        assert np.linalg.norm(quadratic-quadratic.T)<8e-10
        return quadratic
    A,B=advances(z)
    verts=[zero.astype(complex),squeeze(*A),squeeze(A[0]+B[0],A[1]+B[1]),squeeze(*B)]
    def overlap_angle(v,u):
        vals=np.linalg.eigvals(v.conj().T@u)
        return -.5*np.sum(np.imag(np.log1p(-vals)))
    phase=sum(overlap_angle(verts[(i+1)%4],verts[i]) for i in range(4))
    assert 1e-8<abs(phase)<.05
    print(f"Phase around four slices from independently real overlaps (absolute) {abs(phase):.8g} rad")


if __name__=='__main__':
    two_orders()
    particle_creation()
    proper_normal_loop()
    vacuum_phase_loop()
