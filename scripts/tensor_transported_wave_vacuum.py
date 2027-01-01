"""A translating array of transverse oscillator vacua and a light-front probe."""
import numpy as np
from scipy import sparse
from scipy.integrate import solve_ivp
from scipy.sparse.linalg import factorized


def vacuum_profiles(grid, boundary_functions, mass=0.):
    """Return the ground-state centroid of positive local oscillator squares."""
    n=len(grid)-2
    edge=sparse.diags([-np.ones(n-1),2*np.ones(n),-np.ones(n-1)],[-1,0,1])
    lap=(sparse.kronsum(edge,edge)+(mass*(grid[1]-grid[0]))**2*sparse.eye(n*n)).tocsc()
    solve=factorized(lap)
    x,y=np.meshgrid(grid,grid,indexing='ij')
    profiles=[]
    for fun in boundary_functions:
        field=fun(x,y)
        force=np.zeros((n,n))
        force[0,:]+=field[0,1:-1]
        force[-1,:]+=field[-1,1:-1]
        force[:,0]+=field[1:-1,0]
        force[:,-1]+=field[1:-1,-1]
        mean=solve(force.ravel())
        np.testing.assert_allclose(lap@mean,force.ravel(),atol=3e-12)
        result=field.copy()
        result[1:-1,1:-1]=mean.reshape(n,n)
        profiles.append(result)
    return profiles


def continuum_check():
    # Boundary data alone for a nonpolynomial, inhomogeneous profile.
    errors=[]
    for n in (16,32,64):
        grid=np.linspace(-1,1,n+1)
        fun=lambda x,y:np.exp(x)*np.cos(y)
        profile,=vacuum_profiles(grid,[fun])
        exact=fun(*np.meshgrid(grid,grid,indexing='ij'))
        errors.append(np.max(abs(profile-exact)))
    assert errors[-1]<errors[0]/15
    # Breaking the common-height symmetry while preserving locality,
    # positivity and the shift dynamics produces a genuine Ricci source.
    grid=np.linspace(-1,1,65)
    one=lambda x,y:np.ones_like(x+y)
    flat,=vacuum_profiles(grid,[one])
    screened,=vacuum_profiles(grid,[one],mass=1.2)
    np.testing.assert_allclose(flat,1,atol=1e-12)
    c=len(grid)//2
    delta=(screened[c-1,c]+screened[c+1,c]+screened[c,c-1]+screened[c,c+1]-4*screened[c,c])/(grid[1]-grid[0])**2
    np.testing.assert_allclose(delta,1.2**2*screened[c,c],atol=3e-12)
    print(f'transverse vacuum interpolation errors: {errors}; symmetry-breaking Ricci control {-delta/2:.6g}')


def pulse(u):
    return .38*np.sin(2.3*u)+.14, -.27*np.cos(1.9*u)


def probe_check():
    size,span,steps,stop=112,9.,180,1.2
    dt=stop/steps
    grid=np.linspace(-span,span,size+1)
    plus,cross=vacuum_profiles(grid,[lambda x,y:x*x-y*y,lambda x,y:2*x*y])
    plus,cross=plus[:-1,:-1],cross[:-1,:-1]
    x,y=np.meshgrid(grid[:-1],grid[:-1],indexing='ij')
    momentum=2*np.pi*np.fft.fftfreq(size,grid[1]-grid[0])
    px,py=np.meshgrid(momentum,momentum,indexing='ij')
    initial=np.array([.65,-.37,.24,.17])
    def ray(u,state):
        a,b=pulse(u)
        return [state[2],state[3],a*state[0]+b*state[1],b*state[0]-a*state[1]]
    expected=solve_ivp(ray,[0,stop],initial,rtol=1e-12,atol=1e-13).y[:2,-1]
    # One autonomous permutation advances every longitudinal plane, including
    # its boundary tags. Sample the field at a fixed site after each shift.
    history=pulse(dt*(np.arange(steps)+.5))
    stream=np.array(history)[:,(-np.arange(steps))%steps].copy()
    errors=[]
    for k in (2.,5.):
        stream_k=stream.copy()
        wave=np.exp(-((x-initial[0])**2+(y-initial[1])**2)/(4*.57**2)
                    +1j*k*(initial[2]*x+initial[3]*y))
        wave/=np.linalg.norm(wave)
        free=np.exp(-.5j*dt*(px*px+py*py)/k)
        for _ in range(steps):
            a,b=stream_k[:,0]
            kick=np.exp(.25j*k*dt*(a*plus+b*cross))
            wave=kick*np.fft.ifft2(free*np.fft.fft2(kick*wave))
            stream_k=np.roll(stream_k,1,axis=1)
        density=abs(wave)**2
        np.testing.assert_allclose(density.sum(),1,atol=5e-13)
        errors.append(np.linalg.norm(np.array([(density*x).sum(),(density*y).sum()])-expected))
    crossing=np.array(expected)-(initial[:2]+stop*initial[2:])
    assert np.linalg.norm(crossing)>.12 and max(errors)<1e-5
    print(f'propagated pulse: Einstein lens displacement relative to free flight {crossing}; '
          f'wave-packet centroid errors at k=2 and k=5 are {errors}')


if __name__=='__main__':
    continuum_check()
    probe_check()
