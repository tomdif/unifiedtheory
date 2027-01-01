"""Ground force of the local dark band at a scalar-flat, symmetry-free initial geometry."""
import numpy as np
from scipy.fft import fftn, ifftn
from scipy.linalg import expm
from scipy.sparse.linalg import LinearOperator, cg
import sympy as sp


def trajectory(x,y,z):
    return ((x*x-z*z)/2+(x**3-3*x*z*z+3*x*x*y+3*y*z*z-2*y**3)/6
            +(x**3*z-x*z**3)/6)


def slope(n, mass, scale=.24):
    """Traceless log-strain at the middle cell, q -> q exp(s diag(1,0,-1))."""
    size = 2.
    step = size/n
    x = ((np.arange(n)+n//2)%n-n//2)*step
    X,Y,Z = np.meshgrid(x,x,x,indexing='ij',sparse=True)
    radius2 = X*X+Y*Y+Z*Z
    u = np.clip((radius2-.60**2)/(.93**2-.60**2),0.,1.)
    switch = np.ones_like(radius2)
    switch[u>=1.] = 0.
    interior = (u>0.) & (u<1.)
    tau = u[interior]
    lo,hi = np.exp(-1/tau),np.exp(-1/(1-tau))
    switch[interior] = hi/(lo+hi)
    psi = 1+scale*trajectory(X,Y,Z)*switch
    assert psi.min()>.8
    inverse_root_mass = psi**-3
    conductivity = psi**2
    def operator(vec):
        shaped = vec.reshape(psi.shape)
        field = inverse_root_mass*shaped
        ans = np.zeros_like(field)
        for axis in range(3):
            flux = conductivity*(np.roll(field,-1,axis=axis)-field)/step**2
            ans += np.roll(flux,1,axis=axis)-flux
        return (mass**2*shaped+inverse_root_mass*ans).ravel()
    k2=(2*np.sin(np.pi*np.arange(n)/n)/step)**2
    flat_inverse=1/(mass**2+k2[:,None,None]+k2[None,:,None]+k2[None,None,:])
    def precondition(v):
        return ifftn(flat_inverse*fftn(v.reshape(psi.shape))).real.ravel()
    dim=n**3
    native=LinearOperator((dim,dim),matvec=operator,dtype=float)
    pre=LinearOperator((dim,dim),matvec=precondition,dtype=float)
    def inverse(rhs):
        out,code=cg(native,rhs,M=pre,rtol=3e-12,atol=0.)
        assert code==0
        return out
    terms=[]
    for axis in (0,2):
        d=np.zeros_like(psi)
        idx=[0,0,0]; idx[axis]=1
        d[0,0,0],d[tuple(idx)]=-1/step,1/step
        left=inverse((d*inverse_root_mass).ravel())
        right=inverse(left)
        terms.append(left@right)
    # E=-96 pi M^3 Tr(M^2+D)^-2 after volume subtraction, normalized C=1.
    return -192*np.pi*mass**3*(terms[0]-terms[1])/step**3


def finite_level_force():
    x, eps, strength, gap = 2.1,.3,4.,180.
    def h(z):
        return gap*np.array([[z*z,z*eps],[z*eps,eps*eps]])-np.diag([strength,0.])
    e,v=np.linalg.eigh(h(x))
    first=gap*np.array([[2*x,eps],[eps,0.]])
    second=np.diag([2*gap,0.])
    ground=v[:,0]
    force=ground@first@ground
    frozen=ground@second@ground
    relaxed=frozen-2*abs(v[:,1]@first@ground)**2/(e[1]-e[0])
    dx=1e-3
    vals=[np.linalg.eigvalsh(h(x+j*dx))[0] for j in (-1,0,1)]
    np.testing.assert_allclose((vals[2]-vals[0])/(2*dx),force,rtol=3e-6)
    np.testing.assert_allclose((vals[2]+vals[0]-2*vals[1])/dx**2,relaxed,rtol=3e-6)
    assert frozen>0 and relaxed<0
    print(f"Finite port ground-energy slope {force:.8f}, clamped Hessian {frozen:.8f}, "
          f"ground-energy Hessian {relaxed:.8f}")


def marker_test():
    """Probe a true finite filled band by changing the gradient matrix at just one site."""
    n, h, mass, eps, gap, bias = 5,.26,1.1,.45,850.,35.
    grid=(np.indices((n,n,n))+n//2)%n-n//2
    psi=1+.2*trajectory(*(h*grid)).ravel()
    identity=np.eye(n**3)
    d=[]
    for axis in range(3):
        shift=np.roll(identity.reshape((n,n,n,n**3)),-1,axis=axis).reshape(identity.shape)
        d.append((shift-identity)/h/psi[None,:]**3)
    a=mass**2*identity+sum(di.T@(psi[:,None]**2*di) for di in d)
    rows=np.array([di[0] for di in d])
    def lower(spectrum):
        trace=gap*(spectrum**2+eps**2)-bias
        scale=np.sqrt(trace**2+4*gap*bias*eps**2)
        return -2*gap*bias*eps**2/(trace+scale), scale
    vals,vectors=np.linalg.eigh(a)
    level,scale=lower(vals)
    fp=-2*gap*vals*level/scale
    overlaps=rows@vectors
    stress=-(overlaps*fp)@overlaps.T
    expected=2*(stress-np.eye(3)*np.trace(stress)/3)
    def energy(x):
        strain=np.outer(x,x)-np.eye(3)*(x@x)/3
        matrix=a+rows.T@(expm(-strain)-np.eye(3))@rows
        return lower(np.linalg.eigvalsh(matrix))[0].sum()
    axes=np.eye(3)
    def finite(delta):
        return np.array([[(energy(delta*(i+j))+energy(-delta*(i+j))
                           -energy(delta*(i-j))-energy(-delta*(i-j)))/(4*delta**2)
                          for j in axes] for i in axes])
    observed=(4*finite(.02)-finite(.04))/3
    relative=np.linalg.norm(observed-expected)/np.linalg.norm(expected)
    assert relative<2e-4
    curv=np.linalg.eigvalsh(expected)
    normalization=max(abs(curv))
    curv=curv/normalization   # Fix only time units for this coarse detector test.
    observed_curv=np.linalg.eigvalsh(observed)/normalization
    trap=1.3
    def logvol(t):
        return np.sum(np.log(np.cos(t*np.sqrt(trap**2+observed_curv))/np.cos(t*trap)))
    def volume_coeff(t):
        # Remove the small quadratic term left by finite-difference measurement error.
        return (logvol(2*t)-4*logvol(t))/(12*t**4)
    quartic=(4*volume_coeff(.02)-volume_coeff(.04))/3
    np.testing.assert_allclose(quartic,-np.dot(curv,curv)/12,rtol=6e-5)
    print(f"True 125-site filled-band marker Hessian relative error {relative:.2g}; "
          f"blank-referenced quartic coefficient {quartic:.8f}, "
          f"expected {-np.dot(curv,curv)/12:.8f} in normalized time")


def space_curvature_check():
    """Direct curvature of q0-u Ric(q0) near the initial event; u represents t squared."""
    x=sp.symbols('x:3')
    psi=1+trajectory(*x)
    grad=sp.Matrix([psi.diff(xi) for xi in x])
    ricci=(-2*sp.hessian(psi,x)/psi
           +(6*grad*grad.T-2*grad.dot(grad)*sp.eye(3))/psi**2)
    jet=sp.lambdify(x,[psi,ricci],"numpy")
    identity=np.eye(3)
    def scalar(parameter):
        step=.0006
        def metric(point):
            f,ric=jet(*point)
            return f**4*identity-parameter*ric
        def gamma(point):
            dg=np.array([(metric(point+step*e)-metric(point-step*e))/(2*step)
                         for e in identity])
            return .5*np.einsum('il,jlk->ijk',np.linalg.inv(metric(point)),
                                 dg+dg.swapaxes(0,2)-dg.swapaxes(0,1))
        origin=np.zeros(3)
        ch=gamma(origin)
        dch=np.array([(gamma(step*e)-gamma(-step*e))/(2*step) for e in identity])
        curvature=(np.einsum('iijk->jk',dch)-np.einsum('kiji->jk',dch)
                   +np.einsum('iil,ljk->jk',ch,ch)-np.einsum('ikl,lij->jk',ch,ch))
        return np.trace(np.linalg.solve(metric(origin),curvature))
    delta=.0007
    slope=(scalar(delta)-scalar(-delta))/(2*delta)
    np.testing.assert_allclose(slope,8.,atol=3e-4)
    tracefree=np.diag([4.,0.,-4.])
    # With C=1, mu=1/2, the volume equation gives the coefficient of t^4.
    expected=((.25*np.trace(tracefree@tracefree)+slope/3)/(12*(4/3)))
    np.testing.assert_allclose(expected,2/3,atol=2e-5)
    print(f"Initial dR/d(t^2) {slope:.8f}; log-volume fourth-power coefficients "
          f"positive rotor {expected:+.8f}, vacuum GR {-2/3:+.8f}")


def main():
    finite_level_force()
    marker_test()
    space_curvature_check()
    # Small- and large-mass limits are ordered. Increasing n here holds M fixed.
    for mass in (5.,9.):
        values=[]
        for n in ((24,40,64) if mass==5. else (24,40,64,96,120)):
            measured=slope(n,mass)
            values.append(measured)
            target=-4*.24
            print(f"M={mass:g}, {n}³ sites: native shear force density {measured:+.7f}; "
                  f"local Einstein variation {target:+.7f}",flush=True)
        assert all(x<0 for x in values)
        assert abs(values[-1]-target)<abs(values[0]-target)
        if mass==9.:
            assert abs(values[-1]/target-1)<.12


if __name__=='__main__':
    main()
