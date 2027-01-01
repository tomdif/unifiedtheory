"""Local volume phase, a tilted Minkowski clock slice, and coupled near-CMC data."""
import numpy as np
from scipy.linalg import solve


def spectral_grid(n):
    u=2*np.pi*np.arange(n)/n
    k=np.fft.fftfreq(n,1/n)
    def diff(v, order=1):
        return np.fft.ifft((1j*k)**order*np.fft.fft(v)).real
    def poisson(v):
        assert abs(np.mean(v)) < 1e-11
        out=np.fft.fft(v)
        out[0]=0
        out[1:]/=-k[1:]**2
        return np.fft.ifft(out).real
    return u, diff, poisson


def phase_measurement():
    u,diff,_=spectral_grid(95)
    def vol(x):
        return 1+.2*np.cos(x)
    tau=.4*np.cos(2*u)-.7*np.sin(u)
    xi=.7*np.cos(u)-.27*np.sin(2*u)
    def phase(eps):
        # Point-dependent pullback of the physical density at the external, fixed clock setting.
        return (4/3)*2*np.pi*np.mean(tau*vol(u+eps*xi)*(1+eps*diff(xi)))
    step=1e-4
    measured=(phase(step)-phase(-step))/(2*step)
    predicted=-(4/3)*2*np.pi*np.mean(vol(u)*xi*diff(tau))
    np.testing.assert_allclose(measured,predicted,atol=3e-9)
    print(f"Measured volume-phase slope {measured:.10f}, charge identity {predicted:.10f}")


def tilted_slice():
    y,diff,poisson=spectral_grid(95)
    # In flat ambient Minkowski take x'(y)=cosh(beta), t'(y)=sinh(beta).
    beta=.21*np.sin(y)+.08*np.sin(2*y)
    curvature=diff(beta)
    tau=-curvature
    phi=np.exp(.12*np.cos(2*y)+.07*np.sin(3*y))
    vq=phi**-6
    # In this gauge the physical density phi^6 vq is exactly one.
    # For the weighted vector square, L_q^dagger N_q^-1 L_q X = -(8/3)phi^6 X''.
    source=(4/3)*phi**6*diff(tau)
    x=poisson(-3*source/(8*phi**6))
    np.testing.assert_allclose(x,beta/2,atol=4e-14)
    sigma2=phi**12*(8/3)*diff(x)**2
    r_q=-8*phi**5*diff(1/phi,2)
    lap_phi=diff(phi**-2*diff(phi))/vq
    scalar=-8*lap_phi+r_q*phi-sigma2*phi**-7+(2/3)*tau**2*phi**5
    correct_ck=np.mean(vq*source)
    wrong_ck=np.mean(vq*(4/3)*diff(tau))
    assert abs(wrong_ck)>1e-4 and abs(correct_ck)<1e-12
    assert np.max(np.abs(scalar))<5e-10
    assert abs(np.mean(np.sinh(beta)))<1e-12
    print(f"Tilted flat slice: recovered shift error {np.max(abs(x-beta/2)):.2g}, "
          f"scalar residual {np.max(abs(scalar)):.2g}; wrong-weight CK obstruction {wrong_ck:.8f}")


def near_cmc():
    y,diff,poisson=spectral_grid(65)
    tau=1+.12*np.cos(y)+.03*np.cos(2*y)
    dtau=diff(tau)
    # Spatially even scalar and odd vector sector kills the translation obstruction.
    d2=np.column_stack([diff(e,2) for e in np.eye(len(y))])
    def relax_phi(shear2,initial):
        phi=initial.copy()
        for _ in range(12):
            eq=-8*d2@phi-shear2/phi**7+(2/3)*tau**2*phi**5
            if np.max(abs(eq))<6e-12: break
            jac=-8*d2+np.diag(7*shear2/phi**8+(10/3)*tau**2*phi**4)
            phi-=solve(jac,eq,assume_a='sym')
            assert phi.min()>0
        return phi
    def iterate(weight):
        phi=np.ones(len(y))
        for count in range(30):
            x=poisson(-.5*phi**weight*dtau)
            shift=diff(x)
            # Sigma_0=diag(2/3,-1/3,-1/3), a transverse tracefree seed.
            shear2=(2/3)*(1+2*shift)**2
            updated=relax_phi(shear2,phi)
            delta=np.max(abs(updated-phi))
            phi=updated
            if delta<2e-13: break
        vector=-(8/3)*diff(x,2)-(4/3)*phi**6*dtau
        scalar=-8*diff(phi,2)-shear2/phi**7+(2/3)*tau**2*phi**5
        return phi,count+1,np.max(abs(vector)),np.max(abs(scalar))
    phi,n,vec,sc=iterate(6)
    _,_,wrong,_=iterate(0)
    assert vec<1e-10 and sc<1e-10 and wrong>1e-2 and np.ptp(phi)>.02
    print(f"Near-CMC alternating relaxations {n}, phi range [{min(phi):.8f},{max(phi):.8f}], "
          f"vector/scalar residuals {vec:.2g}/{sc:.2g}; wrong-density vector residual {wrong:.8f}")


if __name__=='__main__':
    phase_measurement()
    tilted_slice()
    near_cmc()
