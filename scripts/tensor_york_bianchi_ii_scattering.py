"""Scalar-clock scattering of diagonal homogeneous Bianchi II shear.

The integer Heisenberg fundamental cell has coordinate volume one. Units
set 16πG=1. The logarithmic Misner variables have the flat ordering. The
constraint, kinetic terms and massless scalar clock are inputs. There are
two anisotropies here and no inhomogeneous gravitational wave modes.
"""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import loggamma, roots_legendre


def ricci_scalar(scales):
    """Use the invariant orthonormal frame and Koszul's formula."""
    a, b, c = scales
    bracket = np.zeros((3,3,3))
    bracket[1,2,0] = a/(b*c)
    bracket[2,1,0] = -a/(b*c)
    connection = (bracket-bracket.transpose(2,0,1)+bracket.transpose(1,2,0))/2
    result = 0.
    for i in range(3):
        for j in range(3):
            result += (connection[j,j] @ connection[i,:,i]
                       -connection[i,j] @ connection[j,:,i]
                       -bracket[i,j] @ connection[:,j,i])
    return result


def potential_check():
    alpha, plus, minus = .21, -.16, .31
    scales = np.exp([alpha+plus+np.sqrt(3)*minus,
                     alpha+plus-np.sqrt(3)*minus, alpha-2*plus])
    curvature = ricci_scalar(scales)
    a,b,c = scales
    np.testing.assert_allclose(curvature,-a*a/(2*b*b*c*c))
    parallel = (plus+np.sqrt(3)*minus)/2
    z = (alpha+2*parallel)/np.sqrt(3)
    np.testing.assert_allclose(2*np.prod(scales)**2*curvature,-np.exp(4*np.sqrt(3)*z))


def reflection_ode(nu, hbar):
    """Independent wall solution in u=log(exp(2√3 z)/ħ)."""
    xmax, uleft = 36., -13.
    def ode(u, value):
        return value[1], (np.exp(2*u)-nu**2)*value[0]
    log_derivative = -xmax-.5+(4*nu**2+1)/(8*xmax)
    solution = solve_ivp(ode, (np.log(xmax),uleft), [1.,log_derivative],
                         method='DOP853',rtol=2e-12,atol=2e-13)
    assert solution.success
    value, derivative = solution.y[:,-1]
    phase_z = nu*(uleft+np.log(hbar))
    measured = (np.exp(-2j*phase_z)*(value+derivative/(1j*nu))/
                (value-derivative/(1j*nu)))
    exact = np.exp(loggamma(-1j*nu)-loggamma(1j*nu)-2j*nu*np.log(2*hbar))
    print(f"ν={nu:g}, ħ={hbar:g}, reflected phase {np.angle(measured):.9f}, "
          f"complex error {abs(measured-exact):.3g}")
    np.testing.assert_allclose(measured, exact, atol=2e-9,rtol=0)


def rule(lo, hi, count):
    x,w = roots_legendre(count)
    return (lo+hi)/2+(hi-lo)*x/2, (hi-lo)*w/2


def real_modes(z, nu):
    """Kontorovich–Lebedev modes, delta normalized on dz for ħ=1.

    The normalization squared is 4√3 ν sinh(πν)/π². The integral contour
    shift suppresses cancellation for imaginary-order Bessel functions.
    See https://dlmf.nist.gov/10.43.v for the transform.
    """
    t,w = rule(0,38,620)
    angle = np.pi/3
    x = np.exp(2*np.sqrt(3)*z[:,None])
    plane = np.exp(-x*(np.cosh(t)*np.cos(angle)+1j*np.sinh(t)*np.sin(angle)))
    bessel = ((plane*w) @ np.exp(1j*t[:,None]*nu)).real*np.exp(-angle*nu)
    return bessel*2/np.pi*np.sqrt(np.sqrt(3)*nu*np.sinh(np.pi*nu))


def reflected_packet():
    """Square-integrable state in all three geometric variables.

    Flat normalized amplitudes on finite p_t,p_y intervals. Plancherel
    gives the diagonal average over these labels for every z observable.
    """
    pt, wt = rule(22.,24.,8)
    py, wy = rule(1.,2.,6)
    nu, w = rule(2.1,5.7,140)
    weights_xy = (wt[:,None]*wy[None,:]/2).ravel()
    omega_sq = ((pt[:,None,None]**2-py[None,:,None]**2)/12 - nu[None,None,:]**2)
    assert omega_sq.min() > 0
    omega = np.sqrt(omega_sq).reshape(-1,len(nu))
    # Compact supported taper makes truncation in the scattering coordinate small.
    envelope = np.exp(-(nu-4)**2/(4*.4**2))*np.sin(np.pi*(nu-2.1)/3.6)**2
    envelope /= np.sqrt(w @ envelope**2)
    dz = .006
    z = np.arange(-7.5,1.5,dz)
    modes = real_modes(z,nu)
    mean_nu = w @ (nu*envelope**2)
    history = []
    for time in (-14.,-7.,0.,7.,14.):
        psi = modes @ ((w*envelope)*np.exp(-1j*time*omega)).T
        density = abs(psi)**2 @ weights_xy
        norm = dz*density.sum()
        mean_z = dz*z @ density
        momentum = dz*np.sum((psi.conj()*np.gradient(psi,dz,axis=0)).imag @ weights_xy)
        print(f"χ={time:5.1f}  norm={norm:.7f}  <z>={mean_z:.6f}  <p_z>={momentum:.5f}")
        assert abs(norm-1)<1e-4
        history.append((mean_z,momentum))
    mean_t = weights_xy @ np.broadcast_to(pt[:,None],(len(pt),len(py))).ravel()
    # Covectors before and after the elastic reflection in z.
    p_in = np.array(history[0][1])
    p_out = np.array(history[-1][1])
    alpha_in,alpha_out = (2*mean_t+np.array([p_in,p_out]))/np.sqrt(3)
    beta_in,beta_out = (mean_t+2*np.array([p_in,p_out]))/np.sqrt(3)
    print(f"<p_alpha> {alpha_in:.5f} -> {alpha_out:.5f}, "
          f"<p_beta_parallel> {beta_in:.5f} -> {beta_out:.5f}")
    np.testing.assert_allclose([alpha_out-alpha_in,beta_out-beta_in],
                               [4*mean_nu,8*mean_nu],rtol=.002)
    assert history[0][0]<history[1][0]<history[2][0]
    assert history[2][0]>history[3][0]>history[4][0]
    assert p_in < 0 < p_out


if __name__ == "__main__":
    potential_check()
    for frequency, hbar in ((.7,.65),(2.5,1.),(5.5,1.25)):
        reflection_ode(frequency,hbar)
    reflected_packet()
