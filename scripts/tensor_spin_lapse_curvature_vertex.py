"""The trace/two-shear Taylor coefficient of the actual selected compact port."""
import numpy as np

from tensor_packet_radiative_clock import coframe, fold, port_coefficients
from tensor_packet_rotation_force import EPS, quat, read


def direct_port(rho, strain, a, tag=1.):
    rods = coframe(strain)
    rods[:,:2,:2] *= np.exp(rho/2)[:,None,None]
    source = np.einsum("ik,xkb->xib", EPS[:,2], rods-np.roll(rods,1,axis=0))
    mass = np.einsum("ijk,abc,xkc->xiajb", EPS,EPS,rods).reshape(-1,9,9)
    rotation = -np.linalg.solve(mass, source.reshape(-1,9,1))[...,0].reshape(-1,3,3)
    links = quat(rotation,1.)
    return read(rods,tag,a,[links,links,links,np.roll(links,-1,axis=0)])/tag


def second(x):
    return np.roll(x,1)+np.roll(x,-1)-2*x


def plus_cubic(rho, s, a, tag=1.):
    boundary = .5*(rho+np.roll(rho,-1))
    spring = boundary*((np.roll(s,-1)-s)/a)**2
    mass = (1+tag**2)/(16*tag)+(1-a*a)*tag/4
    derivative = 1/(8*tag)+(1-a*a)*tag/2
    third = 1/24+(1+tag**2)/8+tag**2/6
    lr, ls = second(rho), second(s)
    compact = -(3*third/(a*a)+3*a**6*tag*mass)*lr*ls**2
    mixing = a*(mass*(lr*second(s*s)+2*ls*second(rho*s))
                + derivative*(rho*ls**2-2*s*lr*ls))
    return (spring+compact+mixing).mean()


def cross_cubic(rho, t, a, tag=1.):
    spring = .5*(rho+np.roll(rho,-1))*((np.roll(t,-1)-t)/a)**2
    dr,dt = rho-np.roll(rho,1), t-np.roll(t,1)
    lr,lt = second(rho),second(t)
    horizontal = (dr*np.roll(dt,-1)**2-np.roll(dr,-1)*dt**2)/(8*a*a)
    delta = 1+tag**2
    compact = -(delta/(8*a*a)+a**6*delta/16)*lr*lt**2
    mixing = a*((delta/(16*tag)+(1-a*a)*tag/4)*lr*second(t*t)
                +delta/(8*tag)*lt*second(rho*t)+rho*lt**2/(8*tag)
                -(1-a*a)*tag/2*t*lr*lt)
    return (spring+horizontal+compact+mixing).mean()


def direct_cubic(rho, strain, a, h, tag=1.):
    total = 0.
    for sr in (-1,1):
        shape = direct_port(sr*h*rho,h*strain,a,tag)+direct_port(sr*h*rho,-h*strain,a,tag)
        trace = direct_port(sr*h*rho,0*strain,a,tag)
        total += sr*(shape-2*trace).mean()
    return total/(4*h**3)


def constant_hessian(strain, rho, a):
    c = np.exp(rho)
    eta_t = a**5*c*(1+c)/8
    eta_s = eta_t+a**5*(1-a*a)*c*c/2
    result = np.zeros(len(strain))
    for y, gain in zip(strain.T, (eta_s,eta_t)):
        result += c*((np.roll(y,-1)-y)/a)**2 + gain*(second(y)/a**2)**2
    return result


def check_actual_port():
    rng = np.random.default_rng(146)
    for n in (9,17,27):
        a = 2*np.pi/n
        rho = rng.normal(size=n)
        shape = rng.normal(size=(n,2))
        for c in (-.29,.16):
            h = .0013

            def hessian(h):
                args = np.full(n,c)
                return (direct_port(args,h*shape,a)+direct_port(args,-h*shape,a))/(2*h*h)

            got = (4*hessian(h/2)-hessian(h))/3
            expect = constant_hessian(shape,c,a)
            np.testing.assert_allclose(got,expect,atol=2e-7,rtol=2e-8)
        for label, strain in [("plus",shape*[1,0]), ("cross",shape*[0,1]), ("both",shape)]:
            h = .0018
            got = (4*direct_cubic(rho,strain,a,h/2)-direct_cubic(rho,strain,a,h))/3
            expect = plus_cubic(rho,strain[:,0],a)+cross_cubic(rho,strain[:,1],a)
            np.testing.assert_allclose(got,expect,rtol=5e-8,atol=6e-7)
            print(f"Actual selected compact port n={n}, random trace/{label} cubic "
                  f"{got:.8f}, analytic {expect:.8f}")
        actual, predicted = 0., 0.
        for tag,weight in [(1.,37/24), (2.,-13/24)]:
            for shape_screen in (shape,np.column_stack((shape[:,1],-shape[:,0]))):
                def mixed(h):
                    return direct_cubic(rho,shape_screen,a,h,tag)
                actual += .5*weight*(4*mixed(h/2)-mixed(h))/3
                predicted += .5*weight*(plus_cubic(rho,shape_screen[:,0],a,tag)
                                        +cross_cubic(rho,shape_screen[:,1],a,tag))
        np.testing.assert_allclose(actual,predicted,rtol=6e-8,atol=7e-7)
        print(f"Actual two-gain rotated-screen cubic n={n}, native minus analytic "
              f"{actual-predicted:.3g}")


def pair_vectors(n,r,polarization,pick=5):
    a = 2*np.pi/n
    k = np.arange(-(n//2),n//2+1)
    l = fold(k-r,n)
    ok = (k!=0)&(l!=0)
    k,l = k[ok],l[ok]
    dk, dl = 2*np.sin(a*k/2)/a, 2*np.sin(a*l/2)/a
    cos = np.cos(a*r/2)
    # Stable exact difference between endpoints and spin-face gain.
    bond_minus = -cos*np.sin(a*r/2)**2/(1+cos*cos)
    bond = 2*cos/(1+cos*cos)
    phase = (-1.)**((l+r-k)//n)
    def lap(j):
        return -4*np.sin(a*j/2)**2
    lr,lk,ll = lap(r),lap(k),lap(l)
    mass = (3-2*a*a)/8
    derivative = (5-4*a*a)/8
    spring_defect = phase*dk*dl*bond_minus
    # Polarize the real-space quadratic form with waves exp(-ikz), exp(ilz)
    # and imposed exp(irz). Centered L is self-adjoint.
    if not polarization:
        compact = -(11/(8*a*a)+3*a**6*mass)*lr*lk*ll
        mixing = a*(mass*(lr*lr+lk*lk+ll*ll)+derivative*(lk*ll-lr*(lk+ll)))
    else:
        # The backward bond is centered at j-1/2. Shifting a backward lapse
        # difference from j-1 to j+1 multiplies its Fourier symbol by -2i sin(ar).
        horizontal = phase*dk*dl*np.sin(a*r/2)*np.sin(a*r)/2
        compact = horizontal-(1/(4*a*a)+a**6/8)*lr*lk*ll
        mixing = a*((1/8+(1-a*a)/4)*lr**2+(lk**2+ll**2)/8
                    +lk*ll/8-(1-a*a)/4*lr*(lk+ll))
    gain = port_coefficients(a)[polarization]
    target_bending = gain/a**4*(bond*cos)*lk*ll
    diff = spring_defect+compact+mixing-target_bending
    wk,wl = abs(dk)*np.sqrt(1+gain*dk**2),abs(dl)*np.sqrt(1+gain*dl**2)
    weight = (wk+wl)/np.sqrt(8*n*wk*wl)
    native = phase*dk*dl*cos+compact+mixing
    # A common gain 1+c a²r²/4 changes each excess by c times this vector.
    return weight*diff, weight*native*(a*r)**2/4, diff[k==pick][0]


def check_free_wave():
    n,r = 17,3
    a = 2*np.pi/n
    z = a*np.arange(n)
    rho = np.exp(1j*r*z)
    cos = np.cos(a*r/2)
    bond = 2*cos/(1+cos*cos)
    for p, form in enumerate((plus_cubic,cross_cubic)):
        for k in (2,5,-8):
            l = fold(k-r,n)
            x,y = np.exp(-1j*k*z),np.exp(1j*l*z)
            primary = (form(rho,x+y,a)-form(rho,x-y,a))/4
            dk,dl = 2*np.sin(a*k/2)/a,2*np.sin(a*l/2)/a
            phase = (-1.)**((l+r-k)//n)
            target = phase*dk*dl*bond+port_coefficients(a)[p]*bond*cos*dk**2*dl**2
            np.testing.assert_allclose(primary-target,pair_vectors(n,r,p,k)[2],atol=2e-13)
    for pol,limit in enumerate((np.sqrt(2009/32),np.sqrt(183)/8)):
        for r in (1,3):
            predicted = r*r*limit
            for n in (65,257,1025,4097,16385):
                excess, _, soft = pair_vectors(n,r,pol)
                value = np.linalg.norm(excess)
                print(f"n={n:5d}, pol={pol}, r={r}, commutator/sqrt(n) {value:.8f}, "
                      f"smooth symbol defect {soft:.3g}, limit {predicted:.8f}")
            assert abs(value-predicted)<.003 and abs(soft)<1e-5
    # Orthogonal projection for one unrestricted scalar retiming of each transfer,
    # including a common gain tested simultaneously on both physical polarizations.
    for pols, prediction in [([0], (605/192)**.5), ([0,1],(4153/192)**.5)]:
        for n in (1025,4097,16385,65537):
            vectors = [pair_vectors(n,1,p) for p in pols]
            d = np.concatenate([v[0] for v in vectors])
            g = np.concatenate([v[1] for v in vectors])
            coefficient = -(d@g)/(g@g)
            minimum = np.linalg.norm(d+coefficient*g)
        c_limit = -107/6 if len(pols)==1 else -65/6
        np.testing.assert_allclose([coefficient,minimum], [c_limit,prediction],atol=.003)
        print(f"Optimal scalar profile {pols}, c={coefficient:.8f}, "
              f"minimum/sqrt(n)={minimum:.8f}, limit {prediction:.8f}")


if __name__ == "__main__":
    check_actual_port()
    check_free_wave()
