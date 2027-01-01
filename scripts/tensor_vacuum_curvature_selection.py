"""Compare microscopic vacuum energies for spatially rotated anisotropic coframes."""
import numpy as np
import sympy as sy
from scipy.sparse import coo_matrix

from tensor_spatial_cauchy import cof


def twist(angle):
    c, s = np.cos(angle), np.sin(angle)
    return np.array([[c,-s,0],[s,c,0],[0,0,1]])


def ricci_from_metric_jet(lengths, axis, angle_cs):
    """Exact scalar from the metric, inverse metric, and their coordinate jets."""
    c, s = map(sy.Rational, angle_cs)
    rotate = sy.Matrix([[c,-s,0],[s,c,0],[0,0,1]])
    generator = sy.Matrix([[0,-1,0],[1,0,0],[0,0,0]])
    g = rotate*sy.diag(*(x*x for x in lengths))*rotate.T
    g1 = generator*g-g*generator
    g2 = generator*g1-g1*generator
    inv = g.inv()
    inv1 = -inv*g1*inv
    def gamma(i,j,k, differentiate=False):
        def contraction(w, v):
            return sum(w[i,l]*(int(j==axis)*v[l,k]+int(k==axis)*v[j,l]-int(l==axis)*v[j,k])
                       for l in range(3))/2
        return (contraction(inv1,g1)+contraction(inv,g2)
                if differentiate else contraction(inv,g1))
    def ricci(i,j):
        return sum((gamma(k,i,j,True) if k==axis else 0)-
                   (gamma(k,i,k,True) if j==axis else 0)
                   +sum(gamma(k,k,l)*gamma(l,i,j)-gamma(k,j,l)*gamma(l,i,k)
                        for l in range(3)) for k in range(3))
    return sum(inv[i,j]*ricci(i,j) for i in range(3) for j in range(3))


def network_spectrum(n, axis, coupling):
    """Actual coupled Hessian from the on-site vacuum and squared port differences."""
    sites = list(np.ndindex(n,n,n))
    size = 3*len(sites)
    rows, cols, values = [], [], []
    def add(x, y, block):
        i = 3*np.ravel_multi_index(x, (n,n,n))
        j = 3*np.ravel_multi_index(y, (n,n,n))
        for a,b in np.ndindex(3,3):
            rows.append(i+a)
            cols.append(j+b)
            values.append(block[a,b])
    base = np.diag([2.,1.,1.])
    frames = {x:cof(twist(2*np.pi*x[axis]/n)@base) for x in sites}
    for x in sites:
        e = frames[x]
        add(x,x,e.T@e)
        for direction in range(3):
            y = list(x)
            y[direction] = (y[direction]+1)%n
            y = tuple(y)
            f = frames[y]
            add(x,x,coupling*(e.T@e))
            add(y,y,coupling*(f.T@f))
            add(x,y,-coupling*(e.T@f))
            add(y,x,-coupling*(f.T@e))
    matrix = coo_matrix((values,(rows,cols)),shape=(size,size)).toarray()
    return np.sqrt(np.linalg.eigvalsh(matrix))


def two_site_energy(angle, coupling):
    d = np.diag([1.,2.,2.])
    cross = d@twist(angle)@d
    diag = (1+coupling)*d@d
    stiffness = np.block([[diag,-coupling*cross],[-coupling*cross.T,diag]])
    return np.sqrt(np.linalg.eigvalsh(stiffness)).sum()/2


if __name__ == '__main__':
    a,b,c = (2,1,1)
    normal = -sy.Rational((a*a-b*b)**2,2*a*a*b*b*c*c)
    for cosine,sine in ((1,0),(0,1),(sy.Rational(3,5),sy.Rational(4,5))):
        assert ricci_from_metric_jet((a,b,c),2,(cosine,sine)) == normal
        in_plane = -sy.Rational(2*(a*a-b*b),a*a*b*b)*(cosine**2-sine**2)
        assert ricci_from_metric_jet((a,b,c),0,(cosine,sine)) == in_plane
    original = cof(np.diag([a,b,c]))
    for angle in (0., .3, 1.5, 3.3):
        rotated = cof(twist(angle)@np.diag([a,b,c]))
        np.testing.assert_allclose(rotated.T@rotated,original.T@original,atol=1e-14)
    print(f'mean scalar curvatures: flat 0, twist along z {normal}, twist along x 0')
    for coupling in (0., .1, 1.):
        spec_x = network_spectrum(4,0,coupling)
        spec_z = network_spectrum(4,2,coupling)
        error = np.max(abs(spec_x-spec_z))
        assert error<2e-13
        print(f'spring {coupling}: largest difference of vacuum normal frequencies {error:.3g}')
    angle, eps = .7, .002
    observed = (two_site_energy(angle,eps)-two_site_energy(0.,eps))/eps**2
    target = np.sin(angle)**2/(8*(1+2))
    np.testing.assert_allclose(observed,target,rtol=.01)
    print(f'single bond twist susceptibility {observed:.7f}, weak-coupling limit {target:.7f}')
