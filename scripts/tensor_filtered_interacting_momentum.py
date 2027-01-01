"""Filtered local interactions and spatial Ward charges of a convex scalar vacuum."""
import numpy as np
from scipy.linalg import eigh
from scipy.special import betainc, bdtr


def max_quartic_kernel(side, r):
    # Tensor-product filters: for one charge component the supremum in 3D on
    # the Cartesian grid is achieved with both transverse components zero.
    k = np.arange(side)
    k[k>=(side+1)//2] -= side
    theta = 2*np.pi*k/side
    s = np.sin(theta/2)**2
    cutoff = bdtr(r//8,r,s)
    # Exact integral of 1-f'_R, stable even when f_R is almost the identity.
    loss = np.pi*np.sign(k)*betainc(r+.5,.5,s)
    pairs = np.arange(side)
    b,c = np.meshgrid(pairs,pairs,indexing="ij")
    largest, normal, alias = 0.,0.,0.
    for i in pairs:
        j = (-i-b-c)%side
        winding = (k[i]+k[b]+k[c]+k[j])//side
        defect = 2*np.pi*winding - (loss[i]+loss[b]+loss[c]+loss[j])
        product = cutoff[i]*cutoff[b]*cutoff[c]*cutoff[j]
        size = np.abs(defect)*product
        normal = max(normal,size[winding==0].max(initial=0))
        alias = max(alias,size[winding!=0].max(initial=0))
        largest = max(largest, size.max())
    return largest, normal, alias


def oscillator_check(dim, g):
    # Four-site sine/cosine projection: x,y are the two real quadratures of
    # momentum pi/2. The spatial quartic restricts to a multiple of x⁴+y⁴.
    # Work with exact projections of powers, padding the ladder first.
    pad, w = dim+8, 1.2
    lower = np.diag(np.sqrt(np.arange(1,pad)),1)
    xfull = (lower+lower.T)/np.sqrt(2*w)
    pfull = 1j*np.sqrt(w/2)*(lower.T-lower)
    x = xfull[:dim,:dim]
    momentum = pfull[:dim,:dim]
    xp = [np.linalg.matrix_power(xfull,n)[:dim,:dim] for n in range(7)]
    h = np.diag(w*(np.arange(dim)+.5))+g*xp[4]
    levels, vectors = eigh(h)
    state = vectors[:,0]
    def moment(n):
        return state@xp[n]@state
    predicted = 32*g*g*(moment(6)*moment(2)-moment(4)**2)
    # Apply x*p_y - y*p_x and its commutator to a two-mode wavefunction.
    psi = np.outer(state,state)
    def charge(vec):
        return x@vec@momentum.T-momentum@vec@x.T
    def energy(vec):
        return h@vec+vec@h.T
    force = energy(charge(psi))-charge(energy(psi))
    nforce = np.linalg.norm(force)**2
    np.testing.assert_allclose(nforce,predicted,rtol=2e-7)
    assert levels[1]-levels[0] >= w-1e-10
    assert np.linalg.norm(charge(psi)) <= np.sqrt(nforce)/(levels[1]-levels[0])+1e-12
    # Free Gaussian upper bound from four centered Poincare steps.
    variance = 1/(2*w)
    free_force_sq = 32*g*g*(15-9)*variance**4
    assert nforce <= 24*free_force_sq
    return levels[1]-levels[0],nforce


if __name__ == "__main__":
    prev = np.inf
    for r in (8,16,32,64,128):
        value, normal, alias = max_quartic_kernel(60,r)
        print(f"R=L={r}: max filtered charge mismatch {value:.7g}, "
              f"normal {normal:.7g}, reciprocal {alias:.7g}")
        assert value < prev and normal>0 and alias>0
        prev = value
    for coupling in (.03,.2,.7):
        v = oscillator_check(90,coupling)
        np.testing.assert_allclose(v,oscillator_check(110,coupling),rtol=8e-8)
        print(f"Two quadratures, g={coupling:g}, interacting gap {v[0]:.7f}, "
              f"force variance {v[1]:.7f}")
