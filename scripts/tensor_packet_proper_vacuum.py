"""Separate proper clocks versus a common conditioned Gaussian pin on actual rod differences."""

import numpy as np


COFRAME=np.array([[1.1,.08,-.06],[.08,.76,.05],[-.06,.05,.62]])
SKEW=np.array([[0.,-1.,0.],[1.,0.,0.],[0.,0.,0.]])


def determinants(c,x):
    return np.linalg.det(c+x),np.linalg.det(c-x)


def check_coarse_density():
    rng=np.random.default_rng(830214)
    det=np.linalg.det(COFRAME)
    cof=det*np.linalg.inv(COFRAME).T
    for sigma in (.055,.17,.38):
        x=rng.normal(0.,sigma,size=(180000,3,3))
        dl,dr=determinants(COFRAME,x)
        data=dl*dr
        expected=det**2-sigma**2*np.sum(cof*cof)+2*sigma**4*np.sum(COFRAME**2)-6*sigma**6
        err=data.std()/np.sqrt(len(data))
        assert abs(data.mean()-expected)<4.5*err
        positive=(dl>0)&(dr>0)
        print(f"sigma={sigma:g}: signed coarse weight {data.mean():.6f} ± {err:.6f}, "
              f"exact {expected:.6f}, positive-branch weight {np.mean(data*positive):.6f}")


def check_domain():
    # A regular rank-two zero of D_L with its partner D_R nonsingular.
    # D_L=det(C)*t and D_R=det(C)*(2-t) on this transverse section.
    det=np.linalg.det(COFRAME)
    for cut in (1e-3,1e-6,1e-9):
        upper=.35
        bare=np.log(upper/cut)/det
        corrected=det*(2*(upper-cut)-(upper**2-cut**2)/2)
        next_moment=2*np.log(upper/cut)-(upper-cut)
        print(f"D_L transverse cutoff {cut:g}: bare inverse {bare:.4f}, "
              f"weighted inverse {corrected:.6f}, weighted inverse square {next_moment:.4f}")


def proper_pin(weight, ground):
    pinned=np.sqrt(weight)*ground
    return np.diag(weight)-np.outer(pinned,pinned)


def check_conditional_spectrum():
    rng=np.random.default_rng(10411)
    samples=rng.normal(0.,.19,(95,3,3))
    dl,dr=determinants(COFRAME,samples)
    samples=samples[(dl>0)&(dr>0)]
    det=np.linalg.det(COFRAME)
    for t in (3.,10.,40.):
        shear=t*COFRAME@SKEW
        x=np.concatenate((samples,-samples,shear[None,...],-shear[None,...]))
        dl,dr=determinants(COFRAME,x)
        np.testing.assert_allclose(dl[-2:],det*(1+t*t),rtol=2e-14)
        # Opposed tail nodes have equal Gaussian quadrature mass.
        probability=np.r_[np.ones(len(x)-2),1e-24,1e-24]
        ground=np.sqrt(probability/probability.sum())
        wl,wr=1/dl,1/dr
        hl,hr=proper_pin(wl,ground),proper_pin(wr,ground)
        exact=np.sqrt(dl)*ground
        np.testing.assert_allclose(hl@exact,0.,atol=4e-15)
        both=hl+hr
        inv_sqrt=1/np.sqrt(wl+wr)
        normalized=inv_sqrt[:,None]*both*inv_sqrt[None,:]
        kappa=.5-np.sum(ground**2*np.sqrt(dl*dr)/(dl+dr))
        np.testing.assert_allclose(np.linalg.eigvalsh(normalized)[0],kappa,atol=2e-15)
        mode=np.zeros(len(x)); mode[-2:]=[1/np.sqrt(2),-1/np.sqrt(2)]
        predicted=2/(det*(1+t*t))
        np.testing.assert_allclose(both@mode,predicted*mode,atol=3e-15)
        print(f"escape shear {t:g}, conditioned-pin energy {mode@both@mode:.8f}, "
              f"exact weighted-form lower coefficient {kappa:.7f}")


def check_small_noise():
    rng=np.random.default_rng(171023)
    g=rng.normal(size=(140000,3,3))
    target=np.sum(np.linalg.inv(COFRAME)**2)/4
    for sigma in (.11,.055,.025):
        dl,dr=determinants(COFRAME,sigma*g)
        good=(dl>0)&(dr>0)
        roots=np.sqrt(dl[good])-np.sqrt(dr[good])
        kappa=np.mean(roots**2/(2*(dl[good]+dr[good])))
        print(f"sigma={sigma:g}: kappa/sigma² {kappa/sigma**2:.6f}, limit {target:.6f}")
    assert abs(kappa/sigma**2/target-1)<.015


def check_geometric_cost():
    rng=np.random.default_rng(24017)
    s=.35
    z=rng.normal(size=(200000,3,3))
    for e in (np.zeros((3,3)),COFRAME,8*COFRAME):
        x=e+s*z
        weights=np.abs(np.linalg.det(x))
        weights/=weights.sum()
        mean=np.einsum("a,aij->ij",weights,x)
        scaled_metric=np.sum(weights*np.sum((x-mean)**2,axis=(1,2)))/(4*s*s)
        print(f"Reference magnitude {np.linalg.norm(e):.3f}, "
              f"s² tr(quantum metric) {scaled_metric:.5f}, rigorous floor 1.5")
        assert scaled_metric>1.5
        if np.linalg.norm(e)==0:
            np.testing.assert_allclose(scaled_metric,3,atol=.025)


def check_confined_slow_geometry():
    # Two slow coframes exchange with rate 1/2 and have an isolated uniform ground.
    # Diagonal fast rods diag(D,1,1) make D the observed physical volume.
    slow = np.array([[0.5, -0.5], [-0.5, 0.5]])
    for largest_volume in (20., 80., 320.):
        volumes = np.r_[np.linspace(.25, 6., 24), largest_volume]
        fast_rays = []
        full = np.kron(slow, np.eye(len(volumes)))
        for i, center in enumerate((1., 4.)):
            raw = np.exp(-(volumes - center)**2 / (4 * .55**2))
            raw /= np.linalg.norm(raw)
            corrected = np.sqrt(volumes) * raw
            fast_rays.append(corrected / np.linalg.norm(corrected))
            block = slice(i * len(volumes), (i + 1) * len(volumes))
            full[block, block] += proper_pin(1 / volumes, raw)
        projected = .5 * (1 - abs(fast_rays[0] @ fast_rays[1]))
        ground = np.linalg.eigvalsh(full)[0]
        assert 0 < ground <= 1 / largest_volume + 2e-15
        assert projected > .45
        print(f"Two confined slow coframes, maximal fast volume {largest_volume:g}: "
              f"exact bottom {ground:.8f}, conditional-vacuum bottom {projected:.8f}")


def check_native_mobility():
    # Use a genuine nine-coordinate Gaussian (not a radial truncation). The raw
    # first-order derivative of a translated equal-width Gaussian is exactly a
    # constant times that Gaussian, so only ordinary expectations are needed.
    rng = np.random.default_rng(143377)
    width = .65
    raw_noise = rng.normal(0., width, (100000, 3, 3))
    for t in (4., 16., 64.):
        rods = t * np.eye(3) + raw_noise
        norm_squared = np.einsum("nij,nij->n", rods, rods)
        physical_norm = np.mean(np.abs(np.linalg.det(rods)))
        energies = []
        for p in (0, 1, 2):
            mobility = (1 + norm_squared)**(p / 2)
            energy = 3 * t**2 * mobility.mean() / (4 * width**4 * physical_norm)
            leading = 3**(1 + p / 2) * t**(p - 1) / (4 * width**4)
            energies.append(energy)
            if t == 64:
                np.testing.assert_allclose(energy, leading, rtol=.001)
        print(f"Nine-rod escape sample t={t:g}: p=0,1,2 energies "
              + ", ".join(f"{x:.6f}" for x in energies))
        trace_coordinate = np.trace(rods, axis1=1, axis2=2) / np.sqrt(3)
        traceless_norm_squared = norm_squared - trace_coordinate**2
        prefactor = t**2 / (4 * width**4 * physical_norm)
        shear_energy = prefactor * (3 + np.mean(traceless_norm_squared))
        dilation_energy = prefactor * (3 + np.mean(trace_coordinate**2))
        np.testing.assert_allclose(np.mean(traceless_norm_squared), 8 * width**2, rtol=.005)
        np.testing.assert_allclose(np.mean(trace_coordinate**2), 3*t**2 + width**2, rtol=.001)
        print(f"Same t={t:g}, all eight trace-free affine updates {shear_energy:.6f}, "
              f"single common dilation update {dilation_energy:.6f}")


def check_quartic_confinement():
    # Radial restriction A=xI, x>=.3. Reversible nearest-neighbor gradients
    # annihilate each raw Gaussian exactly before the proper volume sandwich.
    h = .15
    coupling = .12
    previous = None
    for edge_count in (35, 60, 105):
        x = .3 + h * np.arange(edge_count + 1)
        midpoint = (x[1:] + x[:-1]) / 2
        clock = x**(-1.5)
        full = np.kron(coupling * np.array([[1., -1.], [-1., 1.]]), np.eye(len(x)))
        for i, center in enumerate((1., 2.)):
            width = .55
            log_ratio = ((x[1:] - center)**2 - (x[:-1] - center)**2) / (4 * width**2)
            row = np.arange(edge_count)
            derivative = np.zeros((edge_count, len(x)))
            derivative[row, row] = -np.exp(-log_ratio / 2) / h
            derivative[row, row + 1] = np.exp(log_ratio / 2) / h
            np.testing.assert_allclose(
                derivative @ np.exp(-(x - center)**2 / (4 * width**2)), 0., atol=3e-15
            )
            weighted = np.sqrt(1 + midpoint**2)[:, None] * derivative * clock[None, :]
            block = slice(i * len(x), (i + 1) * len(x))
            full[block, block] += weighted.T @ weighted
        bottom = np.linalg.eigvalsh(full)[0]
        assert bottom > .005
        if previous is not None:
            np.testing.assert_allclose(bottom, previous, atol=1.e-6)
        print(f"Two slow sites and reversible growing mobility, maximal rod "
              f"{x[-1]:.2f}, bottom {bottom:.8f}")
        previous = bottom


if __name__=="__main__":
    check_coarse_density()
    check_domain()
    check_conditional_spectrum()
    check_small_noise()
    check_geometric_cost()
    check_confined_slow_geometry()
    check_native_mobility()
    check_quartic_confinement()
