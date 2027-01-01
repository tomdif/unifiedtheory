"""A coordinate-independent four-corner clock for two flat, relatively rotated input screens."""
import numpy as np

from tensor_cylindrical_two_shear_clock import null_link_probability


def incoming(grid, rate, angle):
    # Flat Jacobi transport X=R^T diag(1+ku,1-ku) R has X''=0.
    high, low = 1+rate*grid, 1-rate*grid
    area = high*low
    cs, sn = np.cos(angle), np.sin(angle)
    s11 = (high*high*cs*cs+low*low*sn*sn)/area
    s12 = (high*high-low*low)*cs*sn/area
    return area, np.column_stack([np.log(s11), s12/s11])


def corner_clock(size, n, a, b, angle):
    """Evolve only the two shapes. All interior clock readings use finite overlaps."""
    grid = np.linspace(0.,size,n+1)
    al, left = incoming(grid,a,0.)
    ar, right = incoming(grid,b,angle)
    area = al[:,None]+ar[None,:]-1.
    assert np.min(area)>0.
    shape = np.zeros((n+1,n+1,2))
    shape[:,0], shape[0,:] = left, right
    mixed_phase = 0.
    for diag in range(2,2*n+1):
        i = np.arange(max(1,diag-n),min(n,diag-1)+1)
        j = diag-i
        sw, se, nw = shape[i-1,j-1], shape[i,j-1], shape[i-1,j]
        free = se+nw-sw
        ne = free.copy()
        weight = (area[i,j]+area[i-1,j-1])/2
        da, db = al[i]-al[i-1], ar[j]-ar[j-1]
        for _ in range(5):
            pu, qu = ((se+ne-sw-nw)/2).T
            pv, qv = ((nw+ne-sw-se)/2).T
            exp2p = np.exp((se[:,0]+nw[:,0]+sw[:,0]+ne[:,0])/2)
            ne = free+np.column_stack((
                exp2p*qu*qv-(da*pv+db*pu)/(2*weight),
                -pu*qv-pv*qu-(da*qv+db*qu)/(2*weight)))
        shape[i,j] = ne
        timelike = null_link_probability(*sw.T,*ne.T)
        spacelike = null_link_probability(*se.T,*nw.T)
        mixed_phase += np.sum(spacelike-timelike)/2
    log_area_cross = np.log(area[-1,-1]/(al[-1]*ar[-1]))
    return mixed_phase-log_area_cross/4, shape[-1,-1]


def nutku_halil(size, a, b, angle):
    """Published interaction-region solution with unit incoming clocks."""
    x, y = a*size, b*size
    cx, cy = np.sqrt(1-x*x), np.sqrt(1-y*y)
    z = x*cy + np.exp(2j*angle)*y*cx
    area = 1-x*x-y*y
    norm = 1-abs(z)**2
    base_phase = .5*np.log(norm/(cx*cy*np.sqrt(area)))
    s11 = abs(1+z)**2/norm
    return base_phase, np.array([np.log(s11),2*z.imag/(norm*s11)])


def main():
    a, b = .6, .8
    for angle in (0.,np.pi/8,np.pi/4,np.pi/2):
        orthogonal = abs(angle-np.pi/4)<1e-12
        degree = 4 if orthogonal else 2
        expected = 3*(a*b)**2/4 if orthogonal else -a*b*np.cos(2*angle)
        print(f"angle {angle:.8f} rad, degree {degree}, coefficient {expected:+.8f}")
        for size in (.16,.08,.04,.02):
            phase, _ = corner_clock(size,48,a,b,angle)
            coeff = phase/size**degree
            print(f"  side {size:.2f}, scaled four-clock reading {coeff:+.8f}")
        assert abs(coeff-expected) < 3e-4
    v24, _ = corner_clock(.12,24,a,b,np.pi/4)
    v48, _ = corner_clock(.12,48,a,b,np.pi/4)
    v96, _ = corner_clock(.12,96,a,b,np.pi/4)
    ratio = (v24-v48)/(v48-v96)
    assert 3.7 < ratio < 4.3
    print(f"right-angle target shear, fixed-rectangle refinement ratio {ratio:.6f}")
    for angle in (.19, np.pi/4, 1.21):
        exact, exact_shape = nutku_halil(.8,a,b,angle)
        discrepancies = []
        for n in (32,64,128):
            phase, shape = corner_clock(.8,n,a,b,angle)
            discrepancies.append([abs(phase-exact),np.linalg.norm(shape-exact_shape)])
        ratios = np.array(discrepancies[:-1])/discrepancies[1:]
        assert np.min(ratios)>3.6
        print(f"finite collision at angle {angle:.6f}, exact log lapse {exact:+.8f}, "
              f"clock and shape errors {np.array(discrepancies[-1])}")


if __name__ == "__main__":
    main()
