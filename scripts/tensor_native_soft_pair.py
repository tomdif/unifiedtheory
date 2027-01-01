"""Inclusive two-wave spectral weight at small total momentum in the reference of §38."""
import numpy as np


def pair_weight(n, j, energy_multiple):
    # External momentum is on the x-axis. Only modes below the pair cutoff
    # contribute. |2 sin(k/2)| >= 2 |k| / pi on the principal cell.
    mu = n**-2
    omega = np.hypot(mu,2*np.sin(np.pi*j/n))
    cutoff = min(n//2,int(np.floor(n*energy_multiple*omega/4)))
    indices = np.arange(-cutoff,cutoff+1)
    if cutoff==n//2 and n%2==0:
        indices = indices[:-1]
    y,z = np.meshgrid(indices,indices,indexing='ij')
    weight = zero = 0.
    for x in indices:
        def mode(px,py,pz):
            dx,dy,dz = (2*np.sin(np.pi*p/n) for p in (px,py,pz))
            square = dx*dx+dy*dy+dz*dz
            yy = np.where(square==0,1.,.5*(1-dy*dy/np.where(square==0,1.,square))**2)
            return np.sqrt(mu**2+square),yy
        first,one = mode(x,y,z)
        second,two = mode(j-x,-y,-z)
        active = (first+second<=energy_multiple*omega)
        terms = active*(omega/n**3)*(one/first)*(two/second)
        weight += terms.sum()
        if x in (0,j):
            zero += terms[(y==0)&(z==0)].sum()
    return weight,zero,omega


def cosine_response(n, lam=1.):
    """Keep the normal vacuum variance and all soft companions of the low cosine line."""
    mu = n**-2
    omega = np.hypot(mu,2*np.sin(np.pi/n))
    indices = np.fft.fftfreq(n)*n
    y,z = np.meshgrid(indices,indices,indexing='ij')
    dy,dz = 2*np.sin(np.pi*y/n),2*np.sin(np.pi*z/n)
    variance = two_body_static = 0.
    def mode(x):
        square = (2*np.sin(np.pi*x/n))**2+dy**2+dz**2
        proj = np.where(square==0,1.,.5*(1-dy**2/np.where(square==0,1.,square))**2)
        return np.sqrt(mu**2+square),proj
    for x in indices:
        e,p = mode(x)
        f,q = mode(1-x)
        variance += np.sum(1-p+p/e)/(2*n**3)
        two_body_static += np.sum((p/e)*(q/f)/(e+f))*omega**2/n**3
    v0 = lam**2/(2*n)
    cap = int(.75*omega/mu)
    term,total = v0,0.
    for j in range(1,cap+1,2):
        total += term
        term *= v0*v0/((j+1)*(j+2))
        if term<1e-30:
            break
    suppression = np.exp(-lam**2*variance)
    band = suppression*lam**2*total/2
    asymptotic = suppression*lam**4/4
    static = asymptotic*two_body_static
    np.testing.assert_allclose(n*band,asymptotic,rtol=lam**4/(20*n**2))
    return variance,band,static,asymptotic


def string_probe(n, length, lam=1.):
    """Vacuum overlap for a normalized line along y, with external k along x."""
    ky = 2*np.pi*np.fft.fftfreq(n)
    form = abs(np.exp(1j*ky[:,None]*np.arange(length)).sum(axis=1))**2/length
    np.testing.assert_allclose(form.sum(),n,rtol=1e-13)
    dx,dz = np.meshgrid(2*np.sin(ky/2),2*np.sin(ky/2),indexing='ij')
    transverse = dx*dx+dz*dz
    variance = 0.
    for angle,weight in zip(ky,form):
        dy2 = (2*np.sin(angle/2))**2
        square = dy2+transverse
        proj = np.where(square==0,1.,.5*(transverse/np.where(square==0,1.,square))**2)
        variance += weight*np.sum(1-proj+proj/np.sqrt(n**-4+square))/(2*n**3)
    mu = n**-2
    omega = np.hypot(mu,2*np.sin(np.pi/n))
    x = lam**2*length/(2*n)
    term,total = x,0.
    for j in range(1,int(.75*omega/mu)+1,2):
        total += term
        term *= x*x/((j+1)*(j+2))
        if term<1e-30:
            break
    return variance, np.exp(-lam**2*variance)*(lam**2*length/2)*total


if __name__=='__main__':
    for n in (24,48,96,192,384,768):
        weight,zero,omega = pair_weight(n,1,1.75)
        np.testing.assert_allclose([weight,zero],[1/n,1/n],rtol=2e-13)
        j = max(2,int(n**.55)//2)
        broad,zero,omega = pair_weight(n,j,2.4)
        assert broad>zero
        np.testing.assert_allclose(zero,1/n,rtol=2e-13)
        print(f'L={n}, lowest shell {weight:.8f}; j={j} inclusive {broad:.8f}, '
              f'nonzero-leg weight / omega^2 {(broad-zero)/omega**2:.6f}')
    for n in (24,48,96,192):
        variance,band,static,coefficient = cosine_response(n)
        print(f'L={n}, variance {variance:.6f}, L times low cosine weight {n*band:.6f}, '
              f'L times two-wave static response {n*static:.6f}, soft coefficient {coefficient:.6f}')
    for n in (16,36,64,100,144,256):
        length = int(np.sqrt(n))
        var,line = string_probe(n,length)
        v0,one = string_probe(n,1)
        np.testing.assert_allclose(line, np.exp(-var)/4, rtol=.05/n)
        print(f'L={n}, bounded one-site weight {one:.7f}, length-{length} line weight {line:.7f}, '
              f'line variance {var:.6f}')
