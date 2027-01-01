"""The filled four-component Dirac Hamiltonian on static lapse/coframe perturbations."""
import numpy as np
import scipy.linalg as la

PAULI=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
ALPHA=np.array([np.kron(PAULI[0],s) for s in PAULI])
BETA=np.kron(PAULI[2],np.eye(2))


def finite_hessian():
    # One transverse-momentum fiber, all longitudinal positions and all four orbitals.
    size,a,m=14,.78,.73
    kx,ky=.58,-.29
    shift=np.roll(np.eye(size),1,axis=1)
    dz=(shift-shift.T)/(2j*a)
    d=np.kron(np.eye(size),(np.sin(a*kx)*ALPHA[0]+np.sin(a*ky)*ALPHA[1])/a)
    d+=np.kron(dz,ALPHA[2])
    positions=np.arange(size)
    index=2

    def energy(profile,f,u):
        ends=np.repeat(np.exp(f*profile/2),4)
        mass=np.kron(np.diag(m*np.exp(u*profile)),BETA)
        h=ends[:,None]*(d+mass)*ends[None,:]
        return la.eigvalsh(h,subset_by_index=(0,2*size-1)).sum()/size

    def hessian(profile,step):
        zero=energy(profile,0,0)
        ff=(energy(profile,step,0)+energy(profile,-step,0)-2*zero)/step**2
        uu=(energy(profile,0,step)+energy(profile,0,-step)-2*zero)/step**2
        fu=sum(i*j*energy(profile,i*step,j*step) for i in (1,-1) for j in (1,-1))/(4*step**2)
        return np.array([ff,fu,uu])
    profile=np.sqrt(2)*np.cos(2*np.pi*index*positions/size)
    def comparison(step):
        return hessian(profile,step)-hessian(np.ones(size),step)
    measured=(4*comparison(.004)-comparison(.008))/3

    kz=2*np.pi*positions/(size*a)
    p=np.column_stack((np.full(size,kx),np.full(size,ky),kz))
    s=np.sin(a*p)/a
    w=np.roll(s,-index,axis=0)
    r=np.sqrt((s*s).sum(axis=1)+m*m)
    rp=np.roll(r,-index)
    dot=(s*w).sum(axis=1)
    rr=r*rp
    total=r+rp
    t0=2*np.sum(s*s,axis=1)/r**2
    expected=np.array([2*(rr-dot-m*m)/total,
                       m*m*(r-rp)**2/(total*rr),
                       m*m*(t0/r-2*(1+(dot-m*m)/rr)/total)]).mean(axis=1)
    np.testing.assert_allclose(measured,expected,rtol=6e-8,atol=3e-9)
    print("Finite negative energy trace q−0 Hessian (ff,fu,uu):",np.round(measured,9))


def zone_hessian(mu):
    # Integrate one doubler octant and restore the BZ average. Log panels
    # resolve the small mass at the cone without a cutoff in lattice momentum.
    borders=[0.,mu/2]
    while borders[-1] < np.pi/2:
        borders.append(min(2*borders[-1],np.pi/2))
    node,weight=np.polynomial.legendre.leggauss(9)
    theta=np.concatenate([(l+h+(h-l)*node)/2 for l,h in zip(borders,borders[1:])])
    wt=np.concatenate([(h-l)*weight/np.pi for l,h in zip(borders,borders[1:])])
    ss=np.sin(theta)**2
    sperp=ss[:,None]+ss[None,:]
    wt2=wt[:,None]*wt[None,:]
    result=np.zeros(3)
    for z,weight_z in zip(ss,wt):
        p2=sperp+z
        cb=1-z
        triplet=np.zeros((3,)+p2.shape)
        for ratio,c in ((1,4),(2,-5),(4,1)):
            sq=(mu*ratio)**2
            r=np.sqrt(p2+sq)
            v2=z*cb/r**2
            rrr=cb-z-v2
            relative=(p2-sq)/r**2
            ff=(cb-v2)/(2*r)
            fu=sq*v2/(2*r**3)
            uu=(sq/r**3)*((1+relative*(rrr-v2))/4+(1+relative)*rrr/8)
            triplet+=c*np.array([ff,fu,uu])
        result+=weight_z*np.sum(triplet*wt2, axis=(1,2))
    return result/(12*mu**2*np.log(2))


def native_derivative_limit():
    continuum=np.array([0,-2/(3*np.pi**2),-2/np.pi**2])
    for mu in (.12,.06,.03,.015,.0075,.00375,.001875,.0009375):
        result=zone_hessian(mu)
        print(f"am={mu:.5f}: {result[0]:+.9f}, {result[1]:+.9f}, {result[2]:+.9f}; "
              f"max target error {abs(result-continuum).max():.3g}")
    np.testing.assert_allclose(result,continuum,atol=4e-6)
    print("Static eight-cone target:",continuum)


if __name__=='__main__':
    finite_hessian()
    native_derivative_limit()
