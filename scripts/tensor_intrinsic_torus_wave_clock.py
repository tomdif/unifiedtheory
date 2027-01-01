"""Intrinsic area and volume clocks in two compact vacuum wave sectors."""

import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.sparse import diags
from scipy.special import i0


def four_ricci(t, z, r, rate, rho, n):
    # Compute the full Ricci tensor from g, dg and ddg in (t,z,y,w) coordinates.
    unit=np.eye(2)
    angle=n*z
    shape_axis=np.array([[np.cos(angle),np.sin(angle)],[np.sin(angle),-np.cos(angle)]])
    rotated=np.array([[-np.sin(angle),np.cos(angle)],[np.cos(angle),np.sin(angle)]])
    ch,sh=np.cosh(r),np.sinh(r)
    shape=ch*unit+sh*shape_axis
    radial=sh*unit+ch*shape_axis
    accel=-rate/t-n*n*sh*ch
    rho_t=-1/(4*t)+t*(rate**2+n*n*sh**2)/4
    rho_tt=1/(4*t*t)+(n*n*sh**2-rate**2)/4
    g=np.zeros((4,4))
    dg=np.zeros((4,4,4))
    ddg=np.zeros((4,4,4,4))
    base=np.diag([-1.,1.])*np.exp(2*rho)
    g[:2,:2],g[2:,2:]=base,t*shape
    dg[0,:2,:2],dg[0,2:,2:]=2*rho_t*base,shape+t*rate*radial
    dg[1,2:,2:]=t*n*sh*rotated
    ddg[0,0,:2,:2]=(2*rho_tt+4*rho_t**2)*base
    ddg[0,0,2:,2:]=(2*rate+t*accel)*radial+t*rate**2*shape
    ddg[1,0,2:,2:]=ddg[0,1,2:,2:]=n*(sh+t*rate*ch)*rotated
    ddg[1,1,2:,2:]=-t*n*n*sh*shape_axis
    inv=np.linalg.inv(g)
    def first_kind(d):
        return (d.transpose(1,0,2)+d.transpose(2,1,0)-d)/2
    first=first_kind(dg)
    G=np.einsum('ij,jkl->ikl',inv,first)
    dG=np.array([np.einsum('ij,jkl->ikl',-inv@dg[a]@inv,first)
                 +np.einsum('ij,jkl->ikl',inv,first_kind(ddg[a])) for a in range(4)])
    R=(np.einsum('kkij->ij',dG)-np.einsum('jkik->ij',dG)
       +np.einsum('kkl,lij->ij',G,G)-np.einsum('kjl,lik->ij',G,G))
    return R


def wave_clocks():
    n=2
    def rhs(t,state):
        r,v,rho=state
        return [v,-v/t-n*n*np.sinh(r)*np.cosh(r),
                -1/(4*t)+t*(v*v+n*n*np.sinh(r)**2)/4]
    sol=solve_ivp(rhs,(1.,2.),[.49,.31,.1],method="DOP853",dense_output=True,
                  rtol=4e-12,atol=1e-13)
    assert sol.success
    max_curvature=0.
    for t in np.linspace(1.,2.,11):
        r,v,rho=sol.sol(t)
        u=np.log(t)
        T=u+rho
        pr=t*v/2
        k=1.
        B=pr**2+(n*t*np.sinh(r))**2/4
        p_area=-k/4-B/k
        p_x=p_area+k
        P_T=-k+2*p_x/3
        x=u-2*T/3
        energy=(2/np.sqrt(3))*np.sqrt(p_x**2/3+pr**2+n*n*np.exp(2*x+4*T/3)*np.sinh(r)**2/4)
        assert P_T<0 and abs(P_T+energy)<1e-13
        assert abs(t*rhs(t,[r,v,rho])[2]+1-(.75+B/k**2))<1e-13
        for z in [.12,.7,1.44]:
            max_curvature=max(max_curvature,np.max(abs(four_ricci(t,z,r,v,rho,n))))
    assert max_curvature<3e-13
    print(f"full four-metric Ricci maximum {max_curvature:.4g}, "
          f"log-volume change {np.log(2.)+sol.y[2,-1]-.1:.8f}")


def quantum_area_clock():
    n,alpha,hbar,k=2,1.,.2,1.24
    count,cutoff=64,2.6
    dr=cutoff/count
    r=(np.arange(count)+.5)*dr
    measure=np.sinh(r)*dr
    flux=np.sinh(np.arange(1,count+1)*dr)/dr
    main=flux+np.r_[0.,flux[:-1]]
    main[-1]+=flux[-1] # outer Dirichlet wall half a cell away; regular center has zero flux
    kinetic=hbar*hbar*diags([-flux[:-1]/np.sqrt(measure[:-1]*measure[1:]),main/measure,
                               -flux[:-1]/np.sqrt(measure[:-1]*measure[1:])],[-1,0,1],format="csr")
    spatial=(alpha*n*np.sinh(r))**2/4
    initial=np.sqrt(measure)*np.exp(-((r-.72)/.23)**2)
    initial/=np.linalg.norm(initial)
    def history(k_value):
        def rhs(u,y):
            psi=y[:-1]
            Bpsi=kinetic@psi+np.exp(2*u)*spatial*psi
            volume_rate=.75+np.vdot(psi,Bpsi).real/k_value**2
            return np.r_[-1j/hbar*(k_value*psi/4+Bpsi/k_value),volume_rate]
        return solve_ivp(rhs,(-.16,.21),np.r_[initial.astype(complex),0j],method="DOP853",
                         rtol=3e-10,atol=1e-12).y[:,-1]
    final=history(k)
    psi=final[:-1]
    assert abs(np.vdot(psi,psi)-1)<1e-8
    dk=2e-5
    dpsi=(history(k+dk)[:-1]-history(k-dk)[:-1])/(2*dk)
    phase_time=.37+np.real(-1j*hbar*np.vdot(psi,dpsi))
    assert abs(phase_time-final[-1].real)<1e-7
    q0,q1=(np.vdot(v,np.sinh(r)**2*v).real for v in (initial,psi))
    assert abs(q0-q1)>.01
    print(f"physical radial norm {np.vdot(psi,psi).real:.10f}, wave shape {q0:.7f} to {q1:.7f}, "
          f"log-volume phase {phase_time:.8f}, rate integral {final[-1].real:.8f}")


def quantum_volume_clock():
    # An independent finite form approximation on a Dirichlet x,r box.
    # It samples the time-dependent square root directly, without x-translation identities.
    hbar=.27
    x=np.linspace(-1.6,1.6,10)[1:-1]
    r=np.linspace(0.,1.8,9)[1:-1]
    def dirichlet(values):
        size=len(values)
        return (2*np.eye(size)-np.eye(size,k=1)-np.eye(size,k=-1))/(values[1]-values[0])**2
    px2=hbar**2*dirichlet(x)
    dr=r[1]-r[0]
    weight=np.sinh(r)*dr
    faces=np.sinh(np.arange(.5,len(r)+1.,1.)*dr)/dr
    kr=hbar**2*(np.diag((faces[:-1]+faces[1:])/weight)
         -np.diag(faces[1:-1]/np.sqrt(weight[1:]*weight[:-1]),k=1)
         -np.diag(faces[1:-1]/np.sqrt(weight[1:]*weight[:-1]),k=-1))
    wave=np.kron(np.exp(-2*x**2),np.exp(-4*(r-.55)**2)*np.sqrt(weight)).astype(complex)
    wave/=np.linalg.norm(wave)
    free=(np.kron(px2,np.eye(len(r)))/3+np.kron(np.eye(len(x)),kr))
    strain=np.kron(np.exp(2*x),np.sinh(r)**2)
    def eig(t):
        vals,vecs=np.linalg.eigh(free+np.diag(np.exp(4*t/3)*strain))
        assert vals[0]>0
        return (2/np.sqrt(3))*np.sqrt(vals),vecs
    def evolve(steps):
        psi=wave.copy()
        dt=.4/steps
        for i in range(steps):
            vals,vecs=eig(-.2+(i+.5)*dt)
            psi=vecs@(np.exp(-1j*dt*vals/hbar)*(vecs.T@psi))
        return psi
    a,b=evolve(20),evolve(40)
    assert abs(np.vdot(b,b)-1)<1e-10 and abs(np.vdot(b,wave))<.995
    assert np.linalg.norm(a-b)<4e-5
    dt=1e-4
    E1,U1=eig(dt)
    E0,U0=eig(-dt)
    derivative=(U1@(E1*(U1.T@wave))-U0@(E0*(U0.T@wave)))/(2*dt)
    assert np.linalg.norm(derivative)>.02
    print(f"volume-time propagation norm {np.vdot(b,b).real:.10f}, "
          f"step-doubling error {np.linalg.norm(a-b):.3g}, "
          f"naive squared-constraint ordering term norm {hbar*np.linalg.norm(derivative):.6f}")


def standing_volume():
    n,q,p=3,.8,.6
    z=2*np.pi*np.arange(128)/128
    c=.5*q*p*np.cos(2*n*z)
    dq=-np.sqrt(2)*n*q*np.sin(n*z)
    mom=np.sqrt(2)*p*np.cos(n*z)
    assert np.max(abs(-n*q*p*np.sin(2*n*z)-mom*dq))<2e-14
    ratio=np.mean(np.exp(c))
    assert abs(ratio-i0(p*q/2))<2e-14
    nodes,w=np.polynomial.hermite.hermgauss(50)
    def packet_overlap(angle):
        s=.5*np.cos(angle)
        correction=np.exp((1-np.exp(-2j*s))*nodes**2/2)
        return (np.exp(-1j*s/2)*np.dot(w,correction)/np.sqrt(np.pi)).real
    direct=quad(packet_overlap,0,np.pi)[0]/np.pi
    exact=quad(lambda a:1/np.sqrt(np.cos(.5*np.cos(a))),0,np.pi)[0]/np.pi
    assert abs(direct-exact)<2e-13
    print(f"standing proper/geometric-mean volume {ratio:.8f}; "
          f"even oscillator vacuum ratio {direct:.8f}")


if __name__=="__main__":
    wave_clocks()
    quantum_area_clock()
    quantum_volume_clock()
    standing_volume()
