"""All homogeneous shape/volume rates from native flag geometry, Berry transport and boost energy."""

import numpy as np
from scipy.linalg import expm, expm_frechet
from scipy.spatial.transform import Rotation
from scipy.special import roots_legendre
from numpy.polynomial.hermite import hermgauss

from tensor_lorentz_packet_transport import PAULI, rod, port_energy
from tensor_packet_intrinsic_band import basis


CYCLIC = ((0,1,2),(1,2,0),(2,0,1))
RHO=np.array([1.,0.,-1.])
P=np.array([1.27,.39,-.72])
K=Rotation.from_rotvec([.27,-.51,.19]).as_matrix()
Y=np.array([[.32,.39,-.12],[.39,-.21,.25],[-.12,.25,.15]])


def qr(a, k):
    q,r=np.linalg.qr(a@k)
    signs=np.sign(np.diag(r))
    return q*signs[None,:],r*signs[:,None]


def flag(a,k):
    q,r=qr(a,k)
    return q,np.log(np.diag(r))


def boost(a, k, p):
    f,r=qr(a,k)
    return (f*p)@np.linalg.solve(r.T,k.T)


def spin(b):
    return np.einsum("i,ijk->jk",b,PAULI)/2


def frame(a):
    return np.sqrt(np.linalg.det(a))*np.linalg.inv(a.T)


def check_geometry():
    a=expm(Y)
    f,h=flag(a,K)
    b=boost(a,K,P)
    np.testing.assert_allclose(b@a.T,(f*P)@f.T,atol=3e-15)
    perturb=np.array([[.31,.25,-.41],[-.17,.12,-.22],[.4,.32,.1]])
    step=1e-5
    derivative=P@(flag(a+step*perturb,K)[1]-flag(a-step*perturb,K)[1])/(2*step)
    np.testing.assert_allclose(derivative,np.sum(b*perturb),atol=3e-10)
    tangent=[]
    for v in np.eye(3):
        plus=flag(a,K@Rotation.from_rotvec(step*v).as_matrix())[0]
        minus=flag(a,K@Rotation.from_rotvec(-step*v).as_matrix())[0]
        x=f.T@(plus-minus)/(2*step)
        tangent.append([x[2,1],x[0,2],x[1,0]])
    numerical=abs(np.linalg.det(tangent))
    np.testing.assert_allclose(numerical,np.exp(-2*RHO@h),atol=3e-10)
    print(f"Raw flag Jacobian {numerical:.10f}, QR phase-gradient directional residual "
          f"{abs(derivative-np.sum(b*perturb)):.2g}")


def check_berry():
    nodes,weights=roots_legendre(18)
    nodes,weights=(nodes+1)/2,weights/2
    end=expm(Y)
    endpoint=boost(end,K,P)
    start=boost(np.eye(3),K,P)
    def path(leg,t):
        if leg==0:
            return np.eye(3),t*start,start
        if leg==1:
            a=expm(t*Y)
            delta=2e-5
            derivative=(boost(expm((t+delta)*Y),K,P)-boost(expm((t-delta)*Y),K,P))/(2*delta)
            return a,boost(a,K,P),derivative
        return end,(1-t)*endpoint,-endpoint
    target=P@flag(end,K)[1]
    errors=[]
    for spacing in (.32,.16,.08):
        phase=0.
        for leg in range(3):
            for t,w in zip(nodes,weights):
                a,b,db=path(leg,t)
                rods=frame(a)
                for i,j,k in CYCLIC:
                    g,dg=expm_frechet(spacing*spin(b[:,i]),spacing*spin(db[:,i]))
                    uv=rod(np.r_[0.,rods[:,j]])@rod(np.r_[0.,rods[:,k]],dual=True)
                    phase+=w*np.trace(np.linalg.solve(g,dg)@uv).imag/spacing
        errors.append(abs(phase-target))
        print(f"a={spacing:g} true temporal return phase {phase:.9f}, target {target:.9f}")
    assert errors[-1]<errors[0]/14 and errors[-1]<.001


def check_energy():
    target=-sum(P[i]*P[j] for i,j,_ in CYCLIC)
    for a in (.24,.12,.06,.03):
        measured=[]
        for area,flag_k in [(np.eye(3),np.eye(3)),(expm(Y),K)]:
            e=frame(area)
            volume=np.linalg.det(e)
            b=boost(area,flag_k,P)
            links=[expm(a*spin(u)) for u in b.T]
            total=0.
            for i,j,k in CYCLIC:
                loop=links[i]@links[j]@np.linalg.inv(links[i])@np.linalg.inv(links[j])
                total+=port_energy(np.array([volume,0.,0.,0.]),np.r_[0.,e[:,k]],np.linalg.inv(loop),a)/a**3
            measured.append(total)
        print(f"a={a:g} actual signed static port densities {np.round(measured,8)}, "
              f"spectral target {target:.8f}")
    np.testing.assert_allclose(measured,target,atol=.00075)


def check_wave():
    nodes, weights=hermgauss(5)
    grid=np.stack(np.meshgrid(nodes,nodes,nodes,indexing="ij"),axis=-1).reshape(-1,3)
    weights=(weights[:,None,None]*weights[None,:,None]*weights[None,None,:]).ravel()/np.pi**1.5
    frequencies=np.sort(P+.37*np.sqrt(2)*grid,axis=1)[:,::-1]
    errors=[]
    for a in (.16,.08,.04):
        squared=0.
        for p,w in zip(frequencies,weights):
            links=[expm(a*p[i]*PAULI[i]/2) for i in range(3)]
            energy=0.
            for i,j,k in CYCLIC:
                reverse=links[j]@links[i]@np.linalg.inv(links[j])@np.linalg.inv(links[i])
                energy+=port_energy(np.eye(4)[0],np.eye(4)[k+1],reverse,a)/a**3
            target=-sum(p[i]*p[j] for i,j,_ in CYCLIC)
            squared+=w*abs(np.exp(-.76j*energy)-np.exp(-.76j*target))**2
        errors.append(np.sqrt(squared))
    print("Propagated wave RMS phase errors",np.round(errors,8))
    assert errors[-1]<errors[0]/13


def spd_power(x,exponent):
    ev,v=np.linalg.eigh(x)
    return (v*ev**exponent)@v.T


def packet(q,tau):
    area=np.exp(2*tau/3)*spd_power(q,-.5)
    _,h=flag(area,K)
    return np.exp((-RHO+1j*P)@h)


def check_laplacian():
    target=-sum(P[i]*P[j] for i,j,_ in CYCLIC)
    for q in (np.eye(3),expm(Y-np.trace(Y)*np.eye(3)/3)):
        tau=.29
        value=packet(q,tau)
        dt=.0005
        root=spd_power(q,.5)
        shape=sum((packet(root@expm(dt*s)@root,tau)-2*value
                   +packet(root@expm(-dt*s)@root,tau))/dt**2 for s in basis()[1:])
        vol=(packet(q,tau+dt)-2*value+packet(q,tau-dt))/dt**2
        measured=(-2*shape+.75*vol)/value-1
        np.testing.assert_allclose(measured,target,atol=2e-6)
        print(f"Five-direction shape and volume operator ratio {measured.real:.8f}"
              f"{measured.imag:+.2g}i (spectral {target:.8f})")


if __name__=="__main__":
    check_geometry()
    check_berry()
    check_energy()
    check_laplacian()
    check_wave()
