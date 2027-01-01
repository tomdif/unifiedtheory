"""Distorted-rod clock: doubled Dirac estimate and native shear-vacuum tail."""

import numpy as np
from scipy.linalg import eigh, norm, svdvals
from threadpoolctl import threadpool_limits

from tensor_packet_radiative_clock import curved_wave_operators, port_coefficients


def distorted(n, harmonic, polarization=0, rule="coordinate"):
    a=2*np.pi/n
    z=a*np.arange(n)
    def metric(x):
        return 1+.24*np.cos(2*x)+.21*np.sin(3*x)
    def distance(x):
        return x+.12*np.sin(2*x)+.07*(1-np.cos(3*x))
    length=metric(z)
    vertex=np.exp(1j*harmonic*distance(z))
    if rule=='coordinate':
        positions=distance(z+a/2)
    else:
        positions=(distance(z)+distance(z+a))/2
        if rule=='rod-corrected':
            positions-=a*(metric(z+a)-metric(z))/8
        else:
            assert rule=='proper'
    face=np.exp(1j*harmonic*positions)
    b=1/length
    g=np.sqrt((b+np.roll(b,-1))/2)
    I=np.eye(n)
    shift=np.roll(I,-1,axis=0)
    D=(shift-I)/a
    A=g[:,None]*D*np.sqrt(b)
    fp=D@(b[:,None]*shift.T)/g
    fm=(-D.T)*b/g
    gain=port_coefficients(a)[polarization]
    metric_face=I+gain/2*(fp.T@fp+fm.T@fm)
    d,V=eigh(metric_face)
    Aeta=(V*np.sqrt(d))@V.T@A
    L1=curved_wave_operators(length,np.ones(n),None,gain)
    np.testing.assert_allclose(Aeta.T@Aeta,L1,rtol=3e-12,atol=4e-9)
    Lm=curved_wave_operators(length,vertex,face,gain)
    residual=Lm-Aeta.T@(face[:,None]*Aeta)
    dd,U=eigh(L1)
    omega=np.sqrt(dd[1:]); U=U[:,1:]
    roots=np.sqrt(omega[:,None]*omega[None,:]); sums=omega[:,None]+omega[None,:]
    packet=sums*((U.T@Lm@U)/roots-roots*(U.T@(vertex[:,None]*U)))
    remainder=sums*(U.T@residual@U)/roots
    zero=np.zeros_like(A)
    dirac=np.block([[zero,Aeta.T],[Aeta,zero]])
    lapse=np.diag(np.r_[vertex,face]); repeated=lapse
    for _ in range(3):
        repeated=dirac@repeated-repeated@dirac
    third=svdvals(repeated)[0]
    threshold=sums>2*harmonic+3
    values=[third,norm(packet)/np.sqrt(8),norm(packet[threshold])/np.sqrt(8),norm(remainder)/np.sqrt(8)]
    print(f'n={n} r={harmonic} shear={polarization}, '+rule+
          ' midpoint, triple commutator, total, tail, lifted-spring correction:',
          ' '.join(f'{v:.9g}' for v in values),flush=True)
    return values


def check():
    for polarization in (0,1):
        first=[distorted(n,1,polarization) for n in (33,65,129,257)]
        triple=[distorted(n,3,polarization) for n in (33,65,129,257)]
        assert first[-1][1]<.003 and all(f[1]>g[1] for f,g in zip(first,first[1:]))
        assert abs(triple[-1][1]-np.sqrt(18))<.005
        assert triple[-1][2]<.02
    fixed=distorted(257,1,0,rule='rod-corrected')
    assert fixed[1]<.003
    other=distorted(257,1,0,rule='proper')
    assert other[1]>1


if __name__=='__main__':
    with threadpool_limits(limits=1):
        check()
