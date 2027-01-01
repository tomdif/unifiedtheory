"""Check the vacuum obstruction of a centered scalar stencil and its edge replacement."""
import numpy as np


def vacuum_pair(n):
    h=2*np.pi/n
    k=n//2+1
    d=lambda p:np.sin(p*h)/h
    # Real cosine lapse at momentum two, normalized two-boson state.
    # Here k+k=2 modulo n. The factor 1/2 is the cosine Fourier coefficient.
    amplitude=abs(d(k)*(2*d(k)-d(2)))/(2*np.sqrt(2))
    frequency=np.hypot(1.,d(k))
    return amplitude,frequency


def edge_check(n):
    rng=np.random.default_rng(331)
    h=2*np.pi/n
    chi,pi,first,second=rng.normal(size=(4,n))
    forward=lambda x:(np.roll(x,-1)-x)/h
    backward=lambda x:(x-np.roll(x,1))/h
    mean=lambda x:(x+np.roll(x,-1))/2
    grad=forward(chi)
    # Coordinate and momentum variations of the on-site kinetic and
    # symmetrically weighted edge potential, with any two lapse arrays.
    def partials(lapse):
        return lapse*chi-backward(mean(lapse)*grad),lapse*pi
    nq,np_=partials(first)
    mq,mp=partials(second)
    bracket=h*np.sum(nq*mp-np_*mq)
    shift=(first*np.roll(second,-1)-second*np.roll(first,-1))/h
    on_edges=h*np.dot(mean(pi)*grad,shift)
    np.testing.assert_allclose(bracket,on_edges,atol=1e-11)
    # The Lie bracket of two adjacent edge displacements has range two.
    eye=np.eye(n)
    def edge(i,j):
        return np.outer(eye[i]+eye[j],eye[j]-eye[i])/(2*h)
    a,b=edge(0,1),edge(1,2)
    obstruction=(a@b-b@a)[0,2]
    np.testing.assert_allclose(obstruction,1/(4*h*h))
    # A fixed low-energy cutoff bounds the number of allowed momenta
    # uniformly for the forward graph, even at the Brillouin-zone edges.
    indices=np.fft.fftfreq(n,1/n)
    energies=np.hypot(1,2*np.sin(np.pi*indices/n)/h)
    assert max(abs(indices[energies<2.8]))<=3
    return abs(bracket-on_edges),obstruction


if __name__=='__main__':
    for n in (16,32,64,128):
        amplitude,frequency=vacuum_pair(n)
        error,range_two=edge_check(n)
        print(f'n={n}, smooth-lapse vacuum defect {amplitude:.7f}, doubler energy {frequency:.6f}, '
              f'edge bracket residual {error:.3g}')
    assert abs(amplitude-np.sqrt(2))<.004
