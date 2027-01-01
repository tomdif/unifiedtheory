"""Check the embedding connection of the neutral 1+1 XX stress limit."""

import numpy as np
from numpy.polynomial.legendre import leggauss


size = 385
x = 2*np.pi*np.arange(size)/size
modes = np.fft.fftfreq(size,1/size)


def derivative(field, order=1):
    return np.fft.ifft((1j*modes)**order*np.fft.fft(field,axis=-1),axis=-1).real


def descriptors(periodic_part, tangent):
    slope = 1+derivative(periodic_part)
    assert np.min(slope) > .2
    return tangent/slope, derivative(periodic_part,2)/slope


def potential(periodic_part, tangent):
    u,r = descriptors(periodic_part,tangent)
    return np.mean(r*derivative(u)+u-tangent)/24


def curvature(u,v):
    return np.mean((derivative(u,3)+derivative(u))*v)/12


def fermi_curvature(u,v,complement=False):
    # Sum every occupied-to-empty transition between retained half-integer modes.
    w = np.arange(-30,30)+.5
    h,p = (w[w>0],w[w<0]) if complement else (w[w<0],w[w>0])
    def from_sea(field):
        coeff = np.fft.fft(field)/size
        transfer = np.rint(p[:,None]-h[None,:]).astype(int)
        return .5j*(p[:,None]+h[None,:])*coeff[transfer%size]
    a,b = from_sea(u),from_sea(v)
    return (-np.vdot(a,b)+np.vdot(b,a)).imag


def anomaly_check():
    shape = .11*np.sin(2*x)-.04*np.cos(3*x)
    a,b = np.cos(3*x)+.2*np.sin(x),np.sin(3*x)+.3*np.cos(2*x)
    u,_ = descriptors(shape,a)
    v,_ = descriptors(shape,b)
    omega = curvature(u,v)
    eps = 1e-5
    curl = (potential(shape+eps*a,b)-potential(shape-eps*a,b)
            -potential(shape+eps*b,a)+potential(shape-eps*b,a))/(2*eps)
    assert abs(curl+omega)<2e-8 and abs(omega)>.1
    assert abs(fermi_curvature(u,v)-omega)<1e-9
    assert abs(fermi_curvature(u,v,True)+omega)<1e-9
    print(f"chiral CAR curvatures {fermi_curvature(u,v):.9f}, {fermi_curvature(u,v,True):.9f},"
          f" corrected curvature {curl+omega:.3g}")

    nodes,weights = leggauss(12)
    side = .055
    nodes,weights = (nodes+1)*side/2,weights*side/2
    line,area = 0.,0.
    for t,weight in zip(nodes,weights):
        line += weight*(potential(shape+t*a,a)+potential(shape+side*a+t*b,b)
                        -potential(shape+t*a+side*b,a)-potential(shape+t*b,b))
        for s,other in zip(nodes,weights):
            y = shape+t*a+s*b
            area += weight*other*curvature(descriptors(y,a)[0],descriptors(y,b)[0])
    assert abs(line+area)<1e-13 and abs(line)>.001
    np.testing.assert_allclose(potential(.4+0*x,1+0*x),0,atol=1e-14)
    print(f"finite loop central phase {area:.9f}, net phase {line+area:.3g}")


def hypersurfaces():
    shape = np.array([.13*np.sin(2*x),.18*np.cos(x)+.02*np.sin(3*x)])
    n,m = 1+.13*np.cos(x),.7+.17*np.sin(2*x)
    v,w = .23*np.sin(x),.19*np.cos(3*x)
    def field(kind,descriptor,y):
        slopes = 1+derivative(y)
        root = np.sqrt(np.prod(slopes,axis=0))
        if kind=="D":
            return slopes*descriptor
        return np.array([1,-1])[:,None]*slopes*descriptor/root
    inverse = 1/np.prod(1+derivative(shape),axis=0)
    cases = [
        ("H",n,"H",m,"D",inverse*(n*derivative(m)-m*derivative(n))),
        ("D",v,"H",n,"H",v*derivative(n)),
        ("D",v,"D",w,"D",v*derivative(w)-w*derivative(v)),
    ]
    eps = 1e-5
    for first,a,second,b,kind,answer in cases:
        av,bv = field(first,a,shape),field(second,b,shape)
        bracket = (field(second,b,shape+eps*av)-field(second,b,shape-eps*av)
                   -field(first,a,shape+eps*bv)+field(first,a,shape-eps*bv))/(2*eps)
        err = np.max(abs(bracket+field(kind,answer,shape)))
        assert err<1e-8
        print(f"{first}{second} off-shell embedding bracket residual {err:.3g}")


def bent_slice():
    def parts(y):
        slopes = 1+derivative(y)
        vol = np.sqrt(np.prod(slopes,axis=0))
        boost = np.log(slopes[0]/slopes[1])/2
        return slopes,vol,derivative(np.log(vol)),boost
    def gauge(y):
        _,_,r,eta = parts(y)
        return np.mean(eta*r)/12+np.mean(y[0]-y[1])/24
    y = np.array([.07*np.sin(2*x),-.07*np.sin(2*x)])
    v,n = .11*np.cos(3*x),1+.2*np.sin(2*x)
    slopes,vol,r,eta = parts(y)
    tangent = slopes*(v+np.array([1,-1])[:,None]*n/vol)
    eps = 1e-5
    measured = (potential(y[0],tangent[0])-potential(y[1],tangent[1])
                +(gauge(y+eps*tangent)-gauge(y-eps*tangent))/(2*eps))
    geometric = np.mean(n/vol*(1-2*derivative(r)+r*r-derivative(eta)**2))/12
    assert abs(measured-geometric)<1e-8
    # Remove the extrinsic term. At unit background its two-normal curvature
    # has a nonzero first derivative in the deformation amplitude.
    k = 2
    for bend in (.01,.005,.0025):
        y = np.array([bend*np.sin(k*x),-bend*np.sin(k*x)])
        _,vol,r,eta = parts(y)
        n,m = 1/vol,np.sin(k*x)/vol
        left = (m*derivative(n,2)-n*derivative(m,2)
                +r*(m*derivative(n)-n*derivative(m)))
        defect = np.mean(derivative(eta)*left)/6
        print(f"bend {bend:.4f}, intrinsic-only curvature/bend {defect/bend:.8f}")
    assert abs(defect/bend+k**4/12)<.001


if __name__ == "__main__":
    anomaly_check()
    hypersurfaces()
    bent_slice()
