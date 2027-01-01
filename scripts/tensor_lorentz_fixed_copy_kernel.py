"""Nine physical pins per cell in the fixed-copy, balanced fluctuation limit."""

from itertools import product

import numpy as np
from scipy.linalg import expm

from tensor_lorentz_packet_transport import left_matrix, real_coordinates, rod, spin_generator


axes = ((0,1,2),(1,2,0),(2,0,1))
eye = np.eye(2)


class ActiveGaussian:
    def __init__(self, u, v, link):
        self.q = real_coordinates(rod(u))
        self.p = real_coordinates(1j*rod(v,dual=True))
        self.M = left_matrix(np.linalg.inv(link))

    def log_overlap(self, other):
        d = self.M.T@self.M+other.M.T@other.M
        c = np.linalg.solve(d,self.M.T@self.q+other.M.T@other.q)
        w = other.M.T@other.p-self.M.T@self.p
        r, s = self.M@c-self.q,other.M@c-other.q
        return 4*np.log(2)-np.linalg.slogdet(d)[1]/2-(r@r+s@s+w@np.linalg.solve(d,w))/2+1j*(w@c)


def tagged_overlap(left, right, a):
    return 1+a*a*np.expm1(left.log_overlap(right))


def lower_state(u,v,loop,a):
    base, excited = ActiveGaussian(u,v,eye),ActiveGaussian(u,v,loop)
    inc = a*a*np.expm1(base.log_overlap(excited))
    c = 1+inc
    diagonal = inc.imag/a
    off2 = max(0.,-2*inc.real-abs(inc)**2)/(4*a*a)
    sep = a**-4-diagonal
    energy = diagonal-2*off2/(sep+np.hypot(sep,2*np.sqrt(off2)))
    t = .5j/(a*(a**-4-energy))
    norm = np.sqrt(1+off2/(a**-4-energy)**2)
    return [(base,(1-t*c)/norm),(excited,t/norm)], energy


def cell(a,h,beta):
    t = np.sqrt(a)
    rods = np.column_stack((np.zeros(3),np.eye(3)+t*h))
    links = [expm(t*spin_generator(np.r_[beta[i],np.zeros(3)])) for i in range(3)]
    states, energy = [], 0.
    for i,j,k in axes:
        states.append([(ActiveGaussian(rods[j],rods[k],links[i]),1.)])
        side, _ = lower_state(rods[j],rods[k],eye,a)
        states.append(side)
        loop = links[i]@links[j]@np.linalg.inv(links[i])@np.linalg.inv(links[j])
        spatial, cost = lower_state(np.r_[1.,0.,0.,0.],rods[k],loop,a)
        states.append(spatial)
        energy += cost
    return states,energy


def log_kernel(states1,states2,a):
    total = 0j
    for left,right in zip(states1,states2):
        overlap = sum(c.conjugate()*d*tagged_overlap(x,y,a)
                      for (x,c),(y,d) in product(left,right))
        total += np.log(overlap)
    return total


def tangent_gram(x,y):
    h,b = x
    k,c = y
    def area(d):
        return np.trace(d)*np.eye(3)-d.T
    re = 5*np.sum(h*k)+1.5*np.sum(b*c)+np.diag(b)@np.diag(c)
    im = (np.sum(area(h)*c)-np.sum(area(k)*b))/2
    return re+1j*im


def limiting(x,y):
    return np.exp(tangent_gram(x,y)-(tangent_gram(x,x)+tangent_gram(y,y))/2)


def check():
    rng = np.random.default_rng(217)
    labels = []
    for _ in range(3):
        x = rng.normal(scale=.14,size=(2,3,3))
        labels.append((x+x.transpose(0,2,1))/2)
    zero = np.zeros((2,3,3))
    x,y=labels[:2]
    target=limiting(x,y)
    assert abs(target.imag) > 1e-3
    gram=np.array([[limiting(v,w) for w in [zero,*labels]] for v in [zero,*labels]])
    assert np.linalg.eigvalsh(gram).min() > 0
    errs=[]
    for n in (8,32,128,512):
        a=1/n
        origin,_=cell(a,*zero)
        left,_=cell(a,*x)
        right,_=cell(a,*y)
        logxy=log_kernel(left,right,a)
        phase=log_kernel(origin,right,a).imag-log_kernel(origin,left,a).imag
        actual=np.exp(n**3*(logxy-1j*phase))
        errs.append(abs(actual-target))
        print(f"{n}^3 homogeneous cells, full kernel {actual:.8f}, limit {target:.8f}, error {errs[-1]:.6g}")
    assert errs[-1] < .16*errs[0] and max(errs[1:]) < errs[0]

    # All spatial holonomies are group commutators of actual boosted links.
    for b in ([1.,1.,1.],[1.,-1.,0.]):
        predicted = sum(b[i]*b[j] for i,j,k in axes)
        errors=[]
        for n in (16,64,256):
            a=1/n
            _,e=cell(a,zero[0],np.diag(b))
            scaled=a*n**3*e
            errors.append(abs(scaled-predicted))
        print(f"boost {b}, a H = {scaled:.8f}, expected {predicted:+.1f}")
        assert errors[-1] < .08*errors[0] and errors[-1] < .01


if __name__ == "__main__":
    check()
