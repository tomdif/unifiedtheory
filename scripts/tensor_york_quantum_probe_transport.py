"""Fixed flat three-torus, hbar=1. Sharp Galerkin projection, no wrapping."""
from collections import defaultdict
from itertools import product
from math import sqrt
import numpy as np
from scipy.linalg import expm


def keys(L):
    return list(product(range(-L, L+1), repeat=3))


def charges(k, L, mass):
    kx = k[:, 0]
    w2 = np.sum(k*k, axis=1)+mass**2
    return ((kx < L)*(w2+kx)-(kx > -L)*(w2-kx))/2


def direct_classical(L, mass):
    # Integrate the quadratic energies directly on an oversampled spatial mesh.
    k = np.array(keys(L))
    n = 2*L+3
    grid = (2*np.pi/n)*np.array(list(product(range(n), repeat=3)))
    basis = np.exp(1j*grid@k.T)/n**1.5
    gradients = k@k.T+mass**2
    blocks = []
    for profile in (np.cos(grid[:,0]), np.sin(grid[:,0])):
        A = basis.conj().T@(profile[:,None]*basis)
        B = gradients*A
        blocks.append((A,B))
    (A,B),(C,D) = blocks
    S, P = C@B-A@D,D@A-B@C
    expected = 1j*np.diag(charges(k,L,mass))
    np.testing.assert_allclose(S,expected,atol=1e-12)
    np.testing.assert_allclose(P,expected,atol=1e-12)
    return np.linalg.norm(S-expected)


def fock_terms(L, m, sine):
    """Normal-order the two individual lapse operators from the free-field modes."""
    modes = keys(L)
    index = {key:i for i,key in enumerate(modes)}
    k = np.array(modes)
    w = np.sqrt(np.sum(k*k,axis=1)+m*m)
    terms = []
    for q in (-1,1):
        weight = q/(2j) if sine else .5
        total = np.array([q,0,0])
        for i,p in enumerate(k):
            j = index.get(tuple(p+total))
            if j is not None:
                v = weight*(m*m+p@k[j]+w[i]*w[j])/(2*sqrt(w[i]*w[j]))
                terms.append((v,(i,),(j,)))
            j = index.get(tuple(total-p))
            if j is not None and i < j:
                # Distinct bosonic pair permutations give the factor two here.
                v = weight*(m*m-p@k[j]-w[i]*w[j])/(2*sqrt(w[i]*w[j]))
                terms.extend([(v,(),(i,j)),(v.conjugate(),(i,j),())])
    return terms, index, k


def act(terms, amplitudes):
    result = defaultdict(complex)
    for state, amplitude in amplitudes.items():
        for v,remove,add in terms:
            current=list(state)
            factor=amplitude*v
            for mode in remove:
                count=current.count(mode)
                if count==0:
                    break
                factor*=sqrt(count)
                current.remove(mode)
            else:
                for mode in add:
                    factor*=sqrt(1+current.count(mode))
                    current.append(mode)
                result[tuple(sorted(current))] += factor
    return result


def direct_fock():
    L,m=2,1.3
    cos_op,index,k=fock_terms(L,m,False)
    sin_op,_,_=fock_terms(L,m,True)
    d=charges(k,L,m)
    for momenta in ((),((1,1,0),),((1,2,-1),(0,-2,2)),((2,1,1),(0,0,-1))):
        initial=tuple(sorted(index[t] for t in momenta))
        a=act(cos_op,act(sin_op,{initial:1}))
        b=act(sin_op,act(cos_op,{initial:1}))
        diff={s:(a.get(s,0)-b.get(s,0))/1j for s in a.keys()|b.keys()}
        predicted=-sum(d[i] for i in initial)
        residual=sqrt(sum(abs(v-(predicted if s==initial else 0))**2 for s,v in diff.items()))
        np.testing.assert_allclose(diff.get(initial,0),predicted,atol=1e-11)
        assert residual<1e-10
        print(f"Fock {momenta}: charge {predicted:.6f}, residual {residual:.2e}")


def finite_loop():
    # A single transverse Fourier block suffices to test the actual four gates.
    L,m=3,.9
    kx=np.arange(-L,L+1)
    plus=np.diag(np.ones(len(kx)-1),-1)
    minus=plus.T
    a,b=(plus+minus)/2,(plus-minus)/(2j)
    gram=kx[:,None]*kx[None,:]+1+4+m*m
    zero=np.zeros_like(a)
    F=np.block([[zero,a],[-a*gram,zero]])
    G=np.block([[zero,b],[-b*gram,zero]])
    target=F@G-G@F
    errors=[]
    for delta in (.025,.0125,.00625):
        echo=expm(delta*F)@expm(delta*G)@expm(-delta*F)@expm(-delta*G)
        errors.append(np.linalg.norm(echo-expm(delta**2*target))/delta**2)
    assert errors[-1]<errors[0]*.26
    print("four-gate echo, successive normalized errors:",np.round(errors,7))


def vacuum_pair_norm_squared(radius,m):
    # Spherical cutoff; rationalize the numerator to avoid subtracting large energies.
    transverse=np.arange(-radius,radius+1,dtype=float)
    y,z=np.meshgrid(transverse,transverse,indexing="ij")
    t=y*y+z*z
    accum=0.
    for x in range(1-radius,radius+1):
        p2=x*x+t
        q2=(1-x)**2+t
        mask=np.maximum(p2,q2)<=radius*radius
        transverse2=t[mask]
        wprod=np.sqrt((p2[mask]+m*m)*(q2[mask]+m*m))
        numerator=-(m*m+transverse2)/(wprod+m*m-x*(1-x)+transverse2)
        accum+=np.sum(numerator**2/wprod)
    return accum/16


def tt_holdout():
    def frame(k):
        n=np.array(k,dtype=float)/np.linalg.norm(k)
        v=np.array([-n[1],n[0],0.])
        z=np.array([0.,0.,1.])
        return np.array([(np.outer(v,v)-np.outer(z,z))/sqrt(2),
                         (np.outer(v,z)+np.outer(z,v))/sqrt(2)]).reshape(2,9)
    basis=frame((1,1,0))
    minus=basis@frame((0,1,0)).T
    plus=basis@frame((2,1,0)).T
    d=(3*plus@plus.T-minus@minus.T)/2
    np.testing.assert_allclose(d,np.diag([429/400,11/10]),atol=1e-14)
    print("bare TT projection at (1,1,0):",np.diag(d))


def tt_parallel_transport():
    # Independently rephase both target polarization axes at each vertex.
    def normal(k):
        return np.asarray(k,dtype=float)/np.linalg.norm(k)

    def frame(n, phase):
        axis=np.eye(3)[np.argmin(np.abs(n))]
        u=normal(axis-n*(axis@n))
        v=np.cross(n,u)
        a=np.cos(phase)*u+np.sin(phase)*v
        b=np.cross(n,a)
        return np.array([(np.outer(a,a)-np.outer(b,b))/sqrt(2),
                         (np.outer(a,b)+np.outer(b,a))/sqrt(2)])

    def link(n,m,source,target):
        v=np.cross(n,m)
        X=np.array([[0,-v[2],v[1]],[v[2],0,-v[0]],[-v[1],v[0],0]])
        c=n@m
        R=np.eye(3)+X+X@X/(1+c)
        np.testing.assert_allclose(R@n,m,atol=2e-15)
        moved=R@source@R.T
        transport=target.reshape(2,9)@moved.reshape(2,9).T
        overlap=target.reshape(2,9)@source.reshape(2,9).T
        left,singular,right=np.linalg.svd(overlap)
        np.testing.assert_allclose(singular,[(1+c*c)/2,abs(c)],atol=2e-15)
        if c>1e-12:
            np.testing.assert_allclose(left@right,transport,atol=3e-15)
        elif c < -1e-12:
            assert np.linalg.det(left@right)<0 and np.linalg.det(transport)>0
        else:
            assert singular[-1]<2e-15
        return transport

    north=normal((0,0,1))
    for k in ((1,0,0),(1,0,-1)):
        other=normal(k)
        link(north,other,frame(north,.2),frame(other,-.8))
    n=normal((1,1,0))
    source=frame(n,.37)
    neighbors=[normal((0,1,0)),normal((2,1,0))]
    below,above=[link(n,m,source,frame(m,t)) for m,t in zip(neighbors,(-.14,.91))]
    np.testing.assert_allclose((3*above.T@above-below.T@below)/2,np.eye(2),atol=3e-15)

    n=[normal(k) for k in [(1,1,1),(2,1,1),(2,2,1),(1,2,1)]]
    bases=[frame(v,t) for v,t in zip(n,(.13,-.74,.28,1.14))]
    product=np.eye(2)
    for i in range(4):
        j=(i+1)%4
        product=link(n[i],n[j],bases[i],bases[j])@product
    area=4*np.arctan(1/(12+9*sqrt(2)+7*sqrt(3)+5*sqrt(6)))
    angle=np.arctan2(product[1,0],product[0,0])
    expected=np.array([[np.cos(2*area),-np.sin(2*area)],
                       [np.sin(2*area),np.cos(2*area)]])
    np.testing.assert_allclose(product,expected,atol=3e-15)
    print(f"minimum rotation repairs both TT rates; crossed plaquette angle {angle:.12f} rad")

    # A single positive translation-covariant lapse density has Gram links.
    # The cyclic shift's numerical range bounds their mean visibility.
    alpha=angle/4
    best=1/(np.cos(alpha)+np.sin(alpha))
    actual=np.mean([np.linalg.svd(bases[(i+1)%4].reshape(2,9)@
                         bases[i].reshape(2,9).T,compute_uv=False)[-1] for i in range(4)])
    assert actual<best<1
    # Attain the bound using the 1 and i modes of the four-cycle.
    edge_weight=best*np.cos(alpha)
    lifts=np.column_stack((np.full(4,sqrt(edge_weight)),
                           sqrt(1-edge_weight)*(-1j)**np.arange(4)))
    gram=lifts.conj()@lifts.T
    assert np.linalg.eigvalsh(gram)[0]>-1e-14
    np.testing.assert_allclose([gram[(i+1)%4,i] for i in range(4)],
                               best*np.exp(1j*alpha),atol=1e-14)
    print(f"positive-lapse mean singular loss: required {1-best:.9f}, bare {1-actual:.9f}")


def main():
    print(f"full finite scalar phase-space matrix error {direct_classical(2,1.3):.2e}")
    direct_fock()
    finite_loop()
    expected=np.pi/30
    values=[vacuum_pair_norm_squared(r,1.)/r for r in (16,32,64)]
    print("single cosine vacuum norm squared / radius:",np.round(values,7),
          "limit",round(expected,7))
    assert abs(values[-1]-expected)<abs(values[0]-expected)/3
    tt_holdout()
    tt_parallel_transport()


if __name__=="__main__":
    main()
