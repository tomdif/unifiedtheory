"""A bounded rod-frame exchange of the original centered spatial-port noise."""

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import expm, sqrtm


def sphere(order=40):
    z, w = leggauss(order)
    theta = 2*np.pi*np.arange(2*order)/(2*order)
    points = np.stack(np.broadcast_arrays(np.sqrt(1-z[:,None]**2)*np.cos(theta),
                                          np.sqrt(1-z[:,None]**2)*np.sin(theta),
                                          z[:,None]), axis=-1)
    return points.reshape(-1,3), np.repeat(w/(4*order),2*order)


def angular_state(frame, points):
    return np.sqrt(abs(np.linalg.det(frame)))/np.linalg.norm(points@frame.T,axis=1)**1.5


def born(a, b, points, weights):
    return (weights @ (angular_state(a,points)*angular_state(b,points)))**2


def ray_map(frame, vectors):
    values = vectors@frame.T
    return values / np.linalg.norm(values,axis=-1,keepdims=True)


def check_exchange():
    points, weights = sphere(70)
    a=np.array([[1.2,.25,-.1],[.03,.86,.15],[-.07,.1,1.09]])
    b=np.array([[.85,-.18,.15],[.15,1.11,.19],[.15,.18,1.3]])
    c=a@np.linalg.inv(b)
    np.testing.assert_allclose(ray_map(np.linalg.inv(c),ray_map(c,points)),points,atol=1e-14)
    direct=(weights@angular_state(c,points))*(weights@angular_state(np.linalg.inv(c),points))
    close=born(a,b,points,weights)
    np.testing.assert_allclose(direct,close,atol=3e-14,rtol=0)
    transform=np.array([[1.,.15,.25],[0.,1.,.2],[0.,0.,1.]])
    np.testing.assert_allclose(born(a@transform,b@transform,points,weights),close,atol=2e-14,rtol=0)
    np.testing.assert_allclose(born(a,2.3*a,points,weights),1,atol=3e-14,rtol=0)
    print(f"Two-frame swap return {close:.9f}; dilation and basis-change checks passed")

    u=np.array([[.6,.45,-.1],[.45,-.5,-.18],[-.1,-.18,-.1]])
    u/=np.linalg.norm(u)
    dt=.003
    results=[]
    for frame in (np.eye(3),a,b):
        metrics=[]
        for sign in (-1,1):
            qh=sqrtm(frame.T@frame)
            other=sqrtm(qh@expm(sign*dt*u)@qh)
            metrics.append(-4*np.log(born(frame,other,points,weights))/dt**2)
        results.append(np.mean(metrics))
    np.testing.assert_allclose(results,.3,atol=3e-7,rtol=0)
    print("Angular Fisher metric on three finite backgrounds",np.round(results,8))


def check_native_frames():
    points, weights=sphere(26)
    a=np.diag([1.22,.94,1/(1.22*.94)])
    b=np.array([[1.12,.34,.06],[.34,.91,-.18],[.06,-.18,1.14]])
    rng=np.random.default_rng(4133)
    true=born(a,b,points,weights)
    errors=[]
    for level in (8,10,12,14,16):
        spacing=2.**(-level)
        side=round(spacing**(-5/6))
        cells=side**3
        # The calculation depends on the tag counts and not their locations on a constant block.
        counts=rng.binomial(cells,spacing**2,(360,2,3))
        assert counts.min()>0
        noise=rng.normal(size=(len(counts),2,3,3))/(2*np.sqrt(counts[:,:,None,:]))
        observed=np.array([born(a+pair[0],b+pair[1],points,weights) for pair in noise])
        errors.append(np.mean(observed))
        print(f"Mean native marks {cells*spacing**2:.0f}, ensemble swap {observed.mean():.7f} "
              f"± {observed.std()/np.sqrt(len(observed)):.6f} (limit {true:.7f})")
    assert abs(errors[-1]-true)<.01


def check_inverse_tail():
    # diag(1,1,t) represents a transverse slice through a regular rank-two matrix.
    # A shape-normalized inverse has variance t^(-4/3)/2 on its small singular axis.
    cuts=np.array([1e-3,1e-6,1e-9])
    integrated=1.5*(cuts**(-1/3)-1)
    assert np.all(np.diff(integrated)>0)
    print("Shape-normalized Cartesian noise, truncated transverse variance integrals",
          np.round(integrated,4))


def check_hubbard_sign():
    dim, tunneling, repulsion = 3, .43, 2.7
    rotation=expm(np.array([[0.,-.32,.11],[.32,0.,-.27],[-.11,.27,0.]]))
    one=-tunneling*np.block([[np.zeros((dim,dim)),rotation],
                             [rotation.T,np.zeros((dim,dim))]])
    total_modes=2*dim
    h=np.kron(one,np.eye(total_modes))+np.kron(np.eye(total_modes),one)
    same=(np.arange(total_modes)[:,None]//dim==np.arange(total_modes)[None,:]//dim)
    h+=repulsion*np.diag(same.ravel())
    energy, eigenvectors=np.linalg.eigh(h)
    low=eigenvectors[:,energy<1e-12]
    proj=low@low.T
    swap=np.eye(dim*dim).reshape(dim,dim,dim,dim).swapaxes(2,3).reshape(dim*dim,-1)
    swap=np.kron(rotation,rotation.T)@swap
    allowed=(repulsion-np.sqrt(repulsion**2+16*tunneling**2))/2
    for parity, name in ((1,"bosons"),(-1,"fermions")):
        embed=np.zeros((total_modes**2,dim**2))
        for i in range(dim):
            for j in range(dim):
                embed[i*total_modes+dim+j,dim*i+j]=1/np.sqrt(2)
                embed[(dim+j)*total_modes+i,dim*i+j]=parity/np.sqrt(2)
        raw=proj@embed
        val, basis=np.linalg.eigh(raw.T@raw)
        dressed=raw@(basis/np.sqrt(val))@basis.T
        measured=dressed.T@h@dressed
        predicted=allowed*(np.eye(dim**2)+parity*swap)/2
        err=np.linalg.norm(measured-predicted,2)
        assert err<1e-13
        np.testing.assert_allclose(h@dressed,dressed@predicted,atol=1e-13)
        print(f"Hubbard {name}: signed swap coefficient {parity*allowed/2:+.7f}; "
              f"dressed operator error {err:.2g}")


def check_filled_pins():
    gap, tunneling=3.,.41
    eye=np.eye(2)
    states=[]
    for c in (1.,.999,.81,0.):
        u=np.array([1.,0.]); v=np.array([c,np.sqrt(1-c*c)])
        h=np.block([[gap*(eye-np.outer(u,u)),-tunneling*eye],
                    [-tunneling*eye,gap*(eye-np.outer(v,v))]])
        ev=np.linalg.eigvalsh(h)
        a=gap**2/4+tunneling**2
        expected=gap-np.sqrt(a+gap*tunneling*c)-np.sqrt(a-gap*tunneling*c)
        np.testing.assert_allclose(ev[:2].sum(),expected,atol=3e-15)
        states.append([ev[0],ev[:2].sum()])
    diff=np.array(states)-states[0]
    assert np.all(diff[1:,0]>0) and np.all(diff[1:,1]<0)
    print("Pinned true-ground energy changes at overlap .81, one/two fermions",
          np.round(diff[2],7))


if __name__=="__main__":
    check_exchange()
    check_native_frames()
    check_inverse_tail()
    check_hubbard_sign()
    check_filled_pins()
