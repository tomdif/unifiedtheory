"""Conditional rotation-vacuum bias in the dispersive curvature detector."""
import numpy as np
import sympy as sy
from scipy.special import ndtri
from scipy.stats import qmc
from tensor_packet_rotation_force import EPS, AXES, quat, mul, adj


def force_matrix(e):
    return np.einsum('ijk,abc,kc->iajb',EPS,EPS,e).reshape(9,9)


def analytic(e):
    w,u=np.linalg.eigh(force_matrix(e))
    cov=((u/abs(w)) @ u.T).reshape(3,3,3,3)
    value=0.
    for i,j,k in AXES:
        b=14*(cov[i,:,i,:]+cov[j,:,j,:])-8*(cov[i,:,j,:]+cov[j,:,i,:])
        value += np.trace(b)*(1+e[k]@e[k])/16+(e[k]@b@e[k])/4
    return value


def exact_shear():
    # Expand |M(e)|^{-1} as the inverse of the positive square root through s^2.
    eye=sy.eye(9)
    tr=sy.Matrix(np.eye(3,dtype=int).ravel())
    p=tr*tr.T/3
    q=eye-p
    inv=eye-p/2
    def syl(f):
        return q*f*q/2+(p*f*q+q*f*p)/3+p*f*p/4
    e=[sy.eye(3),sy.diag(1,-1,0),sy.diag(1,1,0)/2]
    m=[sy.Matrix(force_matrix(np.array(v,dtype=float))).applyfunc(sy.Rational) for v in e]
    x1=syl(m[0]*m[1]+m[1]*m[0])
    x2=syl(m[0]*m[2]+m[2]*m[0]+m[1]**2-x1**2)
    cov=[inv,-inv*x1*inv,inv*x1*inv*x1*inv-inv*x2*inv]
    vals=[0,0,0]
    for i,j,k in AXES:
        def sub(c,i,j):
            return c[3*i:3*i+3,3*j:3*j+3]
        bs=[14*(sub(c,i,i)+sub(c,j,j))-8*(sub(c,i,j)+sub(c,j,i)) for c in cov]
        for order in range(3):
            vals[order] += sy.trace(bs[order])/16
            for h in range(order+1):
                for l in range(order-h+1):
                    b=bs[order-h-l]
                    vals[order] += (sy.trace(b)*e[h][k,:].dot(e[l][k,:])/16
                                    +(e[h][k,:]*b*e[l][k,:].T)[0]/4)
    assert vals[0]==sy.Rational(203,4) and vals[1]==0 and vals[2]>0
    print("Exact constant, linear and quadratic coefficients in unit-determinant plus shear:",vals)
    return float(vals[2])


def selected_rotation_read(e,a,normals,positions):
    eye=np.eye(3,dtype=int)
    zero=np.zeros(3,dtype=int)
    w,u=np.linalg.eigh(force_matrix(e))
    root=(u/np.sqrt(abs(w))) @ u.T
    pins=(normals @ root).reshape(len(normals),len(positions),3,3)
    links=quat(pins,a)
    def link(x,i):
        return links[:,positions[tuple(x)],i,:]
    def ring(x,i,j):
        return mul(mul(link(x,i),link(x+eye[i],j)),
                   mul(adj(link(x+eye[j],i)),adj(link(x,j))))
    def inc(q,rod):
        return np.expm1(-(1-q[:,0])*(1+rod@rod)-2j*(q[:,1:]@rod))
    total=np.zeros(len(normals))
    for i,j,k in AXES:
        base=ring(zero,i,j)
        cb=inc(base,e[k])
        for v in eye:
            near=ring(v,i,j)
            delta=inc(mul(adj(near),base),e[k])
            total += -delta.real/(2*a*a)-abs(inc(near,e[k])-cb)**2/4
    return total.mean()


def moving_oscillator():
    # Exact return amplitude for moving the center at unit speed, hbar=1.
    # In the moving frame a constant momentum displacement diagonalizes H-vp.
    time=.73
    for a in (.5,.35,.25,.18):
        m,nu=a**4,a**-10
        centers=a**-3
        phase=centers*m*(time-np.sin(nu*time)/nu)/2
        minus_log_fidelity=centers*(m/nu)*2*np.sin(nu*time/2)**2
        assert abs(phase-a*time/2)<=1.01*a/(2*nu)
        assert minus_log_fidelity<=2*a/nu
        print(f"Sharp moving rotation pins a={a:.2f}: joint phase {phase:.7f}, "
              f"minus log fidelity {minus_log_fidelity:.4g}, rms {1/np.sqrt(2*m*nu):.5g}")


if __name__=='__main__':
    coefficient=exact_shear()
    for s in (.03,.015):
        def shift(s):
            return analytic(np.diag([np.exp(s),np.exp(-s),1.]))
        fit=(4*(shift(s/2)-shift(0))/(s/2)**2-(shift(s)-shift(0))/s**2)/3
        np.testing.assert_allclose(fit,coefficient,rtol=3e-7)
    for f in (.8,1.,1.3):
        np.testing.assert_allclose(analytic(f*np.eye(3)),119/(8*f)+287*f/8)
    eye=np.eye(3,dtype=int)
    positions={tuple(i+j) for i in np.vstack((eye,[0,0,0])) for j in np.vstack((eye,[0,0,0]))}
    positions={v:i for i,v in enumerate(sorted(positions))}
    e=np.diag([np.exp(.14),np.exp(-.14),1.])
    estimates=[]
    for seed in (331,794):
        g=ndtri(qmc.Sobol(9*len(positions),scramble=True,seed=seed).random_base2(13))
        g=g.reshape(len(g),len(positions),9)
        vals=[selected_rotation_read(e,a,g,positions) for a in (.12,.06,.03,.015)]
        estimates.append(vals)
    avg=np.mean(estimates,axis=0)
    print("Exact packet tangent differences at a=.12,.06,.03,.015:",avg,"limit",analytic(e))
    np.testing.assert_allclose((4*avg[-1]-avg[-2])/3,analytic(e),rtol=.004)
    moving_oscillator()
