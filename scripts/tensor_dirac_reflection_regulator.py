#!/usr/bin/env python3
"""All-order finite reflection of the naive mass branch and a one-cone coupling ambiguity."""
from itertools import product

import numpy as np
import scipy.linalg as la

from tensor_dirac_flavor_contrast import samples


def spin_matrices():
    sx = np.array([[0,1],[1,0]])
    sy = np.array([[0,-1j],[1j,0]])
    sz = np.diag([1,-1])
    alpha = [np.kron(sx,s) for s in (sx,sy,sz)]
    beta = np.kron(sz,np.eye(2))
    fifth = alpha[0] @ alpha[1] @ alpha[2] @ beta
    np.testing.assert_allclose(fifth, fifth.conj().T)
    np.testing.assert_allclose(fifth @ fifth,np.eye(4))
    for matrix in [*alpha,beta]:
        np.testing.assert_allclose(fifth @ matrix+matrix @ fifth,0)
    return alpha,beta,fifth


def finite_reflection():
    shape=(4,4,4)
    coords=np.stack(np.indices(shape),axis=-1).reshape(-1,3)
    size=len(coords)
    identity=np.eye(size)
    alpha,beta,fifth=spin_matrices()
    frame=np.array([[1,.47,.18],[.02,.85,-.23],[.05,.16,1.2]])
    shifts=[identity[np.ravel_multi_index(((coords+d)%shape).T,shape)] for d in np.eye(3,dtype=int)]
    kinetic=sum(np.kron((shift-shift.T)/(2j),sum(a*f for a,f in zip(alpha,frame[:,j])))
                for j,shift in enumerate(shifts))
    scalar_w=sum(identity-(shift+shift.T)/2 for shift in shifts)
    wilson=np.kron(scalar_w,beta)
    p=2*np.pi*coords/np.asarray(shape)
    u=.34*np.cos(p[:,0]+p[:,1])+.11*np.sin(p[:,2]-.3)+.07*np.sin(p[:,0]-p[:,2])
    local=.46*np.exp(u)
    h=kinetic+np.kron(np.diag(local),beta)
    twist=kinetic+np.kron(scalar_w,fifth)
    sign_flip=np.kron(identity,beta)
    scalar_mass=np.kron(np.diag(local),beta)
    np.testing.assert_allclose(twist-scalar_mass,-sign_flip @ (twist+scalar_mass) @ sign_flip,
                               atol=1e-14)
    flat=la.eigvalsh(h)
    cutoff=la.eigvalsh(h+wilson)
    for j in range(3):
        reflected=coords.copy()
        reflected[:,j]=-reflected[:,j]
        index=np.ravel_multi_index((reflected%shape).T,shape)
        perm=np.kron(((-1.)**coords[:,j])[:,None]*identity[index],np.eye(4))
        target=kinetic+np.kron(np.diag(local[index]),beta)
        np.testing.assert_allclose(perm @ h @ perm.T,target,atol=1e-13)
        np.testing.assert_allclose(la.eigvalsh(target),flat,atol=3e-13)
        if j==0:
            defect=np.max(abs(cutoff-la.eigvalsh(target+wilson)))
            assert defect>1e-5
    twist_defect=np.max(abs(la.eigvalsh(twist-scalar_mass)+la.eigvalsh(twist+scalar_mass)[::-1]))
    return defect,twist_defect


def check_twisted_shear():
    px,py,pz=np.random.default_rng(903).uniform(-np.pi,np.pi,(3,45))
    x,y,z=np.sin([px,py,pz])
    b,c=x*x+y*y,y*y-x*x
    mu = .38
    def bubble(k):
        zl,zr=np.sin(pz-k/2),np.sin(pz+k/2)
        wl=3-np.cos(px)-np.cos(py)-np.cos(pz-k/2)
        wr=3-np.cos(px)-np.cos(py)-np.cos(pz+k/2)
        el=np.sqrt(b+mu*mu+zl*zl+wl*wl)
        er=np.sqrt(b+mu*mu+zr*zr+wr*wr)
        return -(b+(b*(b+mu*mu+zl*zr+wl*wr)-2*c*c)/(el*er))/(el+er)
    w=3-np.cos(px)-np.cos(py)-np.cos(pz)
    a=-z*z+w*np.cos(pz)
    v2=z*z*(np.cos(pz)+w)**2
    e=np.sqrt(b+mu*mu+z*z+w*w)
    predicted=b*(a+3)/(8*e**3)-3*(b*v2+c*c*(a+1))/(8*e**5)+5*c*c*v2/(8*e**7)
    k=.00025
    np.testing.assert_allclose((bubble(k)-bubble(0))/k**2,predicted,atol=2e-8)


def fifth_mass_susceptibility(mu, order):
    # Fold momentum about all eight corners. For the unit base frame, reflection
    # within each folded octant leaves both sine norm and cosine factors unchanged.
    total=0.
    odd_bulk=tt=0.
    for sinp,weight in samples(order):
        p2=np.sum(sinp*sinp,axis=0)
        cosines=np.sqrt(np.maximum(0.,1-sinp*sinp))
        val=np.zeros_like(p2)
        derivative=np.zeros_like(p2)
        shear=np.zeros_like(p2)
        x,y,z=sinp
        b=x*x+y*y
        c=y*y-x*x
        for direction in product((-1,1),repeat=3):
            w=3-np.einsum("i,ijk->jk",direction,cosines)
            derivative-=2*w/np.sqrt(p2+w*w)
            for mass_multiple,contrast in [(1,4),(2,-5),(4,1)]:
                m=mu*mass_multiple
                # Independent equal populations for the two signs of the scalar mass.
                val-=contrast*(1/np.sqrt(p2+(w+m)**2)+1/np.sqrt(p2+(w-m)**2))/2
                # Independently keep the Wilson term on an orthogonal Clifford axis.
                # v=(sin pz,W), |v'|²=1, v.v''=−sin²pz+W cos pz.
                cz=direction[2]*cosines[2]
                acc=-z*z+w*cz
                vel2=z*z*(cz+w)**2
                e=np.sqrt(p2+w*w+m*m)
                shear+=contrast*(b*(acc+3)/(8*e**3)
                                -3*(b*vel2+c*c*(acc+1))/(8*e**5)
                                +5*c*c*vel2/(8*e**7))
        total+=np.sum(weight*val)/8
        odd_bulk+=np.sum(weight*derivative)/8
        tt+=np.sum(weight*shear)/8
    normalization=12*mu**2*np.log(2)
    return total/normalization,odd_bulk,tt/normalization


def orthogonal_wilson_bulk(mu,order=20):
    counts=[32,-64,42,-11,1]
    total=0.
    for sinp,weight in samples(order):
        p2=np.sum(sinp*sinp,axis=0)
        cosines=np.sqrt(np.maximum(0.,1-sinp*sinp))
        val=np.zeros_like(p2)
        for direction in product((-1,1),repeat=3):
            w=3-np.einsum("i,ijk->jk",direction,cosines)
            baseline=np.sqrt(p2+w*w+mu*mu)
            for j,c in enumerate(counts):
                dm=(2**j-1)*mu*mu
                shifted=np.sqrt(baseline*baseline+dm)
                val+=c*dm**3*(shifted+3*baseline)/(8*baseline**3*(shifted+baseline)**3)
        total-=2*np.sum(weight*val)/8
    return total/mu**4


if __name__=="__main__":
    check_twisted_shear()
    defect,even=finite_reflection()
    print(f"skew Wilson reflected spectral difference {defect:.10f}, twisted mass reflection error {even:.3g}")
    target=-1/(4*np.pi**2)
    for mu in (.04,.02,.01,.005,.0025):
        val,linear,shear=fifth_mass_susceptibility(mu,23)
        print(f"am={mu:g}: fifth-mass stiffness {val:.9f}, orthogonal-Wilson shear {shear:.9f}")
    print(f"one-cone limits {target:.9f}, {1/(24*np.pi**2):.9f}")
    assert abs(shear*24*np.pi**2-1)<.002
    print(f"single-sign Wilson homogeneous bulk slope {linear:.9f}")
    residuals=[orthogonal_wilson_bulk(m) for m in [.04,.01,.0025]]
    print("orthogonal Wilson true bulk contrasts on the unit frame for am=.04,.01,.0025", residuals)
    assert abs(residuals[-1]) < .001 < abs(residuals[0])
    assert linear < 0
    assert abs(val/target-1)<.004
