"""Exact axial reduction of a coarea Hamiltonian and its measured area memory."""
import numpy as np
import sympy as sp
from scipy.integrate import quad, solve_ivp


def field_equations():
    # Pointwise Euler-Lagrange derivation in independent time and z before the null ansatz.
    t,z=sp.symbols("t z",real=True)
    U,s,w=(sp.Function(name)(t,z) for name in ("U","s","w"))
    logs=(U/2+s,U/2-s,w)
    rates=[(sum(logs)-v).diff(t) for v in logs]
    space=sum(v.diff(z)**2 for v in (logs[0],logs[1],U))
    lag=sp.exp(U+w)/2*(sum(x*x for x in rates)-sp.exp(-2*w)*space)
    def variation(v):
        return sp.diff(lag,v.diff(t)).diff(t)+sp.diff(lag,v.diff(z)).diff(z)-sp.diff(lag,v)
    u=sp.symbols("u",real=True)
    A,h=sp.Function("A")(u),sp.Function("h")(u)
    subs={w:0,U:A,s:h}
    for v,value in ((U,A),(s,h),(w,sp.Integer(0))):
        for i,j in ((1,0),(0,1),(2,0),(0,2),(1,1)):
            subs[sp.diff(v,t,i,z,j)]=(-1)**j*sp.diff(value,u,i+j)
    ev=[sp.simplify(variation(v).xreplace(subs)/sp.exp(A)) for v in (U,s,w)]
    assert ev[:2]==[0,0]
    assert sp.simplify(ev[2]-A.diff(u,2)+A.diff(u)**2/2+2*h.diff(u)**2)==0
    rx,ry=[sp.exp(A/2+sign*h) for sign in (1,-1)]
    ricci=-rx.diff(u,2)/rx-ry.diff(u,2)/ry
    assert sp.simplify(ricci+A.diff(u,2)+A.diff(u)**2/2+2*h.diff(u)**2)==0
    print("Unrestricted axial variations and Rosen R_uu give opposite exact focusing signs.")


def pulse_memory(amplitude):
    def shear_rate(u):
        return amplitude*4*np.pi*np.sin(np.pi*u)**3*np.cos(np.pi*u)
    def ode(u,state):
        return state[1],-shear_rate(u)**2*state[0]
    end=solve_ivp(ode,(0.,1.),[1.,0.],rtol=1e-11,atol=1e-13)
    assert end.success and end.y[0,-1]>.5
    radius, rate=end.y[:,-1]
    einstein=2*rate/radius
    coarea=-einstein
    constraint=-2*quad(lambda u:shear_rate(u)**2,0,1,epsabs=1e-15)[0]
    return einstein, coarea, constraint


def pointwise_second_order():
    # Two natural coordinate charts for the normal row. With an ordinary metric coframe
    # the density improvement is a total derivative, preserving the integrated kick.
    u=sp.symbols("u")
    f=sp.Function("f")(u)
    rho=2*f.diff(u)**2
    def predicted(rho_used, nonlinear_readout):
        return -rho_used+nonlinear_readout.diff(u,2)
    assert sp.simplify(predicted(rho,sp.Integer(0))+rho)==0
    assert sp.simplify(predicted(rho-sp.diff(f*f,u,2),-f*f)+rho)==0


def flat_clock_and_crossing_curvature():
    # Repeat optical selection on independent coefficients, using t,z jets of U and w.
    a,b,c,Ut,Uz,st,sz,wt,w,U=sp.symbols("a b c Ut Uz st sz wt w U")
    uu,ss=sp.symbols("Uuu suu")
    kinetic=a*(Ut**2/2+2*st**2+wt**2)+b*(Ut+wt)**2
    lag=sp.exp(U+w)*(kinetic-sp.exp(-2*w)*(c*Uz**2+2*a*sz**2))/2
    def tder(v):
        return v.diff(U)*Ut+v.diff(Ut)*uu+v.diff(st)*ss
    def zder(v):
        return v.diff(U)*Uz+v.diff(Uz)*uu+v.diff(sz)*ss
    null={w:0,wt:0,Uz:-Ut,sz:-st}
    eu=sp.simplify((tder(lag.diff(Ut))+zder(lag.diff(Uz))-lag.diff(U)).subs(null)/sp.exp(U))
    ew=sp.simplify((tder(lag.diff(wt))-lag.diff(w)).subs(null)/sp.exp(U))
    assert sp.simplify(eu-(a/2+b-c)*(uu+Ut**2/2))==0
    assert sp.simplify(ew-b*uu+(a/2-b+c)*Ut**2/2+2*a*st**2)==0
    solution=sp.solve([a+b,a/2+b-c],[b,c])
    assert sp.simplify(ew.subs(solution)+a*(uu+Ut**2/2+2*st**2))==0

    def curvature(g, dg, ddg):
        n=len(g)
        inv=np.linalg.inv(g)
        dinv=-inv@dg@inv
        # axes on C are (upper-before-raising, derivative, derivative)
        C=(dg.transpose(2,0,1)+dg.transpose(2,1,0)-dg)/2
        dC=(ddg.transpose(0,3,1,2)+ddg.transpose(0,3,2,1)-ddg)/2
        G=np.einsum("il,ljk->ijk",inv,C)
        dG=np.einsum("ail,ljk->aijk",dinv,C)+np.einsum("il,aljk->aijk",inv,dC)
        ric=(np.einsum("iijk->jk",dG)-np.einsum("jiik->jk",dG)
             +np.einsum("iil,ljk->jk",G,G)-np.einsum("ijl,lik->jk",G,G))
        return np.sum(inv*ric),G

    rng=np.random.default_rng(471)
    errors=[]
    for _ in range(20):
        g=np.zeros((4,4))
        dg=np.zeros((4,4,4))
        ddg=np.zeros((4,4,4,4))
        g[:2,:2]=[[-1.4,.15],[.15,1.25]]
        r=rng.normal(size=(2,2))
        g[2:,2:]=np.eye(2)+r@r.T
        for sl in (slice(0,2),slice(2,4)):
            r=rng.normal(size=(2,2,2))
            dg[:2,sl,sl]=(r+r.transpose(0,2,1))/2
            r=rng.normal(size=(2,2,2,2))
            r=(r+r.transpose(1,0,2,3))/2
            ddg[:2,:2,sl,sl]=(r+r.transpose(0,1,3,2))/2
        R4,_=curvature(g,dg,ddg)
        R2,conn=curvature(g[:2,:2],dg[:2,:2,:2],ddg[:2,:2,:2,:2])
        ig,ibase=np.linalg.inv(g[2:,2:]),np.linalg.inv(g[:2,:2])
        shape=ig@dg[:2,2:,2:]
        dU=np.trace(shape,axis1=1,axis2=2)/2
        ddU=(np.einsum("ij,abji->ab",ig,ddg[:2,:2,2:,2:])
             -np.einsum("aij,bji->ab",shape,shape))/2
        boxU=np.sum(ibase*(ddU-np.einsum("cab,c->ab",conn,dU)))
        shape=shape-dU[:,None,None]*np.eye(2)
        rhs=R2-2*boxU-1.5*dU@ibase@dU-np.einsum("ab,aij,bji",ibase,shape,shape)/4
        errors.append(abs(rhs-R4))
    assert max(errors)<1e-11
    print(f"Flat-clock and boost coefficients b=-a, c=-a/2. Block-Ricci error {max(errors):.2g}.")


def five_bond_clock_cost():
    from tensor_native_crossed_exchange import build_native_levels

    hamiltonian, eta, tensors = build_native_levels()
    omega = tensors[:, 0]
    quintet = tensors[:, 1:]
    for label, reference, trace_state, expected in (
        ("vacuum", omega, eta, 5/3),
        ("excited singlet", eta, omega, 0),
    ):
        reference_energy = np.vdot(reference, hamiltonian @ reference).real
        relative = hamiltonian - reference_energy * np.eye(len(reference))
        trace_gap = np.vdot(trace_state, relative @ trace_state).real
        shear_block = quintet.conj().T @ relative @ quintet
        shear_gap = shear_block[0, 0].real
        np.testing.assert_allclose(shear_block, shear_gap*np.eye(5), atol=1e-13)
        # Eliminate the momenta. A unit rank-one velocity has trace weight 1/3.
        rank_one_cost = (2 + shear_gap/trace_gap)/3
        np.testing.assert_allclose(rank_one_cost, expected, atol=1e-13)
        print(f"Five-bond {label}: normalized flat-slicing cost {rank_one_cost:.8f}")


def torsion_and_flux_calibration():
    from tensor_shifted_spin_exchange import FRAMES, conserved, einstein
    # Levi-Civita difference acting on the orthonormal face flux, direct exterior products.
    eye=np.eye(3)
    maps=[]
    for A in np.eye(9).reshape(9,3,3):
        torsion=np.stack([np.cross(A[i],eye[j])-np.cross(A[j],eye[i])
                          for i,j in ((1,2),(2,0),(0,1))])
        derivative=sum(np.cross(A[i],eye[i]) for i in range(3))
        maps.append(np.r_[torsion.ravel(),derivative])
    eigen=np.linalg.eigvalsh(np.array(maps)@np.array(maps).T)
    np.testing.assert_allclose(eigen,[1]*5+[3]*3+[4],atol=2e-14)

    # Evaluate H-P Qdot directly at the hard section, with the exact TT oscillator response.
    rng=np.random.default_rng(831)
    errors=[]
    for _ in range(40):
        k=rng.normal(size=3)
        size=np.linalg.norm(k)
        n=k/size
        screen=eye-np.outer(n,n)
        w=rng.choice([0.,-.65,.42,1.4])*size
        rho,j,stress=conserved(k,w,rng)
        target=einstein(k,w,(rho,j,stress))
        for d,e,h in ((1.,-1.,1.),(-1.,-3+2*np.sqrt(2),1.),(-1.,-3-2*np.sqrt(2),1.)):
            q0=-rho*screen/(2*size**2)
            p0=-1j*(d*(np.outer(j,n)+np.outer(n,j)-(j@n)*np.outer(n,n))/size
                    + e*w*rho*screen/(2*size**2))
            # Invert the linear coarea Jacobian in the real Frobenius basis.
            T=np.array([[np.sum(f*(np.trace(t)*eye-t)) for f in FRAMES] for t in FRAMES])
            raw_mom=np.linalg.solve(T,np.einsum('aij,ij->a',FRAMES,p0))
            # Exterior derivative of e, divergence of b, and the canonical one-form.
            spring=sum(np.linalg.norm(np.cross(k,row))**2 for row in q0)
            spring+=np.linalg.norm((np.trace(q0)*eye-q0)@k)**2
            pair=spring+np.vdot(raw_mom,raw_mom).real
            pair+=2*np.vdot(q0,stress+h*rho*eye).real-2*np.vdot(p0,-1j*w*q0).real
            tt=screen@stress@screen-screen*np.trace(screen@stress)/2
            pair-=np.sum(tt*tt)/(size**2-w**2)
            errors.append(abs(pair-target)/(1+abs(target)))
    assert max(errors)<3e-13
    print("Auxiliary connection Hessian weights 4, 3, 1; normalized face-kernel error",
          f"{max(errors):.2g}")


if __name__=="__main__":
    field_equations()
    pointwise_second_order()
    torsion_and_flux_calibration()
    flat_clock_and_crossing_curvature()
    five_bond_clock_cost()
    errors=[]
    for gain in (.12,.06,.03,.015):
        gr,face,row=pulse_memory(gain)
        print(f"pulse {gain:g}: area log-slope Einstein {gr:.8f}, coarea {face:+.8f}, "
              f"quadratic scalar row {row:.8f}")
        assert gr<0<face
        errors.append(abs(gr-row))
    assert all(15<a/b<17 for a,b in zip(errors,errors[1:]))
