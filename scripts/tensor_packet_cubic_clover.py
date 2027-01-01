"""Shared-link curvature clover and coframe anchoring on the oblique spin kernel."""
from itertools import combinations, permutations, product
from fractions import Fraction

import numpy as np
import sympy as sy

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions
from tensor_packet_oblique_spring import phase_average, strain
from tensor_packet_rotation_force import AXES, EPS, adj, density, mul, quat


def oblique(theta):
    return strain(np.array([1,1,-2*np.exp(-1j*theta),-np.sqrt(2),0,0])/np.sqrt(8))


def closed_forms():
    """Exact Laurent calculation with z=exp(i theta), real coefficients."""
    z = sy.Symbol("z",nonzero=True)
    c = (z+1/z)/2
    conj = lambda x: x.subs(z,1/z)
    real = lambda x: sy.expand((x+conj(x))/2)
    rods = sy.Matrix([[1,-1,0],[-1,1,0],[0,0,-2/z]])
    dz = sy.Matrix([1-1/z,1-1/z,0])
    src = sy.Matrix.hstack(*(dz.cross(rods[:,j]) for j in range(3)))
    rot = src.T-sy.trace(src)*sy.eye(3)/2
    accum = [sy.Integer(0) for _ in range(3)]
    scale = 32*(1-c)  # squared norm 8 times Fourier chord squared
    for sign in product((-1,1),repeat=3):
        leaf = [sy.Integer(0) for _ in range(3)]
        zz = [z**sign[0],z**sign[1],sy.Integer(1)]
        rr = [rot[i,:].T*sign[i]*(z**((sign[i]-1)//2) if i<2 else 1) for i in range(3)]
        for i,j,k in AXES:
            path = (rr[i],zz[i]*rr[j],-zz[j]*rr[i],-rr[j])
            linear = sum(path,sy.zeros(3,1))
            leaf[0] += sign[i]*sign[j]*(2*real(conj(rods[k,:]).dot(linear))
                         +sum(real(conj(x).cross(y)[k]) for x,y in combinations(path,2)))
            leaf[1] += real(conj(linear).dot(linear))/4+real(conj(linear[k])*linear[k])/2
            leaf[2] -= real(conj(linear[k])*linear[k])/2
        if sign==(1,1,1):
            assert sy.expand(leaf[0]-scale*(2*c-1))==0
        accum = [s+x/8 for s,x in zip(accum,leaf)]
    expect = ((c+1)*(c-sy.Rational(1,2)),5*(1-c)/2,-3*(1-c)/2)
    for target,got in zip(expect,accum):
        assert sy.expand(got-scale*target)==0
    print("Exact Fourier identities for the selected forward square and shared physical clover.")


def actual_shared_loop(n,theta,a,field,h):
    """Build one outgoing connection on every edge of a periodic 3D lattice."""
    grid = np.indices((n,n,n))
    wave = np.exp(1j*(theta*(grid[0]+grid[1])+.39))
    phase_power = np.mean(wave.real**2)
    vals,vecs = np.linalg.eigh(h*(wave[...,None,None]*field).real)
    rods = (vecs*np.exp(vals)[...,None,:]) @ vecs.swapaxes(-1,-2)
    minus = np.stack([rods-np.roll(rods,1,axis=i) for i in range(3)],axis=-3)
    src = np.einsum("ijk,...jkl->...il",EPS,minus)
    mass = np.einsum("ijk,abc,...kc->...iajb",EPS,EPS,rods).reshape(n,n,n,9,9)
    boson = -np.linalg.solve(mass,src.reshape(n,n,n,9,1))[...,0].reshape(n,n,n,3,3)
    links = quat(boson,1.)
    forward,average = None,0.
    for sign in product((-1,1),repeat=3):
        oriented = [links[...,i,:] if sign[i]>0 else
                    adj(np.roll(links[...,i,:],1,axis=i)) for i in range(3)]
        value = 0.
        for i,j,k in AXES:
            ring = mul(mul(oriented[i],np.roll(oriented[j],-sign[i],axis=i)),
                       mul(adj(np.roll(oriented[i],-sign[j],axis=j)),adj(oriented[j])))
            value += np.mean(density(ring,sign[i]*sign[j]*rods[...,k,:],1.,a))
        if sign==(1,1,1):
            forward = value
        average += value/8
    # At the checkerboard the probe is real up to the fixed input phase.
    divisor = 1 if not np.isclose(abs(theta),np.pi) else 2*phase_power
    return 4*a*a*np.array([forward,average])/(h*h*divisor*4*(1-np.cos(theta)))


def check_actual():
    for n,theta,a in ((4,np.pi/2,.18),(6,2*np.pi/3,.29),(4,np.pi,.24)):
        field = oblique(theta)
        def even(h):
            return (actual_shared_loop(n,theta,a,field,h)+actual_shared_loop(n,theta,a,field,-h))/2
        result = (4*even(.0014)-even(.0028))/3
        c = np.cos(theta)
        mix = a**3*(5-3*a*a)*(1-c)/2
        predicted = np.array([2*c-1,(c+1)*(c-.5)])+mix
        np.testing.assert_allclose(result,predicted,atol=1.1e-8)
        print(f"Actual 3D shared links at theta/pi={theta/np.pi:.5g}, a={a}: "
              f"forward {result[0]:.8f}, clover {result[1]:.8f}")


def recomputed_orbits():
    functions = symbol_functions(stencil_symbols()[0])
    phase = lambda q: np.exp(.5j*(q[:,None]+q[None,:]))
    for theta in (np.pi/3,np.pi/2,2*np.pi/3,np.pi):
        q = np.array([theta,theta,0.])
        field = oblique(theta)
        # Verify membership in the actual four-row constraint, including its weights.
        six = np.array([field[i,i] for i in range(3)]+
                       [np.sqrt(2)*field[i,j] for i,j,_ in AXES])
        np.testing.assert_allclose(functions(q)[2]@six,0,atol=3e-15)
        collocated, staggered = [], []
        chord = 4*(1-np.cos(theta))
        for perm in permutations(range(3)):
            for sign in product((-1,1),repeat=3):
                o = np.eye(3)[list(perm)]*np.asarray(sign)[:,None]
                if np.linalg.det(o)<0:
                    continue
                qq = o@q
                for h,table in [(o@field@o.T,collocated),
                                (phase(qq)*(o@(field/phase(q))@o.T),staggered)]:
                    table.append(phase_average(qq,h,0.)/chord)
        c = np.cos(theta)
        np.testing.assert_allclose(np.mean(collocated),-.5*c**3-.25*c*c+1.75*c,atol=2e-14)
        np.testing.assert_allclose(np.mean(staggered),-.5*c*c+2*c-.5,atol=2e-14)
        if theta==np.pi:
            np.testing.assert_allclose(staggered,-3.,atol=2e-14)
            unique,count = np.unique(np.round(collocated,9),return_counts=True)
            np.testing.assert_allclose(unique,[-3.,0.],atol=2e-14)
            np.testing.assert_array_equal(count,[12,12])
            print("Re-solved checkerboard orbit: 24 staggered readings at −3; "
                  "12 collocated readings at −3 and 12 at zero.")


def exact_lattice_orbits(period):
    # Both checkerboard and period-three waves can be evaluated entirely in integers.
    coords = np.indices((period,)*3)
    eps = EPS.astype(int)
    amplitudes = np.array([[1,-1,0],[-1,1,0],[0,0,-2]])
    chord = 6 if period==3 else 8
    def wave(m):
        return np.where(m%3==0,2,-1) if period==3 else np.where(m%2==0,1,-1)
    for anchored,expected in [(False,Fraction(-5,64)),(True,Fraction(-1,8))]:
        summed = np.zeros(3,dtype=np.int64)
        forward = []
        denom = 0
        for perm in permutations(range(3)):
            for signs in product((-1,1),repeat=3):
                o = np.eye(3,dtype=int)[list(perm)]*np.asarray(signs)[:,None]
                if round(np.linalg.det(o))<0:
                    continue
                old = np.einsum("ia,ixyz->axyz",o,coords)
                strain3 = np.zeros((period,period,period,3,3),dtype=int)
                for i,j in product(range(3),repeat=2):
                    u,v = perm[i],perm[j]
                    m = old[0]+old[1]-int(u==v==2)
                    if anchored:
                        m += (signs[i]-1)//2*int(u<2)+(signs[j]-1)//2*int(v<2)
                    strain3[...,i,j] = signs[i]*signs[j]*amplitudes[u,v]*wave(m)
                back = np.stack([strain3-np.roll(strain3,1,axis=i)
                                 for i in range(3)],axis=-3)
                pin = np.einsum("ijk,...jkl->...li",eps,back)
                assert np.all(np.trace(pin,axis1=-1,axis2=-2)==0)
                for dirs in product((-1,1),repeat=3):
                    leaf = np.zeros(3,dtype=np.int64)
                    rr = [pin[...,i,:] if dirs[i]>0
                          else -np.roll(pin[...,i,:],1,axis=i) for i in range(3)]
                    for i,j,k in AXES:
                        route = (rr[i],np.roll(rr[j],-dirs[i],axis=i),
                                 -np.roll(rr[i],-dirs[j],axis=j),-rr[j])
                        linear = sum(route)
                        cross = sum(np.cross(x,y)[...,k].sum() for x,y in combinations(route,2))
                        leaf[0] += dirs[i]*dirs[j]*(2*(strain3[...,k,:]*linear).sum()+cross)
                        leaf[1] += (linear*linear).sum()+2*(linear[...,k]**2).sum()
                        leaf[2] -= 2*(linear[...,k]**2).sum()
                    norm = chord*(strain3**2).sum()
                    if dirs==(1,1,1):
                        forward.append(Fraction(int(leaf[0]),int(norm)))
                    denom += norm
                    summed += leaf
        coeff = [Fraction(int(x),int(denom)*(4 if k else 1)) for k,x in enumerate(summed)]
        if period==2:
            assert sorted(forward)==[-3]*(24 if anchored else 12)+[0]*(0 if anchored else 12)
            continue
        assert coeff[0] == expected
        assert coeff[0]+coeff[1]/1000+coeff[2]/100000<0
        print(f"Exact 3³ clover plus cubic orbit, staggered={anchored}, "
              f"constant, a³, a⁵ coefficients: {coeff}")


if __name__=="__main__":
    closed_forms()
    check_actual()
    recomputed_orbits()
    exact_lattice_orbits(2)
    exact_lattice_orbits(3)
