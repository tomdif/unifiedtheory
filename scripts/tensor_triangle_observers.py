"""Reconstruct the Einstein tensor from three spin-triangle energies per observer."""
from itertools import combinations

import numpy as np

from tensor_triangle_vacuum import calibration, turning_calibration, turning_cost, vacuum


def observers():
    axes = np.eye(3)
    directions = [np.zeros(3)]+[sign*.75*axis for axis in axes for sign in (-1,1)]
    directions += [10/23*(a+b) for a,b in combinations(axes,2)]
    frames = []
    # Tilt the laboratory relative to the diagonal spacetime to obtain
    # genuine mixed components in the recovered tensor.
    def boost(spatial):
        gamma = np.sqrt(1+spatial@spatial)
        matrix = np.eye(4)
        matrix[0,0] = gamma
        matrix[0,1:] = matrix[1:,0] = spatial
        matrix[1:,1:] += np.outer(spatial,spatial)/(1+gamma)
        return matrix
    laboratory = boost(np.array([.23,-.31,.17]))
    for spatial in directions:
        frames.append(boost(spatial))
    return np.array(frames),laboratory


def metric_data(time,geometry):
    if callable(geometry):
        return geometry(time)
    return np.ones_like(time),np.zeros_like(time),time**geometry,geometry/time


def inner_product(point,v,w,geometry):
    if hasattr(geometry,"inner_product"):
        return geometry.inner_product(point[:,0],v,w)
    clock,_,scale,_ = metric_data(point[:,0,None],geometry)
    return np.sum(scale**2*v[:,1:]*w[:,1:],axis=1)-clock.ravel()**2*v[:,0]*w[:,0]


def shoot(starts,velocities,length,powers):
    def rhs(state):
        time = state[:,0,None]
        v = state[:,4:]
        if hasattr(powers,"acceleration"):
            return np.column_stack((v,powers.acceleration(time.ravel(),v)))
        lapse,clock_rate,scale,rate = metric_data(time,powers)
        acc_time = -(clock_rate*v[:,0,None]**2).ravel()-np.sum(
            scale**2*rate*v[:,1:]**2/lapse**2,axis=1)
        acc_space = -2*rate*v[:,0,None]*v[:,1:]
        return np.column_stack([v,acc_time,acc_space])
    state = np.column_stack((starts,velocities))
    dt = length/12
    for _ in range(12):
        k1 = rhs(state)
        k2 = rhs(state+dt*k1/2)
        k3 = rhs(state+dt*k2/2)
        k4 = rhs(state+dt*k3)
        state += dt*(k1+2*k2+2*k3+k4)/6
    return state[:,:4],state[:,4:]


def connecting_edge(left,right,length,powers):
    edge = (right-left)/length
    position_floor = 20*np.finfo(float).eps*max(1.,np.max(abs(right)))
    for _ in range(35):
        end,ve = shoot(left,edge,length,powers)
        mismatch = (right-end)/length
        if np.max(abs(right-end)) < position_floor+1e-13*length:
            break
        edge += mismatch
    else:
        raise AssertionError("Edge shooting did not reach its endpoint")
    return edge,ve


def triangle_angles(first,second,length,powers):
    starts = np.zeros_like(first)
    starts[:,0] = 1
    left,vl = shoot(starts,first,length,powers)
    right,vr = shoot(starts,second,length,powers)
    edge,ve = connecting_edge(left,right,length,powers)
    def angles(points,v,w):
        def dot(a,b):
            return inner_product(points,a,b,powers)
        return np.arccos(dot(v,w)/np.sqrt(dot(v,v)*dot(w,w)))
    tangent = np.column_stack([np.full(len(first),np.pi/3),angles(left,-vl,edge),angles(right,-vr,-ve)])
    def speed_squared(point,v):
        return inner_product(point,v,v,powers)
    third = length*np.sqrt(speed_squared(left,edge))
    middle_left = shoot(starts,first,length/2,powers)[0]
    middle_right = shoot(starts,second,length/2,powers)[0]
    middle_edge = shoot(left,edge,length/2,powers)[0]
    mids = [(middle_left,middle_right),(middle_left,middle_edge),(middle_right,middle_edge)]
    def ruler(x,y,a,b):
        v,_ = connecting_edge(x,y,length/2,powers)
        opposite_squared = (length/2)**2*speed_squared(x,v)
        return np.arccos((a*a+b*b-opposite_squared)/(2*a*b))
    comparison = np.column_stack([ruler(x,y,length/2,length/2 if i==0 else third/2)
                                  for i,(x,y) in enumerate(mids)])
    return tangent,comparison


def test(powers,sites):
    powers = np.array(powers)
    frames,laboratory = observers()
    slots = [(i,j) for i in range(4) for j in range(i,4)]
    readout = np.array([[(1 if i==j else 2)*u[i]*u[j] for i,j in slots]
                        for u in frames[:,:,0]])
    assert np.linalg.matrix_rank(readout)==10
    first,second = [],[]
    for basis in laboratory@frames:
        for a,b in combinations(basis[:,1:].T,2):
            for sign in (1,-1):
                first.append(sign*a)
                second.append(sign*(a/2+np.sqrt(3)*b/2))
    blank,_,slope = calibration(.5)
    # Reference at t=1 from the diagonal Bianchi I metric.
    density = sum(x*y for x,y in combinations(powers,2))
    stress = [-(x*x+y*y+x*y-x-y) for x,y in (np.delete(powers,i) for i in range(3))]
    reference = laboratory.T@np.diag([density,*stress])@laboratory
    errors,mid_errors,square_errors = [],[],[]
    for h in sites:
        angles,mid_angles = triangle_angles(np.array(first),np.array(second),h,powers)
        signed = np.array([vacuum(angles_i,.5)-blank for angles_i in angles])
        planes = signed.reshape(10,3,2).mean(axis=-1)/(slope*np.sqrt(3)*h*h/4)
        projections = np.sum(planes,axis=1)
        recovered = np.linalg.solve(readout,projections)
        errors.append(max(abs(recovered-np.array([reference[i,j] for i,j in slots]))))
        mid_signed = np.array([vacuum(angles_i,.5)-blank for angles_i in mid_angles])
        mid_planes = mid_signed.reshape(10,3,2).mean(axis=-1)/(.75*slope*np.sqrt(3)*h*h/4)
        mid_recovered = np.linalg.solve(readout,mid_planes.sum(axis=1))
        mid_errors.append(max(abs(mid_recovered-np.array([reference[i,j] for i,j in slots]))))
        # Each orientation is an independent apparatus. Three sectional
        # angle excesses are composed on its bonds before its energy is read.
        excess = (mid_angles.sum(axis=1)-np.pi).reshape(10,3,2).sum(axis=1)
        costs = np.array([[turning_cost(theta) for theta in row] for row in excess])
        squared = costs.mean(axis=1)/(turning_calibration()*(.75*np.sqrt(3)*h*h/4)**2)
        projected = np.einsum('ni,ij,nj->n',frames[:,:,0],reference,frames[:,:,0])
        square_errors.append(max(abs(squared-projected**2)))
    assert max(np.array(errors[1:])/errors[:-1]) < .31
    assert max(np.array(mid_errors[1:])/mid_errors[:-1]) < .31
    assert square_errors[2] < .29*square_errors[1] < .29*square_errors[0]
    if abs(density)<1e-12:
        assert np.max(abs(reference))<1e-12 and np.max(abs(planes[0]))>.1
    else:
        assert min(abs(reference[i,j]) for i,j in slots)>.0001
    print("Exponents",powers,"maximum ten-component errors",errors)
    print("Six-interval reconstruction errors",mid_errors)
    print("Positive ground energy errors for squared Einstein projections",square_errors)
    print("Last three sectional readings in the first observer frame:",planes[0])


if __name__=="__main__":
    test((-1/3,2/3,2/3),(.18,.09,.045))
    test((.3,.65,-.15),(.18,.09,.045))
