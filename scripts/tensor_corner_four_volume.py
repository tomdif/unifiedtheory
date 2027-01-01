"""Crossed Lorentz bivectors and coherent four-volume evolution in a matched simplex."""

from itertools import combinations, product

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import expm_multiply

from tensor_corner_regge import GAMMA
from tensor_corner_unmeasured import local_generators


METRIC = np.diag([-1.,1.,1.,1.])
POINTS = np.array([[0,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],[.06,.25,.30,.20]])


def components(tensor):
    return np.array([tensor[2,3],tensor[3,1],tensor[1,2],*tensor[0,1:]])


def representation(g):
    columns = []
    for a,b in [(2,3),(3,1),(1,2),(0,1),(0,2),(0,3)]:
        tensor = np.outer(g[:,a],g[:,b])-np.outer(g[:,b],g[:,a])
        columns.append(components(tensor))
    return np.column_stack(columns)


def face_frame(e, f):
    x = e/np.sqrt(e@METRIC@e)
    tangent = f-x*(x@METRIC@f)
    y = tangent/np.sqrt(tangent@METRIC@tangent)
    t = np.eye(4)[0].copy()
    t -= x*(x@METRIC@t)+y*(y@METRIC@t)
    t /= np.sqrt(-t@METRIC@t)
    z = np.linalg.svd(np.stack((t,x,y))@METRIC)[2][-1]
    z /= np.sqrt(z@METRIC@z)
    g = np.column_stack((t,x,y,z))
    if np.linalg.det(g) < 0:
        g[:,3] *= -1
    assert np.linalg.norm(g.T@METRIC@g-METRIC) < 1e-13
    return g, np.sqrt((e@METRIC@e)*(f@METRIC@f)-(e@METRIC@f)**2)/2


def pairing(beta):
    eye = np.eye(3)
    return np.block([[-2*beta*eye,(1-beta**2)*eye],[(1-beta**2)*eye,2*beta*eye]])/(1+beta**2)


def check_simplex():
    beta = GAMMA
    rest = np.array([0.,0.,1.,0.,0.,beta])
    wedge = pairing(beta)
    for tet in combinations(POINTS,4):
        edges = np.array(tet[1:])-tet[0]
        assert min(np.linalg.eigvalsh(edges @ METRIC @ edges.T)) > 0
    values = []
    for root in range(5):
        rest_ids = [i for i in range(5) if i != root]
        for other in rest_ids[1:]:
            ordered = [rest_ids[0],other]+[i for i in rest_ids if i not in (rest_ids[0],other)]
            edges = POINTS[ordered]-POINTS[root]
            g,area = face_frame(*edges[:2])
            h,other_area = face_frame(*edges[2:])
            lhs = area*other_area*(representation(g)@rest) @ wedge @ (representation(h)@rest)/(1+beta**2)
            assert abs(lhs-np.linalg.det(edges)/4) < 1e-15
            values.append(abs(lhs/6))
    print(f"all 15 pairings give unsigned four-volume {np.mean(values):.9f}; spread {np.ptp(values):.2g}")


def check_refocusing():
    first,second = 1.,1.5
    g,_ = face_frame(*(POINTS[1:3]-POINTS[0]))
    h,_ = face_frame(*(POINTS[3:5]-POINTS[0]))
    coefficient = representation(g).T @ pairing(GAMMA) @ representation(h)
    a,la,ea = local_generators(first,3,GAMMA)
    b,lb,eb = local_generators(second,3,GAMMA)
    ka = [e+GAMMA*l for l,e in zip(la,ea)]
    kb = [e+GAMMA*l for l,e in zip(lb,eb)]
    q = sum(coefficient[i,k]*sparse.kron(v,w,format="csr") for i,v in enumerate(la+ka)
            for k,w in enumerate(lb+kb) if abs(coefficient[i,k]) > 1e-15).tocsr()
    signs = []
    for mask in product((0,1),repeat=4):
        first_parity = [(-1)**(mask[0]*p+mask[1]*r) for p,r in a]
        second_parity = [(-1)**(mask[2]*p+mask[3]*r) for p,r in b]
        signs.append(np.kron(first_parity,second_parity))
    average = sum(sparse.diags(s)@q@sparse.diags(s) for s in signs)/len(signs)
    assert sparse.linalg.norm(average-sparse.diags(q.diagonal())) < 2e-14
    start = np.zeros(q.shape[0],dtype=complex)
    start[0] = 1.
    duration = .3
    target = np.exp(1j*duration*q[0,0])*start
    raw_error = np.linalg.norm(expm_multiply(1j*duration*q,start)-target)
    assert raw_error > .05
    print(f"raw four-volume pulse, error from geometric phase {raw_error:.5f}")
    previous = np.inf
    for repetitions in (1,4,16):
        state = start.copy()
        for _ in range(repetitions):
            for sign in signs:
                state = sign*expm_multiply(1j*duration*q/(16*repetitions),sign*state)
        error = np.linalg.norm(state-target)
        assert error < previous/3
        previous = error
        print(f"four-volume phase with {repetitions:2d} unitary cycles: full state error {error:.5g}")


if __name__ == "__main__":
    check_simplex()
    check_refocusing()
