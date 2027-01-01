"""Noncommuting bounded quantum sources in a collective-spin Gauss penalty."""
import numpy as np
from scipy.linalg import eigh, expm
from scipy.sparse import csr_matrix, diags


def qutrit_sources():
    e = np.eye(3)
    return (np.outer(e[0],e[1])+np.outer(e[1],e[0]),
            np.outer(e[1],e[2])+np.outer(e[2],e[1]))


def native_two_normal(capacity, weights=(1., 2.)):
    states = [(k,n-k) for n in range(capacity+1) for k in range(n+1)]
    index = {v:i for i,v in enumerate(states)}
    modes = []
    for j in range(2):
        row, col, data = [], [], []
        for col_idx, v in enumerate(states):
            if v[j]:
                dst = list(v); dst[j] -= 1
                row.append(index[tuple(dst)])
                col.append(col_idx)
                data.append(np.sqrt(v[j]*(1-(sum(v)-1)/capacity)))
        modes.append(csr_matrix((data,(row,col)),shape=(len(states),len(states))).toarray())
    z1, z2 = qutrit_sources()
    comm = z1@z2-z2@z1
    curvature = weights[0]*weights[1]/sum(weights)*(comm.T@comm)
    register = .37*z1-.22*z2
    effective = register+curvature
    time = 2.3
    direction = np.array([.6, .8, 0.])
    expected = expm(-1j*time*effective)@direction
    uncoupled = expm(-1j*time*register)@direction
    n = np.asarray([sum(v) for v in states],float)
    eye = np.eye(len(n))
    h = np.kron(np.diag(n-n*n/capacity+n**3/capacity**2),np.eye(3))+np.kron(eye,register)
    for w,b,z in zip(weights,modes,(z1,z2)):
        stiff = np.kron(b,np.eye(3))-np.kron(eye,z)/np.sqrt(capacity)
        h += capacity**2*w*(stiff.T@stiff)
    levels, eig = eigh(h)
    initial = np.kron(eye[0],direction)
    final = eig@(np.exp(-1j*time*levels)*(eig.T@initial))
    bare_err = np.linalg.norm(final-np.kron(eye[0],expected))
    gap_err = max(abs(levels[:3]-np.linalg.eigvalsh(effective)))
    print(f"Native R={capacity:2}, dim={len(h):4}, three-level error {gap_err:.6f}, "
          f"vacuum-input evolution error {bare_err:.6f}, "
          f"change due to curvature in limit {np.linalg.norm(expected-uncoupled):.6f}")
    return gap_err, bare_err


def two_site_mixing():
    # Four canonical modes, two per site, total degree at most three. The ket
    # has a tangential particle, so local N_x mixes tangent and normal rows.
    from itertools import product
    states = [v for v in product(range(4), repeat=4) if sum(v)<=3]
    index = {v:i for i,v in enumerate(states)}
    vac = np.eye(len(states))[:,index[(0,0,0,0)]]
    modes = []
    for j in range(4):
        a = np.zeros((len(states),len(states)))
        for k,v in enumerate(states):
            if v[j]:
                dst = list(v); dst[j] -= 1
                a[index[tuple(dst)],k] = np.sqrt(v[j])
        modes.append(a)
    normal = [(modes[i]+modes[i+2])/np.sqrt(2) for i in range(2)]
    tangent = (modes[0]-modes[2])/np.sqrt(2)
    test = tangent.T@vac
    num = np.array([[sum(v[:2]),sum(v[2:])] for v in states])
    similarity = diags((num*(num-1)).sum(axis=1)/2).toarray()
    # The nonzero second-order collision residual is skew after including w.
    r = [normal[1].T@test,-normal[0].T@test]
    native = sum((a.T@similarity-similarity@a.T)@v for a,v in zip(normal,r))
    d0 = sum(a.T@a for a in normal)
    val, eig = eigh(d0)
    leakage = np.linalg.norm(eig[:,val<1e-10].T@native)
    assert np.linalg.norm(native) > .1 and leakage < 1e-13
    print(f"Two-site tangent spectator: native term {np.linalg.norm(native):.6f}, "
          f"physical projection {leakage:.2g}")


if __name__ == "__main__":
    two_site_mixing()
    errors = [native_two_normal(r) for r in (4,12,28)]
    assert np.all(np.array(errors[-1]) < np.array(errors[0]))
