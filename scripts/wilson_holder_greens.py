"""Curved one-step diagnostic for the interpolated tangent section.

The entire Wilson stencil and all 79 pin paths are assembled from directed
quaternion products on a two-cell torus. No symbolic covariance matrices
enter this calculation. Complex steps differentiate the analytic gradient.
Real displacements check it separately.
"""

import argparse
import json
from pathlib import Path
from itertools import product, combinations
import numpy as np
from wilson_isotropic_aliases import paths

if not __debug__:
    raise RuntimeError("Enable assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_holder_greens.json"
A = range(4)
ONE = np.array([1., 0., 0., 0.])
SGN = np.array([1., -1., -1., -1.])
c = 1. / 401
shape = (4, 2, 2, 2)
coarse = (2, 1, 1, 1)
sites = list(product(*map(range, shape)))
parents = list(product(*map(range, coarse)))
neu = len(sites) * 4
ncu = len(parents) * 4
nf = neu * 3
nc = ncu * 3


def mul(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0)
    b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([
        a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2,
        a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0,
    ], axis=-1)


def expv(x):
    y = x.reshape(-1, 3)
    r = np.linalg.norm(y, axis=1, keepdims=True)
    return np.column_stack([np.cos(r), np.sinc(r/np.pi)*y])


def adjoint(u):
    return mul(mul(u[..., None, :], np.eye(4)[1:]), (SGN*u)[..., None, :])[..., 1:].swapaxes(-1, -2)


def mv(x, i, t=1, box=shape):
    w = list(x)
    w[i] = (w[i] + t) % box[i]
    return tuple(w)


def anc(x):
    return tuple(i // 2 for i in x)


def idx(x, i, grid=sites):
    return grid.index(x)*4+i


def directions():
    plaq = []
    pin = []
    for k, x in enumerate(parents):
        y = tuple(2*i for i in x)
        for a in A:
            for weight, path in paths(a):
                pin.append((y, path, float(weight), k*4+a))
    for x in sites:
        for a,b in combinations(A,2):
            plaq.append((x, ((a,1),(b,1),(a,-1),(b,-1)), 0., 0))
    entries = pin + plaq
    labels = np.full((8,len(entries)), neu+ncu, dtype=int)
    signs = np.ones_like(labels)
    for j, (x,p,_,_) in enumerate(entries):
        for d,(a,t) in enumerate(p):
            if t < 0:
                x = mv(x,a,-1)
            labels[d,j] = idx(x,a)
            signs[d,j] = t
            if t > 0:
                x = mv(x,a)
    return labels, signs, np.array([w for _,_,w,_ in pin]), np.array([k for _,_,_,k in pin])


lab, sign, weight, chan = directions()
npin = len(chan)
sg = np.where(sign[...,None]==1, ONE*0+1, SGN)
tree = []
for x in sites:
    odd = [i for i in A if x[i]%2]
    if odd:
        tree.append(idx(mv(x,odd[0],-1),odd[0]))
free = np.repeat([i not in tree for i in range(neu)],3)
assert free.sum()==49*2*3


def evaluate(U, cost=False):
    V = U[neu:]
    q = np.vstack((U, ONE))[lab]*sg
    prefix = [np.broadcast_to(ONE, q.shape[1:])]
    for u in q:
        prefix.append(mul(prefix[-1], u))
    P = prefix[-1]
    M = np.zeros_like(V)
    np.add.at(M, chan, weight[:,None]*P[:npin])
    t = np.sqrt((M*M).sum(1,keepdims=True))
    den = np.sqrt(c+(1-c)*t*t)
    diff = t-(M*V).sum(1,keepdims=True)
    if cost:
        return np.sum(1-P[npin:,0])+12*np.sum(diff/den), float(np.max(abs(P[npin:]-ONE)))
    dM = 12*((M/t-V)/den-(1-c)*diff*M/den**3)
    grad = np.zeros((neu+ncu+1,3), dtype=U.dtype)
    grad[neu:-1] = mul(-12*M/den, SGN*V)[:,1:]
    incoming = np.empty_like(P)
    incoming[:npin] = weight[:,None]*dM[chan]
    incoming[npin:] = -ONE
    suffix = prefix[0]
    for i in reversed(range(8)):
        after = suffix
        suffix = mul(q[i], after)
        pos = sign[i,:,None] > 0
        L = np.where(pos,prefix[i],prefix[i+1])
        R = np.where(pos,suffix,after)
        d = sign[i,:,None]*mul(mul(SGN*L,incoming),SGN*R)
        np.add.at(grad,lab[i],d[:,1:])
    return grad[:-1].ravel()


def hess(U, columns):
    vals = []
    z = 1e-18
    for k in columns:
        a, i = divmod(k,3)
        W = U.astype(complex)
        W[a] += 1j*z*mul(np.eye(4)[i+1], U[a])
        vals.append(evaluate(W).imag/z)
    return np.array(vals).T


def pullback(V):
    return np.vstack([V[idx(anc(x),a,parents)] if x[a]%2 else ONE for x in sites for a in A]+[V])


def saddle(V):
    U = pullback(V)
    count = 0
    for _ in range(8):
        f = evaluate(U)[:nf][free]
        if max(abs(f))<2e-11:
            break
        H = hess(U,np.flatnonzero(free))[:nf][free]
        d = np.zeros(nf+nc)
        d[:nf][free] = np.linalg.solve(H, -f)
        U = mul(expv(d), U)
        count += 1
    assert np.max(abs(evaluate(U)[:nf]))<1e-9
    return U, count


def grad_site(U,grid,box):
    D = np.zeros((len(grid)*12, len(grid)*3))
    Ad = adjoint(U)
    for k,x in enumerate(grid):
        for i in A:
            y = grid.index(mv(x,i,box=box))
            t = 12*k+3*i
            D[t:t+3,3*k:3*k+3] -= np.eye(3)
            D[t:t+3,3*y:3*y+3] += Ad[4*k+i]
    return D


def corners(V):
    B = np.zeros((len(sites)*3,nc))
    L = np.zeros((len(sites)*3,len(parents)*3))
    for k,x in enumerate(sites):
        odd = [a for a in A if x[a]%2]
        for d in product((0,1),repeat=len(odd)):
            y = anc(x)
            shift = ONE
            for a,step in zip(odd,d):
                if step:
                    i = idx(y,a,parents)
                    B[3*k:3*k+3,i*3:i*3+3] += adjoint(shift)/2**len(odd)
                    shift = mul(shift,V[i])
                    y = mv(y,a,box=coarse)
            p = parents.index(y)
            L[3*k:3*k+3,p*3:p*3+3] += adjoint(shift)/2**len(odd)
    return B,L


def main():
    rng = np.random.default_rng(70124)
    V = expv(.014*rng.normal(size=nc))
    U, count = saddle(V)
    D = grad_site(U[:neu],sites,shape)
    g = grad_site(V,parents,coarse)
    H = hess(U,range(nf+nc))[:nf,:]
    HF, Cross = H[:,:nf], H[:,nf:]
    inv = np.linalg.inv(HF[free][:,free])
    J = np.zeros_like(Cross)
    J[free] = -inv @ Cross[free]
    B,L = corners(V)
    Jnew = J+D@B
    errors = {}

    def check(name,v,bound=2e-9):
        err = np.max(np.abs(v))
        assert err<bound,(name,err)
        errors[name] = float(bound)
    check("fine_symmetry",HF-HF.T)
    check("base_equation",HF@J+Cross)
    check("interpolated_equation",HF@Jnew+Cross)
    check("unchanged_schur",Cross.T@(Jnew-J))
    check("coarse_gauge_intertwining",Jnew@g-D@L)
    assert np.linalg.norm(Jnew-J) > .5
    newtrees = [k for k,x in enumerate(sites) if any(z%2 for z in x)]
    Vint = D[:,np.repeat([i in newtrees for i in range(len(sites))],3)]
    check("interior_gauge_zero",HF@Vint)
    check("mixed_interior_zero",Cross.T@Vint)
    xi = rng.normal(size=nf+nc)
    xi /= np.linalg.norm(xi)
    step = 1e-4
    up = mul(expv(step*xi),U)
    down = mul(expv(-step*xi),U)
    check("central_step",((evaluate(up)-evaluate(down))/(2*step))[:nf]-H@xi,2e-7)
    check("raw_action", (evaluate(up,True)[0]-evaluate(down,True)[0])/(2*step)-evaluate(U)@xi,3e-8)
    # Transform every physical site by the gauge at its ancestor.
    gs = expv(.41*rng.normal(size=(len(parents),3)))
    gg = np.array([gs[parents.index(anc(x))] for x in sites])
    v = np.vstack([mul(mul(gs[k],V[4*k+i]), SGN*gs[parents.index(mv(x,i,box=coarse))])
                   for k,x in enumerate(parents) for i in A])
    u = np.vstack([mul(mul(gg[k],U[4*k+i]), SGN*gg[sites.index(mv(x,i))])
                   for k,x in enumerate(sites) for i in A]+[v])
    def color(z):
        T = np.zeros((len(z)*12,len(z)*12))
        for k,A0 in enumerate(adjoint(z)):
            a = 12*k
            T[a:a+12,a:a+12] = np.kron(np.eye(4),A0)
        return T
    t, r = color(gg), color(gs)
    check("covariant_gradient",evaluate(u)[:nf]-t@evaluate(U)[:nf])
    check("covariant_cross",hess(u,range(nf,nf+nc))[:nf]-t@Cross@r.T)
    check("covariant_corner",grad_site(u[:neu],sites,shape)@corners(v)[0]-t@D@B@r.T)
    check("immobile_tree",u[tree]-ONE)
    h = 2e-5
    vdir = rng.normal(size=nc)
    vdir /= np.linalg.norm(vdir)
    wp, _ = saddle(mul(expv(h*vdir),V))
    wm, _ = saddle(mul(expv(-h*vdir),V))
    finite = mul((wp[:neu]-wm[:neu])/(2*h),SGN*U[:neu])[:,1:].ravel()
    check("stationary_tree_differential", finite-J@vdir, 2e-7)
    check("stationary_vertical_split", finite-Jnew@vdir+D@(B@vdir), 2e-7)
    assert evaluate(U,True)[1]>1e-4
    return dict(tolerances=errors, free_real_dim=int(free.sum()), number_of_paths=int(npin),
                maximum_face_component=round(evaluate(U,True)[1],8),
                displacement_frobenius=round(float(np.linalg.norm(Jnew-J)),8),
                inverse_spectral_norm=round(float(np.linalg.norm(inv,2)),8))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args = p.parse_args()
    output = json.dumps(main(),sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(output)
    assert OUT.read_text() == output
    print(output,end="")

