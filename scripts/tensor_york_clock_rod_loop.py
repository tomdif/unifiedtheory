"""Compare a local-clock evolution loop with the independently calibrated spatial rods."""
import numpy as np
import torch
from scipy.sparse.linalg import LinearOperator, cg

from tensor_york_volume_flow import VolumeFlow


def solve_rods(flow, metric):
    """Three material harmonic rods of unit winding, with mean displacement fixed."""
    v = np.sqrt(np.linalg.det(metric))
    energy = v[...,None,None]*np.linalg.inv(metric)
    shape = v.shape
    def action(vec):
        u = vec.reshape(shape)
        return (-flow.divergence(np.einsum("...ij,...j->...i",energy,flow.gradient(u)))+u.mean()).ravel()
    k2 = flow.k2.copy()
    k2[0,0,0] = 1.
    def pre(vec):
        return np.fft.ifftn(np.fft.fftn(vec.reshape(shape))/k2).real.ravel()
    dimension = (v.size,v.size)
    rods = []
    for a in range(3):
        u, info = cg(LinearOperator(dimension,matvec=action),flow.divergence(energy[...,a]).ravel(),
                     M=LinearOperator(dimension,matvec=pre),rtol=1e-12,atol=1e-12)
        assert info==0
        rods.append(u.reshape(shape))
    return np.stack(rods,axis=-1)


def tick(flow,state,time,rate,step):
    def rhs(d,offset):
        return flow.observe(time+d*rate,state+offset,rate=rate)[0]
    k1=rhs(0,0)
    k2=rhs(step/2,step*k1/2)
    k3=rhs(step/2,step*k2/2)
    k4=rhs(step,step*k3)
    return state+step*(k1+2*k2+2*k3+k4)/6,time+step*rate


def check(n, sizes, vary=False):
    flow = VolumeFlow(n)
    state = np.stack(flow.seed())
    x,y,z = np.meshgrid(*[np.arange(n)*2*np.pi/n]*3,indexing="ij")
    time = -1.25+0*x
    if vary:
        preload = 1+.45*np.sin(x+y)+.24*np.sin(z)
        for _ in range(5):
            state,time = tick(flow,state,time,preload,.012)
    f = .9+.46*np.cos(x)+.19*np.sin(y+z)
    h = 1+.42*np.sin(y)-.16*np.cos(x+z)
    _,g4,nf,_ = flow.observe(time,state,rate=f,variations=True)
    _,_,nh,_ = flow.observe(time,state,rate=h,variations=True)
    g = g4[...,1:,1:]
    xi = np.einsum("...ij,...j->...i",np.linalg.inv(g),
                   nf[...,None]*flow.gradient(nh)-nh[...,None]*flow.gradient(nf))
    dx = np.einsum("...ik,...kj->...ij",g,flow.gradient(xi))
    shift = -np.einsum("...k,...ijk->...ij",xi,flow.gradient(g))-dx-dx.swapaxes(-1,-2)
    target = shift.copy()
    if vary:
        restore = np.einsum("...k,...k->...",xi,flow.gradient(time))
        _,_,nr,_ = flow.observe(time,state,rate=restore,variations=True)
        q,p = state
        phi4 = (np.linalg.det(g)/np.linalg.det(q))**(1/3)
        pt = p-(np.einsum("...ij,...ji->...",q,p)/3)[...,None,None]*np.linalg.inv(q)
        extrinsic = (time[...,None,None]*g/3
                     -(q@pt@q)/(np.sqrt(phi4*np.linalg.det(q)))[...,None,None])
        target -= 2*nr[...,None,None]*extrinsic
    else:
        rods = solve_rods(flow,g)
        rod_target = -np.einsum("...ak,...k->...a",flow.gradient(rods)+np.eye(3),xi)
        rod_target -= rod_target.mean(axis=(0,1,2))
    for size in sizes:
        metrics, reports = [], []
        for step in (size,-size):
            st, tm = state.copy(),time.copy()
            for rate in (f,h,-f,-h):
                st,tm = tick(flow,st,tm,rate,step)
            assert np.max(abs(tm-time))<1e-13
            met = flow.observe(time,st,flow=False)[...,1:,1:]
            metrics.append(met)
            if not vary:
                reports.append(solve_rods(flow,met))
        measured = (np.mean(metrics,axis=0)-g)/size**2
        err = np.max(abs(measured-target))
        if vary:
            rival = np.max(abs(measured-shift))
            print(f"{n}³ varying clock, step {size:.3f}, metric error {err:.7f}, "
                  f"omitting normal compensation {rival:.7f}",flush=True)
        else:
            observed = (np.mean(reports,axis=0)-rods)/size**2
            rod_error = np.max(abs(observed-rod_target))
            print(f"{n}³ uniform starting slice, step {size:.3f}, metric error {err:.7f}, "
                  f"rod error {rod_error:.7f} / displacement {np.max(abs(rod_target)):.6f}",flush=True)
    if vary:
        return err,rival
    return err,rod_error


if __name__=="__main__":
    torch.set_num_threads(1)
    coarse = check(9,(.06,.03))
    fine = check(15,(.03,.015))
    assert max(fine)<.0015 and max(fine)<max(coarse)/2
    err, wrong = check(15,(.03,.015),vary=True)
    assert err<.0015 and err<wrong/4
