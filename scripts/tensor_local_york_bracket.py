"""Many-clock Poisson bracket and locally varying York-time evolution in three spatial dimensions."""
import numpy as np
import torch

from tensor_york_volume_flow import VolumeFlow, symbols


def bracket(flow, state, time, f, g):
    xf, gf, nf, df = flow.observe(time,state,rate=f,variations=True)
    xg, _, ng, dg = flow.observe(time,state,rate=g,variations=True)
    canonical = np.sum(xf[0]*xg[1]-xf[1]*xg[0],axis=(-2,-1)).mean()
    clocks = np.mean(g*df-f*dg)
    metric = gf[...,1:,1:]
    covector = nf[...,None]*flow.gradient(ng)-ng[...,None]*flow.gradient(nf)
    xi = np.einsum("...ij,...j->...i",np.linalg.inv(metric),covector)
    q,p = state
    ch = symbols(np.linalg.inv(q),flow.gradient(q),np.einsum)
    div = np.einsum("...ijj->...i",flow.gradient(p))+np.einsum("...ijk,...jk->...i",ch,p)
    canonical_target = -2*np.einsum("...i,...ij,...j->...",xi,q,div).mean()
    vol = np.sqrt(np.linalg.det(metric))
    profile = np.broadcast_to(time,vol.shape)
    clocks_target = -(4/3)*np.mean(vol*np.sum(xi*flow.gradient(profile),axis=-1))
    return np.array([canonical,clocks]),np.array([canonical_target,clocks_target])


def exact_brackets():
    flow = VolumeFlow(11)
    x = np.broadcast_to((np.arange(flow.n)*2*np.pi/flow.n)[:,None,None],flow.k2.shape)
    n, a = 2, .58
    q,_ = flow.seed()
    p = np.zeros_like(q)
    p[...,0,0],p[...,1,1] = a*np.cos(n*x),-a*np.cos(n*x)
    p[...,0,1] = p[...,1,0] = a*np.sin(n*x)
    mu2 = 3*a*a
    rates, currents = bracket(flow,np.stack([q,p]),-np.sqrt(mu2),np.ones_like(x),np.cos(n*x))
    exact = [-a*n*n/(mu2*(mu2+n*n)),0.]
    np.testing.assert_allclose(rates,exact,atol=1e-10)
    np.testing.assert_allclose(currents,exact,atol=1e-10)
    print("Uniform time, nonzero spatial momentum charge, bracket terms",rates)

    # Induced flat-slice data with a varying rank-one extrinsic curvature.
    eps = .22
    k = 1.1+eps*np.sin(n*x)
    p = k[...,None,None]*np.diag([2/3,-1/3,-1/3])
    f,g = k*k,(n*n+k*k)*np.sin(n*x)
    rates, currents = bracket(flow,np.stack([q,p]),-k,f,g)
    exact = (2*eps*n**2/3)*np.array([-1.,1.])
    np.testing.assert_allclose(rates,exact,atol=1e-10)
    np.testing.assert_allclose(currents,exact,atol=1e-10)
    print("Nonuniform time, flat vacuum data, bracket terms",rates)


def curved_bracket(n):
    flow = VolumeFlow(n)
    x,y,z = np.meshgrid(*[np.arange(n)*2*np.pi/n]*3,indexing="ij")
    seed, _, _ = flow.curved_rest()
    q,p = seed
    p0 = flow.seed()[1]+(.11*np.cos(x))[...,None,None]*np.diag([1.,-1.,0.])
    p[:] = p0-(np.einsum("...ij,...ji->...",q,p0)/3)[...,None,None]*np.linalg.inv(q)
    time = -1.25+.23*np.cos(x)+.14*np.sin(y)
    rates, targets = bracket(flow,seed,time,1+.2*np.cos(y),np.cos(x)+.15*np.sin(x+y))
    error = max(abs(rates-targets))
    print(f"Curved {n}³ bracket {rates}, spatial and clock currents {targets}, error {error:.3g}")
    return error


def nonuniform_flow(n,steps):
    flow = VolumeFlow(n)
    x,y,z = np.meshgrid(*[np.arange(n)*2*np.pi/n]*3,indexing="ij")
    f = 1+.31*np.cos(x)+.17*np.sin(y)-.12*np.cos(x+z)
    state = np.stack(flow.seed())
    dt = .10/steps
    history = []
    for i in range(steps+3):
        profile = -1.25+i*dt*f
        slope, geom = flow.observe(profile,state,rate=f)
        if i>=steps-2:
            history.append(geom)
        if i==steps:
            q,p = state
            gamma = symbols(np.linalg.inv(q),flow.gradient(q),np.einsum)
            div = np.einsum("...ijj->...i",flow.gradient(p))+np.einsum("...ijk,...jk->...i",gamma,p)
            source = (4/3)*np.sqrt(np.linalg.det(geom[...,1:,1:]))[...,None]*flow.gradient(profile)
            imbalance = 2*np.einsum("...ij,...j->...i",q,div)+source
            charge_error = np.max(abs(imbalance))
            source_size = np.max(abs(source))
        if i==steps+2:
            break
        slope_mid,_ = flow.observe(profile+dt*f/2,state+dt*slope/2,rate=f)
        state += dt*slope_mid
    ric = np.max(abs(flow.spacetime_ricci(history,dt)))
    # Independent measured mean curvature from neighboring emitted spacetime metrics.
    g0 = history[2][...,1:,1:]
    lapse = np.sqrt(-history[2][...,0,0])
    dk = -(history[3][...,1:,1:]-history[1][...,1:,1:])/(4*dt*lapse[...,None,None])
    clock_error = np.max(abs(np.einsum("...ij,...ji->...",np.linalg.inv(g0),dk)-(-1.25+.10*f)))
    print(f"{n}³ local clocks, direct Ricci {ric:.7f}, actual clock error {clock_error:.7f}, "
          f"momentum imbalance {charge_error:.7f}, generated source {source_size:.7f}",flush=True)
    return ric,clock_error,charge_error,source_size


if __name__=="__main__":
    torch.set_num_threads(1)
    exact_brackets()
    coarse, fine = (curved_bracket(n) for n in (9,15))
    assert fine < coarse and fine < 1e-5
    results = np.array([nonuniform_flow(n,steps) for n,steps in ((9,10),(13,16),(17,24))])
    assert np.all(results[-1,:3]<results[0,:3]/3)
    assert results[-1,0]<.001 and results[-1,3]>.01
