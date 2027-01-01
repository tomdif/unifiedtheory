"""Four spacetime curvature gradients of the observed York-volume Hamiltonian motion."""

import numpy as np
import torch

from tensor_york_volume_flow import VolumeFlow, curvature, symbols


EPS = np.zeros((3, 3, 3))
for ordering in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
    i, j, k = ordering
    EPS[i, j, k], EPS[i, k, j] = 1, -1


def sample_metrics(flow, step, time=-1.25):
    """RK4 in both directions from identical data at a shared physical time."""
    initial = np.stack(flow.seed())
    metrics = {0: flow.observe(time, initial, flow=False)}
    for sign in (-1, 1):
        h = sign*step
        state, t = initial.copy(), time
        for j in (1, 2):
            def slope(ti, state_i):
                return flow.observe(ti, state_i)[0]
            k1 = slope(t, state)
            k2 = slope(t+h/2, state+h*k1/2)
            k3 = slope(t+h/2, state+h*k2/2)
            k4 = slope(t+h, state+h*k3)
            state += h*(k1+2*k2+2*k3+k4)/6
            t += h
            metrics[sign*j] = flow.observe(t, state, flow=False)
    return metrics


def invariant_values(flow, metrics, index, step):
    g = metrics[index]
    minus, plus = metrics[index-1], metrics[index+1]
    h = g[...,1:,1:]
    hi = np.linalg.inv(h)
    n = np.sqrt(-g[...,0,0])
    ndot = (np.sqrt(-plus[...,0,0])-np.sqrt(-minus[...,0,0]))/(2*step)
    hdot = (plus[...,1:,1:]-minus[...,1:,1:])/(2*step)
    hddot = (plus[...,1:,1:]+minus[...,1:,1:]-2*h)/step**2
    nmat = n[...,None,None]
    k = -hdot/(2*nmat)
    ch = symbols(hi, flow.gradient(h), np.einsum)
    ric3 = curvature(ch, flow.gradient(ch), np.einsum)
    grad_n = flow.gradient(n)
    hess_n = flow.gradient(grad_n)-np.einsum('...aij,...a->...ij', ch, grad_n)
    kk = k @ hi @ k
    spatial_riemann_trace = ric3 + np.trace(hi @ k, axis1=-2, axis2=-1)[...,None,None]*k - kk
    radial = -hddot/(2*nmat**2) + hdot*ndot[...,None,None]/(2*nmat**3) + hess_n/nmat + kk
    electric = (spatial_riemann_trace+radial)/2
    electric -= np.trace(hi@electric, axis1=-2, axis2=-1)[...,None,None] * h/3
    # Covariant index order on dk is (l,j,k). The connection on l drops out of the curl.
    dk = flow.gradient(k)-np.einsum('...akj,...la->...ljk',ch,k)
    curl = h @ np.einsum('akl,...ljk->...aj',EPS,dk) / np.sqrt(np.linalg.det(h))[...,None,None]
    magnetic = (curl+curl.swapaxes(-2,-1))/2
    q = hi @ (electric + 1j*magnetic)
    tr2 = np.trace(q@q, axis1=-2, axis2=-1)
    tr3 = np.trace(q@q@q, axis1=-2, axis2=-1)
    return np.stack([tr2.real,tr2.imag,tr3.real,tr3.imag], axis=-1)


def gradients(n, step, crosscheck_point=None):
    flow = VolumeFlow(n)
    metrics = sample_metrics(flow,step)
    values = [invariant_values(flow,metrics,j,step) for j in (-1,0,1)]
    time_derivative = (values[2]-values[0])/(2*step)
    coord_grad = np.concatenate([time_derivative[...,None],flow.gradient(values[1])],axis=-1)
    if crosscheck_point is not None:
        split = interpolated(values[1],crosscheck_point)
        direct = coordinate_weyl(flow,metrics,step,crosscheck_point)
        discrepancy = np.linalg.norm(split-direct)/np.linalg.norm(direct)
        print('relative difference against full coordinate Weyl tensor',discrepancy)
        assert discrepancy < .001
        columns = [(coordinate_weyl(flow,metrics,step,crosscheck_point,1)
                    -coordinate_weyl(flow,metrics,step,crosscheck_point,-1))/(2*step)]
        offset = .003
        for axis in np.eye(3):
            columns.append((coordinate_weyl(flow,metrics,step,crosscheck_point+offset*axis)
                            -coordinate_weyl(flow,metrics,step,crosscheck_point-offset*axis))/(2*offset))
        direct_frame = frame_gradients(np.column_stack(columns),interpolated(metrics[0],crosscheck_point))
        split_frame = frame_gradients(interpolated(coord_grad,crosscheck_point),interpolated(metrics[0],crosscheck_point))
        relative_rank_det = np.linalg.det(direct_frame)/np.linalg.det(split_frame)-1
        direct_spectrum = normalized_spectrum(direct_frame)
        print('full coordinate derivative unit-row sigma_min',direct_spectrum[-1],
              'fractional determinant difference',relative_rank_det)
        assert direct_spectrum[-1] > .60 and abs(relative_rank_det) < .01
    return coord_grad, metrics[0]


def interpolated(field, point):
    n = field.shape[0]
    freq = np.fft.fftfreq(n)*n
    phases = [np.exp(1j*freq*x) for x in point]
    coefficients = np.fft.fftn(field,axes=(0,1,2))/n**3
    return np.einsum('i,j,k,ijk...->...',*phases,coefficients).real


def coordinate_weyl(flow, metrics, step, point, index=0):
    """An independent four-dimensional Christoffel/Riemann/Weyl contraction at one event."""
    g0 = metrics[index]
    if index == 0:
        first = (metrics[-2]-8*metrics[-1]+8*metrics[1]-metrics[2])/(12*step)
        second = (-metrics[-2]+16*metrics[-1]-30*g0+16*metrics[1]-metrics[2])/(12*step**2)
    else:
        first = (metrics[index+1]-metrics[index-1])/(2*step)
        second = (metrics[index+1]-2*g0+metrics[index-1])/step**2
    g = interpolated(g0,point)
    gi = np.linalg.inv(g)
    dg = np.empty((4,4,4))
    ddg = np.empty((4,4,4,4))
    dg[:,:,0] = interpolated(first,point)
    dg[:,:,1:] = interpolated(flow.gradient(g0),point)
    ddg[:,:,0,0] = interpolated(second,point)
    ddg[:,:,0,1:] = ddg[:,:,1:,0] = interpolated(flow.gradient(first),point)
    ddg[:,:,1:,1:] = interpolated(flow.gradient(flow.gradient(g0)),point)
    ch = np.empty((4,4,4))
    dch = np.empty((4,4,4,4))
    for b in range(4):
        for c in range(4):
            ch[:,b,c] = gi @ (dg[:,c,b]+dg[:,b,c]-dg[b,c,:])/2
            for d in range(4):
                dch[:,b,c,d] = (gi @ (ddg[:,c,b,d]+ddg[:,b,c,d]-ddg[b,c,:,d])/2
                                 - gi @ dg[:,:,d] @ ch[:,b,c])
    riem = (np.einsum('anjm->ajmn',dch)-np.einsum('amjn->ajmn',dch)
            +np.einsum('aml,lnj->ajmn',ch,ch)-np.einsum('anl,lmj->ajmn',ch,ch))
    ric = np.einsum('ajam->jm',riem)
    scalar = np.sum(gi*ric)
    weyl = (np.einsum('ia,ajmn->ijmn',g,riem)
            -(np.einsum('im,nj->ijmn',g,ric)-np.einsum('in,mj->ijmn',g,ric)
              -np.einsum('jm,ni->ijmn',g,ric)+np.einsum('jn,mi->ijmn',g,ric))/2
            +scalar*(np.einsum('im,nj->ijmn',g,g)-np.einsum('in,mj->ijmn',g,g))/6)
    n, h = np.sqrt(-g[0,0]), g[1:,1:]
    electric = weyl[1:,0,1:,0]/n**2
    magnetic = h @ np.einsum('akl,jkl->aj',EPS,weyl[0,1:,1:,1:])/(2*n*np.sqrt(np.linalg.det(h)))
    q = np.linalg.solve(h,electric+1j*magnetic)
    i, j = np.trace(q@q), np.trace(q@q@q)
    return np.array([i.real,i.imag,j.real,j.imag])


def frame_gradients(coord, metric):
    ortho_time = coord[...,:1]/np.sqrt(-metric[...,0,0])[...,None,None]
    coframe = np.linalg.cholesky(metric[...,1:,1:])
    ortho_space = np.linalg.solve(coframe,coord[...,1:].swapaxes(-2,-1)).swapaxes(-2,-1)
    return np.concatenate([ortho_time,ortho_space],axis=-1)


def normalized_spectrum(grads):
    return np.linalg.svd(grads/np.linalg.norm(grads,axis=-1,keepdims=True),compute_uv=False)


def main():
    torch.set_num_threads(1)
    # This fixed witness is also used on meshes that contain none of its coordinates.
    point = 2*np.pi*np.array([8., 0., 8.])/9
    checks = []
    for n, step in ((7,.008),(11,.008),(15,.008),(15,.004),(19,.004)):
        grad, metric = gradients(n,step, point if (n,step)==(15,.004) else None)
        frame = frame_gradients(interpolated(grad,point),interpolated(metric,point))
        singular = normalized_spectrum(frame)
        determinant = np.linalg.det(frame)
        checks.append((frame,singular,determinant))
        print(f'{n}^3 dt={step:.4f} unit-row singular values {singular}; tetrad det {determinant:.10g}',flush=True)
    fine, previous = checks[-1], checks[-2]
    print('physical point',point,'finest frame covectors\n',fine[0])
    assert fine[1][-1] > .6
    assert abs(fine[2]/previous[2]-1) < .005
    assert np.linalg.norm(fine[0]-previous[0])/np.linalg.norm(fine[0]) < .002


if __name__ == '__main__':
    main()
