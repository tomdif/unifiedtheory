"""Second-order overlap of two independent harmonic clock profiles."""

from math import factorial

import numpy as np
from scipy.special import roots_legendre


def monomial_derivative(x, y, i, j, dx, dy):
    if i < dx or j < dy:
        return np.zeros_like(x+y)
    coeff = (factorial(i)//factorial(i-dx)) * (factorial(j)//factorial(j-dy))
    return coeff*x**(i-dx)*y**(j-dy)


def profiles(x, y):
    # Real and imaginary parts are written as real polynomials. This permits
    # complex-step differentiation of the final metric without conjugations.
    return x*x-y*y+.3*x, 2*x*y+.2*x-.4*y


def solve_plate():
    # Unit bending rigidity and unit layer offset. These modes exhaust the
    # quartic displacement up to the three free affine reference readings.
    nodes, weights = roots_legendre(8)
    x, y = np.meshgrid(nodes, nodes, indexing="ij")
    w = np.sqrt(np.outer(weights, weights)).ravel()
    x, y = x.ravel(), y.ravel()
    h_grad = np.stack([2*x+.3, -2*y], axis=1)
    k_grad = np.stack([2*y+.2, 2*x-.4], axis=1)
    stresses = []
    for grad in ((h_grad+k_grad)/2, (h_grad-k_grad)/2):
        stresses.append(grad[:, :, None]*grad[:, None, :]
                        - np.eye(2)[None, :, :]*np.sum(grad**2, axis=1)[:, None, None]/2)
    target = stresses[0]-stresses[1]
    powers = [(i,j) for i in range(5) for j in range(5-i) if i+j >= 2]
    design = np.column_stack([
        np.concatenate([weight*w*monomial_derivative(x, y, i, j, dx, dy)
                        for dx, dy, weight in ((2,0,1), (1,1,np.sqrt(2)), (0,2,1))])
        for i,j in powers])
    loads = np.concatenate([w*target[:, 0, 0], np.sqrt(2)*w*target[:, 0, 1], w*target[:, 1, 1]])
    coeffs, _, rank, _ = np.linalg.lstsq(design, loads, rcond=None)
    assert rank == len(powers)
    error = np.max(np.abs(design@coeffs-loads))
    assert error < 3e-13
    print(f"Bending equilibrium: {rank} nonaffine modes, weighted residual {error:.3g}")
    def displacement(x, y):
        return sum(c*x**i*y**j for c,(i,j) in zip(coeffs, powers))
    return displacement


def overlap_metric(pos, epsilon, displacement, repair):
    x, y = pos[2:]
    h, k = (epsilon*f for f in profiles(x, y))
    # Orbit block in u,v. At quadratic order a product of opposite
    # polarizations requires the area correction as well as the local terms.
    eta = np.array([[0., -1.], [-1., 0.]])
    p = eta @ np.diag([h, k])
    eye = np.eye(2)
    if repair:
        area_log = -.5*epsilon**2*displacement(x, y)
        block = np.exp(area_log)*eta @ (eye+p+p@p/2+p@p@p/6+p@p@p@p/24)
        screen = np.exp(-h*k/4)
    else:
        block = eta + np.diag([h, k])
        screen = 1.
    metric = np.zeros((4,4), dtype=np.result_type(pos, block))
    metric[:2,:2] = block
    metric[2:,2:] = screen*eye
    return metric


def ricci_at(metric, position):
    axes = np.eye(4)
    def gamma(x):
        dg = np.array([metric(x+1e-25j*axis).imag/1e-25 for axis in axes])
        return np.einsum("il,jlk->ijk", np.linalg.inv(metric(x)),
                         dg+dg.transpose(2,1,0)-dg.transpose(1,0,2))/2
    step = 3e-5
    con = gamma(position)
    dc = np.asarray([(gamma(position+step*d)-gamma(position-step*d))/(2*step) for d in axes])
    return (np.einsum("iijk->jk", dc)-np.einsum("kiji->jk", dc)
            + np.einsum("iil,ljk->jk", con, con)-np.einsum("ikl,lij->jk", con, con))


def main():
    displacement = solve_plate()
    point = np.array([0., 0., .37, -.21])
    for repaired in (False, True):
        values = []
        for eps in (.08, .04, .02):
            metric = lambda pos: overlap_metric(pos, eps, displacement, repaired)
            values.append(np.linalg.norm(ricci_at(metric, point)))
        order = np.log2(values[-2]/values[-1])
        np.testing.assert_allclose(order, 3 if repaired else 2, atol=.07)
        print(f"Area correction {repaired}: Ricci norms {np.array(values)}, order {order:.5f}")


if __name__ == "__main__":
    main()
