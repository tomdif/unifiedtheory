"""Finite checks for the Wilson crossing and conditional sweep arguments."""
import json
from collections import Counter
from fractions import Fraction
from itertools import product
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions required")

counts = Counter()
rng = np.random.default_rng(50102)


def close(a, b, atol=2e-11):
    np.testing.assert_allclose(a, b, rtol=3e-10, atol=atol)


def div(p, q):
    assert np.all(p > 0) and np.all(q > 0)
    close(p.sum(), 1.)
    close(q.sum(), 1.)
    return (p*np.log(p/q)).sum()


def info(p):
    return div(p, np.outer(p.sum(axis=1), p.sum(axis=0)))


def crossing(b):
    # Finite alphabet embedded in the real component. Two marked positions.
    x = np.array(list(product((-1., 1.), repeat=4)))
    y = x.copy()
    old = np.exp(rng.normal(size=(2, len(x))))
    new = np.exp(rng.normal(size=len(y)))
    h = np.column_stack([x[:, 2]*x[:, 3], -x[:, 2]])
    K = np.exp(-b*(1-x[:, None, :]*y[None, :, :]))
    R = np.exp(-3*b*(1-x[:, :2]*h))[:, None, :]*np.exp(
        -1.5*b*(1-h[:, None, :]*y[None, :, :2]))
    p = R/K[:, :, :2]
    close(p, np.exp(-b/4*(2*x[:, None, :2]+y[None, :, :2]-3*h[:, None, :])**2))
    joint = old[:, :, None]*new[None, None, :]*K.prod(axis=-1)
    joint /= joint.sum()
    rho = joint.sum(axis=(0, 2))
    w = (old[0]-old[1])/old.sum(axis=0)
    initial = rho@(w**2)
    pred = (joint[0]-joint[1]).sum(axis=0)/joint.sum(axis=(0, 1))
    last = joint.sum(axis=(0, 1))@(pred**2)
    middle = 0.
    kernel = np.zeros((len(x), len(x)))
    recovered = np.zeros_like(joint)
    for mask in product((False, True), repeat=2):
        flags = np.array(mask)
        part = joint*np.where(flags, p, 1-p).prod(axis=-1)[None, :, :]
        recovered += part
        visible = ~np.array([*mask, False, False])
        _, label = np.unique(x[:, visible], axis=0, return_inverse=True)
        for j in range(label.max()+1):
            idx = np.flatnonzero(label.ravel() == j)
            a = part[:, idx, :]
            total = a.sum()
            if total < 1e-22:
                continue
            # Conditional independence of (incoming sign, hidden old values) and y.
            close(a, a.sum(axis=2, keepdims=True)*a.sum(axis=(0, 1))/total)
            marginal = a.sum(axis=(0, 2))
            tilt = old[:, idx].sum(axis=0)*np.exp(
                -3*b*((1-x[idx, :2]*h[idx])*flags).sum(axis=-1))
            close(marginal/total, tilt/tilt.sum())
            middle += (marginal@w[idx])**2/total
            kernel[np.ix_(idx, idx)] += np.outer(marginal, marginal)/total
            counts["mask_conditionals"] += 1
    close(joint, recovered)
    close(kernel.sum(axis=1), rho)
    close(w@kernel@w, middle)
    assert last <= middle+1e-11 <= initial+2e-11
    T = kernel/rho[:, None]
    for k in (1, 2, 3, 7, 32):
        assert (rho*w)@np.linalg.matrix_power(T, k)@w >= initial*(last/initial)**k-1e-10
        counts["mask_powers"] += 1
    counts["crossings"] += 1


def quaternion_tests():
    for b in (.04, .8, 2., 10., 50.):
        for _ in range(64):
            x, y, h = rng.normal(size=(3, 4))
            x, y, h = [v/np.linalg.norm(v) for v in (x, y, h)]
            a = b*(1-x@y)
            c = b*(1-x@h)
            cost = b/4*np.sum((2*x+y-3*h)**2)
            close(cost, 3*c+1.5*b*(1-y@h)-a)
            assert cost <= 6*c+2*a+1e-12
            counts["quaternion_prices"] += 1
            previous = 0.
            for j in range(19):
                d = 2.**(-j)/np.ceil(np.sqrt(1+b))
                lower = np.floor(x/d)*d
                upper = lower+d
                bound = np.maximum(abs(lower-y), abs(upper-y))
                # Ratio of the lower cell weight to the true kernel.
                cumulative = np.exp(a-b/2*(bound@bound))
                assert previous-1e-11 <= cumulative <= 1+1e-11
                assert 1-cumulative <= 2*d*b*np.linalg.norm(x-y)+2*b*d*d+1e-11
                previous = cumulative
                counts["cell_bounds"] += 1


def heat_checks(T):
    for h in (1, 2, 3, 4):
        for m in (3, 4, 6, 9):
            q = np.linalg.matrix_power(T, h)
            k = q@q
            full = np.linalg.matrix_power(q, 2*m)
            a = np.linalg.matrix_power(q, 2*m-2)
            Z = np.trace(full)
            z2 = np.trace(k)
            pi = np.diag(full)/Z
            pi2 = np.diag(k)/z2
            P = q[:, :, None]*q[:, None, :]*a[None, :, :]/Z
            Q = (q[:, :, None]*q[:, None, :])**2/(z2*z2*pi2[:, None, None])
            H = ((k*a)*np.log(k/a)).sum()/Z
            assert H >= -1e-11
            close(info(P.reshape(len(T), -1)), 2*np.log(z2)-np.log(Z)-div(P, Q)-div(pi, pi2)-H)
            counts["triple_subtractions"] += 1


def gaussian_information(table):
    # Input +1/-1. Integrate half the squared conditional-prediction
    # improvement, using sqrt(s) as the integration variable.
    ref = .5*np.log(table[1].sum()/table[0].sum())
    by_group = .5*np.log(table[1]/table[0])
    z, weight = np.polynomial.legendre.leggauss(200)
    nodes, dt = np.polynomial.legendre.leggauss(80)
    t = (5+5*nodes)[:, None]
    dgamma = 10*weight*np.exp(-50*z*z)/np.sqrt(2*np.pi)
    result = 0.
    for j, spin in enumerate((-1., 1.)):
        field = t*(spin*t+10*z[None, :])
        baseline = np.tanh(ref+field)
        for l, bias in enumerate(by_group):
            u = np.tanh(bias+field)-baseline
            result += table[j, l]*((5*dt*t[:, 0])@(u*u)@dgamma)
    close(result, info(table), 2.e-8)
    counts["gaussian_integrals"] += 1


def sweep(Q, m):
    even = np.array(list(product(range(2), repeat=m)))
    odd = even.copy()
    mass = np.ones((len(even), len(odd)))
    for j in range(m):
        mass *= Q[even[:, j, None], odd[None, :, j]]
        mass *= Q[even[:, (j+1) % m, None], odd[None, :, j]]
    Z = mass.sum()
    close(Z, np.trace(np.linalg.matrix_power(Q, 2*m)))
    mass /= Z
    x = 2*even[:, 0]-1
    y = np.broadcast_to(odd[None, :, m//2] if m % 2 else even[:, m//2, None], mass.shape)
    near = np.broadcast_to(2*odd[None, :, -1]+odd[None, :, 0], mass.shape)
    for label in (near, y):
        table = np.array([[mass[(x[:, None] == i) & (label == j)].sum()
                            for j in range(label.max()+1)] for i in (-1, 1)])
        gaussian_information(table)
        assert np.log(Z) <= info(table)+1e-11
    k = (m-1)//2
    for bias in (-1.2, -.25, 0., .61, 1.45):
        post = mass*np.exp(bias*x[:, None])
        post /= post.sum()
        v, w = post.sum(axis=1), post.sum(axis=0)
        center = x@v
        F = (x@post)/w-center
        pred = np.array([((x[:, None]-center)*post*(y == j)).sum()/post[y == j].sum()
                         for j in (0, 1)])
        G = pred[y]
        R = (post.T/w[:, None])@(post/v[:, None])
        close(w@R, w)
        U = R*np.sqrt(w[:, None]/w[None, :])
        close(U.T, U)
        spectrum, vectors = np.linalg.eigh(U)
        assert spectrum.min() >= -1e-11 and spectrum.max() <= 1+1e-11
        target = (post*G**2).sum()
        power = F.copy()
        for j in range(k+1):
            close((post*power[None, :]*G).sum(), target)
            power = R@power
            counts["projection_moments"] += 1
        measure = (vectors.T@(F*np.sqrt(w)))**2
        close(measure[-1], 0.)
        l = k+1
        theta = np.arccos(np.clip(2*spectrum-1, -1., 1.))
        poly = (np.sinc(l*theta/(2*np.pi))/np.sinc(theta/(2*np.pi)))**2
        cap = np.maximum(1, (1-spectrum)*l*l)**(-2.)
        assert target <= measure@(poly*poly)+1e-10 <= measure@cap+2e-10
        # A raw even-cut link undergoes a first conditional redraw,
        # followed by two geometric waiting times in the sweep chain.
        waiting = (l*l-1)/3
        assert (poly <= 1/(1+waiting*(1-spectrum))+1.e-10).all()
        oe = post.T/w[:, None]
        eo = post/v[:, None]
        S = eo@oe
        resolvent = np.linalg.inv((1+waiting)*np.eye(len(x))-waiting*S)
        raw = (v*x)@S@resolvent@resolvent@x-center**2
        spectral = measure@(1+waiting*(1-spectrum))**(-2.)
        close(raw, spectral)
        assert target <= raw+1.e-10
        counts["waiting_times"] += 1
        counts["sweep_bounds"] += 1


def marked_crossing():
    # One label per ordered pair. The step is split asymmetrically entry by entry.
    # The state and label half-turn permutations act without any fixed points.
    for size in (4, 6, 8):
        shift = np.roll(np.arange(size), size//2)
        for _ in range(4):
            A = rng.uniform(.005, .6, (size, size))
            A += 1.8*np.eye(size)
            A = A@A.T
            A += A[shift][:, shift]
            Q = A/np.linalg.eigvalsh(A)[-1]
            row, col = np.indices(Q.shape).reshape(2, -1)
            perm = shift[row]*size+shift[col]
            u = np.eye(size)[:, row]
            v = (np.eye(size)[:, col]*Q[row, col])
            close(u@v.T, Q)
            def c(j):
                return v.T@np.linalg.matrix_power(Q, j-1)@u
            N, m = 12, 6
            full = np.linalg.matrix_power(Q, N)
            Z = np.trace(full)
            chi = np.trace(full[shift])/Z
            mid = c(m)
            p = mid*mid.T/Z
            B = np.sqrt(p)
            close(p.sum(), 1.)
            assert np.linalg.eigvalsh(B)[-1] <= 1/np.sqrt(Z)+1.e-10
            assert np.sum(np.sqrt(p*p[:, perm])) <= chi+1.e-10
            for j in (2, 4, 6):
                assert np.trace(np.linalg.matrix_power(B, j)) <= (
                    np.trace(np.linalg.matrix_power(Q, m*j))/Z**(j//2)+1.e-10)
            counts["record_tables"] += 1
            for t in (2, 4, 5):
                T = c(t)
                avg = (T+T[:, perm])/2
                prob = T*c(N-t).T/Z
                close(prob.sum(), 1.)
                pbar = (prob+prob[:, perm])/2
                F = np.linalg.matrix_power(Q, t+1)
                for limit in (.01, .07, .25, .68):
                    clipped = np.minimum(T, np.exp(limit)*avg)
                    R = u@clipped@v.T
                    assert (R <= F+1.e-12).all()
                    assert (R <= np.exp(limit)*(F+F[:, shift])/2+1.e-12).all()
                    D = F-R
                    d = m-t-1
                    loss = np.sum(prob*(1-clipped/T))
                    close(loss, np.trace(D@np.linalg.matrix_power(Q, N-t-1))/Z)
                    assert np.linalg.norm(D@np.linalg.matrix_power(Q, d))**2 <= Z*loss+1.e-10
                    assert np.sum(pbar*T/avg) <= 1+1.e-10
                    assert loss <= prob[prob>pbar*np.exp(limit/2)].sum()+np.exp(-limit/2)+1.e-10
                    counts["displacement_clips"] += 1


def threshold():
    x = Fraction(14315, 100000)
    lower = x-x**2/2+x**3/3-x**4/4
    assert 6144*Fraction(217, 10**7) < lower
    assert 12*Fraction(1114, 100000) < lower
    counts["exact_threshold"] += 1

    p = [Fraction(1), Fraction(-1, 6), Fraction(1, 120),
         Fraction(-1, 5040), Fraction(1, 362880)]
    upper = Fraction(5, 2)
    assert 0 < sum(v*upper**(2*i) for i, v in enumerate(p)) < Fraction(1, 4)
    power = [Fraction(1)]
    for _ in range(4):
        nxt = [Fraction(0)]*(len(power)+4)
        for i, a in enumerate(power):
            for j, b in enumerate(p):
                nxt[i+j] += a*b
        power = nxt
    integral = sum(a*(upper**(2*i+3)-1)/(2*i+3) for i, a in enumerate(power))
    coef = 1+Fraction(63, 256)+Fraction(3, 4)+3*integral
    assert coef < Fraction(333, 100)
    assert 1536*Fraction(333, 100)*Fraction(261, 10**7) < lower
    counts["exact_threshold"] += 1


if __name__ == "__main__":
    threshold()
    quaternion_tests()
    marked_crossing()
    for b in (.07, .25, .57, 1.2, 2., 3.):
        for _ in range(4):
            crossing(b)
    for size in (2, 3, 5, 8):
        for _ in range(3):
            a = rng.uniform(.1, 1., size=(size, size))
            T = a@a.T + np.eye(size)
            T /= np.linalg.eigvalsh(T)[-1]
            heat_checks(T)
            if size == 2:
                for m in range(3, 7):
                    sweep(T, m)
    print(json.dumps(dict(checks=dict(counts),
                          scope="Finite models and quadrature only. No uniform slow-mode estimate."),
                     sort_keys=True, indent=2))
