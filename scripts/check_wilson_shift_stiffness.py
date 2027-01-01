"""Small independent checks for the conditional estimates, no physical data."""
import itertools
import json
import math
import numpy as np
from scipy.special import ive
from scipy.integrate import quad

if not __debug__:
    raise RuntimeError("Checks require assertions")

rng = np.random.default_rng(723518)
tol = 2e-10


def overlap(beta):
    # e^(2 beta) / sqrt(beta) times the exact overlap for opposite poles.
    t = 2*beta
    a = quad(lambda v: math.exp(-v)*math.sqrt(max(0., 1-(v/t)**2)), 0, min(t,50),
             epsabs=1e-12)[0]
    return 2*a/(math.sqrt(beta)*math.pi*ive(1,t))


def check_caps():
    checks = 0
    for _ in range(200):
        v = rng.normal(size=4)
        w = v + rng.normal(size=4)
        a, b = np.linalg.norm(v), np.linalg.norm(w)
        def j(t):
            return a*t + b*(1-t) - np.linalg.norm(t*v+(1-t)*w)
        def derivative(t):
            h = t*v+(1-t)*w
            return a-b-h@(v-w)/np.linalg.norm(h)
        left, right = 0., 1.
        for _ in range(65):
            t = (left+right)/2
            if derivative(t)>0:
                left = t
            else:
                right = t
        x = t*v+(1-t)*w
        x = x/np.linalg.norm(x)
        assert abs(max(a-v@x, b-w@x)-j(t)) <= tol
        assert j(t) <= np.linalg.norm(v-w)/2 + tol
        checks += 1
    return checks


def check_forward():
    tests = 0
    for B in (0.5, 3., 9., 15.):
        for a,b in itertools.product(np.linspace(0,B,31), repeat=2):
            def endpoints(c):
                u = np.exp(np.array([-c,B-c]))
                prob = (1-u[0])/(u[1]-u[0])
                return u,np.array([1-prob,prob])
            u,p = endpoints(a)
            w,q = endpoints(b)
            alpha = p @ np.minimum(np.outer(u,w),1.) @ q
            assert alpha >= 0.5*math.exp(-2*B/3) - tol
            tests += 1
    return tests


def project(state, probs, indices):
    z = state[:,indices]
    eq = (z[:,None,:] == z[None,:,:]).all(axis=-1)
    return eq * np.sqrt(np.outer(probs,probs)) / (eq @ probs)[:,None]


def chain(k,beta):
    # Binary line with arbitrary exterior fields. No sphere gap is assumed.
    state = np.array(list(itertools.product([-1,1],repeat=k)))
    idx = list(range(k))
    fields = rng.uniform(-2,2,k)
    coupling = rng.uniform(-1,1,k-1)
    p = np.exp(beta*(state@fields + (state[:,1:]*state[:,:-1])@coupling))
    p /= p.sum()
    ident = np.eye(p.size)
    kernel = np.outer(np.sqrt(p),np.sqrt(p))
    generator = np.zeros_like(kernel)
    for i in idx:
        p_rest = project(state,p,idx[:i]+idx[i+1:])
        generator += ident-p_rest
        p_i = project(state,p,[i])
        epsilon = np.exp(-8*beta/3)/2
        assert np.linalg.eigvalsh(p_i@p_rest@p_i-kernel)[-1] <= 1-epsilon+tol
        if i:
            q = project(state,p,idx[:i]) @ np.sqrt(p)
            assert np.max(abs(q-np.sqrt(p))) < tol
            a = (state[:,None,:i] == state[None,:,:i]).all(axis=-1) @ p
            b = (state[:,None,i:] == state[None,:,i:]).all(axis=-1) @ p
            assert (a*b/p).max() <= math.exp(4*beta) + tol
    gap = np.linalg.eigvalsh(generator)[1]
    assert gap >= math.exp(-4*beta)/(2*k)-tol
    if beta<=.025:
        p0,p1 = [project(state,p,idx[s::2]) for s in range(2)]
        bound = 2*np.expm1(.1)
        assert np.linalg.eigvalsh(p0+p1-2*kernel)[-1] <= 1+bound+tol
        assert np.linalg.eigvalsh(p0@p1@p0-kernel)[-1] <= bound**2+tol
    return k


def main():
    cap = {str(b):round(overlap(b),10) for b in (.5,2,10,100,1000,10000)}
    assert abs(cap["10000"]-4/math.sqrt(math.pi)) < 1e-4
    result = {"scaled_opposite_pole_overlaps":cap,
              "minimax_checks":check_caps(), "binary_side_checks":check_forward()}
    lengths = [chain(k,b) for k in range(2,8) for b in (.01,.025,.2,.6,1.2)]
    result.update(chain_checks=len(lengths), single_site_checks=sum(lengths))
    log_tests=0
    for n,m in itertools.product((4,5,7,23),(2,4,17)):
        drops=rng.exponential(size=(n-1)*m)
        accumulated = sum(drops[j:(j//m+2)*m].sum() for j in range((n-2)*m))
        assert accumulated <= 2*m*drops.sum()+tol
        log_tests += 1
    result["log_telescope_checks"]=log_tests
    result["scope"]="Finite checks of conditional estimates only."
    print(json.dumps(result,indent=2))


if __name__ == "__main__":
    main()
