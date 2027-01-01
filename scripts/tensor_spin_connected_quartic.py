"""Fourth ground-energy derivative of the connected two-block, six-flavor parent."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import factorial, prod, sqrt

import numpy as np
from scipy.sparse import coo_matrix, eye
from scipy.sparse.linalg import LinearOperator, cg, eigsh


@lru_cache(None)
def orbit_size(state):
    # Simultaneous permutations of the five spectator flavors preserve H,Q0.
    return factorial(5)//prod(factorial(m) for m in Counter(state[1:]).values())


def matrices(R, g, cap):
    """Exact native matrix on the reducing vacuum-source orbit if cap=2R."""
    states = [((0, 0),)*6]
    index = {states[0]: 0}
    rows = [[], [], []]   # H(0), -Q_left, -Q_right
    def add(which, dest, weight):
        dest = (dest[0], *sorted(dest[1:]))
        if dest not in index:
            index[dest] = len(states)
            states.append(dest)
        rows[which].append((index[dest], col, weight*sqrt(orbit_size(state)/orbit_size(dest))))

    for col, state in enumerate(states):
        n = tuple(map(sum, zip(*state)))
        # U=r+g=1+g cancels the two-creation onsite wave terms.
        diagonal = sum((1+g)*(2*k*(1-k/R)+6-5*k/R)/2+3.5*k*k/R for k in n)
        add(0, state, diagonal)
        for fl, pair in enumerate(state):
            transitions = []
            for site, k in enumerate(pair):
                terms = []
                if k:
                    terms.append((-1, sqrt(k*(1-(n[site]-1)/R)/2)))
                if n[site] < R:
                    terms.append((1, sqrt((k+1)*(1-n[site]/R)/2)))
                transitions.append(terms)
                if fl == 0:
                    for step, q in terms:
                        if sum(n)+step <= cap:
                            dest = list(state)
                            dest[fl] = tuple(v+step*int(i==site) for i,v in enumerate(pair))
                            add(1+site, dest, -q)
            for da, qa in transitions[0]:
                for db, qb in transitions[1]:
                    if sum(n)+da+db <= cap:
                        dest = list(state)
                        dest[fl] = (pair[0]+da, pair[1]+db)
                        add(0, dest, -g*qa*qb)
    mats = []
    for entries in rows:
        i,j,value = zip(*entries)
        mat = coo_matrix((value,(i,j)),shape=(len(states),len(states))).tocsr()
        assert abs(mat-mat.T).max() < 1e-13
        mats.append(mat)
    return mats


def quartics(matrix, finite_source=False):
    h, va, vb = matrix
    seed = np.zeros(h.shape[0])
    seed[0] = 1
    energy, vec = eigsh(h, k=1, which="SA", v0=seed, tol=1e-14)
    e0, ground = energy[0], vec[:,0]
    shifted = h-e0*eye(h.shape[0], format="csr")
    positive = LinearOperator(h.shape, matvec=lambda v:shifted @ v+ground*(ground@v))
    def reduced_solve(v):
        sol, info = cg(positive, v-ground*(ground@v), rtol=2e-13, atol=1e-15)
        assert info == 0
        return sol
    result = []
    for perturbation in [va+vb, va-vb]:
        # Coefficient of t^4 for H+tV, with <V>=0. Only two reduced solves.
        v = perturbation @ ground
        assert abs(v@ground) < 1e-12
        first = reduced_solve(v)
        b = perturbation @ first
        c4 = (v@first)*(first@first)-b@reduced_solve(b)
        result.append(c4)
        if finite_source:
            def estimate(t):
                val = eigsh(h+t*perturbation, k=1, which="SA", v0=ground,
                            return_eigenvectors=False, tol=1e-14)[0]
                return (val-e0+(v@first)*t*t)/t**4
            extrapolated = (4*estimate(.015)-estimate(.03))/3
            assert abs(extrapolated-c4) < 3e-6
    return np.array(result)


def main():
    # At g=0 only -<Q(s)><Q(t)> contributes to the mixed source coefficient
    # in dE/dg. One-site E(s)=-s²/2+c*s⁴, <Q(s)>=s-4c*s³.
    for R in (1, 2, 4):
        c = Fraction(1,4)-Fraction(1,2)*(1-Fraction(1,R))/(2+Fraction(5,R))
        exact = 4*c
        assert exact == Fraction(7,2*R+5)
        slopes = []
        for g in (.0001, .00005):
            cp, cm = quartics(matrices(R, g, 2*R))
            slopes.append((cp-cm)/(4*g))
        slope = 2*slopes[1]-slopes[0]
        assert abs(slope-float(exact)) < 5e-7
        print(f"R={R} exact [g*s³*t]={exact}; connected extrapolation={slope:.9f}")
    # At g=0 the native Hamiltonian is at least 6+N_tot. The positive
    # g terms give H(g)>=H(0) while the vacuum trial gives 6+6g<7.
    # The min-max principle guarantees a unique full projected ground state
    # with nonzero vacuum overlap and an excitation gap >= 1-6g.
    g = .125
    for R in (2, 4, 6):
        h = matrices(R, g, 2*R)
        c = quartics(h, finite_source=R<6)
        print(f"full reducing space R={R:3d} dim={h[0].shape[0]:5d}  "
              f"R*c4(+,+ / +,-)={R*c}  R*c31={R*(c[0]-c[1])/4:.8f}")
    target = 3.5/2*np.array([1., (1+2*g)**-4])
    errors = []
    for R in (64, 256, 1024):
        estimates = np.array([R*quartics(matrices(R, g, cap)) for cap in (10, 14)])
        assert max(abs(estimates[0]-estimates[1])) < .001
        c = estimates[1]
        errors.append(max(abs(c-target)))
        print(f"occupation caps 10/14, R={R:4d}  R*c4={c}  "
              f"R*c31={(c[0]-c[1])/4:.8f}  cap shift={max(abs(estimates[0]-c)):.2g}")
    assert errors[2] < errors[1]/3 < errors[0]/9 and errors[2] < .007
    print(f"predicted limit R*c4={target}  R*c31={(target[0]-target[1])/4:.8f}")


if __name__ == "__main__":
    main()
