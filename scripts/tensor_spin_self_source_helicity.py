"""Exact three-TT finite-angle pole test of the scalarized self stress."""
from itertools import permutations

import sympy as sp


def dot(a, b):
    return sp.expand((a.T*b)[0])


def invariants(ks, es):
    # Use the full ordered polarization of both local first-jet contractions,
    # including i² from the two Fourier derivatives.
    hs = [e*e.T for e in es]
    i2, i3, connection = 0, 0, 0
    for a,b,c in permutations(range(3)):
        i2 -= (ks[b].T*hs[a]*ks[c])[0] * sp.trace(hs[b]*hs[c])
        i3 -= (ks[b].T*hs[a]*hs[c]*hs[b]*ks[c])[0]
        # Torsion-free rotation of the two spin indices in a symmetric frame
        # q=I+g h. The inverse-frame spatial derivative contributes -I2/2.
        for m in range(3):
            omega_b = sp.I*(hs[b][:,m]*ks[b].T-ks[b]*hs[b][:,m].T)/2
            cov = omega_b*hs[c]-hs[c]*omega_b
            connection += sp.trace(sp.I*ks[a][m]*hs[a]*cov)
    assert sp.simplify(connection-2*i3) == 0
    return sp.simplify(i2), sp.simplify(i3)


def fixed_background(ks, es, bg):
    """Compute each part from the raw inverse triad, connection, and Riemann."""
    ka = ks[bg]
    hs = [e*e.T for e in es]
    ha = hs[bg]
    j,l = [v for v in range(3) if v != bg]
    principal = connection = tidal = 0
    for b,c in [(j,l),(l,j)]:
        principal += (ks[b].T*ha*ks[c])[0]*sp.trace(hs[b]*hs[c])/2
        for m in range(3):
            omega = sp.I*(ha[:,m]*ka.T-ka*ha[:,m].T)/2
            connection += sp.trace(sp.I*ks[b][m]*hs[b]*(omega*hs[c]-hs[c]*omega))
        for u in range(3):
            for i in range(3):
                for v in range(3):
                    for h in range(3):
                        r = (-ka[v]*ka[i]*ha[u,h] - ka[h]*ka[u]*ha[i,v]
                             + ka[h]*ka[i]*ha[u,v] + ka[v]*ka[u]*ha[i,h])/2
                        tidal += hs[b][u,v]*hs[c][i,h]*r
    return tuple(map(sp.simplify, (principal,connection,tidal)))


def vertex(legs, pols):
    assert sum((p[0] for p in legs), 0) == 0
    ks = [p[1] for p in legs]
    assert sum(ks, sp.zeros(3,1)) == sp.zeros(3,1)
    for (w,k),e in zip(legs,pols):
        assert dot(k,k) == w*w
        assert dot(k,e) == dot(e,e) == 0
    a = [dot(pols[i], ks[(i+1)%3])*dot(pols[(i+1)%3],pols[(i+2)%3])
         for i in range(3)]
    scalar = sum(x*x for x in a)
    einstein = sum(a)**2
    i2,i3 = invariants(ks,pols)
    assert sp.simplify(i2-2*scalar) == sp.simplify(2*i3-i2+2*einstein) == 0
    for i in range(3):
        x, y = a[i], sum(a)-a[i]
        raw = fixed_background(ks,pols,i)
        assert raw == (-x*x, -2*x*y, y*y)
        assert sum(raw[:2])-raw[2] == -einstein
    return a, scalar, einstein


def mandelstam(p,q):
    w = p[0]+q[0]
    k = p[1]+q[1]
    return sp.expand(dot(k,k)-w*w)


if __name__ == "__main__":
    w = [sp.Integer(x) for x in (1,1,-2)]
    t = [sp.Integer(x) for x in (0,1,-1)]
    rs = [tx/om for tx,om in zip(t,w)]
    legs = [(om,sp.Matrix([tx,sp.I*tx,om])) for tx,om in zip(t,w)]
    minus = [sp.Matrix([1-r*r,-sp.I*(1+r*r),-2*r]) for r in rs]
    plus = sp.Matrix([1,sp.I,0])
    for (om,k),m in zip(legs,minus):
        assert sp.simplify((k/om).cross(m)-sp.I*m) == sp.zeros(3,1)
    left_m = vertex(legs,minus)
    left_p = vertex(legs,[minus[0],minus[1],plus])
    print(f"Left same helicity: a={left_m[0]}, scalar {left_m[1]}, Einstein {left_m[2]}")
    assert left_m == ([-1,-1,2],6,0)

    # Right factorization branch is distinct. Its common vector is 'em',
    # which is dual to the left common vector 'plus'.
    n, em = legs[2][1]/w[2], minus[2]
    assert dot(plus,em) == 2 and dot(n,n) == 1
    p3, p4 = (-1,-n-em), (-1,-n+em)
    opposite_internal = (-legs[2][0],-legs[2][1])
    right = [opposite_internal,p3,p4]
    e3,e4 = plus-2*n-em,em
    right_m = vertex(right,[em,e3,e4])
    right_p = vertex(right,[plus,e3,e4])
    for (om,k),e,sgn in [(p3,e3,-1),(p4,e4,1)]:
        assert sp.simplify((k/om).cross(e)-sgn*sp.I*e) == sp.zeros(3,1)
    factors = [left_m,left_p,right_m,right_p]
    print("Scalar, Einstein cubic on L−, L+, R−, R+:",
          [(v[1],v[2]) for v in factors])
    residues = [(left_m[j]*right_p[j]+left_p[j]*right_m[j])/4 for j in (1,2)]
    channels = [mandelstam(legs[0],p) for p in (legs[1],p3,p4)]
    # Division by 4 is exact rational because e+·e−=2.
    print(f"Channel virtualities {channels}; scalar and Einstein TT residues {residues}")
    assert channels[0] == 0 and channels[1]*channels[2] != 0
    assert residues[0] != 0 and residues[1] == 0

    for i in range(3):
        print("Left cubic with background",i+1,": principal, connection, tidal",
              fixed_background([p[1] for p in legs],minus,i))
