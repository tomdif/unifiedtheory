"""Interval bounds for the Lorentzian stationary star and its shape derivatives."""

from itertools import combinations
from fractions import Fraction

from mpmath import iv

from tensor_intertwiner_gluing import (
    AreaStar, PAIRS, SIMPLEX_FACES, SIMPLICES, boundary,
)


# These five rows are a fixed minor of the comparison using all twelve interfaces.
MINOR = (0,7,5,2,11)


def select(matrix, rows, cols):
    return iv.matrix([[matrix[i,j] for j in cols] for i in rows])


def upper(value):
    return float(value.b)


def certified_data(central, derivatives):
    star = AreaStar()
    gamma = iv.mpf(['0.274066858232829995','0.274066858232829997'])
    rational = {e: Fraction(str(round(x,6))) for e,x in boundary().items()}
    lengths = {e: iv.mpf(x.numerator)/x.denominator for e,x in rational.items()}
    lengths[0,1] = central
    def area_key(face):
        sides = [rational[e] for e in combinations(face,2)]
        return sum(sides)**2-2*sum(x*x for x in sides)
    types = sorted({area_key(face) for face in star.boundary_areas})
    assert len(types)==7
    face_areas = {}
    deficit = iv.matrix(6,1)
    blocks = []
    for simplex in SIMPLICES:
        edges = list(combinations(simplex,2))
        faces = list(combinations(simplex,3))
        jac = iv.matrix(10)
        targets = iv.matrix(10,13)
        for row, (tri, face) in enumerate(zip(SIMPLEX_FACES,faces)):
            face_edges = list(combinations(face,2))
            sides = [lengths[e] for e in face_edges]
            total = sum(sides)
            area = iv.sqrt(total**2-2*sum(x**2 for x in sides))/4
            face_areas[face] = area
            for e,x in zip(face_edges,sides):
                jac[row,edges.index(e)] = (total-2*x)/(16*area)
            if face[:2] != (0,1):
                targets[row,6+types.index(area_key(face))] = 1
                continue
            idx = face[2]-2
            targets[row,idx] = 1
            vertices = [*face[1:], *[v for v in simplex if v not in face]]
            root = face[0]
            def s(i,j):
                return 0 if i==j else lengths[tuple(sorted((i,j)))]
            gram = iv.matrix([[(s(root,i)+s(root,j)-s(i,j))/2 for j in vertices] for i in vertices])
            cross = select(gram,range(2),range(2,4))
            normal = select(gram,range(2,4),range(2,4)) - cross.T*(select(gram,range(2),range(2))**-1)*cross
            cosine = normal[0,1]/iv.sqrt(normal[0,0]*normal[1,1])
            assert abs(cosine) > 1
            angle = iv.ln(abs(cosine) + iv.sqrt(cosine**2-1))
            deficit[idx] += -angle if cosine>0 else angle
        if derivatives:
            blocks.append((edges, (jac**-1)*targets))
    if not derivatives:
        return sum(deficit)

    result = iv.matrix(12,13)
    bounds = []
    # All rows use the same ordered splitting (0,2)|(1,3).
    i,j,k,l = 0,2,1,3
    normals = iv.matrix([[-1,-1,-1],[1,0,0],[0,1,0],[0,0,1]])
    for slot,(tet,left,right) in enumerate(star.shared):
        legs = [face_areas[tuple(w for w in tet if w!=v)]/gamma for v in tet]
        sums = [legs[i]+legs[j],legs[k]+legs[l]]
        differences = [abs(legs[i]-legs[j]),abs(legs[k]-legs[l])]
        lower = (min(v.a for v in sums)-max(v.b for v in differences))/2
        higher = (min(v.b for v in sums)-max(v.a for v in differences))/2
        assert lower>2.05 and higher<2.80
        bounds.append(iv.mpf([lower.a,higher.b]))
        e = list(combinations(tet,2))
        def edge_matrix(vals):
            s = iv.matrix(4)
            for (u,v),value in zip(PAIRS,vals):
                s[u,v] = s[v,u] = value
            return iv.matrix([[(s[0,u]+s[0,v]-s[u,v])/2 for v in (1,2,3)] for u in (1,2,3)])
        inverse = edge_matrix([lengths[edge] for edge in e])**-1
        flux = normals*inverse*normals.T  # common positive scalar cancels in the angle.
        dot = flux[i,k]*flux[j,l]-flux[i,l]*flux[j,k]
        aa = flux[i,i]*flux[j,j]-flux[i,j]**2
        bb = flux[k,k]*flux[l,l]-flux[k,l]**2
        denom = iv.sqrt(aa*bb)
        cos = dot/denom
        # The sine sign is common to every row of this fixed pairing.
        # Reversing all signs leaves all bounds below invariant.
        sine = iv.sqrt(1-cos**2)
        deriv = iv.matrix(1,6)
        for n in range(6):
            dg = edge_matrix([int(s==n) for s in range(6)])
            df = -normals*inverse*dg*inverse*normals.T
            ddot = df[i,k]*flux[j,l]+flux[i,k]*df[j,l]-df[i,l]*flux[j,k]-flux[i,l]*df[j,k]
            da = df[i,i]*flux[j,j]+flux[i,i]*df[j,j]-2*flux[i,j]*df[i,j]
            db = df[k,k]*flux[l,l]+flux[k,k]*df[l,l]-2*flux[k,l]*df[k,l]
            deriv[0,n] = -(ddot-dot*(da/aa+db/bb)/2)/(denom*sine)
        for simplex,sign in ((left,1),(right,-1)):
            edges,dx = blocks[simplex]
            update = deriv*select(dx,[edges.index(edge) for edge in e],range(13))
            for col in range(13):
                result[slot,col] += sign*update[0,col]
    return result, deficit, bounds


def main():
    iv.dps = 48
    lo, hi = '2.24591408985061', '2.24591408985064'
    left = certified_data(iv.mpf(lo),False)
    right = certified_data(iv.mpf(hi),False)
    assert left < 0 < right
    data, deficit, b = certified_data(iv.mpf([lo,hi]),True)
    assert all(abs(value) > iv.mpf('.01') and abs(value)<iv.mpf('.03') for value in deficit)
    gamma = iv.mpf(['0.274066858232829995','0.274066858232829997'])
    transverse = select(data, range(12), range(1,6))
    five = select(transverse, MINOR, range(5))
    delta = select(deficit, range(1,6), [0])
    small = (five.T**-1)*delta
    widths = [v/20 for v in b]
    ratios = [abs(small[k])/widths[row] for k,row in enumerate(MINOR)]
    survival = iv.mpf(1)
    for r in ratios:
        survival *= (1-r)
    assert survival > .9871 and survival < .9873
    support_five = max(upper(sum(widths[row]*abs(five[i,j]) for i,row in enumerate(MINOR))*gamma)
                       for j in range(5))
    assert support_five < 2.63
    # Project the seven independent boundary rounding errors onto the
    # directions that cannot be removed by translating the five normal sums.
    classes = select(data,range(12),range(6,13))
    complement = classes - transverse*((transverse.T*transverse)**-1)*transverse.T*classes
    error = sum(b[i]/50*sum(abs(complement[i,j]) for j in range(7)) for i in range(12))*gamma/2
    support = max(upper(sum(b[i]/50*abs(transverse[i,j]) for i in range(12))*gamma)
                  for j in range(5))
    q = max(map(upper,ratios))*2.5
    assert error < 1 and support < 1.45 and q < .017
    assert iv.cos(1)*(1-iv.mpf('.017'))**19 > .38
    print(f'Stationary sign bracket [{lo},{hi}]; 5-row relative Fourier factor {survival}.')
    print(f'All 12 faces: support < {support+.000001:.6f}, boundary phase spread < {upper(error)+.000001:.6f} radians.')


if __name__ == '__main__':
    main()
