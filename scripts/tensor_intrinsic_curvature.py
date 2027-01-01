"""Curvature response of quantized edge lengths on a flat four-torus."""

from itertools import combinations

import numpy as np
import sympy as sp


# A Freudenthal simplex has vertices 0,e_a,e_a+e_b,...,(1,1,1,1).
# Change the squared length of every edge parallel to the first axis by t.
# There are six permutations for each position of that axis in the chain.
def simplex_gram(axis_position):
    def edge(i,j):
        key = tuple(sorted((i,j)))
        return abs(i-j), int(key==(axis_position,axis_position+1))

    base = sp.zeros(4)
    tangent = sp.zeros(4)
    for i in range(1,5):
        for j in range(1,5):
            for k,matrix in enumerate((base,tangent)):
                matrix[i-1,j-1] = sp.Rational(edge(0,i)[k]+edge(0,j)[k]-edge(i,j)[k],2)
    return base,tangent,edge


def exact_second_variation():
    gradients = (-sp.ones(1,4)).col_join(sp.eye(4))
    second = 0
    for position in range(4):
        G,dG,edge = simplex_gram(position)
        K = G.inv()
        normals = gradients*K*gradients.T
        dn = -gradients*K*dG*K*gradients.T
        for i,j in combinations(range(5),2):
            x,y,z = [v for v in range(5) if v not in (i,j)]
            a,da = edge(x,y)
            b,db = edge(y,z)
            # The successive legs are orthogonal at t=0.
            area = sp.sqrt(a*b)/2
            darea = area*(sp.Rational(da,2*a)+sp.Rational(db,2*b))
            norm = sp.sqrt(normals[i,i]*normals[j,j])
            cosine = -normals[i,j]/norm
            dcosine = -dn[i,j]/norm-cosine*(dn[i,i]/normals[i,i]+dn[j,j]/normals[j,j])/2
            dangle = -dcosine/sp.sqrt(1-cosine**2)
            second -= 6*darea*dangle
    return sp.simplify(second)


def cell_action(t):
    # The unperturbed angles around every triangle sum to 2*pi.
    gradients = np.vstack((-np.ones(4),np.eye(4)))
    value = 0.
    for position in range(4):
        base,tangent,edge = simplex_gram(position)
        def angles(parameter):
            gram = np.asarray(base+parameter*tangent,dtype=float)
            dots = gradients@np.linalg.solve(gram,gradients.T)
            norms = np.sqrt(np.diag(dots))
            cosine = -dots/np.outer(norms,norms)
            return np.arccos(np.clip(cosine,-1,1))
        change = angles(0)-angles(t)
        for i,j in combinations(range(5),2):
            x,y,z = [v for v in range(5) if v not in (i,j)]
            def length2(v,w):
                base_length,increment = edge(v,w)
                return base_length+t*increment
            a,b,c = length2(x,y),length2(y,z),length2(x,z)
            area = np.sqrt(4*a*b-(a+b-c)**2)/4
            value += 6*area*change[i,j]
    return value


if __name__=='__main__':
    second = exact_second_variation()
    assert second == -sp.Rational(3,2)
    print('Unit-cell Regge action, exact second derivative at flat space:',second)
    previous = float('inf')
    for n in (8,16,32,64):
        h = 1/n
        value = cell_action(h)/h**2
        error = abs(value-float(second)/2)
        assert error < previous
        previous = error
        print(f'n={n:2d}, normalized squared length error h: action {value:.9f}')
    assert np.isclose(cell_action(0.001)/0.001**2,float(second)/2,atol=0.015)
