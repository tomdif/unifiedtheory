"""Schur complements for an actual common Regge refinement of a 3-to-3 move."""
from itertools import combinations
import numpy as np


A, B, O = (0, 1, 2), (3, 4, 5), 6
BOUNDARY = list(combinations(range(6), 2))
RADIAL = [(i, O) for i in range(6)]
FILL_A = [A + b for b in combinations(B, 2)]
FILL_B = [a + B for a in combinations(A, 2)]
STAR = [a + b + (O,) for a in combinations(A, 2) for b in combinations(B, 2)]


class ReggeCell:
    def __init__(self, simplices):
        self.simplices = simplices
        self.edges = BOUNDARY + (RADIAL if simplices == STAR else [])
        self.hinges = sorted({t for cell in simplices for t in combinations(cell, 3)})
        self.hinge_edges = np.array([[self.edges.index(e) for e in combinations(t, 2)]
                                     for t in self.hinges])
        self.refangle = np.pi*np.array([
            2 if (O in t or t == A or t == B) else 1 for t in self.hinges])
        self.angle_maps = []
        for cell in simplices:
            for i,j in combinations(range(5),2):
                hinge = tuple(v for k,v in enumerate(cell) if k not in (i,j))
                self.angle_maps.append((self.hinges.index(hinge), i, j))

    def values(self, lengths):
        dist = np.zeros((7,7), dtype=lengths.dtype)
        for (i,j), val in zip(self.edges, lengths):
            dist[i,j] = dist[j,i] = val
        angle = self.refangle.astype(lengths.dtype)
        for m, cell in enumerate(self.simplices):
            v = np.array(cell)
            d = dist[np.ix_(v,v)]
            gram = (d[0,1:,None] + d[0,None,1:] - d[1:,1:])/2
            bat = np.vstack([-np.ones(4), np.eye(4)])
            bd = bat @ np.linalg.inv(gram) @ bat.T
            for ix,i,j in self.angle_maps[10*m:10*m+10]:
                angle[ix] -= np.arccos(-bd[i,j]/np.sqrt(bd[i,i]*bd[j,j]))
        r = lengths[self.hinge_edges]
        sums = r.sum(axis=1)
        area = np.sqrt(sums**2-2*np.sum(r**2, axis=1))/4
        deriv = (sums[:,None]-2*r)/(16*area[:,None])
        grad = np.zeros(len(lengths), dtype=lengths.dtype)
        np.add.at(grad,self.hinge_edges,(angle[:,None]*deriv))
        return area @ angle, grad, angle

    def hessian(self, s):
        eps = 1e-18
        h = np.column_stack([self.values(s+1j*eps*e)[1].imag/eps for e in np.eye(len(s))])
        np.testing.assert_allclose(h, h.T, atol=7e-10)
        return (h+h.T)/2


def radial_section(s, triangle, weights):
    dist = np.zeros((6,6))
    for (i,j), val in zip(BOUNDARY,s):
        dist[i,j] = dist[j,i] = val
    inside = dist[np.ix_(triangle,triangle)]
    return weights @ dist[np.array(triangle), :] - weights @ inside @ weights/2


def generic_example(ia, ib, transform):
    shapes = []
    for bary in [ia, ib]:
        v = np.array([[1.1,.15],[-.1,1.15]])
        shapes.append(np.vstack([v,-bary[:2]@v/bary[2]]))
    points = np.zeros((6,4))
    points[:3, :2], points[3:, 2:] = shapes
    return points @ transform.T


def geometry_test(points, ia, ib, name):
    lengths = np.array([np.sum((points[i]-points[j])**2) for i,j in BOUNDARY])
    fine = np.r_[lengths, np.sum(points**2, axis=1)]
    a, b, star = map(ReggeCell, [FILL_A,FILL_B,STAR])
    va,ga,_ = a.values(lengths)
    vb,gb,_ = b.values(lengths)
    vs,gs,_ = star.values(fine)
    np.testing.assert_allclose([va,vb],vs,atol=1e-12)
    np.testing.assert_allclose(ga,gb,atol=2e-12)
    np.testing.assert_allclose(gs[15:],0,atol=2e-12)
    j = star.hessian(fine)
    gauge = -2*points
    np.testing.assert_allclose(j[:,15:]@gauge,0,atol=2e-9)
    heights = np.repeat(np.eye(2),3,axis=0)
    k = heights.T @ j[15:,15:] @ heights
    r = heights.T @ j[15:,:15]
    eff = j[:15,:15] - r.T @ np.linalg.solve(k,r)
    corrections = []
    for c,tri,weight in [(a,A,ia),(b,B,ib)]:
        embed = np.column_stack([radial_section(e,tri,weight) for e in np.eye(15)])
        chain = np.vstack([np.eye(15),embed])
        old = c.hessian(lengths)
        np.testing.assert_allclose(chain.T@j@chain,old,atol=3e-9)
        source = heights.T @ j[15:,:] @ chain
        corr = source.T @ np.linalg.solve(k,source)
        np.testing.assert_allclose(old-corr,eff,atol=3e-9)
        row = 0 if tri==A else 1
        np.testing.assert_allclose(source[1-row],0,atol=5e-10)
        e = [lengths[BOUNDARY.index(edge)] for edge in combinations(tri,2)]
        area = np.sqrt(sum(e)**2-2*np.dot(e,e))/4
        gain = np.dot(e,1/weight[::-1])/(8*area)
        eps = 1e-18
        dr = np.array([c.values(lengths+1j*eps*x)[2][c.hinges.index(tri)].imag/eps
                       for x in np.eye(15)])
        np.testing.assert_allclose(source[row],gain*dr,atol=2e-9)
        corrections.append(-.5*gain**2*np.linalg.inv(k)[row,row]/area)
    if name.startswith("symmetric"):
        aa,bb = lengths[BOUNDARY.index((0,1))],lengths[BOUNDARY.index((3,4))]
        predicted = (81/2)*np.array([[1/aa,1/aa+1/bb],[1/aa+1/bb,1/bb]])
        np.testing.assert_allclose(k,predicted,atol=1e-10)
        np.testing.assert_allclose(corrections,aa*bb/(3*np.sqrt(3)*(aa**2+aa*bb+bb**2)),
                                   atol=2e-13)
    # Each constrained subdivision retains its coarse action even off flatness.
    tangent = np.linspace(-.8,1.,15)
    off = lengths+1e-4*tangent
    for c,tri,weight in [(a,A,ia),(b,B,ib)]:
        rad = radial_section(off,tri,weight)
        value,grad,theta=c.values(off)
        fval,fgrad,_=star.values(np.r_[off,rad])
        np.testing.assert_allclose(value,fval,atol=1e-12)
        delta = theta[c.hinges.index(tri)]
        np.testing.assert_allclose(fgrad[-6:][:3] if tri==B else fgrad[-6:][3:],0,atol=1e-12)
        assert abs(delta)>1e-10
    print(name, "radial eigenvalues", np.round(np.linalg.eigvalsh(k),8),
          "coeffs of area*deficit²", np.round(corrections,8),
          "bare matrix mismatch", f"{np.linalg.norm(a.hessian(lengths)-b.hessian(lengths)):.7g}")


def rational_null_force():
    import sympy as sy

    p = sy.Matrix([[1,0,0,0],[0,1,0,0],[-2,-1,0,0],
                   [1,0,1,0],[0,0,0,1],[-1,0,-1,-1],[0,0,0,0]])
    edges = BOUNDARY + RADIAL
    directions = [
        [int(i < 3 <= j < 6) for i,j in edges],
        [int(i < 3 and j == O) for i,j in edges],
        [int(i >= 3 and j == O) for i,j in edges],
    ]

    def distances(values):
        mat = sy.zeros(7)
        for (i,j), value in zip(edges,values):
            mat[i,j] = mat[j,i] = value
        return mat

    direction_d = [distances(v) for v in directions]
    d = distances([(p.row(i)-p.row(j)).norm()**2 for i,j in edges])
    delta_d = distances([2*(p[i,0]-p[j,0])*(int(i==O)-int(j==O)) for i,j in edges])
    # The boundary angle times the boundary-area Hessian is independent of
    # stellar-vertex position on the flat orbit and occurs only in H[0,0].
    h, dh = sy.zeros(3), sy.zeros(3)
    lift = sy.Matrix.vstack(-sy.ones(1,4), sy.eye(4))
    for cell in STAR:
        def gram(matrix):
            k = cell[0]
            return sy.Matrix(4,4,lambda i,j:(matrix[k,cell[1+i]]+matrix[k,cell[1+j]]
                                       -matrix[cell[1+i],cell[1+j]])/2)
        g = gram(d)
        m = g.inv()
        mt = -m*gram(delta_d)*m
        normal = lift*m*lift.T
        normal_t = lift*mt*lift.T
        det = sy.sqrt(g.det())
        det_t = det*(m*gram(delta_d)).trace()/2
        normal_v = []
        normal_vt = []
        for matrix in direction_d:
            gv = gram(matrix)
            normal_v.append(-lift*m*gv*m*lift.T)
            normal_vt.append(-lift*(mt*gv*m+m*gv*mt)*lift.T)
        for i,j in combinations(range(5),2):
            hinge = [v for k,v in enumerate(cell) if k not in (i,j)]
            he = list(combinations(hinge,2))
            s, st = [sy.Matrix([mat[u,v] for u,v in he]) for mat in (d,delta_d)]
            aq = sum(s)**2-2*s.dot(s)
            aq_t = 2*sum(s)*sum(st)-4*s.dot(st)
            l, lt = [], []
            for nv,nvt in zip(normal_v,normal_vt):
                tr = sum(nv[t,t]/normal[t,t] for t in (i,j))
                tr_t = sum(nvt[t,t]/normal[t,t]-nv[t,t]*normal_t[t,t]/normal[t,t]**2 for t in (i,j))
                l.append(-nv[i,j]+normal[i,j]*tr/2)
                lt.append(-nvt[i,j]+normal_t[i,j]*tr/2+normal[i,j]*tr_t/2)
            for row,mat in enumerate(direction_d):
                v = sy.Matrix([mat[a,b] for a,b in he])
                num = sum(s)*sum(v)-2*s.dot(v)
                num_t = sum(st)*sum(v)-2*st.dot(v)
                coef = det*num/(2*aq)
                coef_t = (det_t*num+det*num_t)/(2*aq)-coef*aq_t/aq
                for col in range(3):
                    h[row,col] += coef*l[col]
                    dh[row,col] += coef_t*l[col]+coef*lt[col]
    assert h == h.T and dh == dh.T
    relaxed = sy.Matrix.vstack(sy.ones(1,1), -h[1:,1:].inv()*h[1:,:1])
    force = (relaxed.T*dh*relaxed)[0,0]
    assert dh == sy.Matrix([[9,-27,-9],[-27,45,36],[-9,36,9]])
    assert force == -1
    print("rational radial Hessian", h[1:,1:], "mixed row", h[1:,:1].T,
          "relaxed direction", relaxed.T, "third derivative", force)

    def effective(position):
        pts = np.vstack([np.array(p[:6,:],dtype=float), position])
        squared = np.array([np.sum((pts[i]-pts[j])**2) for i,j in edges])
        full = ReggeCell(STAR).hessian(squared)
        reduced = np.array(directions) @ full @ np.array(directions).T
        return reduced[0,0] - reduced[1:,0] @ np.linalg.solve(reduced[1:,1:],reduced[1:,0])

    step = .0001
    offset = np.array([step,0,0,0])
    observed = (effective(offset)-effective(-offset))/(2*step)
    assert abs(observed+1) < 1e-6
    print("independent full-angle centered derivative", observed)
    from scipy.optimize import root
    star = ReggeCell(STAR)
    vertices = np.array(p, dtype=float)
    base = np.array([np.sum((vertices[i]-vertices[j])**2) for i,j in edges])
    chain = np.array(directions, dtype=float)
    null_vector = -2*vertices[:6,0]
    for amplitude in (.003, .001, .0003):
        def force(heights):
            z = base+amplitude*chain[0]+heights@chain[1:]
            return chain[1:] @ star.values(z)[1]
        sol = root(force, np.repeat(amplitude/3,2), tol=1e-10)
        assert np.linalg.norm(force(sol.x)) < 1e-12
        z = base+amplitude*chain[0]+sol.x@chain[1:]
        slope = star.values(z)[1][-6:] @ null_vector
        print(f"true two-height saddle at tau {amplitude}, null force/tau² {slope/amplitude**2:.10g}")
    assert abs(slope/amplitude**2 + .5) < .001


def main():
    ia, ib = np.array([.2,.34,.46]),np.array([.41,.23,.36])
    transform = np.array([[1.,.3,.15,-.25],[.05,1.1,.2,.05],[0.,0.,.85,.12],[0.,0.,.1,1.2]])
    geometry_test(generic_example(ia,ib, transform),ia,ib,"skew")
    geometry_test(generic_example(ia,ib, np.eye(4)),ia,ib,"orthogonal")
    equi = np.array([[1,0],[-.5,np.sqrt(3)/2],[-.5,-np.sqrt(3)/2]])/np.sqrt(3)
    points=np.zeros((6,4))
    points[:3,:2]=equi
    points[3:,2:]=np.sqrt(2)*equi
    geometry_test(points,np.ones(3)/3,np.ones(3)/3,"symmetric 1,2")
    rational_null_force()


if __name__ == "__main__":
    main()
