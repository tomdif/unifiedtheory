#!/usr/bin/env python3
"""A lattice check and analytic controls for WEYL_CLOCK_SADDLE.md.

The tilted detector is imported unchanged from the project's Weyl clock.
The examples are specified local response fields, not emergent backgrounds.
"""
import itertools
import json
import math
import os
from pathlib import Path
for name in ("VECLIB_MAXIMUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[name] = "1"
import numpy as np
import sympy as sp
from scipy.optimize import brentq
from tensor_weyl_tilted_clock import tilted_symbol, PAULI
from morse_null_energy import curvature

OUT = Path(__file__).resolve().parents[1]/"data"/"weyl_clock_saddle.json"
ETA = np.diag([-1.,1.,1.,1.])
BETA = 0.30
DELTA = 0.50
PHASE = 0.16


def quaternion(y,mat=np.array):
    a,b,c,d = y
    return mat([[a,b,c,d],[-b,a,d,-c],[-c,-d,a,b],[-d,c,-b,a]])


def exact_morse():
    y = sp.Matrix(sp.symbols("y0:4", real=True))
    c = sp.Symbol("c",positive=True)
    q = quaternion(y,sp.Matrix)
    r2 = y.dot(y)
    assert q*y == sp.Matrix([r2,0,0,0])
    assert q.T*q == r2*sp.eye(4)
    assert sp.expand(q.det()-r2**2)==0
    m = sp.diag(1,c,c,c)*q
    dual = m.T*sp.diag(-1,1,1,1)*m
    cone = r2*sp.eye(4)-(1+c*c)*y*y.T
    assert (dual*cone-c*c*r2**2*sp.eye(4)).applyfunc(sp.expand) == sp.zeros(4)
    return dict(normal_flux=True, scaled_orthogonal=True, determinant=True,
                isotropic_cone=True)


def frame(theta):
    return np.array([[1.,0.,np.cos(theta)],[0.,1.,0.],[0.,0.,np.sin(theta)]])


def branch_jac(alpha,x):
    p = brentq(lambda p:p-alpha*math.sin(p)-x,0.,x/(1-alpha)+.01,
               xtol=1.e-15,rtol=1.e-15)
    return alpha*math.cos(p)


def packet_columns(E,x=PHASE,b=BETA,delta=DELTA):
    # Unit physical momentum along each tilt axis. The dimensionless
    # phase ak is x. Only raw 2x2 matrices are used for the reconstruction.
    assert np.linalg.norm(E,2)*b <= 1-delta
    assert 0 < x and math.cos(x/delta) >= 1-delta/2 and x/delta<math.pi/2
    covs = []
    biased = []
    fitted = []
    for ej in np.eye(3):
        C,_ = tilted_symbol(x,ej,b*ej,E)
        covs.append(C)
        J = np.linalg.inv(C)
        pauli = np.einsum("ij,kji->k",J,PAULI).real/2
        biased.append(-pauli/b)
        alpha_read = 1-1/np.linalg.eigvalsh(C)[-1]
        up = brentq(lambda t:branch_jac(t,x)-alpha_read,0.,1-delta,
                    xtol=1.e-14,rtol=1.e-14)
        fitted.append(-up*pauli/(b*np.linalg.norm(pauli)))
    raw = np.asarray(biased).T
    recovered = np.asarray(fitted).T
    np.testing.assert_allclose(recovered,E,atol=3.e-12,rtol=3.e-12)
    ratios = np.linalg.svd(raw,compute_uv=False)/np.linalg.svd(E,compute_uv=False)
    assert np.min(ratios) >= math.cos(x/delta)-2.e-9 and np.max(ratios) <= 1+2.e-9
    return np.asarray(covs),raw,recovered,ratios


def lattice_blind_spot():
    ref,_,_,_ = packet_columns(np.eye(3))
    rows = []
    for r in (1.,.5,.25,.125,.0625,.03125,.015625):
        theta = r*r
        E = frame(theta)
        C,raw,fitted,ratios = packet_columns(E)
        axial = float(np.max(abs(np.linalg.eigvalsh(C)-np.linalg.eigvalsh(ref))))
        assert axial < 1.e-12
        # Independent energy of the same native sine stencil at a diagonal.
        p = PHASE*np.array([1.,0.,-1.])
        gap = np.linalg.norm(E@np.sin(p))/math.sin(PHASE)
        gap0 = np.linalg.norm(np.sin(p))/math.sin(PHASE)
        assert abs(gap-2*math.sin(theta/2))<1.e-14
        cond = np.linalg.cond(fitted)
        assert abs(cond*math.tan(theta/2)-1)<1.e-10
        rows.append(dict(r=r,theta=theta,axial_eigenvalue_error=axial,
                         largest_column_error=float(abs(fitted-E).max()),
                         relative_singular_values=ratios.tolist(),
                         diagonal_gap=float(gap),diagonal_ratio=float(gap/gap0),
                         condition=float(cond)))
    # Recover the metric even with an arbitrary spin rotation of a skew frame.
    rng = np.random.default_rng(1824)
    errors = []
    for _ in range(32):
        rot,_ = np.linalg.qr(rng.normal(size=(3,3)))
        E = rot @ frame(rng.uniform(.001,1.25)) @ np.diag(rng.uniform(.6,1.1,3))
        _,_,fit,_ = packet_columns(E)
        errors.append(float(np.max(np.abs(fit.T@fit-E.T@E))))
    return dict(phase=PHASE,tilt=BETA,speed_margin=DELTA,
                reference_diagonal=float(gap0),max_gram_error=max(errors),rows=rows)


def halfspace_degree():
    # The map sends a triangulated boundary to R^4 by linear interpolation
    # on each tetrahedron, then radially to S^3. Count the signed preimages
    # of a generic ray. Use two substantially different maps and two controls.
    ray = np.array([1.,-.3188019,.1932157,.7821247])
    verts = np.asarray(list(itertools.product([-1.,1.],repeat=4)))
    cells = []
    for axis in range(4):
        rest = [k for k in range(4) if k!=axis]
        for side in (-1,1):
            for order in itertools.permutations(rest):
                v = -np.ones(4)
                v[axis] = side
                tet = [v.copy()]
                for i in order:
                    v[i] = 1
                    tet.append(v.copy())
                cells.append(np.stack(tet,axis=1))
    def degree(J):
        n = 0
        for V in cells:
            U = np.column_stack([J(v) for v in V.T])
            if abs(np.linalg.det(U)) < 1e-13:
                assert np.linalg.matrix_rank(np.column_stack((U,ray)))>np.linalg.matrix_rank(U)
                continue
            w = np.linalg.solve(U,ray)
            assert np.min(abs(w))>1e-10
            if np.all(w>0):
                n += int(np.sign(np.linalg.det(V)*np.linalg.det(U)))
        return n
    rows = []
    for j in range(5):
        H = np.diag([-1.]*j+[1.]*(4-j))
        skew = np.array([[0.,-.19,.15,0.],[.19,0.,0.,.10],
                         [-.15,0.,0.,-.12],[0.,-.10,.12,0.]])
        def witness(x):
            y = H@x
            return y+skew@y+.03*y**3
        assert all((H@v)@witness(v)>0 for v in verts)
        plain = degree(lambda v:H@v)
        changed = degree(witness)
        assert plain==changed==(-1)**j
        rows.append(dict(index=j,plain=plain,changed=changed))
    assert degree(lambda v:np.array([1.,0.,0.,0.]))==0
    return dict(tetrahedra=len(cells),indices=rows,regular_control=0)

def metric_from_current(M):
    # All examples here have positive determinant. Use the analytic branch
    # at the positive real axis for complex-step differentiation.
    inv = np.linalg.inv(M)
    # Evaluate this tiny determinant as a polynomial. This also avoids
    # taking a complex logarithm inside the first-derivative stencil.
    det = sum((-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
              *math.prod(M[i,j] for i,j in enumerate(p))
              for p in itertools.permutations(range(4)))
    return det**(2/3) * (inv@ETA@inv.T)


def matrix_field(x,H,kind):
    y = H@x
    r2 = y@y
    R = quaternion(y)
    if kind == "round":
        return R
    if kind == "skew":
        E = np.array([[1.,.13,-.12],[.04,1.22,.17],[.05,.07,.75]])
    elif kind == "collapse":
        E = frame(r2)
    else:
        raise ValueError(kind)
    J = np.eye(4,dtype=x.dtype)
    J[1:,1:] = E
    return J@R


def metric_checks():
    # A regular incoming direction of an index-one clock, away from the axes.
    H = np.diag([-1.,1.,1.,1.])
    w = np.array([.9,.2,.3,.15])
    w /= np.linalg.norm(w)
    assert w@H@w < 0
    rows = []
    for name in ("round","skew","collapse"):
        for r in (1.,.5,.25,.125):
            x = r*w
            y = H@x
            m = matrix_field(x,H,name)
            np.testing.assert_allclose(m@y,[r*r,0.,0.,0.],atol=1.e-15)
            g = metric_from_current(m)
            np.testing.assert_allclose(np.sqrt(-np.linalg.det(g)),np.linalg.det(m)**(1/3),
                                       rtol=2.e-9,atol=1.e-15)
            np.testing.assert_allclose(metric_from_current(r*r*m),r**(4/3)*g,rtol=5.e-10)
            if name == "round":
                assert np.allclose(g,r**(-4/3)*(r*r*np.eye(4)-2*np.outer(y,y)))
            row = dict(family=name,r=r,condition=float(np.linalg.cond(m)),
                       unit_normal_inverse=1/r,volume_density=float(np.linalg.det(m)**(1/3)))
            if name != "collapse":
                def scaled(z):
                    return metric_from_current(matrix_field(r*z,H,name))/r**(2/3)
                Ric,W2 = curvature(scaled,w)
                row.update(rescaled_R=round(float(np.trace(np.linalg.solve(scaled(w),Ric))),8),
                           rescaled_W2=round(float(W2),8))
                assert abs(W2)>1.e-4
                if r!=1.:
                    for key in ("rescaled_W2","rescaled_R"):
                        assert abs(rows[-1][key]-row[key]) < 2.e-6
            rows.append(row)
    return rows


def site_check():
    # A coherent packet uses m rows, each an isometry into a common work
    # space. Collinear detector rows saturate the general kinematic bound.
    rng = np.random.default_rng(5191)
    out = []
    for m in (2,4,8,16,32,64):
        rows = np.array([np.linalg.qr(rng.normal(size=(12,2)))[0] for _ in range(m)])
        S = rows.sum(axis=0)/math.sqrt(m)
        K = S.T@S
        assert np.linalg.eigvalsh(K)[-1] <= m+1.e-11
        same = rows[0]*math.sqrt(m)
        np.testing.assert_allclose(same.T@same,m*np.eye(2),atol=1.e-12)
        out.append(dict(sites=m,random_top=round(float(np.linalg.eigvalsh(K)[-1]),8),
                        aligned_top=m))
    return out



def radial_identities():
    """Exact jets in normalized coordinates x = r z, s=r².
    K0 is diagonal at this one value of s. Neither of its derivatives
    is taken to be diagonal. Work with the conformal representative
    Q(H z)^T diag(-1,U(s z.z)) Q(H z), with H=diag(-1,1,1,1).
    """
    from functools import lru_cache
    a,b,c = sp.symbols("a b c",positive=True)
    d,e,f,h,i,j = sp.symbols("d e f h i j",real=True)
    K0 = sp.diag(-1,a,b,c)
    K1 = sp.diag(0,d,e,f)  # s times U'
    K2 = sp.diag(0,h,i,j)  # s² times U''
    off = []
    for K,name in ((K1,"l"),(K2,"k")):
        for r,t in itertools.combinations([1,2,3],2):
            v = sp.Symbol(name+str(r)+str(t))
            off.append(v)
            K[r,t] = K[t,r] = v
    I = range(4)
    H = sp.diag(-1,1,1,1)
    Q = [quaternion(H[:,k],sp.Matrix) for k in I]

    def components(axis):
        Z = Q[axis]
        g = Z.T*K0*Z
        assert g.is_diagonal()
        inv = g.inv()
        dg,dd = [],{}
        for k in I:
            B = Q[k]
            dg.append(B.T*K0*Z+Z.T*K0*B+2*int(k==axis)*Z.T*K1*Z)
            for l in I:
                D = Q[l]
                dd[k,l] = (B.T*K0*D+D.T*K0*B+2*int(k==axis)*(D.T*K1*Z+Z.T*K1*D)
                           +2*int(l==axis)*(B.T*K1*Z+Z.T*K1*B)
                           +Z.T*(2*int(k==l)*K1+4*int(k==axis and l==axis)*K2)*Z)

        @lru_cache(None)
        def gam(i,j):
            return sp.Matrix([(dg[j][k,i]+dg[i][k,j]-dg[k][i,j])/2 for k in I])

        def R(i,j,k,l):
            second=(dd[j,k][i,l]+dd[i,l][j,k]-dd[j,l][i,k]-dd[i,k][j,l])/2
            return second+(gam(i,l).T*inv*gam(j,k)-gam(i,k).T*inv*gam(j,l))[0]

        def S(i,j):
            return R(i,j,i,j)*inv[i,i]*inv[j,j]

        diff = S(0,1)+S(2,3)-S(0,2)-S(1,3)
        # With all indices distinct at a diagonal metric, R=W.
        return [sp.factor(R(0,1,2,3)),sp.factor(R(0,2,1,3)),sp.factor(diff)]

    u,v,w = [components(k) for k in (1,2,3)]
    assert sp.cancel(a*w[1]+c*u[1]-(a-c)**2)==0
    assert sp.cancel(-b*w[0]-c*v[0]-(b-c)**2)==0
    assert sp.cancel(w[1]-(a*a-a*c+a*f-c*d)/a)==0
    assert sp.cancel(v[0]-(b*c+b*f-c*c-c*e)/c)==0
    isotropic = {b:a,c:a,e:d,f:d,i:h,j:h,**dict.fromkeys(off,0)}
    delta = sp.factor(u[2].subs(isotropic))
    assert sp.cancel(delta-2*(2*a*a-a*d+2*a+d)/a**2)==0
    # The ODE gives s times the derivative of (a+1)^2/a.
    F = (a+1)**2/a
    assert sp.cancel(d*F.diff(a)-2*F-(a+1)/a**2*((a-1)*d-2*a*(a+1)))==0
    return dict(mixed_axes=["(a-c)^2","(b-c)^2"],free_off_diagonal_derivatives=len(off),
                isotropic_difference=str(delta),radial_first_integral=True)


def volume_test():
    from fractions import Fraction as F
    # r <= 1/4.  Rounding the cube root bound outwards uses rational
    # cubing. The three disjoint decisions are made on 4096 local draws.
    n = 4096
    low, high = 1207, 1507
    a = F(8,9)
    p1,p2,p3 = a**8,a**9,a**12
    L = 1-F(1,4)**4/6
    assert p1>F(3897,10000) and p3<F(2434,10000)
    assert p2**3*L > F(3463,10000)**3
    assert p2**3 < F(3466,10000)**3*L

    def left(cut,p):
        # Exact probability of X < cut for p/10000. Integer recurrence.
        q = 10000-p
        t,total = q**n,0
        for i in range(cut):
            total += t
            t,remain = divmod(t*(n-i)*p,(i+1)*q)
            assert remain==0
        return F(total,10000**n)

    errors = [left(high,3897),left(low,3463)+1-left(high,3466),1-left(low,2434)]
    assert max(errors)<F(1,400)
    return dict(draws=n,outer_radius=.25,fractional_radius=float(a)**1.5,cutpoints=[low,high],
                regular_jet_probability=float(p1),collapse_interval=[.3463,.3466],
                cubic_probability=float(p3),error_upper=[float(e) for e in errors])


def run():
    lattice = lattice_blind_spot()
    obj = dict(quaternion=exact_morse(),degree=halfspace_degree(),detector=lattice,
               local_geometry=metric_checks(),finite_sites=site_check(),volume=volume_test(), radial=radial_identities(),
               energy_per_core=18*math.pi**2,energy_four=72*math.pi**2)
    OUT.parent.mkdir(exist_ok=True,parents=True)
    OUT.write_text(json.dumps(obj,sort_keys=True,indent=2,allow_nan=False)+"\n")
    print("Count test",obj["volume"])
    print("Exact checks",obj["quaternion"])
    print("Cubic shell degree",obj["degree"]["indices"])
    print("Rotated frames, worst Gram error",lattice["max_gram_error"])
    print("Smallest radius", lattice["rows"][-1])
    print("Incoming rescaled Weyl samples", [u["rescaled_W2"] for u in obj["local_geometry"]
                                             if u["r"]==1 and "rescaled_W2" in u])


if __name__ == "__main__":
    run()
