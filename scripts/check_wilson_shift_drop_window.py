"""Finite diagnostics for WILSON_SHIFT_DROP_WINDOW.md."""
from itertools import product
from fractions import Fraction
import json
import numpy as np

if not __debug__:
    raise RuntimeError("assertions are required")


def le(x, y):
    assert np.all(np.asarray(x) <= np.asarray(y)+3.e-11), (x,y)


def positive(x):
    return np.maximum(x, 0.)


def fg(x, t, case):
    u = positive(1-x)
    if case == 1:
        return u*u-positive(1-t-x)**2, np.minimum(u,t)
    h = positive(t-x)
    return h*h,h


def clipping(rng):
    grid = np.linspace(0., 2., 51)
    count = 0
    for t in (.01,.1,.25,.5,.99,1.):
        for case in (1,2):
            x,y = grid[:,None],grid[None,:]
            f,g = fg(x,t,case)
            f2,g2 = fg(y,t,case)
            le((g-g2)**2, f-f2+2*g2*(x-y))
            count += grid.size**2
    trials = 0
    for _ in range(32):
        # The common cut coarsens each eight-point block to one point.
        # The redraw exterior identifies a two-point subgroup in that block.
        # Uniform averaging gives an exact reverse martingale in ideal arithmetic.
        initial = rng.exponential(size=8**4)
        initial *= rng.uniform(.05,.98)/initial.mean()
        for theta in (.01,.4,.93):
            for gamma in (0.,.25,1.6):
                r = initial.copy()
                loss = {1:0.,2:0.}
                m = lambda x: np.mean(positive(1-x)**2)
                while len(r)>1:
                    rnext = r.reshape(-1,8).mean(axis=1)
                    mass = m(r)
                    rs = r.reshape(-1,2)[:,::-1].ravel()
                    jump = positive(positive(1-r)-positive(1-rs))**2
                    for case in (1,2):
                        t = theta*mass**(gamma+(.5 if case==1 else 0.))
                        mask = (positive(1-r)<=t) if case==1 else (rs<=t)
                        f,g = fg(r,t,case)
                        le(f.mean(), (2*theta*mass**(1+gamma) if case==1
                                      else theta**2*mass**(1+2*gamma)))
                        f2,_ = fg(rnext,t,case)
                        _,gs = fg(rs,t,case)
                        # Redrawing from the same pair leaves it unchanged half the time.
                        d = .5*np.mean(jump*mask)
                        pay = .5*np.mean(positive(g-gs)**2)
                        le(d,pay)
                        le(pay,f.mean()-f2.mean())
                        loss[case] += d/mass
                    r = rnext
                    trials += 1
                for case, factor in ((1,2*theta),(2,theta**2)):
                    budget = 1-np.log(m(r)) if not gamma else 1+1/(case*gamma)
                    le(loss[case],factor*budget)
    return {"scalar_pairs":count,"nested_steps":trials}


def implicit_window():
    # One real Gaussian bridge. Incoming masses p,q at 1,-1, exchanged on
    # the other branch. The outgoing masses are equal. The bridge point z
    # has a four-component Gaussian mixture law. U is increasing for z>0.
    p,beta = .78,1.4
    q = 1.-p
    x = np.array([1.,1.,-1.,-1.])
    y = np.array([1.,-1.,1.,-1.])
    weights = np.where(x>0,p,q)*np.exp(beta*x*y)
    weights /= weights.sum()
    nodes,gw = np.polynomial.legendre.leggauss(128)

    def evaluate(s,eta,lam,d=None):
        variance = s*(1-s)/beta
        shift = (1-s)*x+s*y

        def level(a):
            if a>=(p-q)/p:
                return 12.
            return min(12.,s/(2*beta)*np.log((p-q+a*q)/(p-q-a*p)))

        def integral(left,right=12.):
            z = (left+right)/2+(right-left)/2*nodes
            t = np.exp(-2*beta*z/s)
            u = (p-q)*(1-t)/(p+q*t)
            grad = 2*beta/s*(p-q)*t/(p+q*t)**2
            density = np.exp(-(z[:,None]-shift[None,:])**2/(2*variance))@weights
            w = gw*(right-left)/2*density/np.sqrt(2*np.pi*variance)
            return w,u,grad**2/beta

        def moments(a):
            w,u,_ = integral(level(a))
            return w@(u-a)**2,w@(u-a)

        if d is not None:
            lo,hi = 0.,.5
            for _ in range(56):
                z = (lo+hi)/2
                f = moments(z)[0]-moments((1+d)*z)[0]
                if f>2*d*z*z:
                    lo = z
                else:
                    hi = z
            ell = moments(0.)[1]
            le(ell/(2+d/2),z)
            le(z,ell)
            w,u,_ = integral(level(z))
            center = w@(u*(u-z))
            w,u,_ = integral(level((1+d)*z))
            center -= w@(u*(u-(1+d)*z))
            le(d*z*z,center)
            le(center,d*z*ell)
            wt,_,force = integral(level(z),level((1+d)*z))
            return z*z,(wt@force)/center
        goal = moments(eta)[0]
        lo,hi = 0.,eta
        for _ in range(56):
            a = (hi+lo)/2
            if moments(a)[0]-goal>(a/lam)**2:
                lo = a
            else:
                hi = a
        h = (a/lam)**2
        residual,mean = moments(a)
        le(abs(h-residual+goal),2.e-12)
        m = moments(0.)[0]
        le(m*(eta/(1+lam))**2,h)
        le(h,m)
        if eta==1:
            w,u,_ = integral(level(a))
            le(abs(h+a*mean-w@(u*(u-a))),2.e-12)
        wt,_,force = integral(level(a),level(eta))
        return h, (wt@force)/(h+a*mean)

    step = 1.e-5
    count = 0
    for lam,eta,s in product((.1,1.,9.),(.12,.55,1.),(.2,.41,.67,.79)):
        h0 = evaluate(s-step,eta,lam)[0]
        h1 = evaluate(s+step,eta,lam)[0]
        lhs = (np.log(h0)-np.log(h1))/(2*step)
        rhs = evaluate(s,eta,lam)[1]
        le(abs(lhs-rhs),5.e-7*(1+abs(rhs)))
        count+=1
    dual = 0
    for d,s in product((.02,.1,.4,1.),(.2,.41,.67,.79)):
        h0 = evaluate(s-step,None,None,d)[0]
        h1 = evaluate(s+step,None,None,d)[0]
        lhs = (np.log(h0)-np.log(h1))/(2*step)
        rhs = evaluate(s,None,None,d)[1]
        le(abs(lhs-rhs),5.e-7*(1+abs(rhs)))
        dual+=1
    return {"single":count, "double":dual}


def exponents():
    b = Fraction(3,8)  # example upper envelope for beta/log D
    assert 8*b<4 and 20*b*Fraction(1,2)<4
    for alpha in (Fraction(1,30),Fraction(1,25),Fraction(49,1000)):
        nu = (1+1/(20*alpha))/2
        assert 1<nu and 20*nu*alpha<1
        q = int((2+nu/2)/(nu-1))+1
        assert q+2<nu*(q-Fraction(1,2))
    return True


def tree(n):
    # Coordinates 0,...,n in four directions.
    def boundary(x):
        return min(x)==0 or max(x)==n

    def step(x,j,dx):
        return tuple(t+dx*(i==j) for i,t in enumerate(x))

    def path(x):
        p = []
        while any(x):
            j = next(i for i in range(4)
                     if x[i] and (not boundary(x) or boundary(step(x,i,-1))))
            p.append(j)
            x = step(x,j,-1)
        return p[::-1]

    def sort(path):
        path = list(path)
        faces = set()
        while True:
            k = next((i for i in range(len(path)-1) if path[i]>path[i+1]), None)
            if k is None:
                break
            base = tuple(path[:k].count(i) for i in range(4))
            face = base,path[k+1],path[k]
            assert face not in faces
            faces.add(face)
            path[k:k+2] = path[k:k+2][::-1]
        assert len(faces)<=6*n*n
        return path,faces

    edges = 0
    for x in product(range(n+1),repeat=4):
        for j in range(4):
            if x[j]==n:
                continue
            y = step(x,j,1)
            p,a = sort(path(x)+[j])
            q,b = sort(path(y))
            assert p==q
            assert len(a)+len(b)+2*len(a&b)<=24*n*n
            edges+=1
    return edges


def angular(rng):
    def sphere(shape):
        x = rng.normal(size=shape)
        return x/np.linalg.norm(x,axis=-1,keepdims=True)
    count = 0
    for beta in (.3,1.,7.,25.):
        for s in range(5):
            for _ in range(32):
                u,w = sphere((2,4))
                def incoming():
                    faces = sphere((150,1+s,4)).sum(axis=1)
                    f = rng.uniform(.1,1.,size=150)
                    return np.log((np.exp(beta*np.stack([u,w])@faces.T)*f).sum(axis=1))
                log_ratio = incoming()-incoming()
                le(abs(log_ratio[1]-log_ratio[0]), 2*beta*(1+s)*np.linalg.norm(u-w))
                count+=1
    return count


def fourier():
    # Compare lag a and continuum on the same fixed bounded spatial k grid.
    # The bump is smooth, separable and strictly supported inside the unit cube.
    q,dk = 6,.5
    k = dk*np.arange(41)
    x,y,z = np.meshgrid(k,k,k,indexing="ij")
    def model(a):
        size = a or 512
        t = np.arange(1-size,size)/size
        t = t[np.abs(t)<.94]
        f = np.exp(-1/(1-(t/.94)**2))
        amp = np.cos(k[:,None]*t[None,:])@f / size
        wt = amp**2*dk/(2*np.pi)
        wt[1:] *= 2
        phi = wt[:,None,None]*wt[None,:,None]*wt[None,None,:]*(2-2*np.cos(z))**q
        if a:
            X,Y,Z = (2-2*np.cos(u/a) for u in (x,y,z))
            s = X+Y+Z
            root = np.sqrt(s*(s+4))
            ratio = (2/(2+s+root))**a
            root[0,0,0] = 1.
            kernel = a*(X+Y)/root
        else:
            length = np.sqrt(x*x+y*y+z*z)
            ratio = np.exp(-length)
            length[0,0,0] = 1.
            kernel = (x*x+y*y)/(2*length)
        V,C = np.sum(phi*kernel),np.sum(phi*kernel*ratio)
        g = ((1+V)**2-C**2)**(-1.5)-(1+V)**(-3)
        assert V>C>0 and g>0
        return np.array([V,C,g])
    target = model(None)
    result = []
    for a in (8,16,32,64,None):
        row = model(a)
        if a==64:
            assert np.max(np.abs(row/target-1))<.01
        result.append(dict(zip(("variance","covariance","gap"),
                               [float(f"{v:.6g}") for v in row]), lag=a or "limit"))
    return result


if __name__ == "__main__":
    seed = 205946
    rng = np.random.default_rng(seed)
    out = {"seed":seed,"clipping":clipping(rng),"exponents":exponents(),
           "tree_edges":sum(tree(n) for n in (2,4,6)),
           "angular_comparisons":angular(rng),"fixed_grid":fourier(),
           "implicit_derivatives":implicit_window(),
           "scope":"Finite algebra and numerical quadrature","status":"passed"}
    print(json.dumps(out,indent=2,sort_keys=True))
