"""Exact tree test of a common local strain weight for electric and curl energies."""
from itertools import permutations

import sympy as s


def sym(matrix):
    return (matrix+matrix.T)/2


def cross(k):
    x,y,z = k
    return s.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])


def legs(cosine, sine, boost, outgoing):
    gamma = 1/s.sqrt(1-boost**2)
    lorentz = s.eye(4)
    lorentz[0,0] = lorentz[1,1] = gamma
    lorentz[0,1] = lorentz[1,0] = boost*gamma
    y = s.Matrix([0,1,0])
    result = []
    for site in range(4):
        sign = 1 if site<2 else -1
        side = (-1)**site
        normal = s.Matrix([0,0,1]) if site<2 else s.Matrix([sine,0,cosine])
        tangent = s.Matrix([1,0,0]) if site<2 else s.Matrix([cosine,0,-sine])
        helicity = 1 if site<2 else outgoing[site-2]
        momentum = sign*lorentz*s.Matrix([1,*(side*normal)])
        polar = lorentz*s.Matrix([0,*(tangent+s.I*sign*side*helicity*y)])
        polar -= momentum*polar[0]/momentum[0]
        q = polar[1:,:]*polar[1:,:].T/2
        p = -s.I*momentum[0]*q
        magnetic = s.I*cross(momentum[1:,:])*q
        result.append((momentum,q,p,magnetic))
    return result


def bare_pair(first,second):
    k,a,e,b = first
    l,c,f,h = second
    total = k+l
    spatial = total[1:,:]
    force = e*f.T+f*e.T+b*h.T+h*b.T
    electric = 2*(a*f+c*e)
    magnetic = 2*(a*h+c*b)
    rho = force.trace()/2
    flux = -sum((e[:,i].cross(h[:,i])+f[:,i].cross(b[:,i])
                 for i in range(3)),s.zeros(3,1))
    jq = sym(force+s.I*cross(spatial)*magnetic)-s.Rational(17,8)*rho*s.eye(3)
    jp = sym(electric)
    return total,jq,jp,rho,flux


def spin_improvement(first,second):
    p,a,_,_ = first
    q,b,_,_ = second
    return (q[0]-p[0])*(a*b-b*a)*(p+q)[1:,:]


def pair(first,second,density_improvement=0,current_improvement=0):
    total,jq,jp,rho,flux = bare_pair(first,second)
    spatial = total[1:,:]
    size = spatial.dot(spatial)
    plane = s.eye(3)-spatial*spatial.T/size
    def tt(matrix):
        projected = plane*matrix*plane
        return projected-plane*projected.trace()/2
    normal_density = rho+density_improvement*(first[1]*spatial).dot(second[1]*spatial)
    qnormal = normal_density*plane/(4*size)
    flux += current_improvement*spin_improvement(first,second)
    pnormal = s.I*(spatial*flux.T+flux*spatial.T-spatial.dot(flux)*(s.eye(3)-plane))/size
    return total,(tt(jq),tt(jp)),(jq,jp),(qnormal,pnormal)


def contract(a,b):
    return (a.T*b).trace()


def check_vertex(first,second,soft_q,soft_p,jq,jp):
    # Evaluate the cubic polynomial itself, without using its current formula.
    momentum = -first[0]-second[0]
    soft = momentum,soft_q,soft_p,s.I*cross(momentum[1:,:])*soft_q
    legs = [first,second,soft]
    coefficient = 0
    for i,j,k in permutations(range(3)):
        _,a,_,_ = legs[i]
        _,_,e,b = legs[j]
        _,_,f,h = legs[k]
        weight = a-s.Rational(17,16)*a.trace()*s.eye(3)
        coefficient += (weight*(e*f.T+b*h.T)).trace()
    assert s.expand(coefficient-contract(soft_q,jq)-contract(soft_p,jp)) == 0


def tree(external,density_improvement=0,current_improvement=0):
    local = 0
    trace_local = 0
    for i,j,k,l in permutations(range(4)):
        _,a,_,_ = external[i]
        _,b,_,_ = external[j]
        _,_,e,f = external[k]
        _,_,g,h = external[l]
        local += (a*b*(e*g.T+f*h.T)).trace()
        trace_local += (a*b).trace()*(e*g.T+f*h.T).trace()
    exchanges = []
    normal = 0
    for i,j,k in ((1,2,3),(2,1,3),(3,1,2)):
        total,(lq,lp),jl,nl = pair(external[0],external[i],density_improvement,current_improvement)
        _,(rq,rp),jr,nr = pair(external[j],external[k],density_improvement,current_improvement)
        freq,spatial = total[0],total[1:,:]
        size = spatial.dot(spatial)
        invq = (lq+s.I*freq*lp)/(size-freq**2)
        invp = (size*lp-s.I*freq*lq)/(size-freq**2)
        exchanges.append(s.factor(contract(rq,invq)+contract(rp,invp)))
        # Eliminating physical momentum before sewing must give the same
        # result, including its instantaneous projected momentum contact.
        lagrange = (contract(rp,lp)+contract(rq-s.I*freq*rp,lq+s.I*freq*lp)/(size-freq**2))
        assert s.factor(exchanges[-1]-lagrange) == 0
        check_vertex(external[0],external[i],nr[0],nr[1],*jl)
        check_vertex(external[j],external[k],nl[0],nl[1],*jr)
        normal += size*contract(nl[0],nr[0])+contract(nl[1],nr[1])
        normal += sum(contract(x,y) for x,y in [*zip(jl,nr),*zip(jr,nl)])
    return s.factor(local),s.factor(trace_local),exchanges,s.factor(normal)


def spatial_pole():
    waves = legs(s.Rational(7,25),s.Rational(24,25),s.Rational(5,3),(1,1))
    k,lq,lp,lr,lj = bare_pair(waves[0],waves[2])
    _,rq,rp,rr,rj = bare_pair(waves[1],waves[3])
    freq,n = k[0],k[1:,:]
    assert n.dot(n) == 0 and freq != 0
    for i in (1,3):
        other = (waves[0][0]+waves[i][0])[1:,:]
        assert other.dot(other) != 0
    def kk(matrix):
        return n.dot(matrix*n)
    # Multiply the t channel by |k|^4 before taking the complex limit.
    # |k|^4 times the TT bilinear tends to (k.A.k)(k.B.k)/2.
    coefficient_in_density = s.symbols('c')
    gl = (waves[0][1]*n).dot(waves[2][1]*n)
    gr = (waves[1][1]*n).dot(waves[3][1]*n)
    assert s.simplify(kk(lp)+2*s.I*freq*gl) == s.simplify(kk(rp)-2*s.I*freq*gr) == 0
    normal = -n.dot(lj)*n.dot(rj)
    normal -= ((rr+coefficient_in_density*gr)*kk(lq)+(lr+coefficient_in_density*gl)*kk(rq))/4
    normal += s.I*(n.dot(rj)*kk(lp)-n.dot(lj)*kk(rp))
    exchange = -(kk(rq)*kk(lq)+s.I*freq*(kk(rq)*kk(lp)-kk(rp)*kk(lq)))/(2*freq**2)
    coefficient = s.simplify(normal-exchange)
    assert s.factor(coefficient-(1+coefficient_in_density/4)*freq**2*(rr*gl+lr*gr)) == 0
    assert coefficient.subs(coefficient_in_density,0) == s.Rational(1062882,66015625)
    assert coefficient.subs(coefficient_in_density,-4) == 0
    print("Unphysical spatial pole: coefficient of 1/|k|^4 =",coefficient)

    waves = legs(s.Rational(7,25),s.Rational(24,25),s.Rational(5,3),(-1,-1))
    _,lq,lp,lr,lj = bare_pair(waves[0],waves[2])
    _,rq,rp,rr,rj = bare_pair(waves[1],waves[3])
    assert lr == rr == 0 and lj == rj == s.zeros(3,1)
    gl = (waves[0][1]*n).dot(waves[2][1]*n)
    gr = (waves[1][1]*n).dot(waves[3][1]*n)
    spin = s.symbols('s')
    jl = spin*spin_improvement(waves[0],waves[2])
    jr = spin*spin_improvement(waves[1],waves[3])
    assert n.dot(jl) == n.dot(jr) == 0
    scalar = coefficient_in_density**2*gl*gr/8
    scalar += coefficient_in_density*(gr*lq.trace()+gl*rq.trace())/4
    shift = 2*jl.dot(jr)+2*s.I*(jl.dot(rp*n)-jr.dot(lp*n))
    flip = s.factor((scalar+shift)/(gl*gr))
    assert s.factor(flip-(coefficient_in_density*(coefficient_in_density+16)/8+8*spin**2))==0
    assert flip.subs({coefficient_in_density:-4,spin:s.Rational(1,2)}) == -4
    print("Reversed channel, simple spatial pole / G_L G_R:",flip)


if __name__ == '__main__':
    rows = []
    for speed in (s.Rational(3,5),s.Rational(5,13),s.Rational(8,17),s.Rational(7,25)):
        for outgoing in ((-1,-1),(1,1)):
            waves = legs(s.Rational(4,5),s.Rational(3,5),speed,outgoing)
            local,trace_local,exchange,normal = tree(waves)
            value = s.factor(local+normal-sum(exchange))
            if outgoing == (-1,-1):
                assert local == trace_local == normal == 0 and exchange == [0,0,0]
            else:
                rows.append([local,trace_local,1,normal-sum(exchange)])
                print("boost",speed,"preserved quartic",value,"=",float(value))
    matrix = s.Matrix(rows)
    prime = 1009
    def mod(entry):
        numerator,denominator = s.fraction(entry)
        return int(numerator)*pow(int(denominator),-1,prime) % prime
    reduced = matrix.applyfunc(mod)
    residue = int(reduced.det()) % prime
    print(f"common row-weight quartic fit: determinant mod {prime} = {residue}")
    assert residue == 932
    spatial_pole()
    for outgoing in ((-1,-1),(1,1)):
        waves = legs(s.Rational(4,5),s.Rational(3,5),s.Rational(3,5),outgoing)
        local,_,exchange,corrected = tree(waves,-4)
        value = s.factor(local+corrected-sum(exchange))
        if outgoing == (-1,-1):
            assert value == -s.Rational(4012686612,7356675625)
        print("density-improved finite angle",outgoing,value)
