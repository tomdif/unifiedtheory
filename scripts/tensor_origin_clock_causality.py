"""Exact contact and clock-speed tests for the reference-clock exchange of section 144."""

import sympy as sp


def check():
    h,r,v,s = sp.symbols('h r v s',real=True)
    time,space = sp.symbols('omega_squared k_squared',nonzero=True)
    alpha,beta,gamma,c,b,stiff = sp.symbols('alpha beta gamma c b lambda',positive=True)
    angular = h-2*v+s*r+r**2/2
    tt = time**2*angular/(2*(space-time))
    instant = time*(c*r**2-beta*v+gamma*s*r)+space*(gamma-alpha)*r**2
    retarded = space**2*angular/(2*(space-time))
    contact = sp.collect(sp.cancel(tt+instant-retarded),time)
    c2 = sp.expand(contact).coeff(time)
    c0 = sp.expand(contact).coeff(space)
    expected = -h/2+(1-beta)*v+(gamma-sp.Rational(1,2))*s*r+(c-sp.Rational(1,4))*r**2
    assert sp.expand(c2-expected)==0
    assert sp.expand(c0).coeff(r,2)==gamma-alpha-sp.Rational(1,4)

    def direction(q,n):
        q,n = sp.diag(*q),sp.Matrix(n)
        k2 = n.dot(n)
        return {r:n.dot(q*n)/k2,v:n.dot(q*q*n)/k2,s:q.trace(),
                h:(q*q).trace()-q.trace()**2/2}
    dz = direction((1,-1,0),(0,0,1))
    dx = direction((1,-1,0),(1,0,0))
    diagonal = direction((1,-1,0),(1,1,0))
    tx = direction((1,0,0),(1,0,0))
    tz = direction((1,0,0),(0,0,1))
    equations = [c2.subs(diagonal)-c2.subs(dz),c2.subs(dx)-c2.subs(dz),
                 c2.subs(tx)-c2.subs(tz),sp.expand(c0).coeff(r,2)]
    selected = sp.solve(equations,(alpha,beta,gamma,c),dict=True)
    assert selected==[{alpha:sp.Rational(1,4),beta:1,gamma:sp.Rational(1,2),c:sp.Rational(1,4)}]

    scalar = (gamma*(space*r+time*s)+2*c*time*r)**2/(2*(stiff*space-2*c*time))
    j0 = time*space*(v-r**2)/(2*(b*space-time/(2*alpha+stiff)))
    ji = time**2*(h+s**2/2-v)/(2*(b*space-time/(2*beta)))
    # The leading omega² piece is its quotient coefficient, independent of the retarded boundary convention.
    contacts = [sp.limit(f/time,time,sp.oo) for f in (instant,scalar,j0,ji,tt)]
    assert sp.simplify(sum(contacts[:-1])+beta*(h+s**2/2)+gamma**2*s**2/(4*c))==0
    assert sp.simplify(contacts[-1].subs(dz)-contacts[-1].subs(dx))==-sp.Rational(3,4)
    print('Four causal contact equations select',selected[0])
    print('Finite-stiffness transverse quadrupole directional jump in the omega² coefficient:',-sp.Rational(3,4))
    print('Auxiliary unity-speed relation beta−alpha−c at selected values:',(beta-alpha-c).subs(selected[0]))


if __name__=='__main__':
    check()
