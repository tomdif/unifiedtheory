"""An exact local ground space for a finite elapsed-area interval and radial shape."""

import numpy as np
from scipy.linalg import eigvalsh
from scipy.integrate import solve_ivp


def radial_register(cells, hbar):
    spacing = 2.4/cells
    r = (np.arange(cells)+.5)*spacing
    weights = np.sinh(r)*spacing
    interior = np.sinh(np.arange(1,cells)*spacing)/spacing
    diagonal = np.r_[0, interior]+np.r_[interior, 2*np.sinh(2.4)/spacing]
    off = -interior/np.sqrt(weights[:-1]*weights[1:])
    kinetic = hbar*hbar*(np.diag(diagonal/weights)+np.diag(off,1)+np.diag(off,-1))
    return r,weights,kinetic


def check_area_ground():
    hbar, momentum, strength = .24, 1.31, .93
    r,weight,kinetic = radial_register(12,hbar)
    dims = len(r)
    eye = np.eye(dims)
    shape = np.sinh(r)**2
    first,last = -.2,.45
    initial = np.sqrt(weight)*np.exp(-((r-.62)/.24)**2)
    initial /= np.linalg.norm(initial)
    def hamiltonian(u,k):
        return k*eye/4+(kinetic+strength*np.exp(2*u)*np.diag(shape))/k

    def history(count,k,assemble=False):
        d = (last-first)/count
        states = [initial.astype(complex)]
        change = 0.
        if assemble:
            rows = np.zeros((dims*count,dims*(count+1)),complex)
        for j in range(count):
            u = first+(j+.5)*d
            matrix = hamiltonian(u,k)
            z = d*matrix/(2*hbar)
            before,after = eye-1j*z, eye+1j*z
            old = states[-1]
            states.append(np.linalg.solve(after,before@old))
            slope = eye/2-matrix/k
            change += d*(1-np.vdot(old,np.linalg.solve(eye+z@z,slope@old)).real)
            if assemble:
                rows[j*dims:(j+1)*dims,j*dims:(j+1)*dims] = -before
                rows[j*dims:(j+1)*dims,(j+1)*dims:(j+2)*dims] = after
        if assemble:
            rates = np.repeat(.7+.4*np.cos(np.arange(count)),dims)
            energies = eigvalsh(rows.conj().T@(rates[:,None]*rows))
            gap = energies[dims]
            assert np.sum(abs(energies)<1e-10)==dims
            assert gap >= 4*min(rates)*np.sin(np.pi/(2*(count+1)))**2-2e-13
            hist = np.asarray(states).ravel()/np.sqrt(count+1)
            assert np.linalg.norm(rows@hist)<2e-14
            print(f"Finite positive parent: {dims} exact zero modes, gap {gap:.8f}, "
                  f"selected history residual {np.linalg.norm(rows@hist):.2g}")
        return np.asarray(states),change

    history(9,momentum,True)
    def rhs(u,y):
        return -1j*hamiltonian(u,momentum)@y/hbar
    sol = solve_ivp(rhs,(first,last),initial.astype(complex),method='DOP853',
                    rtol=1e-12,atol=2e-14)
    assert sol.success
    errors = []
    for count in (30,60,120):
        states,change = history(count,momentum)
        errors.append(np.linalg.norm(states[-1]-sol.y[:,-1]))
    assert errors[2]<errors[1]/3.8 and errors[1]<errors[0]/3.8
    dk = .00001
    hi,_ = history(count,momentum+dk)
    lo,_ = history(count,momentum-dk)
    measured = last-first+np.vdot(states[-1],-1j*hbar*(hi[-1]-lo[-1])/(2*dk)).real
    np.testing.assert_allclose(change,measured,atol=4e-8)
    assert change>.75*(last-first)
    old,new = (np.vdot(v,shape*v).real for v in (states[0],states[-1]))
    assert abs(old-new)>.05
    print(f"Conditional shape energy observable {old:.7f} to {new:.7f}; log-volume change "
          f"{measured:.8f}; continuum evolution errors {errors}")


def check_two_clock_square():
    # Four readings (0,0), (1,0), (0,1), (1,1) of two clocks reading the
    # same shape. Keep a smaller radial mesh to resolve the weak holonomy.
    hbar,k = .35,1.1
    r,_,kinetic = radial_register(6,hbar)
    shape = np.diag(np.sinh(r)**2)
    eye = np.eye(len(r))
    comm = kinetic@shape-shape@kinetic
    det = np.prod(np.diag(comm,1)[::2])**2
    np.testing.assert_allclose(np.linalg.det(comm),det,rtol=1e-13)
    def update(u,step):
        h = (k*eye/4+(kinetic+np.exp(2*u)*shape)/k)/2
        return np.linalg.solve(eye+1j*step*h/(2*hbar),eye-1j*step*h/(2*hbar))
    gaps = []
    steps = (.115,.07,.04,.022,.011,.0055)
    for step in steps:
        left,right = update(-.2,step),update(.45,step)
        difference = left@right-right@left
        assert np.linalg.matrix_rank(difference)==len(r)
        holonomy = (left@right).conj().T@(right@left)
        angles = abs(np.angle(np.linalg.eigvals(holonomy)))
        exact_gap = 4*np.sin(min(angles)/8)**2
        rows = np.block([[-left,eye,0*eye,0*eye],[-right,0*eye,eye,0*eye],
                         [0*eye,-right,0*eye,eye],[0*eye,0*eye,-left,eye]])
        direct = np.linalg.svd(rows,compute_uv=False)[-1]**2
        np.testing.assert_allclose(direct,exact_gap,rtol=2e-8)
        gaps.append(exact_gap)
    print("Two local readings of one radial shape: no ground at zero; "
          f"unitary-link square gaps {[float(f'{v:.5g}') for v in gaps]}")
    assert abs(np.log(gaps[-1]/gaps[-2])/np.log(steps[-1]/steps[-2])-4)<.05


if __name__=='__main__':
    check_area_ground()
    check_two_clock_square()
