"""Two local clock advances acting on three tagged laboratories and a physical energy."""
import itertools
import numpy as np


def interchange(x, edge):
    x = list(x)
    x[edge],x[edge+1] = x[edge+1],x[edge]
    return tuple(x)


def parity(x):
    return sum(x[i] > x[j] for i in range(3) for j in range(i+1,3)) % 2


def main():
    clocks = [(u,v,c) for u,v in itertools.product(range(2), repeat=2)
              for c in itertools.permutations(range(3)) if (u+v)%2 == parity(c)]
    lookup = {clock:j for j,clock in enumerate(clocks)}
    levels = 3*len(clocks)
    gates = []
    bind = np.zeros(levels)
    for edge in (0,1):
        op = np.zeros((levels,levels))
        for j,(u,v,c) in enumerate(clocks):
            next_clock = ((1-u,v) if edge==0 else (u,1-v)) + (interchange(c,edge),)
            k = lookup[next_clock]
            for site in range(3):
                site_after = interchange(range(3),edge)[site]
                op[3*k+site_after,3*j+site] = 1
                bind[3*j+site] = int(c[site]!=0)
        np.testing.assert_array_equal(op@op,np.eye(levels))
        gates.append(op)
    s,t = gates
    hist = np.eye(levels) - .5*(s+t)
    encoding = np.zeros((levels,3))
    for j,(_,_,c) in enumerate(clocks):
        for home in range(3):
            encoding[3*j+c.index(home),home]=1/np.sqrt(12)
    np.testing.assert_allclose(encoding.T@encoding,np.eye(3),atol=1e-14)
    np.testing.assert_allclose(hist@encoding,0.,atol=1e-14)
    np.testing.assert_allclose(np.linalg.eigvalsh(hist)[:4],[0,0,0,1-np.cos(np.pi/6)],atol=2e-14)
    parent = hist+np.diag(bind)
    es,ev = np.linalg.eigh(parent)
    ground = ev[:,0]*np.sign(ev[:,0]@encoding[:,0])
    np.testing.assert_allclose(ground,encoding[:,0],atol=5e-14)
    np.testing.assert_allclose(es[:2],[0.,1-np.cos(np.pi/6)],atol=2e-14)
    density = ground.reshape(12,3)**2
    for reading in itertools.product(range(2),repeat=2):
        chosen = [j for j,c in enumerate(clocks) if c[:2]==reading]
        np.testing.assert_allclose(density[chosen].sum(axis=0),[1/12]*3,atol=2e-14)

    # External operations act on the physically conditioned root state. The
    # unconditioned stationary ground is fixed individually by both gates.
    init = np.zeros(levels); init[3*lookup[(0,0,(0,1,2))]]=1.
    rod_site = lambda state: (abs(state.reshape(12,3))**2).sum(axis=0)
    clock_read = lambda state: clocks[np.argmax(abs(state))//3]
    print(f"Ground multiplicity before/after binding: 3/1; exact gap {es[1]:.9f}")
    for ordering, state in (("12 then 23",t@s@init),("23 then 12",s@t@init)):
        print(f"{ordering}: counters/markers {clock_read(state)}, physical site energy {rod_site(state)}")
    np.testing.assert_allclose(np.linalg.norm(rod_site(t@s@init)-rod_site(s@t@init),1),2)
    for epsilon in (.05,.2,.55,np.pi):
        a,b = (1+np.exp(-1j*epsilon))/2, (1-np.exp(-1j*epsilon))/2
        p,q = a*np.eye(levels)+b*s, a*np.eye(levels)+b*t
        first, second = q@p@init,p@q@init
        amplitude = np.linalg.norm(first-second)
        probability = np.linalg.norm(rod_site(first)-rod_site(second),1)/2
        np.testing.assert_allclose(amplitude,np.sqrt(2)*np.sin(epsilon/2)**2,atol=2e-14)
        np.testing.assert_allclose(probability,np.sin(epsilon/2)**4,atol=2e-14)
        print(f"Pulse {epsilon:.4f}: order amplitude {amplitude:.8f}, rod TV distance {probability:.8f}")

    # A different experiment uses clock-only unitaries to select coherent
    # readings on the original true stationary ground; no initial projection.
    croot = np.eye(12)[:,lookup[(0,0,(0,1,2))]]
    rod_gates, clock_gates = [], []
    for j, gate in enumerate(gates):
        r = np.eye(3)[:,interchange(range(3),j)]
        # Each joint swap is a tensor product in clock x physical-site space.
        c = np.trace(gate.reshape(12,3,12,3).transpose(0,2,1,3)@r.T,axis1=2,axis2=3)/3
        np.testing.assert_allclose(gate,np.kron(c,r))
        rod_gates.append(r)
        clock_gates.append(c)
    shift = rod_gates[1]@rod_gates[0]
    generator = (shift-shift.T)/(2j)
    phase, vecs = np.linalg.eig(shift)
    momentum = vecs@np.diag(np.angle(phase))@vecs.conj().T
    np.testing.assert_allclose(generator,3*np.sqrt(3)/(4*np.pi)*momentum,atol=2e-14)
    link = np.array([1.,1.,0.])/np.sqrt(2)
    marker_state = ground.reshape(12,3)
    for epsilon in (.1,.03,.01):
        a,b = (1+np.exp(-1j*epsilon))/2, (1-np.exp(-1j*epsilon))/2
        cs,ct = [a*np.eye(12)+b*c for c in clock_gates]
        rs,rt = [a.conjugate()*np.eye(3)+b.conjugate()*r for r in rod_gates]
        left = np.conj(ct@cs@croot)@marker_state
        right = np.conj(cs@ct@croot)@marker_state
        for actual, pred in ((left,rt@rs[:,0]), (right,rs@rt[:,0])):
            np.testing.assert_allclose(np.vdot(actual,actual),1/12,atol=2e-14)
            np.testing.assert_allclose(np.sqrt(12)*actual,pred,atol=2e-14)
        reading = 12*(abs(link@left)**2-abs(link@right)**2)
        np.testing.assert_allclose(reading/epsilon**2,.25,rtol=.01)
        print(f"Coherent clock pulse {epsilon:.3f}: local link shift / ε² "
              f"{reading/epsilon**2:.8f}, clock probability 1/12")


if __name__ == "__main__":
    main()
