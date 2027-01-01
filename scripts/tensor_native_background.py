"""Static forces and translated vacua of the original collective-spin parent."""
import numpy as np
import scipy.linalg as la
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh

from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators


def cutoff_comparison():
    # Two sites and two flavors. The antisymmetric combination of the first
    # flavor is normal. One padding sector gives all quadratic boundary terms.
    cutoff = 5
    states, oscillator = finite_operators(4,2,None,cutoff+1)
    occupations = np.array(states).reshape(-1,2,2).sum(axis=2)
    number = occupations.sum(axis=1)
    inside = np.flatnonzero(number<=cutoff)
    driven = np.array([.63,.29,-.41,.17])
    def slow(ann,capacity):
        pos = [(a+a.T)/np.sqrt(2) for a in ann]
        vel = [(a-a.T)/np.sqrt(2) for a in ann]
        f = sum(.2*(q@q)-.5*(p@p)-j*q for q,p,j in zip(pos,vel,driven))
        for i in range(2):
            diff = pos[i]-pos[2+i]
            f += .27*(diff@diff)
        if capacity:
            f += sp.diags(np.sum(.2*occupations/capacity+.4*occupations**3/capacity**2,axis=1))
        return f[inside][:,inside].toarray()
    normal = (oscillator[0]-oscillator[2])/np.sqrt(2)
    fast = (normal.T@normal)[inside][:,inside].toarray()
    columns = []
    for n in range(cutoff+1):
        rows = np.flatnonzero(number[inside]==n)
        local = la.null_space(fast[np.ix_(rows,rows)],rcond=1e-11)
        block = np.zeros((len(inside),local.shape[1]))
        block[rows] = local
        columns.append(block)
    physical = np.hstack(columns)
    projection = physical@physical.T
    canonical = slow(oscillator,None)
    leakage = (np.eye(len(inside))-projection)@canonical@np.hstack(columns[:-2])
    gram = leakage.T@leakage
    np.testing.assert_allclose(gram,gram[0,0]*np.eye(len(gram)),atol=4e-13)
    assert gram[0,0]>.1
    reference = physical.T@canonical@physical
    changes = []
    for capacity in (16,32,64,128,256):
        spin_states,ann = finite_operators(4,2,capacity,cutoff+1)
        assert spin_states==states
        local_weights = np.array([np.prod(1-np.arange(n)/capacity)**(-.5) for n in range(cutoff+2)])
        weights = np.prod(local_weights[occupations],axis=1)
        for i,letter in enumerate(ann):
            scaled = sp.diags(1/weights)@letter.T@sp.diags(weights)
            expected = oscillator[i].T@sp.diags(1-occupations[:,i//2]/capacity)
            defect = (scaled-expected).toarray()
            np.testing.assert_allclose(defect,0,atol=2e-14)
        spin = slow(ann,capacity)
        embedding = weights[inside,None]*physical
        gram = embedding.T@embedding
        iso,root = la.polar(embedding)
        projector = iso@iso.T
        error = la.solve(gram,embedding.T@spin@embedding,assume_a='pos')-reference
        normal_leak = (np.eye(len(inside))-projection)@canonical@physical
        similarity = weights[inside]
        conjugated = spin*similarity[None,:]/similarity[:,None]
        prediction = projector@(similarity[:,None]*((conjugated-canonical)@physical+normal_leak))
        np.testing.assert_allclose(prediction,embedding@error,atol=2e-12)
        np.testing.assert_allclose(root@root,gram,atol=3e-13)
        polar_error = la.norm(iso.T@spin@iso-reference,2)
        bound = 2*(la.norm(gram,2)/la.eigvalsh(gram)[0])*la.norm(error,2)
        assert polar_error<=bound
        changes.append(polar_error)
    assert max(np.array(changes[1:])/changes[:-1]) < .55
    print("Driven physical-compression errors at capacities 16 to 256:",changes)
    print("Squared normal leakage per normalized input:",float(leakage[:,0]@leakage[:,0]))


def raw_spin_ground():
    # No total-occupation cutoff: both sites carry their complete 28-state block.
    constraints = thin_carrier_constraint()
    fast,slow,states = finite_parent(2,constraints)
    _,ann = finite_operators(12,6,2,4)
    profile = np.tile([1.,1.,1.,0.,0.,0.],2)/np.sqrt(3)
    force = sum(a*(op+op.T)/np.sqrt(2) for a,op in zip(profile,ann)).tocsr()
    parent = sp.csr_matrix(4*fast+slow)
    parity = (-1.)**np.sum(states,axis=1)
    def ground(load):
        values,vectors = eigsh(parent-load*force,k=1,which='SA',tol=1e-12,
                               v0=np.linspace(.9,1.1,len(states)))
        return values[0],vectors[:,0]
    energy,plus = ground(.36)
    minus_energy,minus = ground(-.36)
    np.testing.assert_allclose(energy,minus_energy,atol=1e-11)
    np.testing.assert_allclose(abs(minus@(parity*plus)),1.,atol=1e-11)
    moment = plus@(force@plus)/2
    slope = (ground(.3601)[0]-ground(.3599)[0])/.0002
    np.testing.assert_allclose(slope,-2*moment,atol=2e-8)
    assert moment > .05 and abs(plus@minus) < .98
    print(f"784-state ground, displacement/site {moment:.8f}, opposite-load overlap {abs(plus@minus):.8f}")


def soft_mode():
    # Independent Gaussian integration of the homogeneous-mode overlap. The
    # relative coordinate is centered to keep the integral stable at large L.
    from scipy.integrate import quad
    for length in (8,32,96):
        r = length**-4
        vol = length**3
        direction = .45
        precision = np.sqrt(r)*vol
        norm = (precision/np.pi)**.25
        def wave(x,center):
            return norm*np.exp(-precision*(x-center)**2/2)
        overlap = quad(lambda x: wave(x,direction)*wave(x,-direction),
                       -np.inf,np.inf,epsabs=1e-14)[0]
        np.testing.assert_allclose(overlap,np.exp(-length*direction**2),rtol=1e-9)
        np.testing.assert_allclose(-vol*r*direction**2/2,-direction**2/(2*length))
    print("Opposite-load overlap and absolute energy shift checked by zero-mode integration")


if __name__=="__main__":
    cutoff_comparison()
    raw_spin_ground()
    soft_mode()
