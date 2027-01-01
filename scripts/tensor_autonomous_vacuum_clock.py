"""A static gapped oscillator Hamiltonian drives an unmeasured spatial register."""
import numpy as np
import scipy.linalg as la
from scipy.special import roots_hermite, eval_hermite, gammaln


def quadratures(cutoff):
    # Rectangular output retains the first level above the variational cutoff.
    low=np.zeros((cutoff+2,cutoff+1))
    up=low.copy()
    for n in range(cutoff+1):
        up[n+1,n]=np.sqrt(n+1)
        if n:
            low[n-1,n]=np.sqrt(n)
    return (low+up)/np.sqrt(2), (low-up)/np.sqrt(2),np.eye(cutoff+2,cutoff+1)


def clifford_ground():
    x=np.array([[0,1],[1,0]])
    y=np.array([[0,-1j],[1j,0]])
    z=np.diag([1.,-1.])
    def cliff(i,op):
        factors=[z if j<i else (op if j==i else np.eye(2)) for j in range(3)]
        return np.kron(np.kron(factors[0],factors[1]),factors[2])
    alpha=[cliff(i,y) for i in range(3)]
    beta=[cliff(i,x) for i in range(3)]
    e=np.array([[1.04,.15,.04],[-.08,.82,.14],[.02,-.09,1.15]])
    spin=sum(-1j*alpha[i]@beta[a]*e[a,i] for a in range(3) for i in range(3))
    eigen=la.eigvalsh(spin)
    frequencies=la.svdvals(e)
    np.testing.assert_allclose(eigen[0]+sum(frequencies),0,atol=4e-15)
    np.testing.assert_allclose(eigen[1]-eigen[0],2*min(frequencies))
    return eigen[1]-eigen[0]


def compressed_window(cutoff,width):
    x,w=roots_hermite(100)
    k=np.arange(cutoff+1)
    orthogonal=np.array([eval_hermite(i,x)*np.exp(-(i*np.log(2)+gammaln(i+1))/2) for i in k])
    return (orthogonal*(w*np.exp(-x**2/width**2)/(width*np.sqrt(np.pi))))@orthogonal.T


def run():
    gap=clifford_ground()
    sites,cutoff=11,19
    q,p,identity=quadratures(cutoff)
    angle=2*np.pi*np.arange(sites)/sites
    slow_d=(np.roll(np.eye(sites),-1,axis=0)-np.roll(np.eye(sites),1,axis=0))/(4*np.pi/sites)
    slow_p=-1j*slow_d
    cells=[]
    vacua=[]
    potentials=[]
    velocities=[]
    ground_bias=[]
    width=.75
    mask=compressed_window(cutoff,width)
    for u in angle:
        stiffness=1+.18*np.cos(u)
        shift=.35+.21*np.sin(u)
        force=stiffness*q-shift*identity
        # Exact positive Dirac square in the favorable spin sector after
        # projection of the *output* onto capacity+1.
        fast=p.T@p+force.T@force-stiffness*np.eye(cutoff+1)
        eig,vec=la.eigh(fast)
        ground=vec[:,0]*np.sign(vec[0,0])
        np.testing.assert_allclose(ground@q[:-1]@ground,shift/stiffness,atol=3e-10)
        assert eig[1]-eig[0]>1.5
        cells.append(fast)
        ground_bias.append(eig[0])
        vacua.append(ground[:,None])
        potentials.append((.24*np.cos(u)-.07)*mask)
        velocities.append(q[:-1])
    embedding=la.block_diag(*vacua)
    pin=la.block_diag(*cells)
    momentum=np.kron(slow_p,np.eye(cutoff+1))
    speed=la.block_diag(*velocities)
    slow=(speed@momentum+momentum@speed)/2+la.block_diag(*potentials)
    compressed=embedding.T@slow@embedding
    time=1.8
    target=embedding@la.expm(-1j*time*compressed)
    errors=[]
    for scale in (4,16,64,256):
        eig,vec=la.eigh(scale*pin+slow)
        propagated=vec@(np.exp(-1j*time*eig)[:,None]*(vec.conj().T@embedding))
        errors.append(la.norm(propagated-target,2))
    current=la.norm(compressed@np.diag(np.sin(angle))-np.diag(np.sin(angle))@compressed)
    assert errors[-1]<errors[0]/42 and current>.35
    print(f'Clifford-oscillator gap {gap:.6f}, maximum finite fast-vacuum energy {max(ground_bias):.3g}')
    print(f'autonomous spatial transfer errors {errors}, slow-register current {current:.6f}')


if __name__=='__main__':
    run()
