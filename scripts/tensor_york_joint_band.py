"""A positive joint quantum Hamiltonian for a volume register and one canonical shape pair."""
import numpy as np


VOLUMES = np.array([.55,1.2])


def entries(x,p,gap):
    # One homogeneous hyperbolic shear chart with a fixed cyclic momentum.
    # Sines extend its local position and momentum ports smoothly around the torus.
    shear = (np.sin(p)**2+.7*np.exp(-2*np.sin(x)))/2
    energy = shear[...,None]/(6*VOLUMES)+1.2**2*VOLUMES/9
    vac = np.exp(-6*energy)
    vac /= np.linalg.norm(vac,axis=-1,keepdims=True)
    return gap*(np.eye(2)-vac[...,None]*vac[...,None,:])+np.diag(4*VOLUMES/3)


def low(x,p,gap):
    vals, vecs = np.linalg.eigh(entries(x,p,gap))
    return vals[0], vecs[:,0]


def velocity(n,gap):
    hbar = 2*np.pi/n
    x = hbar*np.arange(n)
    p = x.copy()
    j, k = round(.45/hbar), round(.72/hbar)
    def wrap(v):
        return (v+np.pi)%(2*np.pi)-np.pi
    blank = np.exp(-wrap(x)**2/(2*hbar))
    blank /= np.linalg.norm(blank)
    packet = np.roll(blank,j)*np.exp(1j*k*x)
    op_packet = [np.sin(x)*packet, np.fft.ifft(np.sin(p)*np.fft.fft(packet))]
    xc, pc = x[j],p[k]
    _, ground = low(xc,pc,gap)
    total = np.zeros(2,dtype=complex)
    norm = 0.
    for a in range(n):
        shape = np.roll(blank,a)
        overlaps = np.fft.fft(shape*packet)
        symbol = np.einsum("i,...ij,j->...",ground,entries(x[a],p,gap),ground)
        for j, operated in enumerate(op_packet):
            total[j] += np.sum(overlaps.conj()*np.fft.fft(shape*operated)*symbol)/n
        norm += np.vdot(overlaps,overlaps).real/n
    assert abs(norm-1.)<1e-12
    measured = -2*total.imag/hbar
    d = 1e-5
    exact = np.array([(low(xc,pc+d,gap)[0]-low(xc,pc-d,gap)[0])*np.cos(xc),
                      (low(xc-d,pc,gap)[0]-low(xc+d,pc,gap)[0])*np.cos(pc)])/(2*d)
    return measured, exact


def main():
    errors = []
    for n in (65,129,257,513,1025):
        measured, target = velocity(n,1.5)
        errors.append(np.max(abs(measured-target)))
        print(f"slow dimension {n}, joint quantum rates {measured}, "
              f"lowest-band canonical rates {target}, max error {errors[-1]:.8f}")
    assert min(abs(target))>.005
    assert max(np.array(errors[1:])/errors[:-1])<.7
    assert errors[-1]<.003
    x,p = .45,.72
    s = (np.sin(p)**2+.7*np.exp(-2*np.sin(x)))/2
    weight = np.exp(-12*(s/(6*VOLUMES)+1.2**2*VOLUMES/9))
    output = (4/3)*np.average(VOLUMES,weights=weight)
    near, far = [abs(low(x,p,g)[0]-output) for g in (10.,1000.)]
    print(f"volume-band value {output:.9f}, gap errors {near:.7f}, {far:.7f}")
    assert near>90*far


if __name__=="__main__":
    main()
