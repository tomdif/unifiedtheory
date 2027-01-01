"""Apply the single rotation/shear channel on the full outgoing Fock space.

A state key contains two sorted tuples, holding fast and wave momenta. The
array of vertices includes every creation/annihilation choice. No cutoff
on the final occupation is used.
"""
from collections import defaultdict
from itertools import product

import numpy as np

from tensor_packet_radiative_clock import port_coefficients


VACUUM = ((), ())


def norm(state):
    return np.sqrt(sum(abs(amplitude)**2 for amplitude in state.values()))


def add(result, source, scale=1.):
    for state, coefficient in source.items():
        result[state] += scale*coefficient


def change(momenta, edits):
    """Evaluate a local normal-ordered monomial on normalized number states."""
    value = 1.
    modes = list(momenta)
    for index, create in sorted(edits,key=lambda e:e[1]):
        count = modes.count(index)
        if create:
            modes.append(index)
            value *= np.sqrt(count+1)
        elif count:
            modes.remove(index)
            value *= np.sqrt(count)
        else:
            return None, 0.
    return tuple(sorted(modes)), value


class RotationChannel:
    def __init__(self,n):
        a = 2*np.pi/n
        angles = 2*np.pi*np.fft.fftfreq(n)
        h = np.abs(np.sin(angles/2))
        scale = np.sqrt(1+port_coefficients(a)[0]*(2*h/a)**2)
        self.freq = 2*h*scale/a
        self.fast = 1.2
        c = (-11/8)/np.sqrt(2*self.fast)
        u = np.sqrt(2*h**3/scale)
        self.n = n
        self.kernel = c*np.outer(u,u)*np.expm1(1j*(angles[:,None]+angles[None,:]))/np.sqrt(n)
        for r in range(n):
            self.kernel[r,-r%n] = 0.
        self.choices = list(product((False,True),repeat=3))

    def energy(self,state):
        fast,waves = state
        return len(fast)*self.fast+sum(self.freq[k] for k in waves)

    def act(self,vector,part):
        result = defaultdict(complex)
        for (fast,waves),amplitude in vector.items():
            for cf,c1,c2 in self.choices:
                is_pure = cf and c1 and c2
                if (part in ('creation','dressed') and not is_pure) or (part=='mixed' and is_pure):
                    continue
                if (not cf and not fast) or len(waves)<(2-c1-c2):
                    continue
                # Fix any consumed momentum before iterating the free leg.
                first = range(1,self.n) if c1 else {-k%self.n for k in waves}
                second = range(1,self.n) if c2 else {-k%self.n for k in waves}
                for r in first:
                    # With two outgoing waves, a consumed fast momentum fixes
                    # the second leg by momentum conservation.
                    possible_second = {(f-r)%self.n for f in fast} if c2 and not cf else second
                    for t in possible_second:
                        v = self.kernel[r,t]
                        if v==0:
                            continue
                        f = -(r+t)%self.n
                        if not cf and -f%self.n not in fast:
                            continue
                        done,x = change(fast,[(f if cf else -f%self.n,cf)])
                        out,y = change(waves,[(r if c1 else -r%self.n,c1),
                                              (t if c2 else -t%self.n,c2)])
                        if not x*y:
                            continue
                        if part=='dressed':
                            v /= self.fast+self.freq[r]+self.freq[t]
                        result[done,out] += amplitude*x*y*v
        return result


def probe(n,full):
    model = RotationChannel(n)
    omega = {VACUUM:1.}
    created = model.act(omega,'creation')
    dress = model.act(omega,'dressed')
    energy = -sum(np.conj(created[s])*dress[s] for s in dress).real
    connected = model.act(dress,'mixed')
    np.testing.assert_allclose(connected.pop(VACUUM),-energy,rtol=3e-13)
    two = {s:v for s,v in connected.items() if sum(map(len,s))==2}
    four = {s:v for s,v in connected.items() if sum(map(len,s))==4}
    assert len(two)+len(four)==len(connected)
    print(f"n={n} connected two/four output norms {norm(two):.6f}, {norm(four):.6f}, "
          f"sqrt(n) times combined {np.sqrt(n)*norm(connected):.6f}")
    if full:
        dress2 = model.act(dress,'dressed')
        qc = defaultdict(complex,omega)
        add(qc,dress,-1.)
        add(qc,dress2,.5)
        residual = model.act(qc,'all')
        for s,v in qc.items():
            residual[s] += (model.energy(s)-energy)*v
        predicted = defaultdict(complex)
        add(predicted, connected,-1.)
        add(predicted, model.act(dress2,'all'), .5)
        add(predicted, dress, energy)
        add(predicted, dress2,-energy/2)
        diff = residual.copy()
        add(diff,predicted,-1.)
        assert norm(diff)<2e-11
        print(f"  full residual {norm(residual):.7f}, largest final occupation "
              f"{max(sum(map(len,s)) for s in residual)}, direct Wick identity defect {norm(diff):.2g}")
    return np.sqrt(n)*norm(connected)


if __name__=='__main__':
    for n in (5,9,17,33):
        rescaled = probe(n,n in (5,9))
    assert 0 < rescaled < 100.
