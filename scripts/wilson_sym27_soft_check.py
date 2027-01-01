"""Numerical convention check against Gemini's independent path implementation."""
from itertools import product
import sys
sys.dont_write_bytecode = True
import numpy as np
from wilson_sym27_crosscheck import bloch_ops, normalized_covariance


def test(k):
    curl, gauge, b = bloch_ops(k, False)
    h0 = curl.conj().T@curl + gauge.conj().T@gauge
    midpoint = np.exp(.5j*k)
    r = np.sin(k/2)
    s = r@r
    u = np.linalg.svd(r[None,:],full_matrices=True)[2][1:].T
    frame = midpoint[:,None]*u
    hard = u.T@normalized_covariance(k)@u
    for pin in (4,16,18):
        hs = h0+pin*b.conj().T@b
        smin = np.linalg.eigvalsh(hs)[0]
        if smin <= 0:
            raise ArithmeticError("nonpositive pinned Hessian")
        q = pin*np.eye(4)-pin**2*b@np.linalg.solve(hs,b.conj().T)
        actual = 4*s*np.linalg.inv(frame.conj().T@q@frame)
        expected = hard+(4*s/pin)*np.eye(3)
        err = np.linalg.norm(actual-expected)/np.linalg.norm(expected)
        if err > 1e-10 or np.linalg.norm(q@(np.exp(1j*k)-1)) > 1e-10:
            raise ArithmeticError("soft action convention")
        yield pin, err, np.linalg.eigvalsh(actual)[-1],smin


if __name__ == "__main__":
    rng = np.random.default_rng(153174)
    points = list(rng.uniform(-np.pi,np.pi,(100,4)))
    points.extend(np.array(a)*np.pi for a in product((0,1),repeat=4) if any(a))
    data = [x for k in points for x in test(k)]
    print(f"{len(points)} momenta, {len(data)} comparisons")
    for pin in (4,16,18):
        sub = [x for x in data if x[0]==pin]
        print(f"pin={pin}, max relative error={max(x[1] for x in sub):.3g}, "
              f"sample covariance max={max(x[2] for x in sub):.12g}, "
              f"sample fluctuation Hessian min={min(x[3] for x in sub):.7g}")
        if abs(max(x[2] for x in sub)-(1/9+16/pin)) > 1e-10:
            raise ArithmeticError("corner")
    curl, gauge, b = bloch_ops(np.zeros(4), False)
    h = curl.conj().T@curl+gauge.conj().T@gauge+4*b.conj().T@b
    response = 4*np.eye(4)-16*b@np.linalg.solve(h,b.conj().T)
    if np.linalg.norm(response) > 1e-10 or np.linalg.eigvalsh(h)[0] <= 0:
        raise ArithmeticError("harmonic mode")
    print("zero momentum has positive pinned Hessian and zero output precision")
