"""One-sweep response on finite spin rings. No physical Wilson estimate inferred."""
import argparse
import json
import math
import os
from collections import Counter

import numpy as np
import check_wilson_shift_columns as cols


if not __debug__:
    raise RuntimeError("Assertions are required")

rng = np.random.default_rng(2026123178)
counts = Counter()


def close(a, b):
    np.testing.assert_allclose(a, b, atol=1.e-8, rtol=1.e-8)


def weights(n):
    for length in sorted({1, n, max(1, n//2)}):
        a = np.eye((n+length-1)//length)[np.arange(n)//length]
        yield .5*(np.pad(a, ((1, 0), (0, 0)))+np.pad(a, ((0, 1), (0, 0))))
    for r in (2, 5):
        a = rng.normal(size=(n, r))
        a /= np.linalg.norm(a, axis=1, keepdims=True)
        yield .5*(np.pad(a, ((1, 0), (0, 0)))+np.pad(a, ((0, 1), (0, 0))))


def run(width, n, b):
    L = 2*n
    S = 2**width
    spins = 2*((np.arange(S)[:, None] >> np.arange(width)) & 1)-1
    perm = np.array([1, 0]) if width == 1 else np.array([0, 2, 1, 3])
    phi = .6*spins[:, 0]*spins[:, -1]
    Q = np.exp(b*(spins @ spins.T+(phi[:, None]+phi[None, :])/2))
    Q /= np.linalg.eigvalsh(Q)[-1]
    pairs, g, c, _, gram = cols.score_table(Q, perm, n, 1)
    idx = np.arange(S**L, dtype=np.uint32)
    X = np.array([(idx >> (i*width)) % S for i in range(L)], dtype=np.uint8)
    prob = np.ones(len(idx))
    for row in range(L):
        prob *= Q[X[row-1], X[row]]
    prob /= prob.sum()
    z0 = np.linalg.matrix_power(Q, L)
    rho = (np.trace(z0)-np.trace(z0[perm]))/(np.trace(z0)+np.trace(z0[perm]))
    R = -math.log(rho)
    f = np.array([g[j, S*X[u]+X[v]] for j, (u, v) in enumerate(pairs)])
    old = (f*prob) @ f.T
    close(old, gram)
    f /= np.sqrt(old.diagonal())[:, None]
    cov = (f*prob) @ f.T
    close(cov.diagonal(), 1.)
    # Gram of the response between the initial and final copies.
    dist = abs(np.subtract.outer(np.arange(len(f)), np.arange(len(f))))
    response = []
    for method in ("resample", "permutation") if width == 1 else ("resample",):
        cur = f.copy()
        for d in range(1, 5):
            parity = (d-1) % 2
            times = np.arange(parity, L, 2)
            if method == "resample":
                # Conditional expectation is an orthogonal projection.
                # Applying new projections on the left tests the reversed order.
                mask = sum(1 << j for j in range(L*width) if (j//width) % 2 != parity)
                lab = np.unique(idx & mask, return_inverse=True)[1].ravel()
                norm = np.bincount(lab, prob)
                cur = np.array([(np.bincount(lab, prob*v)/norm)[lab] for v in cur])
            else:
                flip = (X[times-1] ^ X[(times+1) % L]).astype(np.uint32)
                dest = idx ^ (flip.T @ (1 << times).astype(np.uint32))
                close(prob, prob[dest])
                cur = cur[:, dest]
            mixed = (f*prob) @ cur.T
            close(mixed[dist >= d], cov[dist >= d])
            loss = 2*cov-mixed-mixed.T
            assert np.linalg.eigvalsh(loss)[0] >= -2.e-8
            counts["distant_entries"] += int(np.count_nonzero(dist >= d))
            if d == 2:
                band = np.diag(loss)*c**2
                cross = np.diag(loss, k=1)*c[1:]*c[:-1]
                close(c @ loss @ c, band.sum()+2.*cross.sum())
                counts["one_sweep"] += 1
            for W in weights(len(f)-1):
                alt = W*((-1.)**np.arange(len(f)))[:, None]
                value = np.trace(W.T @ loss @ W)/(d*d)
                barrier = 4*np.trace(alt.T @ cov @ alt)
                assert -1.e-8 <= value <= barrier+1.e-8
                assert barrier <= (math.sqrt(R)+1+6*math.sqrt(2.))**2+1.e-8
                counts["window_budgets"] += 1
            response.append(round(float(c @ loss @ c), 8))
    return [width, L, b, response]


def geometric():
    rows = []
    for mu in (.5, 1., 1.75):
        for D in (16, 256, 65536):
            lam = math.exp(-mu/D)
            same = 2*(1-lam**4)
            for e in (2, 4, 6):
                near = 2*lam**2-lam**e-lam**(8-e)
                value = D*(same+2*near)/16
                if D == 65536:
                    assert abs(value/mu-1.) < .0002
                    assert abs(D*same/(8*mu)-1.) < .0002
                    assert abs(D*near/(4*mu)-1.) < .0002
                counts["strip_coefficients"] += 1
                rows.append([mu, D, e, round(value, 8)])
    return rows


def dependency():
    for L in (12, 16, 20):
        for d in range(1, 7):
            x = rng.integers(0, 2, size=(L, 64))
            y = x.copy()
            selected = set(int(v) for v in rng.integers(0, L, size=2))
            full = set(range(L))
            layers = []
            active = selected.copy()
            for u in reversed(range(d)):
                times = {t for t in active if t % 2 == u % 2}
                layers.append(times)
                active.update((t+k) % L for t in times for k in (-1, 1))
            untouched = [t for t in full if min(min((t-s) % L, (s-t) % L)
                                                for s in selected) >= d]
            y0 = y.copy()
            for u, layer in enumerate(reversed(layers)):
                for state, sites in [(x, np.arange(u % 2, L, 2)),
                                     (y, np.array(sorted(layer), dtype=int))]:
                    state[sites] ^= state[sites-1] ^ state[(sites+1) % L]
            assert np.array_equal(x[list(selected)], y[list(selected)])
            assert np.array_equal(y0[untouched], y[untouched])
            counts["cone_couplings"] += x.shape[1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    dependency()
    data = [run(1, n, b) for n in range(3, 9) for b in (.65, 1.25)]
    data.extend([run(2, n, .75) for n in range(3, 6)])
    samples = geometric()
    print(json.dumps(dict(scope="Finite models only, no claimed Wilson lower bound.",
                          checks=dict(counts), width_L_b_changes=data, mu_D_e_rate=samples),
                     sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("RayResponse",)
        replay.verify_lean(os.environ.copy())
