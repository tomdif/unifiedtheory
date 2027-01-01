"""Finite tests for the Gaussian coupling, color separation and derivative cutoff."""
from itertools import combinations, product
import json

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O to keep the checks enabled.")


def color_gradient():
    """On an open box the constant color construction recovers every face weight."""
    axes = range(4)
    colors = {(0, 1): 0, (2, 3): 0, (0, 2): 1, (1, 3): 1, (0, 3): 2, (1, 2): 2}
    for i in axes:
        assert {v for e, v in colors.items() if i in e} == {0, 1, 2}
    count = 0
    for size in (1, 2, 3, 5):
        weights, gradient = {}, {}
        for x in product(range(size), repeat=4):
            for i, j in combinations(axes, 2):
                f = x, i, j
                weights[f] = w = 7*len(weights) % 17 - 8
                c = colors[i, j]
                for a, t, s in ((i, j, 1), (j, i, -1)):
                    top = tuple(u+(d == t) for d, u in enumerate(x))
                    gradient[x, a, c] = gradient.get((x, a, c), 0) + s*w
                    gradient[top, a, c] = gradient.get((top, a, c), 0) - s*w
        for (x, i, j), expected in weights.items():
            total = 0
            for t in range(x[j]+1):
                y = tuple(t if d == j else u for d, u in enumerate(x))
                total += gradient[y, i, colors[i, j]]
            assert total == expected
            count += 1
    return count


def projected_coupling():
    """Check covariance loss for nested projections against a full Gaussian coupling."""
    count = 0
    for n in (4, 8, 16, 32):
        H = np.ones((1, 1))
        while H.shape[0] < n:
            H = np.block([[H, H], [H, -H]])
        H /= np.sqrt(n)
        for rank in range(2, n+1, 2):
            p = H[:, :rank] @ H[:, :rank].T
            q = H[:, :rank//2] @ H[:, :rank//2].T
            assert np.max(abs(p@q-q)) < 1e-12
            for phase in (0., .5, 1.3):
                w = np.sin(np.arange(n)+phase)
                a = (p*w)@p
                b = (q*w)@q
                loss = np.sum(a**2)-np.sum(b**2)
                assert abs(loss-np.sum((a-b)**2)) < 1e-11
                assert -1e-11 <= loss <= 2*np.dot(w*w, np.diag(p-q))+1e-11
                count += 1
    return count


def derivative_cutoff():
    """Exercise the exact identity on the cutoff, including singular matrices."""
    count = 0
    for k in range(1, 13):
        for eps in (0., .01, .25, 1.):
            D = np.arange(1, k+1)[:, None] * np.ones((k, k+2))
            D += eps*np.eye(k, k+2)
            gram = D@D.T
            cut = float(np.linalg.eigvalsh(gram).min() > 1e-3)
            B = np.linalg.inv(gram)*cut if cut else np.zeros_like(gram)
            assert np.max(abs((B@D)@D.T-cut*np.eye(k))) < 1e-9
            count += 1
    return count


if __name__ == "__main__":
    print(json.dumps(dict(curl_coordinates=color_gradient(), projection_pairs=projected_coupling(),
                          cutoff_checks=derivative_cutoff()), sort_keys=True, indent=2))
