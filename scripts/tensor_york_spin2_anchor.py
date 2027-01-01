"""Four finite clock tests for a normalized positive tensor readout on a flat three-torus."""
import math
import numpy as np


def polarization_frame(momentum):
    n = momentum / np.linalg.norm(momentum)
    trial = np.eye(3)[np.argmin(abs(n))]
    a = trial - (trial @ n)*n
    a /= np.linalg.norm(a)
    b = np.cross(n, a)
    return np.stack([np.outer(a,a)-np.outer(b,b), np.outer(a,b)+np.outer(b,a)]).reshape(2,9)/math.sqrt(2)


def main():
    vertices = np.array([[1,1,1],[2,1,1],[2,2,1],[1,2,1]])
    anchor = np.array([4,4,4])
    holonomy = np.eye(2)
    for index, k in enumerate(vertices):
        neighbor = vertices[(index+1)%len(vertices)]
        overlap = polarization_frame(neighbor) @ polarization_frame(k).T
        left, _, right = np.linalg.svd(overlap)
        holonomy = left @ right @ holonomy
    theta = abs(math.atan2(holonomy[1,0],holonomy[0,0]))
    # Radial boundary of the numerical range of the cyclic shift of four sites.
    loss = 1-1/(math.cos(theta/4)+math.sin(theta/4))
    bound = (2*loss-loss**2)/6
    assert .0125 < bound < .0126
    print(f"plaquette angle {theta:.12f}, required worst relative clock residual {bound:.8f}")
    actual = []
    for k in vertices:
        wave = anchor-k
        kminus = k-wave
        assert np.max(abs(kminus))<=4 and np.any(kminus) and k@wave>k@k
        target = k@wave
        plus = polarization_frame(anchor) @ polarization_frame(k).T
        minus = polarization_frame(kminus) @ polarization_frame(k).T
        measured = ((k@k+target)*(plus.T@plus)-(k@k-target)*(minus.T@minus))/2
        defect = np.eye(2) - measured/target
        first_term = (k@anchor)/(2*target)*(np.eye(2)-plus.T@plus)
        assert np.min(np.linalg.eigvalsh(defect-first_term))>=-1e-14
        errors = np.linalg.eigvalsh(defect)
        actual.append(max(errors))
        print(f"mode {tuple(k.tolist())}, clock wave {tuple(wave.tolist())}, relative shortfalls "
              f"{errors[0]:.8f}, {errors[1]:.8f}")
    assert max(actual)>=bound


if __name__ == "__main__":
    main()
