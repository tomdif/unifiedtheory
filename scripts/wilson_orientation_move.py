"""Joint O(2) change of orientation sector in the flat determinant,
principal real curl region. Includes integer determinant and row-space tests.
See WILSON_ORIENTATION_MOVE.md for disintegration and acceptance weights.
"""

from pathlib import Path
from itertools import combinations, product
import json, tempfile, subprocess, ctypes as ct, math, argparse
from concurrent.futures import ThreadPoolExecutor
import numpy as np
import scipy.fft as sf
from wilson_transverse_modes import ROOT, LABELS
from flint import fmpz_mat

C = Path(__file__).with_suffix(".c")
DATA = ROOT / "data" / "wilson_orientation_move.json"
axes = (1, 2, 3, 4)
pairs = list(combinations(range(4), 2))
P = ct.POINTER(ct.c_double)


def setup(where):
    lib = Path(where) / "orient.so"
    subprocess.run(
        [
            "clang",
            "-Wall",
            "-Werror",
            "-Wextra",
            "-O3",
            "-shared",
            "-fPIC",
            str(C),
            "-o",
            str(lib),
            "-lm",
        ],
        check=True,
    )
    obj = ct.CDLL(str(lib))
    obj.orientation_steps.argtypes = [ct.c_int, ct.c_int, ct.c_double, ct.c_int, ct.c_uint64, P, P]
    obj.orientation_steps.restype = None
    return obj


def apply_twist(shape, w):
    S = np.ones((4, *shape), np.int8)
    for j, h in enumerate(w):
        if h:
            S[j].swapaxes(0, j)[-1] = -1
    return S


def unpack(u):
    s = np.where(u[..., 2] ** 2 + u[..., 3] ** 2 > 0.5, -1, 1).astype(np.int8)
    theta = np.arctan2(u[..., 1] - u[..., 3], u[..., 0] + u[..., 2])
    return np.moveaxis(s, -1, 0), np.moveaxis(theta, -1, 0)


def pack(s, t):
    u = np.zeros((*t.shape[1:], 4, 4))
    z = np.moveaxis(t, 0, -1)
    k = np.moveaxis(s, 0, -1)
    u[..., 0] = np.where(k == 1, np.cos(z), 0)
    u[..., 1] = np.where(k == 1, np.sin(z), 0)
    u[..., 2] = np.where(k == -1, np.cos(z), 0)
    u[..., 3] = np.where(k == -1, -np.sin(z), 0)
    return u


def curl(s, t):
    return np.stack(
        [
            t[i] + s[i] * np.roll(t[j], -1, axis=i) - s[j] * np.roll(t[i], -1, axis=j) - t[j]
            for i, j in pairs
        ]
    )


def wrap(x):
    return (x + np.pi) % (2 * np.pi) - np.pi


def gauge_fix(s, t):
    # Propagate a sign from the origin via recursively extended coordinate slices.
    shp = s.shape[1:]
    g = np.array(1, dtype=np.int8)
    w = []
    for i in range(4):
        e = s[i][(slice(None),) * (i + 1) + (0,) * (3 - i)]
        w.append(int(np.prod(e[(0,) * i]) < 0))
        p = np.ones_like(e)
        np.cumprod(e[..., :-1], axis=-1, out=p[..., 1:])
        g = g[..., None] * p
    w = tuple(w)
    z = apply_twist(shp, w)
    if any(np.any(g * s[i] * np.roll(g, -1, axis=i) != z[i]) for i in range(4)):
        return None, None
    return w, wrap(curl(z, t * g))


class Frame:
    def __init__(self, shape, w):
        self.w = tuple(w)
        self.n = math.prod(shape)
        self.shape = tuple(shape)
        grid = np.indices(shape)
        self.phase = np.exp(-1j * np.pi * sum(k * h / L for k, h, L in zip(grid, w, shape)))
        self.d = np.array(
            [np.exp(2j * np.pi * (k + h / 2) / L) - 1 for k, h, L in zip(grid, w, shape)]
        )
        lam = (np.abs(self.d) ** 2).sum(axis=0)
        self.inv = np.zeros_like(lam)
        mask = lam > 1e-12
        self.inv[mask] = lam[mask] ** -0.5
        self.logdet = np.log(lam[mask]).sum()
        self.rank = 3 * (self.n - int(not any(w)))
        self.logvol = self.logdet - (np.log(4) if any(w) else 0.5 * np.log(self.n))
        self.s = apply_twist(shape, w)

    def fft(self, v):
        return sf.fftn(v * self.phase, axes=axes, norm="ortho")

    def undo(self, v):
        out = sf.ifftn(v, axes=axes, norm="ortho") * self.phase.conj()
        if np.max(abs(out.imag)) > 1e-9:
            raise ArithmeticError("Complex inverse")
        return out.real.copy()

    def coiso(self, q):
        return np.stack([self.inv * (self.d[i] * q[j] - self.d[j] * q[i]) for i, j in pairs])

    def adj(self, a):
        u = np.zeros((4, *self.shape), dtype=complex)
        for k, (i, j) in enumerate(pairs):
            u[j] += self.d[i].conj() * a[k]
            u[i] -= self.d[j].conj() * a[k]
        return self.inv * u

    def errors(self, seed):
        rng = np.random.default_rng(seed)
        v = rng.normal(size=(4, *self.shape))
        a = curl(self.s, v)
        u = self.fft(v)
        b = self.undo(self.coiso(u))
        c = self.undo(u * self.inv)
        p = self.adj(self.fft(b))
        return [
            float(np.max(abs(self.undo(self.coiso(p)) - b))),
            float(np.max(abs(curl(self.s, c) - b))),
            float(np.max(abs(self.undo(self.coiso(self.adj(self.fft(a)))) - a))),
            float(abs((b * b).sum() - (np.abs(p) ** 2).sum()) / self.n),
        ]

    def raw(self, rng, v):
        # v is real ambient link noise, in physical site coordinates.
        theta = self.undo(self.fft(v) * self.inv)
        flux = curl(self.s, theta)
        # Conditional Haar on the full flat fibre.
        gauge = rng.uniform(-np.pi, np.pi, size=self.shape)
        eta = rng.choice(np.array([-1, 1], dtype=np.int8), size=self.shape)
        eta[(0, 0, 0, 0)] = 1
        out = np.empty_like(self.s)
        for j in range(4):
            hol = np.pi * rng.integers(2) if any(self.w) else rng.uniform(-np.pi, np.pi)
            theta[j].swapaxes(0, j)[-1] += hol
            theta[j] += gauge - self.s[j] * np.roll(gauge, -1, axis=j)
            out[j] = self.s[j] * eta * np.roll(eta, -1, axis=j)
        return pack(out, theta * eta), flux


class Moves:
    def __init__(self, shape, beta, kappa):
        self.shape = shape
        self.b = beta
        self.k = kappa
        self.frames = [Frame(shape, w) for w in product((0, 1), repeat=4)]
        self.logweights = np.array(
            [-f.logvol - f.rank * math.log(2 * np.pi * kappa) / 2 for f in self.frames]
        )
        self.logweights -= self.logweights[0]
        pr = np.exp(self.logweights)
        self.pr = 0.8 * pr / pr.sum() + 0.2 / len(pr)

    def rem(self, a):
        return np.sum((self.k / 2) * a * a - self.b * (1 - np.cos(a)))

    def propose(self, u, rng):
        w, a = gauge_fix(*unpack(u))
        if w is None:
            return -1, -1, 0
        i = sum(w[j] << (3 - j) for j in range(4))
        f = self.frames[i]
        q = f.fft(a)
        x = f.adj(q)
        if abs(f.coiso(x) - q).max() > 1e-8:
            return i, i, 1
        noise = rng.normal(size=x.shape, scale=1 / math.sqrt(self.k))
        v = f.undo(x) + noise - f.undo(f.adj(f.coiso(f.fft(noise))))
        j = int(rng.choice(len(self.pr), p=self.pr))
        g = self.frames[j]
        candidate, y = g.raw(rng, v)
        if abs(y).max() >= np.pi:
            return i, i, 2
        rate = (
            self.logweights[j]
            - self.logweights[i]
            + math.log(self.pr[i] / self.pr[j])
            + self.rem(y)
            - self.rem(a)
        )
        if math.log(1 - rng.random()) < rate:
            u[:] = candidate
            return i, j, 4 if i != j else 3
        return i, i, 2


def volume_check(f):
    # A maximal independent column set spans a lattice of finite index
    # in the primitive image. Correct its Gram determinant by the Smith index.
    import scipy.linalg

    v = f.n
    e = np.eye(4 * v, dtype=np.int64)
    A = np.array([curl(f.s, row.reshape(4, *f.shape)).ravel() for row in e]).T
    _, r, p = scipy.linalg.qr(A.astype(float), mode="economic", pivoting=True)
    assert (abs(np.diag(r)) > 1e-8).sum() == f.rank
    B = fmpz_mat(A[:, p[: f.rank]].tolist())
    smith = B.snf()
    torsion = math.prod(int(smith[j, j]) for j in range(f.rank))
    vol_sq, rem = divmod(int((B.transpose() * B).det()), torsion**2)
    assert rem == 0 and vol_sq > 0
    assert abs(0.5 * math.log(vol_sq) - f.logvol) < 1e-10
    # Exact discriminant via site incidence.
    grad = np.array(
        [
            np.stack([f.s[k] * np.roll(t, -1, axis=k) - t for k in range(4)]).ravel()
            for t in np.eye(v, dtype=int).reshape(v, *f.shape)
        ]
    ).T
    assert not np.any(A @ grad)
    lap = grad.T @ grad
    det = int(fmpz_mat((lap if any(f.w) else lap[1:, 1:]).tolist()).det())
    assert vol_sq * 16 == det * det if any(f.w) else vol_sq == v * det * det
    return dict(
        shape=f.shape,
        w=f.w,
        rank=f.rank,
        torsion_selected=torsion,
        volume_sq=str(vol_sq),
        laplacian_minor=str(det),
    )


def checks(obj, full=True):
    tests = []
    for shape in ((2, 2, 2, 2), (3, 2, 2, 2)):
        for w in product((0, 1), repeat=4):
            if full or w in [(0, 0, 0, 0), (0, 0, 0, 1)]:
                tests.append(volume_check(Frame(shape, w)))
    rng = np.random.default_rng(1998)
    err = 0
    for shape in ((3, 4, 5, 6), (7, 3, 3, 3)):
        for w in product((0, 1), repeat=4):
            f = Frame(shape, w)
            errors = f.errors(int(rng.integers(1 << 31)))
            err = max(err, max(errors))
            u, y = f.raw(rng, rng.normal(scale=0.18, size=(4, *shape)))
            w1, z = gauge_fix(*unpack(u))
            assert w == w1
            err = max(err, abs(z - y).max())
            if len(set(shape[1:])) == 1:
                obs = np.empty((shape[0], 12))
                obj.orientation_steps(
                    shape[1], shape[0], 2.3, 0, 1, u.ctypes.data_as(P), obs.ctypes.data_as(P)
                )
                err = max(err, float(np.max(abs(np.cos(y[3:]).mean(axis=(0, 2, 3, 4)) - obs[:, 0]))))
                assert np.max(abs(obs[:, 11] - sum(w[1:]) / 3)) < 1e-10
    assert err < 1e-10
    return dict(exact=tests, finite_error=err)


def run(obj, moves, seed, initial, sweeps, burn, stride=3):
    rng = np.random.default_rng(seed)
    f = moves.frames[initial]
    u, _ = f.raw(rng, np.zeros((4, *f.shape)))
    T, L = f.shape[:2]
    obs = np.empty((T, 12), dtype=float)
    stats = np.zeros(5, dtype=int)
    records = np.zeros(17, dtype=int)
    swaps = np.zeros((16, 16), dtype=int)
    time_series = []
    visited = []
    for j in range(burn + sweeps):
        old, new, key = moves.propose(u, rng)
        obj.orientation_steps(
            L,
            T,
            moves.b,
            stride,
            int(rng.integers(1 << 62)),
            u.ctypes.data_as(P),
            obs.ctypes.data_as(P),
        )
        if j < burn:
            continue
        if old >= 0:
            swaps[old, new] += 1
        records[new] += 1
        stats[key] += 1
        time_series.append(obs.copy())
        visited.append(new)
    arr = np.stack(time_series)
    x = arr[:, :, 3].copy()
    x -= x.mean()
    wind = arr[:, :, 11].mean(axis=1)
    return dict(
        seed=seed,
        initial=initial,
        counts=records.tolist(),
        stats=stats.tolist(),
        swaps=swaps.tolist(),
        plaq=arr[:, :, 0].mean(),
        plaq_minus=arr[:, :, 2].mean(),
        wind_minus=wind.mean(),
        corr1=(x * np.roll(x, 1, axis=1)).sum() / (x * x).sum(),
        spatial_visits=sum(q > 0 and q % 8 != 0 for q in visited),
        second_half_wind=wind[sweeps // 2 :].mean(),
        wind_binned=[float(v.mean()) for v in np.array_split(wind, 20)],
    )


def main(args):
    with tempfile.TemporaryDirectory() as path:
        obj = setup(path)
        check = checks(obj)
        print("checks", len(check["exact"]), check["finite_error"], flush=True)
        out = dict(
            checks=check,
            beta=2.3,
            kappa=2.03,
            burn=args.burn,
            sweeps=args.sweeps,
            stride=args.stride,
            experiments=[],
        )
        for L in args.sides:
            moves = Moves((12, L, L, L), out["beta"], out["kappa"])
            record = dict(
                L=L,
                relative_gaussian_weights=np.exp(moves.logweights).tolist(),
                proposal=moves.pr.tolist(),
                chains=[],
            )
            out["experiments"].append(record)

            def task(k):
                return run(
                    obj, moves, 520000 + L * 500 + k, k % 16, args.sweeps, args.burn, args.stride
                )

            with ThreadPoolExecutor(max_workers=args.workers) as pool:
                for result in pool.map(task, range(args.chains)):
                    print(
                        L,
                        result["initial"],
                        result["stats"],
                        "P %.5f neg %.6f corr %.5f"
                        % (result["plaq"], result["wind_minus"], result["corr1"]),
                        flush=True,
                    )
                    record["chains"].append(result)
                    args.out.write_text(json.dumps(out, indent=1, allow_nan=False) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--sides", type=int, nargs="+", default=[4, 6])
    p.add_argument("--chains", type=int, default=16)
    p.add_argument("--workers", type=int, default=2)
    p.add_argument("--sweeps", type=int, default=1500)
    p.add_argument("--burn", type=int, default=400)
    p.add_argument("--stride", type=int, default=3)
    p.add_argument("--out", type=Path, default=DATA)
    main(p.parse_args())
