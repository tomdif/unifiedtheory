"""Finite volume diagnostics for WILSON_TRANSVERSE_MODES.

Use the sampler from Route F Wave 52 in place. Each process thread runs a
distinct seeded C chain. Error estimates use only dispersion between chains.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import ctypes as ct
import hashlib
import json
import math
from pathlib import Path
import subprocess
import tempfile
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
W52 = ROOT / "mass_gap_swarm_20261221" / "route_f_formal_comp"
IMPL = W52 / "_wave52_cascade_mirror_kernel.c"
C = Path(__file__).with_suffix(".c")
DATA = ROOT / "data" / "wilson_transverse_modes.json"
MODELS = [("SU2", 0, 2.30), ("U1", 1, 2.30), ("O2", 2, 2.30), ("MH", 3, 2.00)]
LABELS = [
    "plaq",
    "plaq_w52a",
    "detpl_minus",
    "sq_T1",
    "sq_L1",
    "sq_T2",
    "sq_L2",
    "poly_x",
    "poly_y",
    "poly_z",
    "poly_w52a",
    "detpol_minus",
    "T1",
    "L1",
    "T2",
    "L2",
]
P = ct.POINTER(ct.c_double)


def setup(tmp):
    lib = Path(tmp) / "transfer.so"
    subprocess.run(
        [
            "clang",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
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
    obj.tm_check.argtypes = [ct.c_int, ct.c_uint64, P]
    obj.tm_run.argtypes = [ct.c_int] * 3 + [ct.c_double] + [ct.c_int] * 4 + [ct.c_uint64, P]
    return obj


def selftest(lib):
    reports = {}
    for name, g, _ in MODELS:
        out = np.zeros((16, 5))
        for i in range(len(out)):
            assert lib.tm_check(g, 15200 + 100 * g + i, out[i].ctypes.data_as(P)) == 0
        want = np.array([0, 64 / 12, 0, 64 / 3, 0])
        assert max(out[:, 0]) < 1e-10
        assert abs(out - want).max() < 1e-7
        reports[name] = dict(gauge_error=max(out[:, 0]), plane_wave=out[0, 1:].tolist())
    return reports


def chain(lib, L, T, g, beta, start, burn, N, stride, seed):
    result = np.zeros((len(LABELS), T // 2 + 2))
    assert lib.tm_run(L, T, g, beta, start, burn, N, stride, seed, result.ctypes.data_as(P)) == 0
    assert np.isfinite(result).all()
    return result


def complete_stats(raw):
    mean = raw[:, 0]
    cov = raw[:, 1:] - mean[:, None] ** 2
    for j in (7, 8, 9):
        cov[j] = raw[j, 1:]
    good = cov[:, 0] > 1e-13
    ratio = np.zeros_like(cov)
    ratio[good] = cov[good] / cov[good, 0, None]
    return np.column_stack((mean, cov[:, 0], ratio[:, 1:]))


def summarize(x, g):
    # Delete one whole chain for each jackknife replicate.
    estimate = complete_stats(x.mean(axis=0))
    n = len(x)
    loo = np.stack([complete_stats((x.sum(axis=0) - row) / (n - 1)) for row in x])
    err = np.sqrt((n - 1) * np.mean((loo - loo.mean(axis=0)) ** 2, axis=0))
    out = {}
    for i, label in enumerate(LABELS):
        if (i >= 12 and g in (0, 2)) or (i in (2, 11) and g != 2):
            continue
        out[label] = dict(
            mean=estimate[i, 0],
            se_between_chains=err[i, 0],
            variance=estimate[i, 1],
            variance_se=err[i, 1],
            rho=estimate[i, 2:].tolist(),
            rho_se=err[i, 2:].tolist(),
        )
    return out


def mirror_response(r):
    return (r * (1 + r) * (1 + r + r * r + r**3)) / sum(r**i for i in range(7))


def response_inversion(u):
    if not 0 < u < 8 / 7:
        return None
    lo = 0.0
    hi = 1.0
    for _ in range(70):
        mid = (lo + hi) / 2
        if mirror_response(mid) < u:
            lo = mid
        else:
            hi = mid
    return -math.log(hi)


def audit_wave52():
    report = json.loads((W52 / "wave52_mechanism_discovery_results.json").read_text())
    obj = report["exp2c_mirror_loops_172"]
    out = []
    for row in obj["mirror_rates_T12"]:
        d = row["hi_all_poly"]
        if d["D1"] <= 0:
            continue
        v = d["D2"] / d["D1"]
        if d["gamma_mirror"] is not None:
            assert abs(d["gamma_mirror"] + math.log(v)) < 1e-12
        out.append(
            dict(
                group=row["group"],
                b=row["b"],
                ratio=v,
                log_slope=d["gamma_mirror"],
                slope_se=d["se"],
                single_pair_equivalent=response_inversion(v),
            )
        )
    return out


def diagnostic(outdir, args):
    with tempfile.TemporaryDirectory() as tmp:
        lib = setup(tmp)
        result = dict(
            selftests=selftest(lib),
            kernel_sha256=hashlib.sha256(IMPL.read_bytes()).hexdigest(),
            source_sha256=hashlib.sha256(C.read_bytes()).hexdigest(),
            response=audit_wave52(),
            raw_columns=["mean", "C0"] + ["C" + str(i) for i in range(1, 1 + args.time // 2)],
            labels=LABELS,
            chains=args.chains,
            samples=args.samples,
            burn=args.burn,
            stride=args.stride,
            time_period=args.time,
            run=[],
        )
        print(result["selftests"], flush=True)
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            for L in args.sides:
                for name, g, beta in MODELS:
                    for start in (0, 1):
                        seeds = [
                            25000000 + L * 100000 + g * 1000 + start * 100 + u
                            for u in range(args.chains)
                        ]
                        raw = np.stack(
                            list(
                                pool.map(
                                    lambda z: chain(
                                        lib,
                                        L,
                                        args.time,
                                        g,
                                        beta,
                                        start,
                                        args.burn,
                                        args.samples,
                                        args.stride,
                                        z,
                                    ),
                                    seeds,
                                )
                            )
                        )
                        obs = summarize(raw, g)
                        row = dict(
                            model=name,
                            g=g,
                            L=L,
                            beta=beta if g != 3 else [0.2, 10.0],
                            start=["identity", "Haar"][start],
                            seeds=seeds,
                            observables=obs,
                            raw=raw.tolist(),
                        )
                        result["run"].append(row)
                        print(
                            L,
                            name,
                            row["start"],
                            "P %.4f" % obs["plaq"]["mean"],
                            " ".join(
                                "%s %.4f(%.4f)" % (a, obs[a]["rho"][0], obs[a]["rho_se"][0])
                                for a in ("T1", "L1", "T2", "L2", "sq_T1", "sq_T2")
                                if a in obs
                            ),
                            flush=True,
                        )
                        outdir.write_text(json.dumps(result, indent=1, allow_nan=False) + "\n")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--sides", type=int, nargs="+", default=[4, 6])
    parser.add_argument("--time", type=int, default=12)
    parser.add_argument("--burn", type=int, default=512)
    parser.add_argument("--samples", type=int, default=1536)
    parser.add_argument("--stride", type=int, default=2)
    parser.add_argument("--chains", type=int, default=6)
    parser.add_argument("--out", type=Path, default=DATA)
    args = parser.parse_args()
    assert args.chains >= 2 and args.samples >= 1 and args.time >= 4 and min(args.sides) >= 3
    diagnostic(args.out, args)
