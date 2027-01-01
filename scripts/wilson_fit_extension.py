"""Statistical check of the three steps extrapolated in Route F Wave 62.

Run with python3 -B scripts/wilson_fit_extension.py > data/wilson_fit_extension.json.
The shared input at k=10 is held fixed in every replicate and error estimate.
"""

from concurrent.futures import ThreadPoolExecutor
import ctypes as ct
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import numpy as np

BASE = Path(__file__).resolve().parents[1] / "mass_gap_swarm_20261221" / "route_f_formal_comp"
SOURCE = BASE / "_wave62_iterated_rg_kernel.c"
DATA = BASE / "wave62_mechanism_discovery_results.json"


def build(tmp):
    c = tmp / "kernel.c"
    c.write_text(SOURCE.read_text() + "\nvoid prepare_paths(void){init_sym79();}\n")
    so = tmp / "test.so"
    subprocess.run(["cc", "-O3", "-fPIC", "-shared", str(c), "-o", str(so), "-lm"], check=True)
    lib = ct.CDLL(str(so))
    lib.prepare_paths.restype = None
    lib.prepare_paths()
    p = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
    lib.run_wave62_rg_step_chain.restype = None
    lib.run_wave62_rg_step_chain.argtypes = (
        [ct.c_int, p]
        + [ct.c_double] * 4
        + [ct.c_int, ct.c_uint64, ct.c_int, ct.c_int, ct.c_int]
        + [p] * 5
    )
    return lib


def summary(x):
    return [np.mean(x, axis=0).tolist(), (np.std(x, axis=0, ddof=1) / np.sqrt(len(x))).tolist()]


def step(lib, pool, previous, offset, k, n=12, nt=45, nm=25):
    b = np.asarray(previous["beta8"])
    s, t = previous["means"]
    pin = max(previous["beta"], 0.4)

    def chain(i):
        gram = np.zeros((2, 19, 19))
        rhs = np.zeros((2, 19))
        lf = np.zeros((2, 6))
        diag = np.zeros(8)
        meta = np.zeros(6)
        lib.run_wave62_rg_step_chain(
            0,
            b,
            s,
            t,
            12 * pin,
            16 * pin / 3,
            0,
            offset + 100 * k + i,
            nt,
            nm,
            2,
            gram,
            rhs,
            lf,
            diag,
            meta,
        )
        ids = [0, 1, 2, 3, 4, 5, 6, 15]
        v = np.linalg.solve(gram[1][np.ix_(ids, ids)], rhs[1, ids])
        raw = v[:2] + (8 / 3) * v[2:4] + 8 * v[4:6] + 16 * v[6]
        corrected = raw + 4 * (1 - meta[1:3]) * v[7]
        return v, raw, corrected, lf[1, :2], lf[0, :2], meta[:3], lf[1, 4]

    v, raw, cor, means, inputs, meta, rough = map(np.asarray, zip(*pool.map(chain, range(n))))
    return dict(
        k=k + 1,
        beta=raw.mean().item(),
        beta_error=summary(raw.mean(axis=1))[1],
        beta8=summary(v)[0],
        beta8_error=summary(v)[1],
        means=summary(means)[0],
        input_mean=summary(inputs),
        stiffness_raw=summary(raw),
        stiffness_at_identity=summary(cor),
        accept_and_centers=summary(meta),
        rough=summary(rough),
    )


def main():
    x = json.loads(DATA.read_text())["exp2_iterated_markovian_rg"]["SU2_b6.00"]["steps"][9]
    assert x["k_out"] == 10
    start = {
        "beta8": x["out_beta8_mean"],
        "means": [x["out_pf_sp"][0], x["out_pf_tm"][0]],
        "beta": x["out_btot"][0],
    }
    result = {"source_sha256": sha256(SOURCE.read_bytes()).hexdigest(), "start": start, "runs": []}
    with TemporaryDirectory() as temp, ThreadPoolExecutor(2) as pool:
        lib = build(Path(temp))
        for offset in [640000, 3400000, 4400000]:
            y = start
            steps = []
            for k in range(10, 13):
                y = step(lib, pool, y, offset, k)
                steps.append(y)
                print(
                    offset,
                    k + 1,
                    y["beta"],
                    y["beta_error"],
                    file=__import__("sys").stderr,
                    flush=True,
                )
            result["runs"].append(dict(offset=offset, steps=steps))
    print(json.dumps(result, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
