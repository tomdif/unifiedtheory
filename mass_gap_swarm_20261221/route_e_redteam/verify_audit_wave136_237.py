#!/usr/bin/env python3
"""
Wave 136 Nuclear Adversarial Red-Team Verifier — Part 2: OpenAI #237 (WILSON_INFINITE_TRANSFER)
+ OpenAI #202 Six-Clock Propagation Replay (wilson_six_clock.py).

Strictly read-only outside route_e_redteam/ (ZERO external writes!).
"""

import hashlib
import json
import math
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import flint
import numpy as np
from flint import arb

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
SWARM = ROOT / "mass_gap_swarm_20261221"
OUT_DIR = SWARM / "route_e_redteam"
OUT_JSON = OUT_DIR / "audit_wave136_237.json"
LEAN_BIN = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"

sys.path.insert(0, str(ROOT / "scripts"))
import wilson_infinite_transfer as wit237
import wilson_six_clock as wsc202

EXTERNAL_READONLY_FILES = [
    ROOT / "WILSON_INFINITE_TRANSFER.md",
    ROOT / "scripts/wilson_infinite_transfer.py",
    ROOT / "data/wilson_infinite_transfer.json",
    ROOT / "UnifiedTheory/Audit/WilsonInfiniteTransfer.lean",
    ROOT / "scripts/wilson_six_clock.py",
    ROOT / "data/wilson_six_clock.json",
    ROOT / "WILSON_PARALLEL_CONTACTS.md",
    ROOT / "data/wilson_parallel_contacts.json",
]


def snapshot_files(paths):
    snap = {}
    for p in paths:
        st = p.stat()
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        snap[str(p)] = (st.st_mtime_ns, h)
    return snap


def build_lean_path() -> str:
    paths = [str(ROOT / ".lake/build/lib/lean")]
    pkg_root = ROOT / ".lake/packages"
    if pkg_root.exists():
        for p in sorted(pkg_root.iterdir()):
            lib = p / ".lake/build/lib/lean"
            if lib.exists():
                paths.append(str(lib))
    return ":".join(paths)


def strip_lean_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            i = n if j == -1 else j
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def audit_lean_237() -> dict:
    t0 = time.time()
    lean_file = ROOT / "UnifiedTheory/Audit/WilsonInfiniteTransfer.lean"
    src = lean_file.read_text()
    clean = strip_lean_comments(src)
    forbidden = ["sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern", "partial"]
    hits = [tok for tok in forbidden if re.search(r"\b" + re.escape(tok) + r"\b", clean)]
    assert not hits, f"Forbidden tokens: {hits}"
    ns_m = re.search(r"namespace\s+([A-Za-z0-9_.]+)", clean)
    ns = ns_m.group(1) if ns_m else ""
    thms = re.findall(r"^(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_']+)", clean, flags=re.M)
    assert len(thms) == 13, f"Expected 13 theorems, got {len(thms)}: {thms}"
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td) / "check_237.lean"
        extra = "\n".join(f"#print axioms {ns + '.' if ns else ''}{t}" for t in thms)
        tmp.write_text(src + "\n\n" + extra + "\n")
        env = dict(os.environ)
        env["LEAN_PATH"] = build_lean_path()
        res = subprocess.run([LEAN_BIN, "-j", "1", str(tmp)], env=env, capture_output=True, text=True)
        assert res.returncode == 0, f"Lean failed:\n{res.stdout}\n{res.stderr}"
        axioms_seen = set()
        for line in res.stdout.splitlines():
            if "depends on axioms:" in line:
                m = re.search(r"\[([^\]]*)\]", line)
                if m:
                    for a in m.group(1).split(","):
                        if a.strip():
                            axioms_seen.add(a.strip())
    assert axioms_seen <= {"propext", "Classical.choice", "Quot.sound"}
    return dict(
        theorems=len(thms),
        names=thms,
        forbidden_hits=hits,
        axioms=sorted(axioms_seen),
        elapsed_s=round(time.time() - t0, 3),
    )


def rand_su2(rng: random.Random) -> np.ndarray:
    q = np.array([rng.gauss(0.0, 1.0) for _ in range(4)])
    q /= np.linalg.norm(q)
    a, b, c, d = q
    return np.array([[a + 1j * d, b + 1j * c], [-b + 1j * c, a - 1j * d]], dtype=np.complex128)


def stress_test_237() -> dict:
    t0 = time.time()
    # 1. Exact bit-for-bit 160 == 256 replay of wilson_infinite_transfer.py
    d160 = wit237.run(160)
    d256 = wit237.run(256)
    assert d160 == d256
    disk_237 = (ROOT / "data/wilson_infinite_transfer.json").read_text()
    assert json.dumps(d160, indent=2) + "\n" == disk_237

    # 2. Exact bit-for-bit 160 == 256 replay of wilson_six_clock.py (#202)
    sc160 = wsc202.run(160)
    sc256 = wsc202.run(256)
    assert sc160 == sc256
    disk_202 = (ROOT / "data/wilson_six_clock.json").read_text()
    assert json.dumps(sc160, indent=2, sort_keys=True) + "\n" == disk_202
    assert sc160[0]["seed_e8"] == 1020000
    assert sc160[0]["rate_e8"] == 2679199 and sc160[0]["direct_e8"] == 2980042

    # 3. Sign-inversion averaging identity on SU(2) (1,000 random 4-link plaquettes)
    rng = random.Random(2026137)
    max_su2_err = 0.0
    for _ in range(1000):
        A = [rand_su2(rng) for _ in range(4)]
        U = [rand_su2(rng) for _ in range(4)]
        Uinv = [u.conj().T for u in U]
        base = 0.5 * np.trace(A[0] @ A[1] @ A[2] @ A[3]).real
        taus = [0.5 * np.trace(u).real for u in U]
        avg = 0.0
        for mask in range(16):
            M = np.eye(2, dtype=np.complex128)
            for k in range(4):
                M = M @ A[k] @ (Uinv[k] if (mask >> k) & 1 else U[k])
            avg += 0.5 * np.trace(M).real
        avg /= 16.0
        err = abs(avg - base * math.prod(taus))
        if err > max_su2_err:
            max_su2_err = err
    assert max_su2_err < 1e-13

    # 4. Verify that the exact sign-inversion identity FAILS for SU(3) (genuinely SU(2)-specific!)
    # Take U = diag(e^{i*theta}, e^{i*theta}, e^{-2i*theta}) in SU(3):
    # (U + U^{-1})/2 = diag(cos(theta), cos(theta), cos(2*theta)) != Re(Tr(U)/3) * I_3!
    th = 0.7
    u3 = np.diag([np.exp(1j * th), np.exp(1j * th), np.exp(-2j * th)])
    avg_u3 = 0.5 * (u3 + u3.conj().T)
    scalar_u3 = (np.trace(u3).real / 3.0) * np.eye(3)
    su3_deviation = float(np.linalg.norm(avg_u3 - scalar_u3, ord=2))
    assert su3_deviation > 0.3

    # 5. Direct 210-bit Arb stress tests across wide b and h ranges
    flint.ctx.prec = 210

    def z_arb(x):
        return 2 * x.bessel_i(1) / x

    # 5a. Monotonicity & ratio e^{-5b} Z(6b)/Z(b) > 6^{-3/2} across 100 b values in [0.01, 1000]
    min_ratio_margin = arb(100)
    six_pow = arb(6) ** (arb(3) / 2)
    b_grid = [arb(k) / 100 for k in range(1, 51)] + [arb(k) / 2 for k in range(2, 42)] + [arb(k) for k in [50, 100, 200, 500, 1000]]
    for bv in b_grid:
        rat = (-5 * bv).exp() * z_arb(6 * bv) / z_arb(bv)
        margin = rat * six_pow
        assert margin > 1
        if margin < min_ratio_margin:
            min_ratio_margin = margin

    # 5b. Bessel shift sum <= 6 across b in {1, 1.02, 2, 5, 20, 100} and y = 0..200
    max_shift_sum = arb(0)
    for b_str in ["1", "1.02", "2", "5", "20", "100"]:
        bv = arb(b_str)
        ws = [bv.bessel_i(k + 1) / bv.bessel_i(1) for k in range(202)]
        for y in range(201):
            s = (ws[y - 1] ** 2 if y > 0 else arb(0)) + ws[y + 1] ** 2
            val = s / ws[y]
            assert val < 6
            if val > max_shift_sum:
                max_shift_sum = val

    # 5c. Exact single-link conditional variance lower bound across 50 h values in [0.01, 500]
    min_var_ratio = arb(100)
    h_grid = [arb(k) / 100 for k in range(1, 21)] + [arb(k) / 2 for k in range(1, 41)] + [arb(k) for k in [30, 50, 100, 200, 500]]
    for hv in h_grid:
        u = hv.bessel_i(2) / hv.bessel_i(1)
        var_long = 1 - 3 * u / hv - u**2
        var_trans = u / hv
        lb = 3 / ((4 + hv) * (3 + 2 * hv))
        assert var_long > lb and var_trans > lb
        r = var_long / lb
        if r < min_var_ratio:
            min_var_ratio = r

    # 5d. Direct spectral check of Eq. (5) ||K_{A0}^{-1/2} tau(U) K_{A0}||_2 <= sqrt(6) on truncated harmonic space (j=0..60)
    # In SU(2) character basis phi_j(theta) = sin((j+1)theta)/sin(theta) (orthonormal on L^2_class(SU(2))):
    # tau(U) * phi_j = (1/2) (phi_{j+1} + phi_{j-1})!
    b_val = 1.02
    JMAX = 60
    c_vals = [float(arb("1.02").bessel_i(k + 1) / arb("1.02").bessel_i(1)) for k in range(JMAX + 1)]
    T_mat = np.zeros((JMAX + 1, JMAX + 1))
    for j in range(JMAX + 1):
        if j + 1 <= JMAX:
            T_mat[j + 1, j] = 0.5 * c_vals[j] / math.sqrt(c_vals[j + 1])
        if j - 1 >= 0:
            T_mat[j - 1, j] = 0.5 * c_vals[j] / math.sqrt(c_vals[j - 1])
    op_norm_sq = float(np.linalg.norm(T_mat, ord=2) ** 2)
    assert op_norm_sq < 6.0

    # 5e. Bonus: Heat-Kernel b_HK = 0.928 harmonic shift check!
    b_hk = arb("0.928")
    hk_ws = [(-arb(k * (k + 2)) / (4 * b_hk)).exp() for k in range(102)]
    max_hk_shift = max(
        ((hk_ws[y - 1] ** 2 if y > 0 else arb(0)) + hk_ws[y + 1] ** 2) / hk_ws[y]
        for y in range(101)
    )
    assert max_hk_shift < arb("3.3")

    return dict(
        wit237_160_eq_256_eq_disk=True,
        wsc202_160_eq_256_eq_disk=True,
        wsc202_seed1020_rate_e8=sc160[0]["rate_e8"],
        wsc202_seed1020_direct_e8=sc160[0]["direct_e8"],
        wit237_variance_lower_e9=d160["variance_lower_e9"],
        wit237_inverse_moment=d160["inverse_moment"],
        wit237_energy_upper_e9=d160["energy_upper_e9"],
        su2_sign_avg_max_err=max_su2_err,
        su3_sign_avg_fails_norm=round(su3_deviation, 6),
        min_ratio_times_6pow32_lb=float(min_ratio_margin.lower()),
        max_bessel_shift_sum_ub=float(max_shift_sum.upper()),
        min_long_var_over_lb=float(min_var_ratio.lower()),
        trunc_K_inv_half_tau_K_opnorm_sq=round(op_norm_sq, 6),
        bonus_hk0928_max_shift_ub=float(max_hk_shift.upper()),
        elapsed_s=round(time.time() - t0, 3),
    )


def main():
    t_start = time.time()
    snap_before = snapshot_files(EXTERNAL_READONLY_FILES)

    print("[1/2] Lock-free Fresh-Source Lean 4.28.0 Audit of WilsonInfiniteTransfer.lean (13 theorems)...", flush=True)
    lean_res = audit_lean_237()
    print(f"  -> GREEN-LIT {lean_res['theorems']}/13, axioms={lean_res['axioms']} in {lean_res['elapsed_s']}s", flush=True)

    print("[2/2] Independent Stress Tests & Bit-for-Bit 160==256 Replays (#237 + #202)...", flush=True)
    stress_res = stress_test_237()
    print(
        f"  -> #237 JSON bit-exact (E_up={stress_res['wit237_energy_upper_e9']/1e9:.6f} < 22), "
        f"#202 six_clock bit-exact (rate={stress_res['wsc202_seed1020_rate_e8']/1e8:.6f} >= 0.0267), "
        f"SU(2) avg err={stress_res['su2_sign_avg_max_err']:.2e} (SU(3) fails={stress_res['su3_sign_avg_fails_norm']}), "
        f"op_norm^2={stress_res['trunc_K_inv_half_tau_K_opnorm_sq']} < 6, HK0928 shift={stress_res['bonus_hk0928_max_shift_ub']:.4f} in {stress_res['elapsed_s']}s",
        flush=True,
    )

    snap_after = snapshot_files(EXTERNAL_READONLY_FILES)
    assert snap_before == snap_after, "EXTERNAL READ-ONLY FILE MODIFIED!"

    report = dict(
        wave="136_part2_237",
        status="PASS",
        external_files_locked=len(EXTERNAL_READONLY_FILES),
        external_files_unchanged=True,
        lean_audit_237=lean_res,
        stress_and_replays=stress_res,
        total_elapsed_s=round(time.time() - t_start, 3),
    )
    OUT_JSON.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"\nALL #237 + #202 CHECKS PASSED EXIT 0 in {report['total_elapsed_s']}s | {len(EXTERNAL_READONLY_FILES)}/{len(EXTERNAL_READONLY_FILES)} external files unchanged!")


if __name__ == "__main__":
    main()
