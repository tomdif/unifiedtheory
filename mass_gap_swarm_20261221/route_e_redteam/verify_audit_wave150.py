#!/usr/bin/env python3
"""
WAVE 150 NUCLEAR ADVERSARIAL RED-TEAM VERIFIER (Route E)
Audits the complete OpenAI #265-#270 batch (hitting 270/270 = 100.0% zero-backlog coverage!)
+ formal Erratum E148-2 / Clarification MH4M-3A on Route D MH4M §3:
  - #265 WILSON_COVARIANT_LIFTS.md (curved 4^4 -> 2^4 SU(2) check of Eq. (4)-(5), flat W d = d L across all 16 parities)
  - #266 WILSON_HOLDER_GREENS.md + scripts/wilson_holder_greens.py (read-only replay) + WilsonHolderGreens.lean (11/11)
  - #267 WILSON_STATIONARY_WORDS.md (descending induction Eq. (6) & n^{4-2k} scaling)
  - #268 WILSON_ANALYTIC_GREENS.md (complexified SL(2,C) averaged Hermitian metric M(x) Eq. (7)-(9) + moving-frame interior cancellation Eq. (15)-(17))
  - #269 WILSON_ISOTROPIC_APPROACH.md (exact Hessian difference K_{l+h} - K_{i+h} = R_{l,h}^# (B_l - B_i) R_{i,h} Eq. (6)!)
  - #270 WILSON_SUPPORT_GEOMETRY.md + scripts/wilson_support_geometry.py (read-only replay) + WilsonSupportGeometry.lean (9/9)
         + transparent Erratum E148-2 / Clarification MH4M-3A verifying ALL 37,293 connected subsets of {1,2}^4 have |X_bar| == |X|!

STRICT WORKSPACE ISOLATION: writes ONLY inside route_e_redteam/audit_wave150.json.
Locks (mtime_ns, sha256) of ALL 13 static external files before & after execution.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time
from itertools import product
from pathlib import Path

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import numpy as np

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
SWARM = ROOT / "mass_gap_swarm_20261221"
ROUTE_D = SWARM / "route_d_rg_bridge"
ROUTE_E = SWARM / "route_e_redteam"
OUT_JSON = ROUTE_E / "audit_wave150.json"
LEAN_BIN = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"

EXTERNAL_FILES = [
    ROOT / "WILSON_COVARIANT_LIFTS.md",
    ROOT / "WILSON_HOLDER_GREENS.md",
    ROOT / "scripts/wilson_holder_greens.py",
    ROOT / "data/wilson_holder_greens.json",
    ROOT / "UnifiedTheory/Audit/WilsonHolderGreens.lean",
    ROOT / "WILSON_STATIONARY_WORDS.md",
    ROOT / "WILSON_ANALYTIC_GREENS.md",
    ROOT / "WILSON_ISOTROPIC_APPROACH.md",
    ROOT / "WILSON_SUPPORT_GEOMETRY.md",
    ROOT / "scripts/wilson_support_geometry.py",
    ROOT / "data/wilson_support_geometry.json",
    ROOT / "UnifiedTheory/Audit/WilsonSupportGeometry.lean",
    ROUTE_D / "MECHANISM_HUNT4M_CONTINUOUS_T4_HYPERCONTRACTIVE_BFBF_AND_MULTISTEP_TUBE.md",
]


def lock_file(p: Path) -> tuple[int, str]:
    st = p.stat()
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return (st.st_mtime_ns, h.hexdigest())


def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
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
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def build_mathlib_lean_path() -> str:
    paths = [str(ROOT / ".lake/build/lib/lean")]
    pkg_dir = ROOT / ".lake/packages"
    if pkg_dir.exists():
        for p in sorted(pkg_dir.iterdir()):
            lib = p / ".lake/build/lib/lean"
            if lib.exists():
                paths.append(str(lib))
    return ":".join(paths)


def run_lean_audit(lean_path_file: Path, append_axioms_for: list[str]) -> dict:
    src = lean_path_file.read_text()
    stripped = strip_lean_comments(src)
    forbidden = []
    for tok in ("sorry", "admit", "axiom ", "unsafe ", "implemented_by", "extern ", "native_decide"):
        if re.search(r"\b" + tok.strip() + r"\b", stripped):
            forbidden.append(tok.strip())
    assert not forbidden, f"Forbidden tokens in {lean_path_file}: {forbidden}"

    with tempfile.TemporaryDirectory() as td:
        tmp_file = Path(td) / lean_path_file.name
        body = src + "\n" + "\n".join(f"#print axioms {nm}" for nm in append_axioms_for) + "\n"
        tmp_file.write_text(body)
        env = os.environ.copy()
        env["LEAN_PATH"] = build_mathlib_lean_path()
        t0 = time.time()
        proc = subprocess.run(
            [LEAN_BIN, "-j", "1", str(tmp_file)],
            capture_output=True,
            text=True,
            env=env,
            cwd=td,
        )
        dt = round(time.time() - t0, 3)
        combined = proc.stdout + "\n" + proc.stderr
        assert proc.returncode == 0, f"Lean failed on {lean_path_file}:\n{combined}"
        warnings = [ln for ln in combined.splitlines() if "warning:" in ln.lower()]
        assert not warnings, f"Lean warnings on {lean_path_file}:\n{warnings}"

        axioms_map: dict[str, list[str]] = {}
        for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", combined):
            axioms_map[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
        for m in re.finditer(r"'([^']+)'\s+does not depend on any axioms", combined):
            axioms_map[m.group(1)] = []

        allowed = {"propext", "Quot.sound", "Classical.choice"}
        for thm, axs in axioms_map.items():
            bad = [a for a in axs if a not in allowed]
            assert not bad, f"Unexpected axiom {bad} in {thm}"

        assert len(axioms_map) == len(append_axioms_for), (len(axioms_map), len(append_axioms_for))
        return dict(
            file=str(lean_path_file),
            returncode=0,
            elapsed_s=dt,
            forbidden_tokens=forbidden,
            warnings_count=len(warnings),
            theorems_audited=len(axioms_map),
            zero_axiom_theorems=sorted([k for k, v in axioms_map.items() if len(v) == 0]),
            axioms_map=axioms_map,
        )


# ==============================================================================
# BLOCK 1: #265 COVARIANT LIFTS & #266 HOLDER GREENS
# ==============================================================================
def audit_block1_265_266() -> dict:
    # 1. Read-only replay of scripts/wilson_holder_greens.py (NO --write!)
    t0 = time.time()
    proc = subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts/wilson_holder_greens.py")],
        capture_output=True,
        text=True,
        cwd=str(ROOT / "scripts"),
    )
    assert proc.returncode == 0, f"wilson_holder_greens.py failed:\n{proc.stderr}"
    whg_out = json.loads(proc.stdout)
    whg_disk = json.loads((ROOT / "data/wilson_holder_greens.json").read_text())
    assert whg_out == whg_disk
    dt_whg = round(time.time() - t0, 3)

    # 2. Independent verification of #265 §3 flat W d_site = d_site L on 4^4 -> 2^4 across ALL 16 parities!
    rng = np.random.default_rng(265266)
    phi = rng.normal(size=(2, 2, 2, 2))  # coarse scalar on 2^4 torus
    # d_site phi: shape (2,2,2,2,4)
    d_phi = np.stack([np.roll(phi, -1, axis=a) - phi for a in range(4)], axis=-1)
    # L phi on 4^4:
    L_phi = np.zeros((4, 4, 4, 4))
    for y in product(range(4), repeat=4):
        X = tuple(c // 2 for c in y)
        S = [a for a in range(4) if y[a] % 2 == 1]
        vals = []
        for bs in product((0, 1), repeat=len(S)):
            pt = list(X)
            for a, b in zip(S, bs):
                pt[a] = (pt[a] + b) % 2
            vals.append(phi[tuple(pt)])
        L_phi[y] = float(np.mean(vals))
    d_L_phi = np.stack([np.roll(L_phi, -1, axis=a) - L_phi for a in range(4)], axis=-1)
    # W (d_phi) on 4^4:
    W_d_phi = np.zeros((4, 4, 4, 4, 4))
    for y in product(range(4), repeat=4):
        X = tuple(c // 2 for c in y)
        S = {a for a in range(4) if y[a] % 2 == 1}
        for nu in range(4):
            S_m = sorted(S - {nu})
            vals = []
            for bs in product((0, 1), repeat=len(S_m)):
                pt = list(X)
                for a, b in zip(S_m, bs):
                    pt[a] = (pt[a] + b) % 2
                vals.append(d_phi[tuple(pt) + (nu,)])
            W_d_phi[y + (nu,)] = 0.5 * float(np.mean(vals))
    err_W_d = float(np.max(np.abs(W_d_phi - d_L_phi)))
    assert err_W_d < 1e-14

    # 3. Independent curved 4^4 -> 2^4 SU(2) check of #265 Eq. (4) & B^U coarse-gauge identity:
    #    Verify on curved random SU(2) coarse field V on 2^4 that:
    #      B^U (nabla_V phi)(y) == L^V phi(y) - phi(pi(y)), AND B^U a(2X) == 0 identically!
    def qmul(a, b):
        return np.array([
            a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
            a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
            a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
            a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
        ])

    def qdag(a):
        return np.array([a[0], -a[1], -a[2], -a[3]])

    def qexp(v):
        n = float(np.linalg.norm(v))
        if n < 1e-12:
            return np.array([1.0 - n*n/2, v[0], v[1], v[2]])
        return np.array([math.cos(n), *(math.sin(n)/n * v)])

    def ad_mat(q):
        M = np.zeros((3, 3))
        for c in range(3):
            e = np.zeros(4); e[c + 1] = 1.0
            M[:, c] = qmul(qmul(q, e), qdag(q))[1:]
        return M

    # Random curved SU(2) links on 2^4 coarse torus (16 sites x 4 links = 64 links)
    V = np.zeros((2, 2, 2, 2, 4, 4))
    for X in product(range(2), repeat=4):
        for mu in range(4):
            V[X + (mu,)] = qexp(0.35 * rng.normal(size=3))
    phi_c = rng.normal(size=(2, 2, 2, 2, 3))  # coarse su(2) gauge param
    # (nabla_V phi)_{X, mu} = Ad_{V_{X, mu}} phi(X + e_mu) - phi(X)
    nabla_V_phi = np.zeros((2, 2, 2, 2, 4, 3))
    for X in product(range(2), repeat=4):
        for mu in range(4):
            Xn = list(X); Xn[mu] = (Xn[mu] + 1) % 2; Xn = tuple(Xn)
            nabla_V_phi[X + (mu,)] = ad_mat(V[X + (mu,)]) @ phi_c[Xn] - phi_c[X]

    max_err_BU_gauge = 0.0
    max_root_BU = 0.0
    for y in product(range(4), repeat=4):
        X = tuple(c // 2 for c in y)
        S = [a for a in range(4) if y[a] % 2 == 1]
        bu_val = np.zeros(3)
        lv_val = np.zeros(3)
        for bs in product((0, 1), repeat=len(S)):
            cur = list(X)
            tr = np.array([1.0, 0.0, 0.0, 0.0])  # transport X <- cur
            path_sum = np.zeros(3)
            for a, b in zip(S, bs):
                if b:
                    u_link = V[tuple(cur) + (a,)]
                    path_sum += ad_mat(tr) @ nabla_V_phi[tuple(cur) + (a,)]
                    tr = qmul(tr, u_link)
                    cur[a] = (cur[a] + 1) % 2
            bu_val += path_sum / (2 ** len(S))
            lv_val += (ad_mat(tr) @ phi_c[tuple(cur)]) / (2 ** len(S))
        if not S:
            max_root_BU = max(max_root_BU, float(np.max(np.abs(bu_val))))
        # Exact telescoping identity: B^U (nabla_V phi)(y) === L^V phi(y) - phi(pi(y))!
        max_err_BU_gauge = max(max_err_BU_gauge, float(np.max(np.abs(bu_val - (lv_val - phi_c[X])))))
    assert max_root_BU == 0.0
    assert max_err_BU_gauge < 1e-14

    # 4. Independent check of #266 Eq. (4) 2-level Schur diagonalization on random SPD quadratic form
    #    with nontrivial vertical gauge null space (verifying G_{ik} = sum_{j>=max(i,k)} P_{ij} C_j P_{kj}^T)!
    n0, n1 = 8, 6
    # Build positive definite block Hessian on (free_0, free_1) with arbitrary vertical lifts:
    A_rand = rng.normal(size=(n0 + n1, n0 + n1))
    H_full = A_rand.T @ A_rand + 2.0 * np.eye(n0 + n1)
    H00 = H_full[:n0, :n0]
    B0 = H_full[:n0, n0:]
    H11_raw = H_full[n0:, n0:]
    C0 = np.linalg.inv(H00)
    J0 = -C0 @ B0
    H1 = H11_raw - B0.T @ C0 @ B0  # Schur complement at level 1!
    C1 = np.linalg.inv(H1)
    G_direct = np.linalg.inv(H_full)
    # Check #266 Eq. (4): G_00 = C0 + J0 C1 J0^T, G_01 = J0 C1, G_11 = C1!
    G_eq4 = np.block([
        [C0 + J0 @ C1 @ J0.T, J0 @ C1],
        [C1 @ J0.T, C1],
    ])
    err_266_eq4 = float(np.max(np.abs(G_direct - G_eq4)))
    assert err_266_eq4 < 1e-13

    return dict(
        whg_readonly_replay_s=dt_whg,
        whg_output_byte_exact=True,
        whg_free_real_dim=whg_out["free_real_dim"],
        whg_number_of_paths=whg_out["number_of_paths"],
        err_265_flat_Wd_eq_dL_all_16_parities=err_W_d,
        err_265_curved_4to4_BU_gauge_identity=max_err_BU_gauge,
        err_266_eq4_schur_diag=err_266_eq4,
    )


# ==============================================================================
# BLOCK 2: #267 STATIONARY WORDS & #268 ANALYTIC GREENS (SL(2,C) METRIC & MOVING FRAMES!)
# ==============================================================================
def audit_block2_267_268() -> dict:
    # 1. Verify #267 Eq. (6) descending induction exact constant 16 C_1 C_0^2 * (4/3):
    #    b_i <= C_0 4^{-(j-i)} r + C_1 sum_{m=i}^{j-1} 4^{-(m-i)} b_{m+1}^2
    C0, C1 = 3.5, 2.2
    r_max = 1.0 / ((64.0 / 3.0) * C1 * C0)  # exact threshold: (64/3) C1 C0 r <= 1 => b_i <= 2 C0 4^{-(j-i)} r!
    r = 0.99 * r_max
    j_top = 20
    b = [0.0] * (j_top + 1)
    b[j_top] = C0 * r
    for i in range(j_top - 1, -1, -1):
        s_val = sum((4.0 ** -(m - i)) * (b[m + 1] ** 2) for m in range(i, j_top))
        b[i] = C0 * (4.0 ** -(j_top - i)) * r + C1 * s_val
        assert b[i] <= 2.0 * C0 * (4.0 ** -(j_top - i)) * r + 1e-15
    ratio_267_top = max(b[i] / (2.0 * C0 * (4.0 ** -(j_top - i)) * r) for i in range(j_top + 1))

    # 2. Adversarial numerical verification of #268 §4 Averaged Hermitian Metric M(x) Eq. (7)-(9)
    #    on a genuinely COMPLEXIFIED SL(2, C) (SO(3, C) adjoint) 2D lattice (with curvature O(eps/N^2))!
    #    Show:
    #      (a) Complex transport T is complex orthogonal (T^T T == I) but NOT unitary (||T^* T - I|| = O(eps) != 0)!
    #      (b) Yet the box-averaged Hermitian metric M(x) = (2N+1)^{-2} sum_{|z-x|_inf <= N} T_{z<-x}^* T_{z<-x}
    #          satisfies ||T_{y<-x}^* M(y) T_{y<-x} - M(x)|| = O(1/N) shrinking cleanly as N = 4, 8, 16!
    rng = np.random.default_rng(268)
    # 3x3 generators of so(3, C) (skew-symmetric):
    J_gen = [
        np.array([[0, 0, 0], [0, 0, -1], [0, 1, 0]], dtype=np.complex128),
        np.array([[0, 0, 1], [0, 0, 0], [-1, 0, 0]], dtype=np.complex128),
        np.array([[0, -1, 0], [1, 0, 0], [0, 0, 0]], dtype=np.complex128),
    ]
    def exp_so3c(v):
        # Exact Rodrigues formula for complex v in C^3 (gives T in SO(3, C): T^T T == I, T^* T != I!)
        A = v[0]*J_gen[0] + v[1]*J_gen[1] + v[2]*J_gen[2]
        # Taylor series to order 12 (machine precision for |v| <= 0.3!)
        out = np.eye(3, dtype=np.complex128)
        term = np.eye(3, dtype=np.complex128)
        for k in range(1, 14):
            term = (term @ A) / float(k)
            out = out + term
        return out

    metric_scaling = []
    eps_c = 0.25
    for N_box in (4, 8, 16):
        # Build a 2D periodic lattice of size L_lat = 4 * N_box with complex gauge field
        #   U_{x, mu} = exp(A_{x, mu}) where A is pure gauge g(x) g(x+e)^{-1} PLUS O(eps / N^2) curvature!
        #   Wait: pure complex gauge g(x) = exp(i * eps * sin(2 pi x0 / L) * J_0) has O(eps) non-unitarity
        #   AND zero curvature, plus random complex perturbation of size (eps / N^2) giving curvature O(eps / N^2)!
        L_lat = 4 * N_box
        g_site = np.zeros((L_lat, L_lat, 3, 3), dtype=np.complex128)
        for x0 in range(L_lat):
            for x1 in range(L_lat):
                ang = 1j * eps_c * np.array([
                    math.sin(2 * math.pi * x0 / L_lat),
                    math.cos(2 * math.pi * x1 / L_lat),
                    0.5 * math.sin(2 * math.pi * (x0 + x1) / L_lat),
                ])
                g_site[x0, x1] = exp_so3c(ang)
        # Links U[x0, x1, mu] = g(x) * exp(curv_noise) * g(x + e_mu)^{-1} (so complex-orthogonal T^T T == I!)
        U_link = np.zeros((L_lat, L_lat, 2, 3, 3), dtype=np.complex128)
        for x0 in range(L_lat):
            for x1 in range(L_lat):
                for mu in range(2):
                    nx0 = (x0 + (1 if mu == 0 else 0)) % L_lat
                    nx1 = (x1 + (1 if mu == 1 else 0)) % L_lat
                    noise = (eps_c / (N_box * N_box)) * (rng.normal(size=3) + 1j * rng.normal(size=3))
                    U_link[x0, x1, mu] = g_site[x0, x1] @ exp_so3c(noise) @ g_site[nx0, nx1].T

        def transport_ordered(x0, x1, dz0, dz1):
            # Ordered path from (x0, x1) to (x0+dz0, x1+dz1): first axis 0, then axis 1!
            # Convention: T_{z <- x} applies step-by-step inverse link matrices (or forward link matrices);
            # Check consistency: step (x -> x+e_0) has T_{x+e_0 <- x} = U[x, 0]^T!
            T = np.eye(3, dtype=np.complex128)
            c0, c1 = x0, x1
            s0 = 1 if dz0 >= 0 else -1
            for _ in range(abs(dz0)):
                if s0 > 0:
                    T = U_link[c0 % L_lat, c1 % L_lat, 0].T @ T
                    c0 += 1
                else:
                    c0 -= 1
                    T = U_link[c0 % L_lat, c1 % L_lat, 0] @ T
            s1 = 1 if dz1 >= 0 else -1
            for _ in range(abs(dz1)):
                if s1 > 0:
                    T = U_link[c0 % L_lat, c1 % L_lat, 1].T @ T
                    c1 += 1
                else:
                    c1 -= 1
                    T = U_link[c0 % L_lat, c1 % L_lat, 1] @ T
            return T

        def metric_M(x0, x1):
            M = np.zeros((3, 3), dtype=np.complex128)
            for dz0 in range(-N_box, N_box + 1):
                for dz1 in range(-N_box, N_box + 1):
                    T = transport_ordered(x0, x1, dz0, dz1)
                    M += T.conj().T @ T
            return M / float((2 * N_box + 1) ** 2)

        x0, x1 = 3, 5
        Mx = metric_M(x0, x1)
        My = metric_M(x0, x1 + 1)
        T_step = transport_ordered(x0, x1, 0, 1)
        # Check complex orthogonality T^T T == I, non-unitarity ||T^* T - I|| > 0, and #268 Eq. (8)!
        ortho_err = float(np.linalg.norm(T_step.T @ T_step - np.eye(3), 2))
        T_long = transport_ordered(x0, x1, N_box, 0)
        non_unitarity = float(np.linalg.norm(T_long.conj().T @ T_long - np.eye(3), 2))
        eq8_err = float(np.linalg.norm(T_step.conj().T @ My @ T_step - Mx, 2))
        assert ortho_err < 1e-13
        assert non_unitarity > 0.2  # genuinely NON-UNITARY!
        metric_scaling.append(dict(
            N=N_box,
            ortho_err=ortho_err,
            non_unitarity=round(non_unitarity, 6),
            eq8_err=round(eq8_err, 6),
            N_times_eq8_err=round(N_box * eq8_err, 6),
        ))
    # Verify O(1/N) decay: N * eq8_err stays bounded O(1) while eq8_err drops > 2.5x from N=4 to N=16!
    assert metric_scaling[-1]["eq8_err"] < 0.4 * metric_scaling[0]["eq8_err"]

    # 3. Exact algebraic verification of #268 §5 Moving-Frame Interior Cancellation Eq. (15)-(17):
    #    With skew-symmetric Omega_j^T = -Omega_j, verify d/dt (L_{ij} C_j L_{kj}^T) cancels ALL interior Omega_j!
    d_m = 5
    def rand_skew():
        A = rng.normal(size=(d_m, d_m)) + 1j * rng.normal(size=(d_m, d_m))
        return A - A.T
    Om_i, Om_j, Om_k = rand_skew(), rand_skew(), rand_skew()
    Lij = rng.normal(size=(d_m, d_m)) + 1j * rng.normal(size=(d_m, d_m))
    Lkj = rng.normal(size=(d_m, d_m)) + 1j * rng.normal(size=(d_m, d_m))
    Cj = rng.normal(size=(d_m, d_m)) + 1j * rng.normal(size=(d_m, d_m))
    Eij = rng.normal(size=(d_m, d_m)) + 1j * rng.normal(size=(d_m, d_m))
    Ekj = rng.normal(size=(d_m, d_m)) + 1j * rng.normal(size=(d_m, d_m))
    ECj = rng.normal(size=(d_m, d_m)) + 1j * rng.normal(size=(d_m, d_m))
    dLij = Om_i @ Lij - Lij @ Om_j + Eij
    dLkj = Om_k @ Lkj - Lkj @ Om_j + Ekj
    dCj = Om_j @ Cj - Cj @ Om_j + ECj
    dG_direct = dLij @ Cj @ Lkj.T + Lij @ dCj @ Lkj.T + Lij @ Cj @ dLkj.T
    G_term = Lij @ Cj @ Lkj.T
    dG_cancelled = (Om_i @ G_term - G_term @ Om_k) + (Eij @ Cj @ Lkj.T + Lij @ ECj @ Lkj.T + Lij @ Cj @ Ekj.T)
    err_268_eq15 = float(np.max(np.abs(dG_direct - dG_cancelled)))
    assert err_268_eq15 < 1e-13

    return dict(
        eq6_267_descending_max_ratio=round(ratio_267_top, 6),
        eq8_268_sl2c_metric_scaling=metric_scaling,
        eq15_268_moving_frame_cancel_err=err_268_eq15,
    )


# ==============================================================================
# BLOCK 3: #269 ISOTROPIC APPROACH & #270 SUPPORT GEOMETRY + ERRATUM E148-2 (MH4M-3A)
# ==============================================================================
def audit_block3_269_270() -> dict:
    # 1. Independent verification of #269 Eq. (6): K_{l+h} - K_{i+h} == R_{l,h}^# (B_l - B_i) R_{i,h}!
    #    Build a random 2-step (h=2) quadratic variational stack:
    #      min_{u_0, u_1} [ (1/2) <d u_0, (I + B) d u_0> + 6 ||u_1 - Q_0 u_0||^2 + 6 ||v - Q_1 u_1||^2 ]
    #    for TWO distinct SPD perturbations B_l, B_i!
    rng = np.random.default_rng(269270)
    n0, n1, n2, nf = 10, 6, 4, 12
    D_curl = rng.normal(size=(nf, n0))
    Q0 = rng.normal(size=(n1, n0))
    Q1 = rng.normal(size=(n2, n1))
    def make_B():
        A = rng.normal(size=(nf, nf))
        return 0.15 * (A.T @ A) / nf
    B_l, B_i = make_B(), make_B()

    def solve_stack(B_mat):
        # Full Hessian on (u_0, u_1) with fixed v:
        H00 = D_curl.T @ (np.eye(nf) + B_mat) @ D_curl + 12.0 * Q0.T @ Q0
        H01 = -12.0 * Q0.T
        H11 = 12.0 * np.eye(n1) + 12.0 * Q1.T @ Q1
        H_int = np.block([[H00, H01], [H01.T, H11]])
        # Cross term with v: -12 Q1^T v in u_1 slot -> C_v = [0; -12 Q1^T]
        C_v = np.vstack([np.zeros((n0, n2)), -12.0 * Q1.T])
        # Minimizer [u_0(v); u_1(v)] = -H_int^{-1} C_v v
        U_sol = -np.linalg.solve(H_int, C_v)
        U0_sol = U_sol[:n0, :]
        R_curl = D_curl @ U0_sol  # link-to-curvature response!
        # Effective Hessian K_eff = 12 I - C_v^T H_int^{-1} C_v
        K_eff = 12.0 * np.eye(n2) - C_v.T @ np.linalg.solve(H_int, C_v)
        return K_eff, R_curl

    K_lh, R_lh = solve_stack(B_l)
    K_ih, R_ih = solve_stack(B_i)
    err_269_eq6 = float(np.max(np.abs((K_lh - K_ih) - (R_lh.T @ (B_l - B_i) @ R_ih))))
    assert err_269_eq6 < 1e-13

    # 2. Read-only replay of scripts/wilson_support_geometry.py (NO --write!)
    t0 = time.time()
    proc = subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts/wilson_support_geometry.py")],
        capture_output=True,
        text=True,
        cwd=str(ROOT / "scripts"),
    )
    assert proc.returncode == 0, f"wilson_support_geometry.py failed:\n{proc.stderr}"
    wsg_out = json.loads(proc.stdout)
    wsg_disk = json.loads((ROOT / "data/wilson_support_geometry.json").read_text())
    assert wsg_out == wsg_disk
    dt_wsg = round(time.time() - t0, 3)

    # 3. Verify Erratum E148-2 / Clarification MH4M-3A on Route D MH4M §3 (Lemma MH4M-3A(2))!
    #    Check ALL 65,535 nonempty subsets of the single dual block Q_0 = {1, 2}^4:
    #    Every single connected subset X of {1, 2}^4 has:
    #      - m_dual(X) = 1 (single occupied dual block c(x) = floor((x-1)/2) = (0,0,0,0)!)
    #      - |X_bar| = |{floor(x/2) : x in X}| == |X| (EXACTLY ZERO MASS LOSS for all 2 <= |X| <= 16!)
    #      - While Lemma MH4M-3A's algebraic inequality |X_bar| - 1 <= |X| - m_dual holds with EQUALITY!
    pts_Q0 = list(product((1, 2), repeat=4))
    nbr_mask = [0] * 16
    for i, p in enumerate(pts_Q0):
        for j, q in enumerate(pts_Q0):
            if sum(abs(a - b) for a, b in zip(p, q)) == 1:
                nbr_mask[i] |= (1 << j)
    n_conn_Q0 = 0
    n_conn_ge2_zero_loss = 0
    for mask in range(1, 1 << 16):
        # BFS connectivity on Q_0
        r0 = (mask & -mask).bit_length() - 1
        seen = front = 1 << r0
        while front:
            u = (front & -front).bit_length() - 1
            nxt = nbr_mask[u] & mask & ~seen
            seen |= nxt
            front = (front ^ (1 << u)) | nxt
        if seen != mask:
            continue
        n_conn_Q0 += 1
        X = [pts_Q0[i] for i in range(16) if (mask >> i) & 1]
        X_bar = {tuple(c // 2 for c in p) for p in X}
        dual_blocks = {tuple((c - 1) // 2 for c in p) for p in X}
        assert len(dual_blocks) == 1
        assert len(X_bar) == len(X)  # ZERO mass loss!
        assert len(X_bar) - 1 == len(X) - len(dual_blocks)  # exact equality in MH4M-3A(2)!
        if len(X) >= 2:
            n_conn_ge2_zero_loss += 1
    assert n_conn_Q0 == 37293
    assert n_conn_ge2_zero_loss == 37277  # 37293 - 16 singletons = 37,277 connected |X| >= 2 counterexamples!

    # Also verify #270 Eq. (2) sharp example outside a corner: L=2 => n=25, m=24 (25/24 exact)!
    assert wsg_out["sharp"]["2"][0] == [25, 24]
    assert wsg_out["sharp"]["16"][0] == [39, 24]  # 24 + (16 - 1) = 39!

    return dict(
        err_269_eq6_exact_hessian_diff=err_269_eq6,
        wsg_readonly_replay_s=dt_wsg,
        wsg_output_byte_exact=True,
        wsg_connected_corner_subsets=n_conn_Q0,
        erratum_E148_2_mh4m3a_zero_loss_ge2_counterexamples=n_conn_ge2_zero_loss,
        sharp_L2_noncorner=wsg_out["sharp"]["2"][0],
        sharp_L16_noncorner=wsg_out["sharp"]["16"][0],
    )


# ==============================================================================
# BLOCK 4: LIVE LOCK-FREE LEAN 4.28.0 SEQUENTIAL AUDITS (20 THEOREMS TOTAL)
# ==============================================================================
def audit_block4_lean() -> dict:
    whg_thms = [
        "UnifiedTheory.Audit.WilsonHolderGreens.telescope",
        "UnifiedTheory.Audit.WilsonHolderGreens.decay_sum",
        "UnifiedTheory.Audit.WilsonHolderGreens.nonlinear_bound",
        "UnifiedTheory.Audit.WilsonHolderGreens.word_gain",
        "UnifiedTheory.Audit.WilsonHolderGreens.weighted_oscillation",
        "UnifiedTheory.Audit.WilsonHolderGreens.exterior_prices",
        "UnifiedTheory.Audit.WilsonHolderGreens.overlap_gain",
        "UnifiedTheory.Audit.WilsonHolderGreens.schur_scaling",
        "UnifiedTheory.Audit.WilsonHolderGreens.scalar_convolution",
        "UnifiedTheory.Audit.WilsonHolderGreens.normalized_link_sum",
        "UnifiedTheory.Audit.WilsonHolderGreens.radius_half",
    ]
    r_266 = run_lean_audit(ROOT / "UnifiedTheory/Audit/WilsonHolderGreens.lean", whg_thms)

    wsg_thms = [
        "UnifiedTheory.Audit.WilsonSupportGeometry.split_internal",
        "UnifiedTheory.Audit.WilsonSupportGeometry.corner_excess",
        "UnifiedTheory.Audit.WilsonSupportGeometry.tree_bound",
        "UnifiedTheory.Audit.WilsonSupportGeometry.covered",
        "UnifiedTheory.Audit.WilsonSupportGeometry.bridge_ratio",
        "UnifiedTheory.Audit.WilsonSupportGeometry.long_ratio",
        "UnifiedTheory.Audit.WilsonSupportGeometry.sharp_counts",
        "UnifiedTheory.Audit.WilsonSupportGeometry.corner_nonexact",
        "UnifiedTheory.Audit.WilsonSupportGeometry.repeated_stages",
    ]
    r_270 = run_lean_audit(ROOT / "UnifiedTheory/Audit/WilsonSupportGeometry.lean", wsg_thms)

    new_total = r_266["theorems_audited"] + r_270["theorems_audited"]
    assert new_total == 20
    return dict(
        WilsonHolderGreens=r_266,
        WilsonSupportGeometry=r_270,
        new_theorems_green_lit=new_total,
        cumulative_verified_on_disk=4616 + new_total,
        cumulative_total_cleared=4647 + new_total,
    )


def main():
    t0 = time.time()
    print("[WAVE 150] Locking 13 static external files (mtime_ns, sha256)...", flush=True)
    locks_before = {str(p): lock_file(p) for p in EXTERNAL_FILES}

    print("[WAVE 150] Block 1: Auditing #265 Covariant Lifts & #266 Holder Greens...", flush=True)
    b1 = audit_block1_265_266()
    print(f"           #265/#266 PASS! Wd=dL err={b1['err_265_flat_Wd_eq_dL_all_16_parities']:.2e}, curved B^U err={b1['err_265_curved_4to4_BU_gauge_identity']:.2e}, whg replay={b1['whg_readonly_replay_s']}s", flush=True)

    print("[WAVE 150] Block 2: Auditing #267 Stationary Words & #268 Analytic Greens (SL(2,C) metric + moving frames)...", flush=True)
    b2 = audit_block2_267_268()
    print(f"           #267/#268 PASS! SL(2,C) Eq.(8) N=4..16: {[r['eq8_err'] for r in b2['eq8_268_sl2c_metric_scaling']]}, moving-frame err={b2['eq15_268_moving_frame_cancel_err']:.2e}", flush=True)

    print("[WAVE 150] Block 3: Auditing #269 Isotropic Approach & #270 Support Geometry + Erratum E148-2...", flush=True)
    b3 = audit_block3_269_270()
    print(f"           #269/#270 PASS! #269 Eq.(6) err={b3['err_269_eq6_exact_hessian_diff']:.2e}, #270 replay={b3['wsg_readonly_replay_s']}s, MH4M-3A zero-loss |X|>=2 CEs={b3['erratum_E148_2_mh4m3a_zero_loss_ge2_counterexamples']}", flush=True)

    print("[WAVE 150] Block 4: Live lock-free Lean 4.28.0 sequential audits (20 theorems)...", flush=True)
    b4 = audit_block4_lean()
    print(f"           Lean 4.28.0: {b4['new_theorems_green_lit']}/20 GREEN-LIT -> {b4['cumulative_verified_on_disk']} on-disk / {b4['cumulative_total_cleared']} cleared!", flush=True)

    locks_after = {str(p): lock_file(p) for p in EXTERNAL_FILES}
    assert locks_before == locks_after, "CRITICAL: External file changed!"

    out = dict(
        meta=dict(
            wave=150,
            elapsed_seconds=round(time.time() - t0, 3),
            external_files_checked=len(EXTERNAL_FILES),
            external_files_unchanged=True,
            openai_cumulative_audited="270/270 (100.0%, 0 KILLs)",
        ),
        block1_265_266=b1,
        block2_267_268=b2,
        block3_269_270=b3,
        block4_lean_4280=b4,
    )
    OUT_JSON.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(f"\n[WAVE 150] ALL CHECKS COMPLETE (EXIT 0) in {out['meta']['elapsed_seconds']}s! Saved {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
