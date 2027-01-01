#!/usr/bin/env python3
"""
WAVE 143 NUCLEAR ADVERSARIAL RED-TEAM VERIFICATION SCRIPT
Targets:
  1. OpenAI #246 (WILSON_GAUSSIAN_CONTACT.md + scripts/wilson_gaussian_contact.py
     + data/wilson_gaussian_contact.json + UnifiedTheory/Audit/WilsonGaussianContact.lean)
  2. Transparent Erratum E141-2 verification (hard-wall bivariate Gaussian derivative)
  3. Exact Pillar-I -> #246 interface certification with Route B MH2F (Obs E143-1)
  4. OpenAI #247 (WILSON_RADIAL_DETERMINANT.md + scripts/wilson_radial_determinant.py
     + data/wilson_radial_determinant.json + UnifiedTheory/Audit/WilsonRadialDeterminant.lean)

STRICT ISOLATION:
  - Writes ONLY inside route_e_redteam/audit_wave143.json.
  - Zero external writes; snapshots & asserts (mtime_ns, sha256) invariance of ALL 9 external files.
  - Lock-free single-process LEAN_PATH=... lean -j 1 in mktemp -d (NEVER lake build/env).
"""

import hashlib
import importlib.util
import json
import math
import os
import re
import subprocess
import tempfile
import time
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

import numpy as np
import sympy as sp
from flint import arb, ctx

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
OUT_DIR = ROOT / "mass_gap_swarm_20261221" / "route_e_redteam"
OUT_JSON = OUT_DIR / "audit_wave143.json"
LEAN_BIN = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"

EXTERNAL_FILES = [
    ROOT / "WILSON_GAUSSIAN_CONTACT.md",
    ROOT / "UnifiedTheory" / "Audit" / "WilsonGaussianContact.lean",
    ROOT / "scripts" / "wilson_gaussian_contact.py",
    ROOT / "data" / "wilson_gaussian_contact.json",
    ROOT / "mass_gap_swarm_20261221" / "route_b_affinity" / "verify_mechanism_hunt2f.json",
    ROOT / "WILSON_RADIAL_DETERMINANT.md",
    ROOT / "UnifiedTheory" / "Audit" / "WilsonRadialDeterminant.lean",
    ROOT / "scripts" / "wilson_radial_determinant.py",
    ROOT / "data" / "wilson_radial_determinant.json",
]


def snapshot_files(paths):
    snap = {}
    for p in paths:
        st = p.stat()
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        snap[str(p)] = (st.st_mtime_ns, h)
    return snap


def assert_files_unchanged(before, paths):
    after = snapshot_files(paths)
    for k in before:
        assert before[k] == after[k], f"EXTERNAL FILE MUTATED: {k}"
    return len(before)


def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def build_lean_path():
    parts = [str(ROOT / ".lake" / "build" / "lib" / "lean")]
    pkg_dir = ROOT / ".lake" / "packages"
    if pkg_dir.exists():
        for p in sorted(pkg_dir.iterdir()):
            lib = p / ".lake" / "build" / "lib" / "lean"
            if lib.exists():
                parts.append(str(lib))
    return ":".join(parts)


# =====================================================================
# BLOCK 1: READ-ONLY IMPORTLIB REPLAY OF #246 scripts/wilson_gaussian_contact.py
# =====================================================================
def run_block1_replay_246():
    print("[Block 1] Read-only importlib replay of #246 scripts/wilson_gaussian_contact.py ...", flush=True)
    script_path = ROOT / "scripts" / "wilson_gaussian_contact.py"
    disk_json_path = ROOT / "data" / "wilson_gaussian_contact.json"

    spec = importlib.util.spec_from_file_location("wgc_ro", str(script_path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    a160 = mod.proof(160)
    a256 = mod.proof(256)
    assert a160 == a256, "160-bit != 256-bit in wilson_gaussian_contact.py"
    pruf = mod.prufer()
    cell = mod.tree_cell()
    blob = json.dumps(dict(prufer=pruf, cell=cell, **a160), indent=2) + "\n"
    disk_blob = disk_json_path.read_text()
    assert blob == disk_blob, "Replay JSON does not match disk data/wilson_gaussian_contact.json!"
    print(f"  [PASS] 160==256==disk bit-exact! prufer={pruf}, cell={cell}", flush=True)
    return dict(prec_160_eq_256=True, bit_exact_disk_match=True, prufer=pruf, cell=cell, proof=a160)


# =====================================================================
# BLOCK 2: NUCLEAR MATHEMATICAL KILL-TESTS ON #246 §§2-8
# =====================================================================
def test_sec2_hard_wall():
    print("[Block 2.1] #246 §2 Hard-wall bivariate Gaussian derivative (Erratum E141-2) ...", flush=True)
    R_sym, x = sp.symbols("R x", positive=True, real=True)
    I_expr = sp.integrate((x**2 - 1) * sp.exp(-(x**2) / 2) / sp.sqrt(2 * sp.pi), (x, -R_sym, R_sym))
    p_dd_sym = sp.simplify(I_expr**2)
    target = 4 * R_sym**2 * sp.exp(-(R_sym**2)) / (2 * sp.pi)
    assert sp.simplify(p_dd_sym - target) == 0

    xs, ws = np.polynomial.legendre.leggauss(48)
    max_rel_err = 0.0
    vals = {}
    for R_val in [1.0, 1.5, 2.0]:
        u = R_val * xs
        w = R_val * ws
        U, V = np.meshgrid(u, u, indexing="ij")
        W = np.outer(w, w)

        def prob(h):
            det = 1.0 - h * h
            dens = np.exp(-(U * U - 2.0 * h * U * V + V * V) / (2.0 * det)) / (
                2.0 * math.pi * math.sqrt(det)
            )
            return float(np.sum(W * dens))

        eps = 1e-4
        p0, pp, pm = prob(0.0), prob(eps), prob(-eps)
        p_d_fd = (pp - pm) / (2.0 * eps)
        p_dd_fd = (pp - 2.0 * p0 + pm) / (eps * eps)
        exact = 4.0 * R_val**2 * math.exp(-(R_val**2)) / (2.0 * math.pi)
        rel_err = abs(p_dd_fd - exact) / exact
        assert abs(p_d_fd) < 1e-12
        assert rel_err < 1e-6
        max_rel_err = max(max_rel_err, rel_err)
        vals[str(R_val)] = dict(exact=exact, fd=p_dd_fd, rel_err=rel_err)

    print(f"  [PASS] SymPy exact == 0 & 2D quadrature FD max_rel_err={max_rel_err:.3e}", flush=True)
    return dict(sympy_exact_zero=True, max_fd_rel_err=max_rel_err, spot_checks=vals)


def su2_adj_so3(rng):
    q = rng.normal(size=4)
    q /= np.linalg.norm(q)
    w, x, y, z = q
    return np.array(
        [
            [1 - 2 * (y * y + z * z), 2 * (x * y - w * z), 2 * (x * z + w * y)],
            [2 * (x * y + w * z), 1 - 2 * (x * x + z * z), 2 * (y * z - w * x)],
            [2 * (x * z - w * y), 2 * (y * z + w * x), 1 - 2 * (x * x + y * y)],
        ],
        dtype=np.float64,
    )


def test_sec3_nonabelian_gauge_elimination():
    print("[Block 2.2] #246 §3 Odd-site gauge elimination (L=4,6,8 geom + L=4 & L=2 non-Abelian J_U) ...", flush=True)
    geom_res = {}
    for L in [4, 6, 8]:
        dirs = range(4)

        def step(x, d, L=L):
            return tuple((a + (j == d)) % L for j, a in enumerate(x))

        def dist(x, y, L=L):
            return max(min(abs(a - b), L - abs(a - b)) for a, b in zip(x, y))

        def route(x):
            t = []
            x = list(x)
            while any(a % 2 for a in x):
                d = next(j for j in dirs if x[j] % 2)
                x[d] -= 1
                t.append((tuple(x), d))
            return t

        edges = [(x, d) for x in product(range(L), repeat=4) for d in dirs]
        tree = set(e for x, d in edges if d == 0 for e in route(x))
        assert 64 * len(tree) == 15 * len(edges)
        deps = {e: [] for e in edges}
        for e in set(edges) - tree:
            x, d = e
            deps[e].append(e)
            for t in route(x) + route(step(x, d)):
                deps[t].append(e)
        support = {e: set(v) for e, v in deps.items()}
        hits = {e: 0 for e in set(edges) - tree}
        row = max(map(len, deps.values()))
        for adj in deps.values():
            for f in adj:
                hits[f] += 1
        col = max(hits.values())
        max_link_dist = max(dist(x[0], f[0]) for x, adj in deps.items() for f in adj)
        uses = {f: 0 for f in hits}
        peak = 0
        max_face_dist = 0
        for e in edges:
            x, d = e
            for f in support[e]:
                uses[f] += 1
            for j in range(d):
                links = [e, (step(x, d), j), (step(x, j), d), (x, j)]
                sup = set().union(*(support[a] for a in links))
                peak = max(peak, len(sup))
                for f in sup:
                    max_face_dist = max(max_face_dist, dist(x, f[0]))
                    uses[f] += 1
        max_inc = max(uses.values())
        assert row <= 64 and col <= 9 and max_link_dist <= 2
        assert peak <= 256 and max_face_dist <= 3 and max_inc <= 63
        geom_res[f"L={L}"] = dict(
            row_mult=row,
            col_mult=col,
            max_link_dist=max_link_dist,
            largest_face=peak,
            max_face_dist=max_face_dist,
            largest_inc=max_inc,
        )

    def build_nonabelian_J(L, seed):
        rng = np.random.default_rng(seed)

        def stepL(x, d):
            return tuple((a + (j == d)) % L for j, a in enumerate(x))

        def routeL(x):
            t = []
            x = list(x)
            while any(a % 2 for a in x):
                d = next(j for j in range(4) if x[j] % 2)
                x[d] -= 1
                t.append((tuple(x), d))
            return t

        sites = list(product(range(L), repeat=4))
        odd_sites = [x for x in sites if any(a % 2 for a in x)]
        edges = [(x, d) for x in sites for d in range(4)]
        edge_idx = {e: i for i, e in enumerate(edges)}
        odd_idx = {x: i for i, x in enumerate(odd_sites)}
        R_bg = {e: su2_adj_so3(rng) for e in edges}

        tree_edges = set(t for x in odd_sites for t in routeL(x))
        free_edges = [e for e in edges if e not in tree_edges]
        free_idx = {e: i for i, e in enumerate(free_edges)}

        # Sparse dict representation of J_U: map e -> dict(f -> 3x3 block)
        J_blocks = {e: {e: np.eye(3)} for e in free_edges}
        inc_at = {u: [] for u in odd_sites}
        for e in edges:
            x, d = e
            y = stepL(x, d)
            if x in odd_idx:
                inc_at[x].append((e, np.eye(3)))
            if y in odd_idx:
                inc_at[y].append((e, -R_bg[e]))

        tree_list = sorted(
            list(tree_edges),
            key=lambda t: sum(a % 2 for a in stepL(t[0], t[1])),
            reverse=True,
        )
        for t in tree_list:
            u = stepL(t[0], t[1])
            Rt_inv = R_bg[t].T
            acc = {}
            for e, coeff in inc_at[u]:
                if e == t:
                    continue
                for f, blk in J_blocks[e].items():
                    prod_blk = Rt_inv @ (coeff @ blk)
                    acc[f] = acc.get(f, np.zeros((3, 3))) + prod_blk
            J_blocks[t] = acc

        # Verify D_U J_U == 0 sparsely at EVERY odd site and EVERY free edge
        max_DU_JU = 0.0
        for u in odd_sites:
            acc = {}
            for e, coeff in inc_at[u]:
                for f, blk in J_blocks[e].items():
                    acc[f] = acc.get(f, np.zeros((3, 3))) + coeff @ blk
            for blk in acc.values():
                max_DU_JU = max(max_DU_JU, float(np.max(np.abs(blk))))
        assert max_DU_JU < 1e-13

        # Verify every 3x3 block norm <= multiplicity in deps
        depsL = {e: [] for e in edges}
        for e in free_edges:
            x, d = e
            depsL[e].append(e)
            for t in routeL(x) + routeL(stepL(x, d)):
                depsL[t].append(e)
        max_row_bnorm = 0.0
        col_bnorms = {f: 0.0 for f in free_edges}
        max_blk_excess = -1.0
        for e in edges:
            counts = {}
            for f in depsL[e]:
                counts[f] = counts.get(f, 0) + 1
            rsum = 0.0
            for f, blk in J_blocks[e].items():
                bn = float(np.linalg.norm(blk, ord=2))
                c_exp = counts.get(f, 0)
                max_blk_excess = max(max_blk_excess, bn - c_exp)
                assert bn <= c_exp + 1e-12
                rsum += bn
                col_bnorms[f] += bn
            max_row_bnorm = max(max_row_bnorm, rsum)
        max_col_bnorm = max(col_bnorms.values())
        assert max_row_bnorm <= 49.0 + 1e-11 and max_col_bnorm <= 8.0 + 1e-11

        # Fast power iteration for ||J_U||_op^2 using sparse J_blocks
        n_f = len(free_edges)
        v = rng.normal(size=(n_f, 3))
        v /= np.linalg.norm(v)
        lam_est = 0.0
        for _ in range(60):
            # y_e = sum_f J_{e, f} v_f
            y_map = {}
            for e in edges:
                acc_v = np.zeros(3)
                for f, blk in J_blocks[e].items():
                    acc_v += blk @ v[free_idx[f]]
                y_map[e] = acc_v
            # w_f = sum_e J_{e, f}^T y_e
            w = np.zeros((n_f, 3))
            for e in edges:
                ye = y_map[e]
                for f, blk in J_blocks[e].items():
                    w[free_idx[f]] += blk.T @ ye
            lam_est = float(np.linalg.norm(w))
            v = w / lam_est
        assert lam_est <= 576.0

        extra = {}
        if L == 2:
            # Dense exact SVD / eigvalsh on full cell (15 odd, 64 edges, 49 free => 147x147)
            D_dense = np.zeros((3 * len(odd_sites), 3 * len(edges)))
            for u in odd_sites:
                ui = odd_idx[u]
                for e, coeff in inc_at[u]:
                    ei = edge_idx[e]
                    D_dense[3 * ui : 3 * ui + 3, 3 * ei : 3 * ei + 3] += coeff
            J_dense = np.zeros((3 * len(edges), 3 * n_f))
            for e in edges:
                ei = edge_idx[e]
                for f, blk in J_blocks[e].items():
                    fi = free_idx[f]
                    J_dense[3 * ei : 3 * ei + 3, 3 * fi : 3 * fi + 3] = blk
            assert np.linalg.eigvalsh(D_dense @ D_dense.T)[0] > 1e-10
            JtJ = J_dense.T @ J_dense
            ev_JtJ = np.linalg.eigvalsh(JtJ)
            assert ev_JtJ[0] >= 1.0 - 1e-12 and ev_JtJ[-1] <= 576.0
            A_c = rng.normal(size=(3 * n_f, 3 * n_f))
            C_mat = 0.01 * np.eye(3 * n_f) + (A_c @ A_c.T) / (3 * n_f)
            L_c = np.linalg.cholesky(C_mat)
            lam_G_pos = float(np.linalg.eigvalsh(L_c.T @ JtJ @ L_c)[0])
            lam_C_min = float(np.linalg.eigvalsh(C_mat)[0])
            assert lam_C_min >= lam_G_pos / 576.0 - 1e-14
            extra = dict(
                dense_J_op_sq=float(ev_JtJ[-1]),
                dense_J_min_sq=float(ev_JtJ[0]),
                lam_C_min=lam_C_min,
                lam_G_pos_div_576=lam_G_pos / 576.0,
            )

        return dict(
            L=L,
            max_DU_JU=max_DU_JU,
            max_row_bnorm=max_row_bnorm,
            max_col_bnorm=max_col_bnorm,
            max_blk_excess=max_blk_excess,
            power_J_op_sq=lam_est,
            **extra,
        )

    na_L2 = build_nonabelian_J(2, 14301)
    na_L4 = build_nonabelian_J(4, 14302)
    print(
        f"  [PASS] L=4,6,8 geom OK; L=4 sparse non-Abelian ||D_U J_U||={na_L4['max_DU_JU']:.2e}, "
        f"row={na_L4['max_row_bnorm']:.2f}<=49, col={na_L4['max_col_bnorm']:.2f}<=8, "
        f"||J||^2={na_L4['power_J_op_sq']:.2f}<=576; L=2 dense C_min={na_L2['lam_C_min']:.5f}>=G/576={na_L2['lam_G_pos_div_576']:.5f}",
        flush=True,
    )
    return dict(geom=geom_res, nonabelian_L2=na_L2, nonabelian_L4=na_L4)


def test_sec4_sec5_bkar_hardwall_and_psd():
    print("[Block 2.3] #246 §§4-5 PSD C(u)>=gI, exact 3-block hard-wall BKAR (2-simplex), Hermite ...", flush=True)
    x, y, t = sp.symbols("x y t", real=True)
    for k in range(9):
        He_k = sp.simplify((-1) ** k * sp.exp(x**2 / 2) * sp.diff(sp.exp(-(x**2) / 2), x, k))
        norm_sq = sp.integrate(He_k**2 * sp.exp(-(x**2) / 2) / sp.sqrt(2 * sp.pi), (x, -sp.oo, sp.oo))
        assert sp.simplify(norm_sq - sp.factorial(k)) == 0

    c11, c22, c12 = sp.symbols("c11 c22 c12", positive=True)
    det = c11 * c22 - t**2 * c12**2
    p2 = sp.exp(-(c22 * x**2 - 2 * t * c12 * x * y + c11 * y**2) / (2 * det)) / (
        2 * sp.pi * sp.sqrt(det)
    )
    assert sp.simplify(sp.diff(p2, t) - c12 * sp.diff(p2, x, y)) == 0

    # 200 random 5-block PSD preservation tests
    rng = np.random.default_rng(14303)
    g, M_cap = 0.05, 5.0
    n_blk = 5
    blk_sizes = [3, 4, 2, 3, 2]
    N_tot = sum(blk_sizes)
    blk_of = np.array([bi for bi, sz in enumerate(blk_sizes) for _ in range(sz)])
    min_C_excess, max_G_excess = 1e9, -1e9
    for _ in range(200):
        A_r = rng.normal(size=(N_tot, N_tot))
        S_r = A_r @ A_r.T
        S_r = S_r / (np.linalg.norm(S_r, ord=2) + 1e-12) * (M_cap - g)
        C = g * np.eye(N_tot) + S_r
        edges_all = [(i, j) for i in range(n_blk) for j in range(i + 1, n_blk)]
        rng.shuffle(edges_all)
        parent = list(range(n_blk))

        def find(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a

        forest = []
        for i, j in edges_all:
            if rng.random() < 0.8 and find(i) != find(j):
                parent[find(i)] = find(j)
                forest.append((i, j, float(rng.uniform(0.0, 1.0))))
        M_blk = np.eye(n_blk)
        adj = {i: [] for i in range(n_blk)}
        for i, j, w in forest:
            adj[i].append((j, w))
            adj[j].append((i, w))
        for src in range(n_blk):
            stack = [(src, 1.0)]
            seen = {src}
            while stack:
                cur, mn = stack.pop()
                M_blk[src, cur] = mn
                for nxt, w in adj[cur]:
                    if nxt not in seen:
                        seen.add(nxt)
                        stack.append((nxt, min(mn, w)))
        C_u = M_blk[np.ix_(blk_of, blk_of)] * C
        eigs = np.linalg.eigvalsh(C_u)
        min_C_excess = min(min_C_excess, float(eigs[0] - g))
        max_G_excess = max(max_G_excess, float(eigs[-1] - M_cap))
        assert eigs[0] >= g - 1e-13 and eigs[-1] <= M_cap + 1e-13

    # Exact 3-block hard-wall BKAR with smooth 2-simplex splitting of [0, 1]^2 (no diagonal kink!)
    C3 = np.array([[1.0, 0.25, -0.15], [0.25, 1.1, 0.20], [-0.15, 0.20, 0.95]], dtype=np.float64)
    g3 = 0.5
    R3 = 1.4
    xs, ws = np.polynomial.legendre.leggauss(22)
    u = R3 * xs
    w = R3 * ws
    X1, X2, X3 = np.meshgrid(u, u, u, indexing="ij")
    W3 = np.einsum("i,j,k->ijk", w, w, w)
    Z_pts = np.stack([X1, X2, X3], axis=-1)

    def eval_p_and_derivs(Cm, order_pairs):
        invC = np.linalg.inv(Cm)
        detC = np.linalg.det(Cm)
        q = np.einsum("ij,...j->...i", invC, Z_pts)
        quad = np.einsum("...i,...i->...", Z_pts, q)
        p = np.exp(-0.5 * quad) / ((2.0 * math.pi) ** 1.5 * math.sqrt(detC))
        if len(order_pairs) == 0:
            return p
        if len(order_pairs) == 1:
            a, b = order_pairs[0]
            return (q[..., a] * q[..., b] - invC[a, b]) * p
        a, b = order_pairs[0]
        c, d = order_pairs[1]
        term4 = q[..., a] * q[..., b] * q[..., c] * q[..., d]
        pairs = [((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]
        term2 = sum(
            invC[i1, i2] * q[..., i3] * q[..., i4] + invC[i3, i4] * q[..., i1] * q[..., i2]
            for (i1, i2), (i3, i4) in pairs
        )
        term0 = sum(invC[i1, i2] * invC[i3, i4] for (i1, i2), (i3, i4) in pairs)
        return (term4 - term2 + term0) * p

    direct_val = float(np.sum(W3 * eval_p_and_derivs(C3, [])))
    ts, tws = np.polynomial.legendre.leggauss(12)
    ts = 0.5 * (ts + 1.0)
    tws = 0.5 * tws

    bkar_total = float(np.sum(W3 * eval_p_and_derivs(C3 * np.eye(3), [])))
    for a, b in [(0, 1), (0, 2), (1, 2)]:
        for u1, wt1 in zip(ts, tws):
            M1 = np.eye(3)
            M1[a, b] = M1[b, a] = u1
            bkar_total += wt1 * C3[a, b] * float(np.sum(W3 * eval_p_and_derivs(C3 * M1, [(a, b)])))

    tree_terms = []
    tree_bounds = []
    for v_c in range(3):
        leaves = [j for j in range(3) if j != v_c]
        e1 = (min(v_c, leaves[0]), max(v_c, leaves[0]))
        e2 = (min(v_c, leaves[1]), max(v_c, leaves[1]))
        other = (min(leaves[0], leaves[1]), max(leaves[0], leaves[1]))
        sub = 0.0
        # Integrate over the two smooth simplices: (u1 >= u2 = u1*v) and (u2 >= u1 = u2*v)
        for sgn_ord in (0, 1):
            for s_hi, ws_hi in zip(ts, tws):
                for v_rat, wv_rat in zip(ts, tws):
                    u1, u2 = (s_hi, s_hi * v_rat) if sgn_ord == 0 else (s_hi * v_rat, s_hi)
                    jac = s_hi
                    M2 = np.eye(3)
                    M2[e1[0], e1[1]] = M2[e1[1], e1[0]] = u1
                    M2[e2[0], e2[1]] = M2[e2[1], e2[0]] = u2
                    M2[other[0], other[1]] = M2[other[1], other[0]] = min(u1, u2)
                    Cu = C3 * M2
                    val_u = C3[e1] * C3[e2] * float(np.sum(W3 * eval_p_and_derivs(Cu, [e1, e2])))
                    d_u = math.sqrt(float(np.sum(W3 * eval_p_and_derivs(Cu, []))))
                    bnd_u = d_u * (abs(C3[e1]) / g3) * (abs(C3[e2]) / g3) * math.sqrt(2.0)
                    assert abs(val_u) <= bnd_u + 1e-12
                    sub += ws_hi * wv_rat * jac * val_u
        tree_terms.append(sub)
        tree_bounds.append((abs(C3[e1]) / g3) * (abs(C3[e2]) / g3) * math.sqrt(2.0))
        bkar_total += sub

    bkar_err = abs(bkar_total - direct_val)
    assert bkar_err < 1e-12, f"3-block hard-wall BKAR mismatch: {bkar_total} vs {direct_val} (err={bkar_err})"

    print(
        f"  [PASS] SymPy Hermite & heat eq == 0; 200 PSD trials OK (min C-gI={min_C_excess:.2e}); "
        f"3-block hard-wall BKAR exact err={bkar_err:.2e}, Eq.(5) verified on all 3 trees!",
        flush=True,
    )
    return dict(
        sympy_hermite_heat_zero=True,
        psd_trials=200,
        min_C_minus_g=min_C_excess,
        max_G_minus_M=max_G_excess,
        bkar_hardwall_direct=direct_val,
        bkar_hardwall_forest=bkar_total,
        bkar_hardwall_err=bkar_err,
        tree_terms=tree_terms,
        tree_eq5_bounds=tree_bounds,
    )


def test_sec6_sec8_complex_plaquette_and_monotone():
    print("[Block 2.4] #246 §§6 & 8 chi3^2 moments, 200 complex |theta_p|<=1/20 plaquettes, monotonicity ...", flush=True)
    r = sp.symbols("r", positive=True)
    for k, exp_val in [(1, 3), (2, 15), (3, 105)]:
        mk = sp.integrate(r ** (2 * k) * sp.sqrt(2 / sp.pi) * r**2 * sp.exp(-(r**2) / 2), (r, 0, sp.oo))
        assert sp.simplify(mk - exp_val) == 0

    rng = np.random.default_rng(14304)
    s1 = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    s2 = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
    s3 = np.array([[1, 0], [0, -1]], dtype=np.complex128)

    def su2_exp_scaled(t_sc, v):
        # Holomorphic in complex scalar t_sc for real v in R^3: exp(i * t_sc * (v.sigma) / 2)
        n = float(np.linalg.norm(v))
        if n < 1e-15:
            return np.eye(2, dtype=np.complex128)
        u = v / n
        ang = 0.5 * t_sc * n
        return np.cos(ang) * np.eye(2) + 1j * np.sin(ang) * (u[0] * s1 + u[1] * s2 + u[2] * s3)

    def complex_herm_exp(theta, u_dir):
        H = u_dir[0] * s1 + u_dir[1] * s2 + u_dir[2] * s3
        return np.cos(theta) * np.eye(2) + 1j * np.sin(theta) * H

    b_test, c_cap = 100.0, 5.0 / 4.0
    c3 = 4.0 * c_cap / 3.0
    max_ratio_v3 = max_ratio_v4 = max_ratio_fp = 0.0
    for _ in range(200):
        U0 = [su2_exp_scaled(1.0, rng.normal(size=3)) for _ in range(4)]
        phi = rng.uniform(0.0, 2.0 * math.pi)
        theta = (1.0 / 20.0) * (math.cos(phi) + 1j * math.sin(phi))
        U_def = []
        for j in range(4):
            u_dir = rng.normal(size=3)
            u_dir /= np.linalg.norm(u_dir)
            sgn = 1.0 if j < 2 else -1.0
            U_def.append(U0[j] @ complex_herm_exp(sgn * theta, u_dir))
        ys = [rng.normal(size=3) * 0.35 for _ in range(4)]
        mp = 0.25 * sum(float(np.linalg.norm(y)) for y in ys)

        def plaq_price(t_sc):
            M = np.eye(2, dtype=np.complex128)
            for j in range(4):
                sgn = 1.0 if j < 2 else -1.0
                F = su2_exp_scaled(sgn * t_sc / math.sqrt(b_test), ys[j])
                M = M @ U_def[j] @ F
            return b_test * (1.0 - 0.5 * np.trace(M))

        r_c, n_fft = 0.5, 32
        vals_c = np.array([plaq_price(r_c * np.exp(2j * math.pi * k / n_fft)) for k in range(n_fft)])
        coeffs = [
            np.mean(vals_c * np.exp(-2j * math.pi * n * np.arange(n_fft) / n_fft)) / (r_c**n)
            for n in range(4)
        ]
        vp = plaq_price(1.0) - (coeffs[0] + coeffs[1] + coeffs[2])
        vp4 = vp - coeffs[3]
        bnd3 = (c3 / math.sqrt(b_test)) * (mp**3)
        bnd4 = (2.0 * c_cap / (3.0 * b_test)) * (mp**4)
        fp = np.exp(-vp) - 1.0
        bnd_fp = math.exp(bnd3) * bnd3
        assert abs(vp) <= bnd3 + 1e-12 and abs(vp4) <= bnd4 + 1e-12 and abs(fp) <= bnd_fp + 1e-12
        max_ratio_v3 = max(max_ratio_v3, abs(vp) / bnd3)
        max_ratio_v4 = max(max_ratio_v4, abs(vp4) / bnd4)
        max_ratio_fp = max(max_ratio_fp, abs(fp) / bnd_fp)

    ctx.prec = 256
    a_arb, M_arb = arb(22) / 100, arb(461) / 100
    alpha_arb = a_arb / M_arb
    p_over_q_max = arb(3) / 2 / (arb(1) / 2 - alpha_arb)
    assert p_over_q_max < arb(4) and arb(20) * alpha_arb < arb(1) < arb(21) * alpha_arb

    print(
        f"  [PASS] chi3^2 exact; 200 complex |theta|=1/20 trials OK "
        f"(v3={max_ratio_v3:.4f}, v4={max_ratio_v4:.4f}, fp={max_ratio_fp:.4f}); max p/q={float(p_over_q_max):.4f}<4",
        flush=True,
    )
    return dict(
        chi3_moments_exact=True,
        complex_plaq_trials=200,
        max_ratio_v3=max_ratio_v3,
        max_ratio_v4=max_ratio_v4,
        max_ratio_fp=max_ratio_fp,
        max_monotone_p_over_q=float(p_over_q_max),
    )


def test_sec7_kruskal_penrose_ursell():
    print("[Block 2.5] #246 §7 Kruskal-Penrose Ursell bound brute-force on k=2..6 ...", flush=True)
    rng = np.random.default_rng(14305)
    graphs = [(f"K_{k}", k, list(combinations(range(k), 2))) for k in range(2, 6)]
    for t_idx in range(10):
        k = 6
        all_e = list(combinations(range(k), 2))
        edges = [(i, i + 1) for i in range(k - 1)]
        extras = [e for e in all_e if e not in edges]
        rng.shuffle(extras)
        edges.extend(extras[: int(rng.integers(3, 8))])
        graphs.append((f"rand6_{t_idx}", k, edges))

    checked = []
    for name, k, edges in graphs:
        m_e = len(edges)
        ursell = n_trees = n_zero_opt = 0
        for mask in range(1 << m_e):
            bc = bin(mask).count("1")
            if bc < k - 1:
                continue
            parent = list(range(k))

            def find(a):
                while parent[a] != a:
                    parent[a] = parent[parent[a]]
                    a = parent[a]
                return a

            comps = k
            for idx in range(m_e):
                if (mask >> idx) & 1:
                    u, v = edges[idx]
                    ru, rv = find(u), find(v)
                    if ru != rv:
                        parent[ru] = rv
                        comps -= 1
            if comps != 1:
                continue
            ursell += -1 if (bc % 2 == 1) else 1
            if bc == k - 1:
                n_trees += 1
                adj = {i: [] for i in range(k)}
                for idx in range(m_e):
                    if (mask >> idx) & 1:
                        u, v = edges[idx]
                        adj[u].append((v, idx))
                        adj[v].append((u, idx))
                has_opt = False
                for idx in range(m_e):
                    if not ((mask >> idx) & 1):
                        u, v = edges[idx]
                        stack = [(u, -1, -1)]
                        max_on_path = -1
                        while stack:
                            cur, par, mx = stack.pop()
                            if cur == v:
                                max_on_path = mx
                                break
                            for nxt, e_idx in adj[cur]:
                                if nxt != par:
                                    stack.append((nxt, cur, max(mx, e_idx)))
                        if idx > max_on_path:
                            has_opt = True
                            break
                if not has_opt:
                    n_zero_opt += 1
        assert abs(ursell) == n_zero_opt <= n_trees
        checked.append(dict(name=name, k=k, edges=m_e, ursell=ursell, n_zero_opt=n_zero_opt, n_trees=n_trees))

    print(f"  [PASS] All {len(checked)} graphs satisfy |phi_T| == #Opt=0 <= #trees!", flush=True)
    return dict(n_graphs=len(checked), samples=checked[:6])


# =====================================================================
# BLOCK 3: MH2F -> #246 EXACT INTERFACE CHECK (Obs E143-1) IN 160==256 ARB
# =====================================================================
def test_mh2f_interface():
    print("[Block 3] Exact Pillar-I MH2F -> #246 Eq. (1) interface audit (160==256-bit Arb) ...", flush=True)
    mh2f = json.loads(
        (ROOT / "mass_gap_swarm_20261221" / "route_b_affinity" / "verify_mechanism_hunt2f.json").read_text()
    )
    w_act = mh2f["actions"]["WILSON"]
    p2 = w_act["part2"]

    def certify_rescaled(bits, label, M_num, M_den, W_val, gam_num, gam_den, r_val, mu_num, mu_den, L_b):
        ctx.prec = bits
        M = arb(M_num) / M_den
        a = M
        c = arb(5) / 4
        W = arb(W_val)
        gam = arb(gam_num) / gam_den
        mu = arb(mu_num) / mu_den
        g = arb(1) / 10**8
        C0 = arb(10) * (2 * r_val + 1) ** 4
        S = C0 * (mu * r_val).exp() + arb(9 * 256 * 63) * W / g * (6 * gam - (gam - mu) * r_val).exp()
        T = arb(27) / 4 * S * arb(".25").exp()

        b = arb(10) ** L_b
        R = (8 * M * b.log()).sqrt()
        base = 4 * c / 3
        eps = base * R**3 / b.sqrt()
        assert b.log() > 4 and R < 2 * b.sqrt() and eps < arb(".05") and R**2 / (12 * b) < 1 / b.sqrt()

        A1_p = 10 * c * a**2 + eps.exp() / 2 * base**2 * 105 * a**3
        A1_e = a / 4 + 3 / b
        A1_ceil = int(max(A1_p, A1_e).ceil().unique_fmpz())
        assert A1_p < A1_ceil and A1_e < A1_ceil

        B1_raw = base * eps.exp() * (3 * a + 9 * M) ** arb("1.5")
        B1_ceil = int(B1_raw.ceil().unique_fmpz())
        assert B1_raw < B1_ceil and B1_ceil >= 3

        ratio = B1_ceil * T / b.sqrt()
        assert ratio < arb("0.5")
        anchor = (A1_ceil + B1_ceil**2 * T / (1 - ratio)) * (mu * r_val + arb(".25")).exp()
        kp_val = C0 * anchor / b
        assert kp_val < arb(".25")
        return dict(
            label=label,
            r=r_val,
            mu=float(mu),
            log10_b=L_b,
            A1_ceil=A1_ceil,
            B1_ceil=B1_ceil,
            log10_S=int((S.log() / arb(10).log() * 1000).ceil().unique_fmpz()) / 1000.0,
            log10_K=int((anchor.log() / arb(10).log() * 1000).ceil().unique_fmpz()) / 1000.0,
            tree_ratio=float(ratio),
            kp_ratio_lt_025=float(kp_val),
        )

    nf_160 = certify_rescaled(160, "MH2F-2B_WILSON_nonflat", 20, 13, 1245000, 195, 10000, 2400, 1, 1000, 42)
    nf_256 = certify_rescaled(256, "MH2F-2B_WILSON_nonflat", 20, 13, 1245000, 195, 10000, 2400, 1, 1000, 42)
    assert nf_160 == nf_256

    fl_160 = certify_rescaled(160, "MH2F-1C_WILSON_flat", 10, 13, 145131, 1, 10, 450, 5, 1000, 34)
    fl_256 = certify_rescaled(256, "MH2F-1C_WILSON_flat", 10, 13, 145131, 1, 10, 450, 5, 1000, 34)
    assert fl_160 == fl_256

    print(
        f"  [PASS] MH2F->#246 interface certified (160==256 Arb)! Non-flat WILSON: r=2400, mu=0.001, "
        f"b>=10^42, K<=10^{nf_256['log10_K']:.2f}, KP={nf_256['kp_ratio_lt_025']:.3e}<0.25",
        flush=True,
    )
    return dict(
        mh2f_wilson_M=1.0 / p2["c_conv"],
        mh2f_wilson_gamma_sf_half=p2["gamma_sf"] / 2.0,
        mh2f_wilson_W_sf=p2["C_G_sf_half"],
        mh2f_wilson_W_flat_010=w_act["part1c_C_G_flat_010"],
        mh2f_odd_diag_ceiling=mh2f["theorem_mh2f_1a"]["m_odd_diag_star"],
        mh2f_odd_ax_ceiling=mh2f["theorem_mh2f_1a"]["m_odd_ax_star"],
        rescaled_nonflat_wilson=nf_256,
        rescaled_flat_wilson=fl_256,
    )


# =====================================================================
# BLOCK 5: READ-ONLY REPLAY OF #247 scripts/wilson_radial_determinant.py
# =====================================================================
def run_block5_replay_247():
    print("[Block 5] Read-only importlib replay of #247 scripts/wilson_radial_determinant.py ...", flush=True)
    script_path = ROOT / "scripts" / "wilson_radial_determinant.py"
    disk_json_path = ROOT / "data" / "wilson_radial_determinant.json"

    spec = importlib.util.spec_from_file_location("wrd_ro", str(script_path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    a38 = mod.verify(38)
    a54 = mod.verify(54)
    assert a38 == a54, "38-bit != 54-bit in wilson_radial_determinant.py"
    doc = json.dumps(a38, indent=2) + "\n"
    assert doc == disk_json_path.read_text(), "Replay JSON != disk data/wilson_radial_determinant.json!"

    # Also cross-check trig(64, Q) integer enclosures against 256-bit FLINT Arb!
    ctx.prec = 256
    Q = 3 << 54
    s0, s1 = mod.trig(64, Q)
    pi_arb = arb.pi()
    for i in range(65):
        if i == 0:
            assert s0[i] == 0 and s1[i] == 0
        elif i == 32:
            assert s0[i] == Q // 2 and s1[i] == Q // 2
        elif i == 64:
            assert s0[i] == Q and s1[i] == Q
        else:
            exact_s = (pi_arb * i / 128).sin() ** 2 * Q
            assert arb(s0[i]) <= exact_s <= arb(s1[i]), f"trig(64) enclosure failed at i={i}"

    print(f"  [PASS] 38==54==disk bit-exact & all 65 trig(64) integer brackets verified in 256-bit Arb!", flush=True)
    return dict(prec_38_eq_54=True, bit_exact_disk_match=True, trig64_arb256_ok=True, data=a38)


# =====================================================================
# BLOCK 6: NUCLEAR MATHEMATICAL KILL-TESTS ON #247 §§1-6
# =====================================================================
def run_block6_math_247():
    print("[Block 6] #247 §§1-6 SymPy identities, 20 random J=3 Eq.(3)-(4) tests, Eq.(10)-(11), BZ check ...", flush=True)
    # 6.1 SymPy exact checks: radial_square, Eq.(5) Taylor, Eq.(9) 16-alias sum, 79-path flux average
    c, th = sp.symbols("c th", real=True)
    t_cos = sp.cos(th) ** 2
    r_c = t_cos / sp.sqrt(c + (1 - c) * t_cos**2)
    series_r = sp.series(1 / r_c - 1, th, 0, 4).removeO()
    assert sp.simplify(series_r - c * th**2) == 0

    # Exact 79-path weighted phase sum on commuting flux theta in (mu, nu)
    # Offsets o = (o1, o2, o3) in {-1, 0, 1}^3, weights (1/4, 1/2, 1/4) per coord, uniform step orders
    wt_1d = {-1: sp.Rational(1, 4), 0: sp.Rational(1, 2), 1: sp.Rational(1, 4)}
    n_paths = 0
    total_w = sp.Integer(0)
    avg_phase_affected = sp.Integer(0)
    avg_phase_unaffected = sp.Integer(0)
    for o in product((-1, 0, 1), repeat=3):
        nz = [j for j in range(3) if o[j] != 0]
        perms = list(permutations(nz)) if nz else [()]
        w_p = wt_1d[o[0]] * wt_1d[o[1]] * wt_1d[o[2]] / len(perms)
        for _perm in perms:
            n_paths += 1
            total_w += w_p
            # Affected plane (rho, 1): signed area = 2 * o[0] (independent of step order & o_rho!)
            avg_phase_affected += w_p * sp.exp(sp.I * 2 * o[0] * th)
            avg_phase_unaffected += w_p * sp.Integer(1)
    assert n_paths == 79 and total_w == 1
    assert sp.simplify(sp.re(avg_phase_affected) - sp.cos(th) ** 2) == 0
    assert sp.simplify(sp.im(avg_phase_affected)) == 0

    # Exact 16-alias sum for S_0 and S_1 (Eq. 9)
    z0, z1, z2, z3 = sp.symbols("z0 z1 z2 z3")
    s_syms = [4 * z * (1 - z) for z in (z0, z1, z2, z3)]
    S0_sum = sp.Integer(0)
    S1_sum = sp.Integer(0)
    for l0, l1, l2, l3 in product((0, 1), repeat=4):
        c0 = 1 - z0 if l0 == 0 else z0
        c1 = 1 - z1 if l1 == 0 else z1
        c2 = 1 - z2 if l2 == 0 else z2
        c3 = 1 - z3 if l3 == 0 else z3
        S0_sum += sp.Rational(1, 4) * c0 * (c1 * c2 * c3) ** 2
        S1_sum += sp.Rational(1, 4) * c1 * (c1 * c2 * c3) ** 2
    S0_target = sp.Rational(1, 4) * (1 - s_syms[1] / 2) * (1 - s_syms[2] / 2) * (1 - s_syms[3] / 2)
    S1_target = sp.Rational(1, 2) * (1 - 3 * s_syms[1] / 4) * (1 - s_syms[2] / 2) * (1 - s_syms[3] / 2)
    assert sp.simplify(S0_sum - S0_target) == 0
    assert sp.simplify(S1_sum - S1_target) == 0

    # 6.2 Live numerical check of Eqs. (3) & (4) on 20 random 3-level (J = 3) non-commuting matrices!
    rng = np.random.default_rng(14306)
    dims = [10, 7, 5, 4]  # dim(x_0)=10, dim(x_1)=7, dim(x_2)=5, dim(x_3)=4 (final)
    max_eq3_err = 0.0
    max_eq4_R_err = 0.0
    max_eq4_det_err = 0.0
    for _ in range(20):
        # Random SPD H_W on x_0 (even test weakly positive / indefinite-shifted where H_0 > 0!)
        A_w = rng.normal(size=(dims[0], dims[0]))
        H_W = A_w @ A_w.T + 0.5 * np.eye(dims[0])
        Qs = [rng.normal(size=(dims[i], dims[i - 1])) * 0.6 for i in range(1, 4)]
        kappas = [rng.uniform(1.0, 4.0, size=dims[i]) for i in range(1, 4)]
        rs = [rng.uniform(0.6, 0.98, size=dims[i]) for i in range(1, 4)]

        # Assemble block matrix D mapping x = (x_0, x_1, x_2) -> (x_1 - Q_1 x_0, x_2 - Q_2 x_1, -Q_3 x_2)
        n_int = sum(dims[:3])
        n_pin = sum(dims[1:])
        D_mat = np.zeros((n_pin, n_int))
        # Row offsets for pins i=1,2,3; col offsets for x_0, x_1, x_2
        ro = [0, dims[1], dims[1] + dims[2]]
        co = [0, dims[0], dims[0] + dims[1]]
        # i=1: x_1 - Q_1 x_0
        D_mat[ro[0] : ro[0] + dims[1], co[0] : co[0] + dims[0]] = -Qs[0]
        D_mat[ro[0] : ro[0] + dims[1], co[1] : co[1] + dims[1]] = np.eye(dims[1])
        # i=2: x_2 - Q_2 x_1
        D_mat[ro[1] : ro[1] + dims[2], co[1] : co[1] + dims[1]] = -Qs[1]
        D_mat[ro[1] : ro[1] + dims[2], co[2] : co[2] + dims[2]] = np.eye(dims[2])
        # i=3: -Q_3 x_2 (since x_3 = 0)
        D_mat[ro[2] : ro[2] + dims[3], co[2] : co[2] + dims[2]] = -Qs[2]

        kap_all = np.concatenate(kappas)
        r_all = np.concatenate(rs)
        S_mat = np.diag(np.sqrt(kap_all)) @ D_mat
        H_W_big = np.zeros((n_int, n_int))
        H_W_big[: dims[0], : dims[0]] = H_W
        H_0 = H_W_big + S_mat.T @ S_mat
        H_c = H_0 - S_mat.T @ np.diag(1.0 - r_all) @ S_mat

        # Direct Delta (Eq. 3 LHS)
        s0_l, ld0 = np.linalg.slogdet(H_0)
        sc_l, ldc = np.linalg.slogdet(H_c)
        assert s0_l > 0 and sc_l > 0
        delta_lhs = 0.5 * (ldc - ld0) - 0.5 * float(np.sum(np.log(r_all)))

        # Eq. (3) RHS: 0.5 * log det(I + (r^{-1} - I) R)
        R_mat = np.eye(n_pin) - S_mat @ np.linalg.solve(H_0, S_mat.T)
        sr_l, ldr = np.linalg.slogdet(np.eye(n_pin) + np.diag(1.0 / r_all - 1.0) @ R_mat)
        assert sr_l > 0
        delta_eq3 = 0.5 * ldr
        max_eq3_err = max(max_eq3_err, abs(delta_lhs - delta_eq3))

        # Assemble Schur complement K_J of H_0 in full quadratic form with x_3 free!
        # Full coupling with x_3 is kappa_3 * ||x_3 - Q_3 x_2||^2
        # Cross block B (n_int x dims[3]) has -kappa_3 Q_3^T in x_2 slot; corner block C_3 = kappa_3 I
        B_cross = np.zeros((n_int, dims[3]))
        B_cross[co[2] : co[2] + dims[2], :] = -Qs[2].T @ np.diag(kappas[2])
        C_corner = np.diag(kappas[2])
        K_J = C_corner - B_cross.T @ np.linalg.solve(H_0, B_cross)

        # Assemble P = [Q_3 Q_2 kap_1^{-1/2}, Q_3 kap_2^{-1/2}, kap_3^{-1/2}]
        P_mat = np.zeros((dims[3], n_pin))
        P_mat[:, ro[0] : ro[0] + dims[1]] = Qs[2] @ Qs[1] @ np.diag(1.0 / np.sqrt(kappas[0]))
        P_mat[:, ro[1] : ro[1] + dims[2]] = Qs[2] @ np.diag(1.0 / np.sqrt(kappas[1]))
        P_mat[:, ro[2] : ro[2] + dims[3]] = np.diag(1.0 / np.sqrt(kappas[2]))

        R_from_P = P_mat.T @ K_J @ P_mat
        max_eq4_R_err = max(max_eq4_R_err, float(np.max(np.abs(R_mat - R_from_P))))

        sf_l, ldf = np.linalg.slogdet(
            np.eye(dims[3]) + K_J @ P_mat @ np.diag(1.0 / r_all - 1.0) @ P_mat.T
        )
        assert sf_l > 0
        delta_eq4 = 0.5 * ldf
        max_eq4_det_err = max(max_eq4_det_err, abs(delta_lhs - delta_eq4))
        assert max_eq3_err < 1e-12 and max_eq4_R_err < 1e-12 and max_eq4_det_err < 1e-12

    # 6.3 Check Eq. (10) on 500 random q in (0, pi]^4 & spatial trace corner extremum on 1000 random boxes
    min_eq10_diff = 1e9
    max_eq10_diff = -1e9
    for _ in range(500):
        q = rng.uniform(0.01, math.pi, size=4)
        s = np.sin(q / 2.0) ** 2
        f0_q = 1.0 / (4.0 * float(np.sum(s)))
        Lf0 = np.zeros(4)
        for l in product((0, 1), repeat=4):
            k = q / 2.0 + math.pi * np.array(l)
            sk = np.sin(k / 2.0) ** 2
            ck = np.cos(k / 2.0) ** 2
            omk = 4.0 * float(np.sum(sk))
            g_sp = (ck[1] * ck[2] * ck[3]) ** 2
            for rho in range(4):
                Lf0[rho] += 0.25 * ck[rho] * g_sp / omk
        diffs = Lf0 - f0_q
        min_eq10_diff = min(min_eq10_diff, float(np.min(diffs)))
        max_eq10_diff = max(max_eq10_diff, float(np.max(diffs)))
        assert float(np.min(diffs)) >= -0.25 - 1e-12 and float(np.max(diffs)) <= 0.125 + 1e-12

    # Spatial trace corner check on 1000 random boxes
    for _ in range(1000):
        y = rng.uniform(0.1, 10.0, size=4)
        lo = rng.uniform(0.0, 0.8, size=4)
        hi = lo + rng.uniform(0.01, 0.2, size=4)

        def sp_tr(s_vec):
            denom = float(np.dot(s_vec, y))
            return float(np.sum(y[1:]) - np.sum(s_vec[1:] * y[1:] ** 2) / denom)

        # Max uses s0 = hi[0], min uses s0 = lo[0], corners on s1,s2,s3
        hi_corners = [sp_tr(np.array([hi[0], z1, z2, z3])) for z1, z2, z3 in product(*zip(lo[1:], hi[1:]))]
        lo_corners = [sp_tr(np.array([lo[0], z1, z2, z3])) for z1, z2, z3 in product(*zip(lo[1:], hi[1:]))]
        ub, lb = max(hi_corners), min(lo_corners)
        for _pt in range(5):
            pt = rng.uniform(lo, hi)
            val = sp_tr(pt)
            assert lb - 1e-12 <= val <= ub + 1e-12

    # 6.4 Independent midpoint BZ quadrature of C_1, C_2, C_4 (confirming inside #247 certified brackets!)
    # Use 8^4 midpoint grid on [0, pi]^4 with exact recursion f_0 -> f_1 -> f_2 -> f_3 -> f_4
    n_grid = 8
    qs_1d = (np.arange(n_grid) + 0.5) * (math.pi / n_grid)
    d_vec = np.array([3.0 / 16.0, 1.0 / 12.0, 1.0 / 12.0, 1.0 / 12.0])

    def eval_f_J(q, depth):
        if depth == 0:
            s = np.sin(q / 2.0) ** 2
            v = 1.0 / (4.0 * float(np.sum(s)))
            return np.full(4, v)
        acc = np.zeros(4)
        for l in product((0, 1), repeat=4):
            k = q / 2.0 + math.pi * np.array(l)
            ck = np.cos(k / 2.0) ** 2
            g_sp = (ck[1] * ck[2] * ck[3]) ** 2
            w_k = 0.25 * ck * g_sp
            acc += w_k * eval_f_J(k, depth - 1)
        return d_vec + acc

    def eval_h_J(q, depth):
        # h_1 = d, h_2 = d + (1/16) L(d), etc.
        if depth == 1:
            return d_vec.copy()
        acc = np.zeros(4)
        for l in product((0, 1), repeat=4):
            k = q / 2.0 + math.pi * np.array(l)
            ck = np.cos(k / 2.0) ** 2
            g_sp = (ck[1] * ck[2] * ck[3]) ** 2
            w_k = 0.25 * ck * g_sp
            acc += w_k * eval_h_J(k, depth - 1)
        return d_vec + (1.0 / 16.0) * acc

    # Evaluate C_1 and C_2 on 8^4 (grouping spatial permutations for speed)
    mc_est = {}
    for J_d in (1, 2):
        ts_sum = ss_sum = 0.0
        cnt = 0
        for i0 in range(n_grid):
            for i1, i2, i3 in combinations_with_replacement(range(n_grid), 3):
                mult = 1 if i1 == i3 else (3 if i1 == i2 or i2 == i3 else 6)
                q = np.array([qs_1d[i0], qs_1d[i1], qs_1d[i2], qs_1d[i3]])
                s = np.sin(q / 2.0) ** 2
                fJ = eval_f_J(q, J_d)
                hJ = eval_h_J(q, J_d)
                y = 1.0 / fJ
                sy_tot = float(np.dot(s, y))
                K_diag = y - s * (y**2) / sy_tot
                ts_sum += mult * K_diag[0] * hJ[0]
                ss_sum += mult * (2.0 / 3.0) * float(np.sum(K_diag[1:] * hJ[1:]))
                cnt += mult
        C_ts = (3.0 / 32.0) * ts_sum / cnt
        C_ss = (3.0 / 32.0) * ss_sum / cnt
        mc_est[f"J={J_d}"] = dict(C_ts=C_ts, C_ss=C_ss)

    # Confirm J=1 and J=2 midpoint estimates sit strictly inside #247's certified intervals!
    assert 0.0603289 <= mc_est["J=1"]["C_ts"] <= 0.0669679
    assert 0.0805237 <= mc_est["J=1"]["C_ss"] <= 0.0899344
    assert 0.0560041 <= mc_est["J=2"]["C_ts"] <= 0.0670289
    assert 0.0678690 <= mc_est["J=2"]["C_ss"] <= 0.1019137

    print(
        f"  [PASS] SymPy 79-path & S_0/S_1 exact == 0; 20 J=3 Eq.(3)-(4) max_err={max(max_eq3_err, max_eq4_det_err):.2e}; "
        f"Eq.(10) in [{min_eq10_diff:.4f}, {max_eq10_diff:.4f}]; 1000 boxes OK; "
        f"BZ J=1 ({mc_est['J=1']['C_ts']:.5f}, {mc_est['J=1']['C_ss']:.5f}), "
        f"J=2 ({mc_est['J=2']['C_ts']:.5f}, {mc_est['J=2']['C_ss']:.5f}) inside #247 brackets!",
        flush=True,
    )
    return dict(
        sympy_79path_and_S_exact=True,
        eq3_4_trials=20,
        max_eq3_err=max_eq3_err,
        max_eq4_R_err=max_eq4_R_err,
        max_eq4_det_err=max_eq4_det_err,
        eq10_range=[min_eq10_diff, max_eq10_diff],
        spatial_corner_boxes=1000,
        bz_midpoint_check=mc_est,
    )


# =====================================================================
# BLOCKS 4 & 7: LOCK-FREE FRESH-SOURCE LEAN 4.28.0 AUDITS (#246 & #247)
# =====================================================================
def audit_lean_file(lean_src_path: Path, expected_count: int):
    print(f"[Lean] Lock-free fresh-source Lean 4.28.0 audit of {lean_src_path.name} ...", flush=True)
    src = lean_src_path.read_text()
    stripped = strip_lean_comments(src)
    forbidden = ["sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by"]
    found_forbidden = [tok for tok in forbidden if re.search(rf"\b{tok}\b", stripped)]
    assert not found_forbidden, f"FORBIDDEN TOKENS in {lean_src_path.name}: {found_forbidden}"

    ns_m = re.search(r"^\s*namespace\s+([A-Za-z0-9_.]+)", stripped, re.M)
    ns = ns_m.group(1) if ns_m else ""
    thms = re.findall(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)", stripped, re.M)
    assert len(thms) == expected_count, f"{lean_src_path.name}: expected {expected_count} thms, got {len(thms)}: {thms}"

    lines = [ln for ln in src.splitlines() if not re.match(r"^\s*#print\s+axioms\b", ln)]
    for thm in thms:
        fq = f"{ns}.{thm}" if ns else thm
        lines.append(f"#print axioms {fq}")
    probe_src = "\n".join(lines) + "\n"

    t0 = time.time()
    env = os.environ.copy()
    env["LEAN_PATH"] = build_lean_path()
    with tempfile.TemporaryDirectory() as td:
        tmp_lean = Path(td) / f"{lean_src_path.stem}_probe.lean"
        tmp_lean.write_text(probe_src)
        proc = subprocess.run(
            [LEAN_BIN, "-j", "1", str(tmp_lean)],
            env=env,
            capture_output=True,
            text=True,
            timeout=2400,
        )
    elapsed = time.time() - t0
    assert proc.returncode == 0, f"Lean FAILED on {lean_src_path.name}:\n{proc.stdout}\n{proc.stderr}"

    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axioms_map = {}
    pat = re.compile(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        re.S,
    )
    for m in pat.finditer(proc.stdout):
        name = m.group(1)
        if m.group(2) is not None:
            axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
            assert set(axs).issubset(allowed), f"Disallowed axiom in {name}: {axs}"
            axioms_map[name] = sorted(axs)
        else:
            axioms_map[name] = []
    assert len(axioms_map) == len(thms), (
        f"Axiom count mismatch on {lean_src_path.name}: {len(axioms_map)} vs {len(thms)}\n"
        f"STDOUT:\n{proc.stdout}"
    )
    all_axioms = sorted(set().union(*axioms_map.values()))
    print(f"  [PASS] {lean_src_path.name}: {len(thms)}/{len(thms)} GREEN-LIT in {elapsed:.2f}s! axioms={all_axioms}", flush=True)
    return dict(
        file=str(lean_src_path),
        theorem_count=len(thms),
        theorems=thms,
        forbidden_tokens=found_forbidden,
        elapsed_s=round(elapsed, 3),
        all_axioms=all_axioms,
        per_theorem_axioms=axioms_map,
    )


def main():
    t_start = time.time()
    before_snap = snapshot_files(EXTERNAL_FILES)

    b1 = run_block1_replay_246()
    b2_1 = test_sec2_hard_wall()
    b2_2 = test_sec3_nonabelian_gauge_elimination()
    b2_3 = test_sec4_sec5_bkar_hardwall_and_psd()
    b2_4 = test_sec6_sec8_complex_plaquette_and_monotone()
    b2_5 = test_sec7_kruskal_penrose_ursell()
    b3 = test_mh2f_interface()
    b5 = run_block5_replay_247()
    b6 = run_block6_math_247()

    # Slow Lean compilations run LAST after all fast math checks pass!
    b4 = audit_lean_file(ROOT / "UnifiedTheory" / "Audit" / "WilsonGaussianContact.lean", 13)
    b7 = audit_lean_file(ROOT / "UnifiedTheory" / "Audit" / "WilsonRadialDeterminant.lean", 15)

    n_locked = assert_files_unchanged(before_snap, EXTERNAL_FILES)
    total_s = round(time.time() - t_start, 3)

    out = dict(
        wave=143,
        status="ALL_PASS",
        elapsed_s=total_s,
        external_files_locked_unchanged=n_locked,
        block1_replay_246=b1,
        block2_math_246=dict(
            sec2_hard_wall=b2_1,
            sec3_nonabelian_gauge=b2_2,
            sec4_sec5_bkar_psd=b2_3,
            sec6_sec8_complex_plaq=b2_4,
            sec7_kruskal_penrose=b2_5,
        ),
        block3_mh2f_interface=b3,
        block4_lean_246=b4,
        block5_replay_247=b5,
        block6_math_247=b6,
        block7_lean_247=b7,
    )
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(
        f"\n[WAVE 143 COMPLETE] EXIT 0 in {total_s}s ({n_locked}/{n_locked} external files locked unchanged; "
        f"+{b4['theorem_count'] + b7['theorem_count']} Lean GREEN-LIT!)",
        flush=True,
    )


if __name__ == "__main__":
    main()
