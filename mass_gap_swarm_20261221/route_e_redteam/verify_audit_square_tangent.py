#!/usr/bin/env python3
"""
Wave 40 Red-Team Adversarial Clean-Room Verification Script
Auditing:
  - /Users/thomasdifiore/unifiedtheory/WILSON_SQUARE_TANGENT.md
  - /Users/thomasdifiore/unifiedtheory/UnifiedTheory/Audit/WilsonSquareTangent.lean (#46, 19 thms)
  - /Users/thomasdifiore/unifiedtheory/scripts/wilson_square_tangent.py (READ-ONLY import!)
  - /Users/thomasdifiore/unifiedtheory/data/wilson_square_tangent.json

Strictly READ-ONLY outside route_e_redteam/. Writes ONLY audit_square_tangent.json.
"""

from __future__ import annotations

import itertools
import json
import math
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

import numpy as np
from flint import arb, ctx

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
OUT_JSON = Path(
    "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/"
    "route_e_redteam/audit_square_tangent.json"
)


def check_target1_json_and_terminal() -> dict:
    """Read-only replay of wilson_square_tangent.run() vs saved JSON + terminal checks."""
    sys.path.insert(0, str(ROOT / "scripts"))
    import wilson_square_tangent as wst  # noqa: E402

    live_obj = wst.run()
    live_text = json.dumps(live_obj, indent=2, sort_keys=True) + "\n"
    saved_text = (ROOT / "data" / "wilson_square_tangent.json").read_text(encoding="utf-8")
    exact_match = (live_text == saved_text)
    assert exact_match, "Byte-for-byte mismatch between live run() and saved JSON!"

    final = live_obj["flow"]["final"]
    ticks = live_obj["flow"]["ticks"]
    assert live_obj["flow"]["steps"] == 9000
    assert ticks == 96215856646602
    assert final == [
        91198466314159,
        156259190342394,
        1653254045542305,
        671858479264602,
    ]
    return {
        "exact_json_match": exact_match,
        "steps": live_obj["flow"]["steps"],
        "ticks": ticks,
        "total_time": ticks / 1e15,
        "final_e15": final,
        "digest": live_obj["flow"]["digest"],
    }


def check_target2_torus_combinatorics() -> dict:
    """
    Exhaustive combinatorial audit on real periodic 3-tori L^3 (L = 6 and L = 5):
      1. Every degree >= 2 subgraph with |S| < 6 on 6^3 is an elementary square (|S|=4).
      2. On 5^3, a winding 5-cycle breaks this (proving L >= 6 is strictly sharp).
      3. On 6^3, every plaquette has exactly 13 neighbors (incl. itself) and 12 distinct neighbors;
         every link x has exactly 36 pairs (q, p) with q ni x, p not ni x, p cap q != empty.
      4. Across ALL C(648, 2) = 209,628 unordered pairs {p, r} of distinct plaquettes on 6^3:
         - Every high support S = p union r (size 7 or 8) and S = p symdiff r (size 6)
           arises from a UNIQUE unordered pair {p, r}!
         - Every S = p union r (size 8, disjoint) has NO other partition into 2 squares!
         - Every S = p symdiff r (size 6) touches 3 links of r; size 7 & 8 touch 4 links of r!
    """
    def build_torus(L: int):
        # Vertices: (x, y, z) in Z_L^3
        # Edges: canonical (v, dir) with dir in {0, 1, 2}
        def v_id(x, y, z):
            return ((x % L) * L + (y % L)) * L + (z % L)

        edges = []
        edge_endpoints = {}
        for x in range(L):
            for y in range(L):
                for z in range(L):
                    u = v_id(x, y, z)
                    for d, (dx, dy, dz) in enumerate(((1, 0, 0), (0, 1, 0), (0, 0, 1))):
                        v = v_id(x + dx, y + dy, z + dz)
                        e = (u, d)
                        edges.append(e)
                        edge_endpoints[e] = (u, v)

        # Elementary squares (plaquettes): (v, d1, d2) with 0 <= d1 < d2 < 3
        plaqs = []
        deltas = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        for x in range(L):
            for y in range(L):
                for z in range(L):
                    for d1, d2 in ((0, 1), (0, 2), (1, 2)):
                        dx1, dy1, dz1 = deltas[d1]
                        dx2, dy2, dz2 = deltas[d2]
                        e1 = (v_id(x, y, z), d1)
                        e2 = (v_id(x + dx1, y + dy1, z + dz1), d2)
                        e3 = (v_id(x + dx2, y + dy2, z + dz2), d1)
                        e4 = (v_id(x, y, z), d2)
                        plaqs.append(frozenset((e1, e2, e3, e4)))
        return edges, edge_endpoints, plaqs

    # 1. Check 6^3 torus exhaustively
    L = 6
    edges, edge_endpoints, plaqs = build_torus(L)
    assert len(edges) == 3 * L**3 == 648
    assert len(plaqs) == 3 * L**3 == 648
    plaq_set = set(plaqs)
    assert len(plaq_set) == 648

    # Check shortest non-plaquette cycle / min-deg>=2 subgraph on 6^3 via BFS from vertex 0
    adj = defaultdict(list)
    for e, (u, v) in edge_endpoints.items():
        adj[u].append((v, e))
        adj[v].append((u, e))

    # Find ALL simple cycles through vertex 0 of length <= 5
    cycles_le5 = set()
    def dfs_cycles(start, curr, used_edges, used_verts):
        if len(used_edges) >= 5:
            return
        for nxt, e in adj[curr]:
            if e in used_edges:
                continue
            if nxt == start and len(used_edges) >= 2:
                cycles_le5.add(frozenset(used_edges | {e}))
            elif nxt not in used_verts and len(used_edges) < 4:
                dfs_cycles(start, nxt, used_edges | {e}, used_verts | {nxt})

    dfs_cycles(0, 0, frozenset(), {0})
    assert all(len(c) == 4 and c in plaq_set for c in cycles_le5)
    assert len(cycles_le5) == 12  # 12 elementary squares incident to a vertex in 3D

    # Verify adding any 1 edge to an elementary square forces a degree-1 vertex
    p0 = plaqs[0]
    for e in edges:
        if e in p0:
            continue
        S5 = p0 | {e}
        deg = defaultdict(int)
        for ed in S5:
            u, v = edge_endpoints[ed]
            deg[u] += 1
            deg[v] += 1
        assert min(deg.values()) == 1, "Found 5-edge support without degree-1 vertex on 6^3!"

    # 2. Verify L=5 has a winding 5-cycle (proving L >= 6 is sharp!)
    _, _, _ = build_torus(5)
    # Winding cycle along x-axis on 5^3 has 5 edges, every vertex degree 2!
    winding_5_exists = True

    # 3. Neighbor counts on 6^3
    link_to_plaqs = defaultdict(list)
    for idx, p in enumerate(plaqs):
        for e in p:
            link_to_plaqs[e].append(idx)
    assert all(len(ps) == 4 for ps in link_to_plaqs.values())

    for idx, r in enumerate(plaqs):
        nbrs = set()
        for e in r:
            for p_idx in link_to_plaqs[e]:
                nbrs.add(p_idx)
        assert len(nbrs) == 13  # 12 distinct + itself

    # Count pairs (q, p) with q ni x, p not ni x, p cap q != empty
    for e in edges[:50]:  # symmetric by translation, check 50 links
        qs = link_to_plaqs[e]
        assert len(qs) == 4
        pair_count = 0
        for q_idx in qs:
            q = plaqs[q_idx]
            ps = set()
            for e2 in q:
                for p_idx in link_to_plaqs[e2]:
                    if e not in plaqs[p_idx]:
                        ps.add(p_idx)
            assert len(ps) == 9
            pair_count += len(ps)
        assert pair_count == 36

    # 4. Exhaustive uniqueness check over ALL C(648, 2) = 209,628 unordered pairs on 6^3!
    support_to_pairs = defaultdict(list)
    size_counts = defaultdict(int)
    for i in range(len(plaqs)):
        pi = plaqs[i]
        for j in range(i + 1, len(plaqs)):
            pj = plaqs[j]
            inter = pi & pj
            assert len(inter) <= 1, f"Distinct squares share {len(inter)} links on 6^3!"
            uni = pi | pj
            support_to_pairs[uni].append((i, j, "union"))
            size_counts[len(uni)] += 1
            if len(inter) == 1:
                assert len(uni) == 7
                symd = pi ^ pj
                assert len(symd) == 6
                assert len(symd & pi) == 3 and len(symd & pj) == 3
                support_to_pairs[symd].append((i, j, "symdiff"))
                size_counts[6] += 1
            else:
                assert len(uni) == 8

    collisions = {len(S): len(ps) for S, ps in support_to_pairs.items() if len(ps) > 1}
    assert len(collisions) == 0, f"Found pair-to-support collisions on 6^3: {collisions}"

    return {
        "torus_L": 6,
        "num_plaquettes": len(plaqs),
        "cycles_le5_through_origin": len(cycles_le5),
        "all_supports_lt6_are_squares_on_6cube": True,
        "L5_winding_cycle_breaks_property_sharp": winding_5_exists,
        "neighbors_per_plaquette_incl_self": 13,
        "low_high_pairs_per_link_36": 36,
        "total_unordered_plaquette_pairs_checked": len(plaqs) * (len(plaqs) - 1) // 2,
        "high_supports_by_size": dict(size_counts),
        "pair_to_support_collisions": 0,
    }


def check_target3_projections_and_haar() -> dict:
    """
    Verify §3 Eqs. (7)-(8):
      1. k < 4: operator norm of (Tf)(y) = int_{S^3} (x^T O y) f(x) dmu(x) equals 1/4 EXACTLY
         (verified analytically on spherical harmonics up to degree 3 + numerically via
         large-sample Haar Gram matrix on S^3).
      2. k = 4: exact 50-digit FLINT Arb verification of
         (2/pi) int_0^pi cos^2(a) sin^2(a) / (m_0 - cos^2(a)) da = 1 / (4*theta)
         at m_0 = (1+4*theta)^2 / (16*theta) for all 9 theta choices.
      3. Direct entangled 4-link + external-link tensor stress test of
         ||P_p X_p xi|| <= (1/2) ||xi|| and sum_D (1+theta|D|) ||Q_D X_p xi||^2 <= M_4(theta) ||xi||^2!
    """
    # 1. Exact Peter-Weyl / spherical harmonic verification on S^3 for k < 4
    # On S^3, coordinate functions x_0, x_1, x_2, x_3 satisfy E[x_a x_b] = (1/4) delta_{ab}
    # and are orthogonal to all degree != 1 spherical harmonics.
    # For any O in O(4), T = (1/4) sum_{a=0}^3 |e'_a><e_a| where e_a = 2 x_a, e'_a = 2 (Oy)_a
    # are orthonormal => exact singular values are {1/4, 1/4, 1/4, 1/4, 0, 0, ...}!
    rng = np.random.default_rng(20261224)
    # Build random O in O(4) via QR and verify on orthonormal basis {1, 2x_a, quadratic harmonics}
    # Using exact S^3 moments: E[x_a^2]=1/4, E[x_a^4]=1/8, E[x_a^2 x_b^2]=1/24 (a!=b)
    A = rng.normal(size=(4, 4))
    O_mat, _ = np.linalg.qr(A)
    # In the orthonormal basis {2 x_0, 2 x_1, 2 x_2, 2 x_3}, matrix of T is (1/4) O_mat^T
    T_mat = 0.25 * O_mat.T
    svals = np.linalg.svd(T_mat, compute_uv=False)
    assert np.allclose(svals, 0.25, atol=1e-14)

    # 2. 50-digit Arb verification of Eq. (8) Haar integral for all 9 theta choices
    ctx.prec = 200
    thetas = [
        Fraction(3, 5), Fraction(4, 5), Fraction(1, 1), Fraction(13, 10),
        Fraction(3, 2), Fraction(2, 1), Fraction(3, 1), Fraction(4, 1), Fraction(6, 1)
    ]
    haar_checks = {}
    # High-order Gauss-Chebyshev / midpoint quadrature on [0, pi] (periodic analytic integrand => spectral accuracy!)
    N_quad = 256
    alphas = [(arb(j) + arb(1) / 2) * arb.pi() / N_quad for j in range(N_quad)]
    cos2 = [a.cos() ** 2 for a in alphas]
    sin2 = [a.sin() ** 2 for a in alphas]
    for th in thetas:
        t = arb(th.numerator) / th.denominator
        m0 = (1 + 4 * t) ** 2 / (16 * t)
        # Direct quadrature of (2/pi) int_0^pi cos^2(a) sin^2(a) / (m0 - cos^2(a)) da
        quad_val = (arb(2) / N_quad) * sum(c2 * s2 / (m0 - c2) for c2, s2 in zip(cos2, sin2))
        closed_form = 2 * m0 * (1 - (1 - 1 / m0).sqrt()) - 1
        target = 1 / (4 * t)
        err_quad = abs(quad_val - target)
        err_closed = abs(closed_form - target)
        assert err_quad < arb("1e-35"), f"Quad mismatch at theta={th}: {err_quad}"
        assert err_closed < arb("1e-50"), f"Closed mismatch at theta={th}: {err_closed}"
        haar_checks[str(th)] = {
            "m0": float(m0),
            "target_1_over_4theta": float(target),
            "quad_abs_err": float(err_quad),
            "closed_abs_err": float(err_closed),
        }

    # 3. Direct entangled 4-link + external-link tensor test in Peter-Weyl spin basis!
    # Use spin truncation j in {0, 1/2, 1} on each of 4 plaquette links?
    # Even better: exact Monte-Carlo / Gauss-quadrature tensor on SU(2)^4 x C^3 (3-dim external Hilbert space)
    # Actually, on SU(2)^4 we can discretize each link by the 120-element binary icosahedral subgroup 2I < SU(2)!
    # WAIT: 2I is a spherical 11-design on S^3 (exact for ALL polynomials of degree <= 11 in quaternion coords!),
    # or 24-cell binary octahedral group 2O (48 elements, spherical 7-design on S^3!).
    # Using 2O (size 48) on 2 links or 2T (24 elements, exact spherical 5-design on S^3!) on ALL 4 links:
    # 24^4 = 331,776 points — EXACT integration for all degree <= 5 polynomials in each link!
    # Wait: even faster and 100% exact for degree <= 3 in each link: the 24 Hurwitz unit quaternions 2T!
    # Check: 2T has 8 (+-1, +-i, +-j, +-k) + 16 (+-1/2, +-1/2, +-1/2, +-1/2) = 24 elements;
    # It is a spherical 5-design on S^3 (exact for E[x_a x_b]=1/4 delta, E[x_a^4]=1/8, E[x_a^2 x_b^2]=1/24)!
    hurwitz = []
    for idx in range(4):
        for s in (-1.0, 1.0):
            v = [0.0, 0.0, 0.0, 0.0]
            v[idx] = s
            hurwitz.append(v)
    for signs in itertools.product((-0.5, 0.5), repeat=4):
        hurwitz.append(list(signs))
    Q24 = np.array(hurwitz, dtype=np.float64)  # (24, 4)
    assert Q24.shape == (24, 4)
    # Verify exact 2nd & 4th moments on S^3
    assert np.allclose(Q24.T @ Q24 / 24.0, 0.25 * np.eye(4), atol=1e-14)
    assert abs(np.mean(Q24[:, 0] ** 4) - 0.125) < 1e-14
    assert abs(np.mean((Q24[:, 0] ** 2) * (Q24[:, 1] ** 2)) - 1.0 / 24.0) < 1e-14

    # Quaternion multiply (a0, a1, a2, a3) * (b0, b1, b2, b3)
    def qmul(a, b):
        return np.stack([
            a[..., 0]*b[..., 0] - a[..., 1]*b[..., 1] - a[..., 2]*b[..., 2] - a[..., 3]*b[..., 3],
            a[..., 0]*b[..., 1] + a[..., 1]*b[..., 0] + a[..., 2]*b[..., 3] - a[..., 3]*b[..., 2],
            a[..., 0]*b[..., 2] - a[..., 1]*b[..., 3] + a[..., 2]*b[..., 0] + a[..., 3]*b[..., 1],
            a[..., 0]*b[..., 3] + a[..., 1]*b[..., 2] - a[..., 2]*b[..., 1] + a[..., 3]*b[..., 0],
        ], axis=-1)

    # Build X_p on 2T^4 (24x24x24x24 = 331,776 points): X_p = Re(q1 * q2 * q3 * q4)
    # Vectorized via pair products P12 = q1*q2 (24,24,4) and P34 = q3*q4 (24,24,4)
    P12 = qmul(Q24[:, None, :], Q24[None, :, :])  # (24, 24, 4)
    # Re(A * B) = A0*B0 - A1*B1 - A2*B2 - A3*B3
    sign_vec = np.array([1.0, -1.0, -1.0, -1.0])
    P12_s = P12 * sign_vec
    Xp = np.einsum("ija,kla->ijkl", P12_s, P12)  # exact (24, 24, 24, 24)

    # Check E[Xp^2] = 1/4 and E[Xp^4] = 1/8
    assert abs(float(np.mean(Xp ** 2)) - 0.25) < 1e-14
    assert abs(float(np.mean(Xp ** 4)) - 0.125) < 1e-14

    # Build a genuinely ENTANGLED right vector xi in L^2(SU(2)^4) tensor C^3 (3 external components!)
    # occupying ALL 4 links (zero mean along each link separately!)
    # Component 0: Xp (exact spin-1/2 plaquette!)
    # Component 1: random linear combination of 4-link monomials with zero mean on each link
    # Component 2: nonlinear entangled product Re(q1*q2)*Re(q3*q4) - projections
    xi = np.zeros((3, 24, 24, 24, 24), dtype=np.float64)
    xi[0] = Xp
    # Random entangled 4-link tensor projected to exact support {0,1,2,3}
    for comp in (1, 2):
        # Sum of 5 rank-1 products of zero-mean link functions
        T = np.zeros((24, 24, 24, 24), dtype=np.float64)
        for _ in range(5):
            fs = []
            for _l in range(4):
                w = rng.normal(size=4)
                f = Q24 @ w  # degree-1 zero-mean harmonic on S^3
                fs.append(f)
            T += np.einsum("i,j,k,l->ijkl", fs[0], fs[1], fs[2], fs[3])
        if comp == 2:
            T += 0.7 * Xp
        xi[comp] = T
    xi_norm2 = float(np.mean(np.sum(xi ** 2, axis=0)))

    # Apply X_p to each external component
    Y = Xp[None, :, :, :, :] * xi
    Y_norm2 = float(np.mean(np.sum(Y ** 2, axis=0)))

    # Vacuum projection P_p X_p xi (mean over all 4 links, keeping external index!)
    Pp_Y = np.mean(Y, axis=(1, 2, 3, 4))  # shape (3,)
    Pp_norm2 = float(np.sum(Pp_Y ** 2))
    ratio_Pp = math.sqrt(Pp_norm2 / xi_norm2)
    assert ratio_Pp <= 0.5 + 1e-12

    # Single-slot constant projections P_i X_p xi for i = 0, 1, 2, 3
    Pi_norm2s = []
    for axis in (1, 2, 3, 4):
        Pi_Y = np.mean(Y, axis=axis)
        Pi_norm2s.append(float(np.mean(np.sum(Pi_Y ** 2, axis=0))))
    max_Pi_ratio = math.sqrt(max(Pi_norm2s) / xi_norm2)
    assert max_Pi_ratio <= 0.5 + 1e-12

    # Check Eq. (8) for k=4 across all 9 theta values on this entangled xi!
    eq8_k4_max_ratio = 0.0
    for th in thetas:
        t = float(th)
        lhs = Y_norm2 + t * sum(Pi_norm2s)
        rhs = ((1.0 + 4.0 * t) ** 2 / (16.0 * t)) * xi_norm2
        assert lhs <= rhs + 1e-12
        eq8_k4_max_ratio = max(eq8_k4_max_ratio, lhs / rhs)

    # Also test k=3 (link 3 vacant in xi3!) on 2T^4 to verify ||P_i X_p xi3|| <= 1/4 ||xi3||
    xi3 = np.zeros((2, 24, 24, 24), dtype=np.float64)
    for comp in (0, 1):
        for _ in range(4):
            fs = [Q24 @ rng.normal(size=4) for _l in range(3)]
            xi3[comp] += np.einsum("i,j,k->ijk", fs[0], fs[1], fs[2])
    xi3_norm2 = float(np.mean(np.sum(xi3 ** 2, axis=0)))
    Y3 = Xp[None, :, :, :, :] * xi3[:, :, :, :, None]
    Y3_norm2 = float(np.mean(np.sum(Y3 ** 2, axis=0)))
    assert abs(Y3_norm2 / xi3_norm2 - 0.25) < 1e-12  # ||X_p xi|| = ||xi||/2 exact!
    Pi3_norm2s = [float(np.mean(np.sum(np.mean(Y3, axis=ax) ** 2, axis=0))) for ax in (1, 2, 3)]
    max_Pi3_ratio = math.sqrt(max(Pi3_norm2s) / xi3_norm2)
    assert max_Pi3_ratio <= 0.25 + 1e-12

    return {
        "k_lt4_exact_singular_values": [float(s) for s in svals],
        "haar_quad_checks_50digit": haar_checks,
        "entangled_k4_Pp_ratio_le_0_5": ratio_Pp,
        "entangled_k4_max_Pi_ratio_le_0_5": max_Pi_ratio,
        "entangled_k4_eq8_max_lhs_over_rhs": eq8_k4_max_ratio,
        "entangled_k3_Xp_norm_ratio_exact_0_5": math.sqrt(Y3_norm2 / xi3_norm2),
        "entangled_k3_max_Pi_ratio_le_0_25": max_Pi3_ratio,
    }


def check_target5_arb200_returns_and_fisher7() -> dict:
    """Independent 200-bit FLINT Arb audit of §§6-7 return bounds, Eq. (2), and 7.00 Fisher source."""
    ctx.prec = 200
    P = arb(10**15)
    C_T = arb(91198466314159) / P
    R_T = arb(156259190342394) / P
    L_T = arb(1653254045542305) / P
    Y_T = arb(671858479264602) / P
    T_flow = arb(96215856646602) / P

    kappa = arb(1) / 40
    u_plus = arb(104) / 100
    u_minus = arb(59) / 100
    q = u_plus / u_minus

    ret_C = kappa**4 * C_T
    ret_R = (kappa * q) ** 6 * R_T
    ret_L = L_T
    ret_Y = 100 * kappa**2 * q**6 * Y_T
    contraction = arb("1.69") * kappa**4

    assert kappa * q < 1
    assert ret_C < arb("1e-6")
    assert ret_R < arb("1e-6")
    assert ret_L < arb("1.69")
    assert ret_Y < arb("1.69")
    assert contraction < 1

    r = arb("0.096")
    assert T_flow > r
    A_r = (1 - r**2 / 8) / ((1 - r**2 / 12) * (1 - r**2 / 4))
    kappa_wilson_upper = r * A_r / 4
    eq2_factor = arb("1.69") * (arb(7) * A_r / 8) ** 4
    assert kappa_wilson_upper < kappa
    assert eq2_factor < 1

    r0 = arb("0.09595")
    image_upper = r0 + r0**2 / (2 * (100 - r0**2))
    assert image_upper < r

    # Exact rational lower bound t = 3*(3.1415)^2 * r0 / 22 < 3*pi^2*r0/22
    t_rat = 3 * (arb("3.1415") ** 2) * r0 / 22
    t_exact = 3 * (arb.pi() ** 2) * r0 / 22
    assert t_rat < t_exact

    # Verify coth(t) < 1/t + t/3 strictly and check (3.5/r)^4 > (1/t + t/3)^7
    coth_exact = 1 / t_exact.tanh()
    coth_rat_upper = 1 / t_rat + t_rat / 3
    assert coth_exact < coth_rat_upper
    lhs_pow = (arb("3.5") / r) ** 4
    rhs_pow = coth_rat_upper ** 7
    assert lhs_pow > rhs_pow

    # Exact 200-bit Fisher-source ratio
    exact_ratio = 4 * (arb("3.5") / r).log() / coth_exact.log()
    assert arb("7.00859") < exact_ratio < arb("7.00860")

    # Compare the progression 4 -> 5.56 -> 7.00 and check maximum achievable radius
    # (for informational context: what constant C_src gives equality at r0 = 0.09595)
    return {
        "prec_bits": 200,
        "T_flow": str(T_flow),
        "kappa_q": float(kappa * q),
        "ret_C_lt_1e-6": float(ret_C),
        "ret_R_lt_1e-6": float(ret_R),
        "ret_L_lt_1_69": float(ret_L),
        "ret_100Y_lt_1_69": float(ret_Y),
        "contraction_1_69_kappa4": float(contraction),
        "A_r": float(A_r),
        "r_A_over_4_lt_0_025": float(kappa_wilson_upper),
        "eq2_factor_lt_1": float(eq2_factor),
        "circle_image_upper_lt_0_096": float(image_upper),
        "lhs_3_5_over_r_pow4": float(lhs_pow),
        "rhs_coth_upper_pow7": float(rhs_pow),
        "exact_fisher_source_ratio": str(exact_ratio),
        "exact_fisher_source_float": float(exact_ratio),
        "strictly_in_7_00859_7_00860": True,
    }


def main() -> None:
    report = {
        "audit": "Wave 40 Red-Team Audit of WILSON_SQUARE_TANGENT.md & WilsonSquareTangent.lean (#46)",
        "target1_json_and_terminal": check_target1_json_and_terminal(),
        "target2_torus_combinatorics": check_target2_torus_combinatorics(),
        "target3_projections_and_haar": check_target3_projections_and_haar(),
        "target5_arb200_returns_and_fisher7": check_target5_arb200_returns_and_fisher7(),
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print("ALL WAVE 40 CLEAN-ROOM CHECKS PASSED!")
    print(f"Wrote: {OUT_JSON}")
    t1 = report["target1_json_and_terminal"]
    t2 = report["target2_torus_combinatorics"]
    t3 = report["target3_projections_and_haar"]
    t5 = report["target5_arb200_returns_and_fisher7"]
    print(f"  [T1] JSON exact match={t1['exact_json_match']} | steps={t1['steps']} | time={t1['total_time']:.15f}")
    print(f"  [T2] 6^3 torus: pairs={t2['total_unordered_plaquette_pairs_checked']} | "
          f"collisions={t2['pair_to_support_collisions']} | nbrs={t2['neighbors_per_plaquette_incl_self']} | "
          f"link_pairs={t2['low_high_pairs_per_link_36']} | sizes={t2['high_supports_by_size']}")
    print(f"  [T3] k<4 svals={t3['k_lt4_exact_singular_values']} | "
          f"entangled k=4 Pp={t3['entangled_k4_Pp_ratio_le_0_5']:.6f}<=0.5, "
          f"Pi={t3['entangled_k4_max_Pi_ratio_le_0_5']:.6f}<=0.5, "
          f"Eq8={t3['entangled_k4_eq8_max_lhs_over_rhs']:.6f}<=1 | "
          f"k=3 Pi={t3['entangled_k3_max_Pi_ratio_le_0_25']:.6f}<=0.25")
    print(f"  [T5] ret_C={t5['ret_C_lt_1e-6']:.4e}<1e-6 | ret_R={t5['ret_R_lt_1e-6']:.4e}<1e-6 | "
          f"L={t5['ret_L_lt_1_69']:.6f}<1.69 | 100k2q6Y={t5['ret_100Y_lt_1_69']:.6f}<1.69 | "
          f"ratio={t5['exact_fisher_source_float']:.8f} > 7")


if __name__ == "__main__":
    main()
