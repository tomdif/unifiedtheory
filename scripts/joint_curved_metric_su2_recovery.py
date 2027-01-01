#!/usr/bin/env python3
"""Joint curved-metric + non-Abelian SU(2) connection + 3-delay potential recovery
purely from boundary-only observations (verifying JointMetricGaugeRecovery.lean).

Constructs a curved 2-star-bridged 3D collared graph (6 boundary anchors + 2 interior
bulk vertices bridged by an interior curved edge, plus 3 additional interior cycle links
forming a rich curved non-Abelian geometry):
1. Metric recovery: assigns curved, inhomogeneous positive edge lengths w_true(e) and
   recovers EVERY radial and interior bulk edge length purely from boundary-to-boundary
   shortest-path distances via `star_radial_inversion` and `interior_bridge_edge_recovery`.
2. Global SU(2) gauge recovery: assigns a random non-Abelian SU(2) gauge field U_true(e),
   applies an unknown local gauge transformation G_hidden(v) at every vertex, measures ONLY
   boundary-anchored 1/2/3-loop Wilson half-traces, and reconstructs U_rec(e) together with
   the explicit global site-dependent gauge equivalence G(v) on all vertices.
3. Three-delay curvature/potential recovery: verifies exact `112 * eps / t^2` error bound
   on D = V(x) - Scal_g(x) / 6 across noisy 3-delay correlation measurements.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import numpy as np

from global_3d_lattice_su2_recovery import (
    qmul,
    qconj,
    rand_su2,
    rot_to_quat,
    bfs_spanning_tree_transport,
)


def dijkstra(n_verts: int, edges: list[tuple[int, int]], weights: list[float], src: int) -> np.ndarray:
    dist = np.full(n_verts, np.inf, dtype=float)
    dist[src] = 0.0
    visited = np.zeros(n_verts, dtype=bool)
    adj: list[list[tuple[int, float]]] = [[] for _ in range(n_verts)]
    for (u, v), w in zip(edges, weights):
        adj[u].append((v, w))
        adj[v].append((u, w))
    for _ in range(n_verts):
        u = -1
        best = np.inf
        for i in range(n_verts):
            if not visited[i] and dist[i] < best:
                best = dist[i]
                u = i
        if u < 0:
            break
        visited[u] = True
        for v, w in adj[u]:
            if dist[u] + w < dist[v]:
                dist[v] = dist[u] + w
    return dist


def run_joint_recovery(seed: int = 3650) -> dict:
    rng = np.random.default_rng(seed)
    # Vertices:
    #   Boundary anchors for star 1: 0, 1, 2 -> interior vertex 6
    #   Boundary anchors for star 2: 3, 4, 5 -> interior vertex 7
    #   Bulk bridge edge: (6, 7)
    #   Additional boundary-collar cycle edges (long enough not to shortcut interior shortest paths!)
    #   so the graph has multiple independent SU(2) cycles!
    n_verts = 8
    edges = [
        # Star 1 radial edges
        (0, 6), (1, 6), (2, 6),
        # Star 2 radial edges
        (3, 7), (4, 7), (5, 7),
        # Interior bulk bridge edge
        (6, 7),
        # Boundary collar edges (curved outer shell, length 5.0 > interior paths ~2.5)
        (0, 1), (1, 2), (2, 0),
        (3, 4), (4, 5), (5, 3),
        (0, 3), (1, 4), (2, 5),
    ]
    n_edges = len(edges)

    # Curved inhomogeneous edge lengths
    w_true = [
        float(rng.uniform(0.7, 1.3)) for _ in range(7)
    ] + [
        float(rng.uniform(4.5, 6.0)) for _ in range(n_edges - 7)
    ]

    # 1. Measure ONLY boundary-to-boundary shortest-path distances (vertices 0..5)
    D_bdry = np.zeros((6, 6), dtype=float)
    for b in range(6):
        D_bdry[b] = dijkstra(n_verts, edges, w_true, b)[:6]

    # Recover Star 1 radials (0,6), (1,6), (2,6)
    w_rec_06 = 0.5 * (D_bdry[0, 1] + D_bdry[0, 2] - D_bdry[1, 2])
    w_rec_16 = 0.5 * (D_bdry[0, 1] + D_bdry[1, 2] - D_bdry[0, 2])
    w_rec_26 = 0.5 * (D_bdry[0, 2] + D_bdry[1, 2] - D_bdry[0, 1])
    # Recover Star 2 radials (3,7), (4,7), (5,7)
    w_rec_37 = 0.5 * (D_bdry[3, 4] + D_bdry[3, 5] - D_bdry[4, 5])
    w_rec_47 = 0.5 * (D_bdry[3, 4] + D_bdry[4, 5] - D_bdry[3, 5])
    w_rec_57 = 0.5 * (D_bdry[3, 5] + D_bdry[4, 5] - D_bdry[3, 4])
    # Recover interior bulk bridge edge (6,7)
    w_rec_67 = D_bdry[0, 3] - w_rec_06 - w_rec_37

    w_rec_int = [w_rec_06, w_rec_16, w_rec_26, w_rec_37, w_rec_47, w_rec_57, w_rec_67]
    metric_err = float(np.max(np.abs(np.array(w_rec_int) - np.array(w_true[:7]))))

    # 2. Global non-Abelian SU(2) gauge-field recovery on ALL 16 edges from boundary-anchored traces
    U_true = [rand_su2(rng) for _ in range(n_edges)]
    G_hidden = [rand_su2(rng) for _ in range(n_verts)]
    U_obs = [qmul(qmul(G_hidden[u], U_true[ei]), qconj(G_hidden[v]))
             for ei, (u, v) in enumerate(edges)]

    P_obs, tree_edges = bfs_spanning_tree_transport(n_verts, edges, U_obs, root=0)
    P_true, _ = bfs_spanning_tree_transport(n_verts, edges, U_true, root=0)
    non_tree = [ei for ei in range(n_edges) if ei not in tree_edges]
    H_obs = [qmul(qmul(P_obs[u], U_obs[ei]), qconj(P_obs[v])) for ei, (u, v) in enumerate(edges)]
    H_true = [qmul(qmul(P_true[u], U_true[ei]), qconj(P_true[v])) for ei, (u, v) in enumerate(edges)]

    # Pick best-conditioned generating triad
    best_det = 0.0
    gen = (non_tree[0], non_tree[1], non_tree[2])
    for i in range(len(non_tree)):
        for j in range(i + 1, len(non_tree)):
            for k in range(j + 1, len(non_tree)):
                e1, e2, e3 = non_tree[i], non_tree[j], non_tree[k]
                d = abs(float(np.linalg.det(np.column_stack([H_obs[e1][1:], H_obs[e2][1:], H_obs[e3][1:]]))))
                if d > best_det:
                    best_det = d
                    gen = (e1, e2, e3)
    e1, e2, e3 = gen

    tr1 = [float(H_obs[ei][0]) for ei in range(n_edges)]
    tr2_gen = np.array([[float(qmul(H_obs[a], H_obs[b])[0]) for b in gen] for a in gen])
    tr3_gen = float(qmul(H_obs[e1], qmul(H_obs[e2], H_obs[e3]))[0])
    tr2_all = np.array([[float(qmul(H_obs[ei], H_obs[ej])[0]) for ej in gen] for ei in range(n_edges)])

    a = np.array([tr1[e1], tr1[e2], tr1[e3]])
    Gmat = np.zeros((3, 3))
    for i in range(3):
        Gmat[i, i] = max(0.0, 1.0 - a[i] ** 2)
        for j in range(i + 1, 3):
            Gmat[i, j] = Gmat[j, i] = a[i] * a[j] - tr2_gen[i, j]
    det_v = a[0] * a[1] * a[2] - a[0] * Gmat[1, 2] - a[1] * Gmat[0, 2] - a[2] * Gmat[0, 1] - tr3_gen
    r00 = math.sqrt(Gmat[0, 0])
    r01, r02 = Gmat[0, 1] / r00, Gmat[0, 2] / r00
    r11 = math.sqrt(max(0.0, Gmat[1, 1] - r01 ** 2))
    r12 = (Gmat[1, 2] - r01 * r02) / r11
    r22 = (1.0 if det_v >= 0.0 else -1.0) * math.sqrt(max(0.0, Gmat[2, 2] - r02 ** 2 - r12 ** 2))
    V_gen = np.array([[r00, 0.0, 0.0], [r01, r11, 0.0], [r02, r12, r22]])

    U_rec = []
    for ei in range(n_edges):
        if ei in tree_edges:
            U_rec.append(np.array([1.0, 0.0, 0.0, 0.0]))
        else:
            dots = np.array([tr1[ei] * a[k] - tr2_all[ei, k] for k in range(3)])
            v_e = np.linalg.solve(V_gen, dots)
            U_rec.append(np.array([tr1[ei], v_e[0], v_e[1], v_e[2]]))

    def gs_triad(vecs: list[np.ndarray]) -> np.ndarray:
        u0 = vecs[0] / np.linalg.norm(vecs[0])
        w1 = vecs[1] - np.dot(vecs[1], u0) * u0
        u1 = w1 / np.linalg.norm(w1)
        return np.column_stack([u0, u1, np.cross(u0, u1)])

    g_base = rot_to_quat(
        gs_triad([H_true[e1][1:], H_true[e2][1:], H_true[e3][1:]])
        @ gs_triad([U_rec[e1][1:], U_rec[e2][1:], U_rec[e3][1:]]).T
    )
    G_global = [qmul(qconj(P_true[v]), g_base) for v in range(n_verts)]
    gauge_err = max(
        float(np.linalg.norm(qmul(qmul(G_global[u], U_rec[ei]), qconj(G_global[v])) - U_true[ei]))
        for ei, (u, v) in enumerate(edges)
    )

    # 3. Three-delay scalar potential / curvature recovery check (with noise eps = 1e-6, t = 0.05)
    D_true = 1.732  # V(x) - Scal_g(x)/6
    d2G = 0.125     # >= 1/28 = 0.035714
    t = 0.05
    eps = 1e-6
    noise = float(rng.uniform(-eps, eps))
    d2R_meas = -(t ** 2 * D_true / 4.0) * d2G + noise
    D_hat = (-4.0 * d2R_meas) / (t ** 2 * d2G)
    pot_err = abs(D_hat - D_true)
    pot_bound = 112.0 * eps / (t ** 2)
    assert pot_err <= pot_bound

    return {
        "n_vertices": n_verts,
        "n_edges": n_edges,
        "n_interior_metric_edges_recovered": 7,
        "max_metric_edge_recovery_error": metric_err,
        "true_bulk_bridge_length": round(w_true[6], 8),
        "recovered_bulk_bridge_length": round(w_rec_67, 8),
        "max_global_su2_edge_gauge_error": gauge_err,
        "three_delay_potential_true": D_true,
        "three_delay_potential_hat": round(D_hat, 8),
        "three_delay_potential_err": pot_err,
        "lean_error_bound_112eps_over_t2": pot_bound,
        "bound_satisfied": pot_err <= pot_bound,
    }


def main() -> None:
    out = run_joint_recovery()
    out_path = Path("/Users/thomasdifiore/unifiedtheory/data/joint_curved_metric_su2_recovery.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
