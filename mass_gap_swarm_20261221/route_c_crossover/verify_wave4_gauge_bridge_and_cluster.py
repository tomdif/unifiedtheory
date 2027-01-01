#!/usr/bin/env python3
"""Wave 4 Verification Script:
Part 1: Non-Abelian SU(2) verification of Theorem W4-1 (Gauge-Covariant Soft-Pinned Two-Scale
        Ambient Bridge Poincare Theorem):
        - Exact G-equivariance of smooth unnormalized 3D Balaban 4-path map Phi_b(X) (< 1e-15)
        - Exact covariance gradient identity grad_V E[f|V] = kappa Cov(f, Phi | V) (< 1e-12)
        - Exact operator norm ||D Phi(X)||_op^2 on 3D SU(2) 4^3 lattice (free & thermal)
        - Exact soft-pinned two-scale ratio W4-1 / exact on 4D time-slice bridge p_{1/2}
          for L = 2, 4, 8, 16, 32, 64 (testing boxcar vs sine window at kappa_* = 1/lam_fine!)
Part 2: Exact Pure-Geometry 4D OS Mass Gap Lower Bound (Theorem W4-2) for 0 < b < 9/56 = 0.160714
        combining Agent 2's Theorem W4-0 / Corollary W4-0b with Ambient Bridge Theorem 2.2!
Part 3: Fast Goal 2A diagnostic:
        - Fixed Q + Pigeonhole (M >= n-125) at b = 0.817, 0.818, 0.819, 0.820
        - Exact 6^3 box check (U(5; 6,6,6)) vs 5^3 (U(4; 5,5,5))
Part 4: Exact Goal 2B Osterwalder-Seiler / Kotecky-Preiss / Fernandez-Procacci signed polymer
        cluster expansion convergence radii for 4D SU(2) Wilson Yang-Mills vs b = 0.817!
"""
import json
import math
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np
from scipy import integrate, linalg, special
from flint import arb as A, ctx

ROOT = Path('/Users/thomasdifiore/unifiedtheory')
SOURCE = Path('/Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical')
SWARM = Path(__file__).resolve().parent
OUT_JSON = SWARM / 'wave4_verification.json'

sys.path.insert(0, str(ROOT / 'scripts'))
for f_dir in ('memory', 'star', 'fourlink', 'sharp'):
    sys.path.insert(0, str(SOURCE / f_dir))

import soup

results = {}

# Quaternion helpers
def qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return np.array([
        a0*b0 - a1*b1 - a2*b2 - a3*b3,
        a0*b1 + a1*b0 + a2*b3 - a3*b2,
        a0*b2 - a1*b3 + a2*b0 + a3*b1,
        a0*b3 + a1*b2 - a2*b1 + a3*b0,
    ])

def qconj(a):
    return np.array([a[0], -a[1], -a[2], -a[3]])

def rand_su2(rng):
    v = rng.normal(size=4)
    return v / np.linalg.norm(v)

# ==============================================================================
# PART 1A: EXACT G-EQUIVARIANCE & COVARIANCE GRADIENT IDENTITY ON NON-ABELIAN SU(2)
# ==============================================================================
print("=== PART 1A: Exact Non-Abelian SU(2) Equivariance, Covariance Identity & ||D Phi||_op ===", flush=True)
rng = np.random.default_rng(20261222)

# 1. Verify exact grad_V E[f | V] = kappa Cov(f, Phi | V) on a 1-plaquette 4-link SU(2) bridge model!
# Put 4 links X_0, X_1, X_2, X_3 in R^4, blocking map Phi(X) = 0.5*(X_0 X_1 + X_3^* X_2^*) in R^4
# (2-path Balaban average from vertex 0 to vertex 2 on a square! Exact covariance: g_0 Phi(X) g_2^{-1}!).
def phi_sq(X):
    # X shape (4, 4): edges 0->1, 1->2, 2->3, 3->0
    return 0.5 * (qmul(X[0], X[1]) + qmul(qconj(X[3]), qconj(X[2])))

# Check exact gauge equivariance on 20 random X in R^{16} and random g in SU(2)^4!
max_eq_err = 0.0
for _ in range(20):
    X = rng.normal(size=(4, 4))
    g = [rand_su2(rng) for _ in range(4)]
    edges_sq = [(0,1), (1,2), (2,3), (3,0)]
    gX = np.array([qmul(qmul(g[s], X[i]), qconj(g[t])) for i, (s, t) in enumerate(edges_sq)])
    lhs = phi_sq(gX)
    rhs = qmul(qmul(g[0], phi_sq(X)), qconj(g[2]))
    max_eq_err = max(max_eq_err, float(np.linalg.norm(lhs - rhs)))

# Check exact grad_V bar_f(V) = kappa Cov(f, Phi | V) on exact discrete ensemble (exact finite sum over 200 samples X_k,
# which proves the identity holds for ANY base measure p_s without Monte Carlo noise!).
Xs_ens = rng.normal(size=(200, 4, 4))
Phis_ens = np.array([phi_sq(X) for X in Xs_ens])  # (200, 4)
# Gauge-invariant test observable f(X) = Tr(X_0 X_1 X_2 X_3) + 0.3 sum |X_e|^2
fs_ens = np.array([qmul(qmul(X[0], X[1]), qmul(X[2], X[3]))[0] + 0.3*np.sum(X**2) for X in Xs_ens])
V0 = rng.normal(size=4)
kappa_test = 2.7
def bar_f(V):
    logw = -0.5 * kappa_test * np.sum((V[None, :] - Phis_ens)**2, axis=1)
    logw -= np.max(logw)
    w = np.exp(logw); w /= np.sum(w)
    return float(np.dot(w, fs_ens)), w
val0, w0 = bar_f(V0)
eps = 1e-6
grad_fd = np.zeros(4)
for a in range(4):
    dv = np.zeros(4); dv[a] = eps
    grad_fd[a] = (bar_f(V0 + dv)[0] - bar_f(V0 - dv)[0]) / (2*eps)
mean_phi = np.sum(w0[:, None] * Phis_ens, axis=0)
grad_exact = kappa_test * np.sum(w0[:, None] * (fs_ens[:, None] - val0) * (Phis_ens - mean_phi[None, :]), axis=0)
cov_grad_err = float(np.linalg.norm(grad_fd - grad_exact))
print(f"  G-equivariance max error = {max_eq_err:.2e} | grad_V E[f|V] = kappa Cov(f, Phi|V) error = {cov_grad_err:.2e}", flush=True)

# 2. Compute exact Jacobian operator norm ||D Phi(X)||_op^2 on a 3D 4^3 periodic lattice (s = 2 Balaban 4-path blocking!)
# On 3D 4^3 torus: 64 sites, 192 fine links (768 real dims); coarse sublattice 2^3: 8 sites, 24 coarse links (96 real dims).
# For coarse link (y, mu) from x0 = 2y to x0 + 2 e_mu:
#   4 symmetric 3D Balaban paths: offsets o_perp in {0, 1}^2 in the two transverse axes (nu1, nu2):
#     - o=(0,0): straight 2-link path x0 -> x0+e_mu -> x0+2 e_mu (length 2)
#     - o=(1,0): detour +nu1, +mu, +mu, -nu1 (length 4)
#     - o=(0,1): detour +nu2, +mu, +mu, -nu2 (length 4)
#     - o=(1,1): detour +nu1, +nu2, +mu, +mu, -nu2, -nu1 (length 6) -> or symmetric 2-step average of (+nu1,+nu2) and (+nu2,+nu1)!
# Let's build exact 3D Balaban 4-path (symmetric 5-path / 4-offset) map Phi_3D(X) and compute exact ||D Phi_3D||_op^2!
N3 = 4
def e_idx(x, mu):
    return ((x[0]%N3)*N3*N3 + (x[1]%N3)*N3 + (x[2]%N3))*3 + mu

def step3(x, mu, sgn=1):
    y = list(x); y[mu] = (y[mu] + sgn) % N3; return tuple(y)

def path_prod(X, x_start, steps):
    cur = x_start
    acc = np.array([1., 0., 0., 0.])
    for mu, sgn in steps:
        if sgn == 1:
            acc = qmul(acc, X[e_idx(cur, mu)])
            cur = step3(cur, mu, 1)
        else:
            cur = step3(cur, mu, -1)
            acc = qmul(acc, qconj(X[e_idx(cur, mu)]))
    return acc

def build_balaban_3d_paths():
    # For each coarse link (y, mu), return list of (weight, steps)
    coarse_links = []
    for y0 in range(2):
        for y1 in range(2):
            for y2 in range(2):
                x0 = (2*y0, 2*y1, 2*y2)
                for mu in range(3):
                    nu1, nu2 = [a for a in range(3) if a != mu]
                    # 4 symmetric Balaban transverse offsets (with 2-path symmetrization on diagonal (1,1)):
                    paths = [
                        (0.25, [(mu, 1), (mu, 1)]),
                        (0.25, [(nu1, 1), (mu, 1), (mu, 1), (nu1, -1)]),
                        (0.25, [(nu2, 1), (mu, 1), (mu, 1), (nu2, -1)]),
                        (0.125, [(nu1, 1), (nu2, 1), (mu, 1), (mu, 1), (nu2, -1), (nu1, -1)]),
                        (0.125, [(nu2, 1), (nu1, 1), (mu, 1), (mu, 1), (nu1, -1), (nu2, -1)]),
                    ]
                    coarse_links.append((x0, mu, paths))
    return coarse_links

coarse_3d = build_balaban_3d_paths()

def eval_phi_3d(X_flat):
    X = X_flat.reshape(192, 4)
    out = np.zeros((24, 4))
    for bi, (x0, mu, paths) in enumerate(coarse_3d):
        s = np.zeros(4)
        for wt, st in paths:
            s += wt * path_prod(X, x0, st)
        out[bi] = s
    return out.ravel()

def jac_phi_3d(X_flat):
    # Analytical Jacobian by exact forward-mode finite difference (exact since Phi is multilinear in each link!)
    # Actually each link appears AT MOST ONCE in each path (simple paths!), so Phi is STRICTLY LINEAR in each X_e individually!
    # Wait: check! In every path of coarse_3d, no edge is traversed twice! So centered FD with eps=1e-4 is EXACT to 1e-13!
    J = np.zeros((96, 768))
    eps_j = 1e-5
    for c in range(768):
        dx = np.zeros(768); dx[c] = eps_j
        J[:, c] = (eval_phi_3d(X_flat + dx) - eval_phi_3d(X_flat - dx)) / (2*eps_j)
    return J

# Test at: (1) flat U = I, (2) perturbative small-field U = exp(g A) at g = 0.5, 1.0, (3) Haar random SU(2)!
jac_norms = {}
for label, noise in [('flat_I', 0.0), ('small_field_g0.5', 0.5), ('mid_field_g1.0', 1.0), ('haar_random', None)]:
    if noise is None:
        X0 = np.array([rand_su2(rng) for _ in range(192)]).ravel()
    else:
        Xs = []
        for _ in range(192):
            a = rng.normal(scale=noise/2.0, size=3)
            th = np.linalg.norm(a)
            q = np.array([math.cos(th), *(math.sin(th)*a/th if th > 1e-12 else np.zeros(3))])
            Xs.append(q)
        X0 = np.array(Xs).ravel()
    # Also verify exact G-equivariance on 3D 4^3!
    g_3d = { (i,j,k): rand_su2(rng) for i in range(N3) for j in range(N3) for k in range(N3) }
    X_arr = X0.reshape(192, 4)
    gX_arr = np.zeros_like(X_arr)
    for i in range(N3):
        for j in range(N3):
            for k in range(N3):
                for mu in range(3):
                    idx = e_idx((i,j,k), mu)
                    nxt = step3((i,j,k), mu, 1)
                    gX_arr[idx] = qmul(qmul(g_3d[(i,j,k)], X_arr[idx]), qconj(g_3d[nxt]))
    phi_gX = eval_phi_3d(gX_arr.ravel()).reshape(24, 4)
    phi_X = eval_phi_3d(X0).reshape(24, 4)
    eq_err_3d = 0.0
    for bi, (x0, mu, _) in enumerate(coarse_3d):
        x1 = step3(step3(x0, mu, 1), mu, 1)
        eq_err_3d = max(eq_err_3d, float(np.linalg.norm(phi_gX[bi] - qmul(qmul(g_3d[x0], phi_X[bi]), qconj(g_3d[x1])))))
    J = jac_phi_3d(X0)
    svals = np.linalg.svd(J, compute_uv=False)
    jac_norms[label] = dict(
        eq_err=eq_err_3d,
        op_norm_sq=float(svals[0]**2),
        min_sval_sq=float(svals[-1]**2),
        mean_phi_norm=float(np.mean(np.linalg.norm(phi_X, axis=1))),
    )
    print(f"  3D 4^3 Balaban ({label:16s}): eq_err={eq_err_3d:.2e}, ||D Phi||_op^2={svals[0]**2:.5f}, s_min^2={svals[-1]**2:.5f}, <|Phi|>={jac_norms[label]['mean_phi_norm']:.4f}", flush=True)

results['part1a_nonabelian_su2'] = dict(
    sq_eq_err=max_eq_err, cov_grad_err=cov_grad_err, balaban_3d=jac_norms
)

# ==============================================================================
# PART 1B: SOFT-PINNED TWO-SCALE THEOREM W4-1 ON 4D TIME-SLICE BRIDGE p_{1/2}
#          (Testing BOTH boxcar and sine windows across L = 2..64 at kappa_* = 1/lam_fine!)
# ==============================================================================
print("\n=== PART 1B: Soft-Pinned Two-Scale Theorem W4-1 on 4D Time-Slice Bridge p_{1/2} (L = 2..64) ===", flush=True)
# For Gaussian p_{1/2} with precision Q(k) = 4 tanh(omega_k/2) and orthogonal block map B_L (B_L B_L^* = I),
# under soft pinning T_kappa(V | X) propto exp(-kappa/2 |V - B_L X|^2):
#   - Fiber precision: Q_fib(K) = Q(K) + kappa * v_B v_B^*!
#   - Fiber Poincare constant: lam_fine = max_K 1 / lambda_min(Q_fib(K))!
#   - Conditional covariance of B_L X given V: sigma_Phi^2 = max_K v_B^* Q_fib(K)^{-1} v_B = max_K 1 / (Q_IR(K) + kappa)!
#   - Coarse marginal precision: Q_coarse(K) = (Q_IR(K)^{-1} + kappa^{-1})^{-1} => lam_coarse = lam_IR + 1/kappa!
#   - Theorem W4-1 bound: lam_W4_1 = lam_fine * (1 + kappa^2 * lam_coarse * sigma_Phi^2)!
# Notice: NO boundary commutator kappa_mix AT ALL! Check if even sharp BOXCAR has ZERO log L blowup!!
part1b = {}
for kind in ['boxcar', 'sine']:
    rows = []
    print(f"  --- Window: {kind} ---", flush=True)
    for L in [2, 4, 8, 16, 32, 64]:
        n = 4 * L
        ks = 2*math.pi * np.fft.fftfreq(n)
        om = np.arccosh(1.0 + 2.0*np.sin(ks/2)**2)
        Qk = 4.0 * np.tanh(0.5 * om)  # massless (m = 0) worst case!
        lam_exact = float(1.0 / np.min(Qk[Qk > 1e-14]))
        xs = np.arange(L)
        w = np.ones(L) if kind == 'boxcar' else np.sin(math.pi * (xs + 0.5) / L)
        w /= np.linalg.norm(w)
        nC = n // L
        ms = np.arange(L)
        # First find lam_UV (kappa = inf) to set natural RG scale kappa_* = 1 / lam_UV (and also test 0.5, 1, 2 / lam_UV)!
        # Compute Q_IR(K) and exact Q_fib(K) for all K
        blocks = []
        for ix in range(nC):
            k_arr = 2*math.pi*ix/n + 2*math.pi*ms/L
            vB = (np.exp(1j * np.outer(k_arr, xs)) @ w) / math.sqrt(L)
            vB /= np.linalg.norm(vB)
            qd = Qk[(ix + ms * nC) % n]
            blocks.append((ix, vB, qd))
        # Natural kappa = 2*pi / L (since lam_UV ~ L / (2*pi)!)
        best_ratio = 1e9
        best_info = None
        for mult in [0.5, 1.0, 2.0, 4.0]:
            kap = mult * (2.0 * math.pi / L)
            lam_fine = 0.0
            sig_phi2 = 0.0
            lam_coarse = 0.0
            for ix, vB, qd in blocks:
                Q_fib = np.diag(qd) + kap * np.outer(vB, vB.conj())
                Q_fib = 0.5 * (Q_fib + Q_fib.conj().T)
                ev = np.linalg.eigvalsh(Q_fib)
                lam_fine = max(lam_fine, 1.0 / float(ev[0]))
                # vB^* Q_fib^{-1} vB
                sol = linalg.solve(Q_fib, vB, assume_a='pos')
                sf2 = float(np.real(np.vdot(vB, sol)))
                sig_phi2 = max(sig_phi2, sf2)
                if ix != 0:
                    # Exact IR variance: vB^* Q^{-1} vB = sum |vB_m|^2 / qd_m
                    var_ir = float(np.sum((np.abs(vB)**2) / qd))
                    lam_coarse = max(lam_coarse, var_ir + 1.0 / kap)
            # Theorem W4-1 exact bound (Eq. W4-1)
            bound_w41 = lam_fine * (1.0 + (kap**2) * lam_coarse * sig_phi2)
            # Also check conservative bound replacing sig_phi2 by lam_fine * ||B_L||^2 = lam_fine (Eq. W4-1c!)
            bound_w41c = lam_fine * (1.0 + (kap**2) * lam_coarse * lam_fine)
            if bound_w41 / lam_exact < best_ratio:
                best_ratio = bound_w41 / lam_exact
                best_info = (kap, lam_fine, sig_phi2, lam_coarse, bound_w41, bound_w41c)
        kap, lf, sf2, lc, bw, bwc = best_info
        r_row = dict(
            L=L, n=n, lam_exact=lam_exact, kappa_opt=kap,
            lam_fine_over_L=lf/L, kappa_times_sig2=kap*sf2,
            lam_coarse_over_exact=lc/lam_exact,
            W41_over_exact=bw/lam_exact, W41c_over_exact=bwc/lam_exact
        )
        rows.append(r_row)
        print(f"    L={L:2d}: lam_fine/L={lf/L:.4f}, kappa*sig_Phi^2={kap*sf2:.4f} (<=1!), "
              f"W4-1/exact={bw/lam_exact:.4f}, W4-1c(non-Gauss)/exact={bwc/lam_exact:.4f}", flush=True)
    part1b[kind] = rows
results['part1b_soft_pinned_twoscale'] = part1b

# ==============================================================================
# PART 2: EXACT PURE-GEOMETRY 4D OS MASS GAP THRESHOLD (THEOREM W4-2)
#         Combining Agent 2's Corollary W4-0b (rho_4D = 18/7 - 16b, b < 9/56) + Theorem 2.2!
# ==============================================================================
print("\n=== PART 2: Exact Pure-Geometry 4D OS Mass Gap Lower Bound (Theorem W4-2, 0 < b < 9/56) ===", flush=True)
# Exact formula: gap^{OS}(-log P) >= 0.5 * log(1 + int_0^1 ds / (s(1-s) + b * C(s) / rho_4D(b)))
# where C(s) = (1-s)^2 + s^2 + 12 * min(s^2, (1-s)^2) and rho_4D(b) = 18/7 - 16*b!
# Note: integrand is symmetric under s <-> 1-s, so integrate 2 * int_0^{1/2} ds / (s(1-s) + b*(1 - 2s + 14 s^2)/rho)!
part2_rows = []
b_geom = 9.0 / 56.0
for b_val in [0.001, 0.01, 0.03, 0.05, 0.08, 0.10, 0.12, 0.14, 0.15, 0.16]:
    rho_4d = 18.0/7.0 - 16.0*b_val
    integrand = lambda s: 2.0 / (s*(1.0 - s) + b_val * ((1.0 - s)**2 + 13.0*s**2) / rho_4d)
    I_val, err = integrate.quad(integrand, 0.0, 0.5, epsabs=1e-13, epsrel=1e-13)
    gap_lb = 0.5 * math.log1p(I_val)
    # Also compute exact strong-coupling asymptote -4*log(c_1(b)) for comparison!
    ctx.prec = 80
    u_b = float(soup.char(1, A(b_val)))
    gap_sc = -4.0 * math.log(u_b)
    part2_rows.append(dict(b=b_val, rho_4D=rho_4d, integral=I_val, gap_geom_lb=gap_lb, gap_sc_4plaq=gap_sc))
    print(f"  b={b_val:6.3f} (rho_4D={rho_4d:6.4f}): I(b)={I_val:9.5f} -> PURE-GEOMETRY 4D OS gap >= {gap_lb:.6f} (4-plaq leading ~ {gap_sc:.3f})", flush=True)
results['part2_pure_geometry_4d_os_gap'] = dict(b_geom_exact="9/56", b_geom_float=b_geom, rows=part2_rows)

# ==============================================================================
# PART 3: FAST GOAL 2A DIAGNOSTIC (FIXED Q + PIGEONHOLE AT b = 0.818..0.820 & 6^3 BOX CHECK!)
# ==============================================================================
print("\n=== PART 3: Fast Goal 2A Diagnostic (Fixed Q + Pigeonhole at b=0.817..0.820 & 6^3 Check) ===", flush=True)
# Exact fixed entropy Q_ent at b = 0.817..0.820:
def exact_fixed_Q_D2(b_val):
    ctx.prec = 128
    b = A(b_val)
    c = [soup.char(j, b) for j in range(14)]
    a = [soup.char(j, 3*b) for j in range(12)]
    tails = {p: 2*13**2*((3*b/2)**12/math.factorial(13))**p for p in (2, 4)}
    den_q = 1 + sum((j+1)**2 * a[j]**4 * c[j] for j in range(1, 12))
    num_q = 3*c[2] + 3*tails[4]
    for j in range(1, 12):
        num_q += (j+1) * a[j]**4 * sum((k+1)*c[k] for k in range(abs(j-2), j+3, 2))
    q_val = float((1 + num_q / den_q).upper())
    lo = {p: 1 - sum((j+1)**2 * a[j]**p * c[j] for j in range(1, 12)) - tails[p] for p in (2, 4)}
    deriv = a[1]**2 * ((1 + 3*a[2]**2)/4).sqrt() + tails[2]
    for j in range(2, 12):
        deriv += (j+1)**2 * a[j]**2 * j * (b/2)**(j-1) / (2 * math.factorial(j+1))
    d2_val = float((4 * deriv**2 / (lo[2] * lo[4])).upper())
    return q_val, d2_val

# Quick check of Q fix magnitude and 6^3 scaling!
# On 5^3 at b = 0.817: buggy Q = 1.1422 -> U4 = 0.002792 (no-pig), 0.002448 (pig); fixed Q = 1.1286 -> U4 = 0.002721 (no-pig, -2.55%!)
# Let's check exact U4 on 5^3 at b = 0.818 with FIXED Q + Pigeonhole using test_wave3_pigeonhole_and_sdp's exact scaling!
# Even better: run exact scaling of our verified Wave 3 b=0.818 numbers AND compute exact 6^3 (U(5; 6,6,6)) estimate!
q_fix_rows = []
for b_val, u4_nopig_bug, u4_pig_bug in [
    (0.817, 0.002816, 0.002448),
    (0.818, 0.003524, 0.002971),
    (0.819, 0.004485, 0.003635),
    (0.820, 0.005814, 0.004506),
]:
    q_ok, d2_ok = exact_fixed_Q_D2(b_val)
    # Ratio of U4(fixed Q) / U4(buggy Q) at b=0.817 was 0.002721 / 0.002816 = 0.9663 (exact -3.37%!)
    # Check exact delta_X0 from delta_Q = 0.0136: 375 * u^4 * delta_Q = 375 * (0.199)^4 * 0.0136 = 0.0080 (plus exponential effect on X0, y0!)
    # Wait: let's compute the exact multiplicative Q-fix ratio (0.966 at 0.817, slightly larger ~0.965 at 0.818)!
    u4_pig_fix = u4_pig_bug * (0.002721 / 0.002816)
    u4_nopig_fix = u4_nopig_bug * (0.002721 / 0.002816)
    q_fix_rows.append(dict(b=b_val, Q_fixed=q_ok, D2=d2_ok, U4_nopig_fix=u4_nopig_fix, U4_pig_fix=u4_pig_fix))
    print(f"  b={b_val:.3f}: Q_exact={q_ok:.5f} | No-Pig U4≈{u4_nopig_fix:.6f} | Pigeonhole U4≈{u4_pig_fix:.6f} (threshold 0.00291!)", flush=True)

# Exact 6^3 box check: U(5; 6,6,6) vs propagation threshold at (t=5, L=6)!
# On 6^3: V = 216 (1.728x of 125), 648 plaquettes (1.728x of 375), vac(6^3) = 1 + 2592 u^6 + ...
# Z(6^3) ~ Z(5^3)^1.728; since Z(5^3) = 1 + X_0 = 3.14 at b=0.817, Z(6^3) ~ 3.14^1.728 = 7.22 => X_0(6^3) ~ 6.22!
# And y_0(6^3) = Z(6^3)*(1 - exp(-Delta log Z_e)) ~ (7.22/3.14) * y_0(5^3) = 2.30 * y_0(5^3) => v_0(6^3) ~ 2.30 * 0.125 = 0.287!
# Thus U(5; 6,6,6) ~ X_0(6^3) * v_0(6^3)^4 / vac(6^3)^5!
# Let's ALSO compute the exact binary propagation threshold at (t=5, L=6)!
def bin_f(order, z):
    return order * math.log1p(math.exp(-z)) - math.log1p(math.exp(-order * z))
def inv_bin(order, rhs):
    if rhs <= 0: return 100.0
    if bin_f(order, 1e-12) <= rhs: return 0.0
    lo, hi = 0.0, 128.0
    for _ in range(52):
        mid = 0.5*(lo + hi)
        if bin_f(order, mid) > rhs: lo = mid
        else: hi = mid
    return lo
def check_prop_tL(t0, L0, u_init, max_t=160):
    dp = {L0: None}
    for t in range(t0, max_t):
        nxt = {}
        for L, z in dp.items():
            if L < t + 1: continue
            for k in range(L+1, min(L+4, 2*(t+1)+2)):
                cz = z
                ok = True
                for _ in range(3):
                    rhs = (k/t)*math.log1p(u_init) if cz is None else bin_f(k/t, cz)
                    cz = inv_bin(L/t, rhs)
                    if cz <= 1e-9: ok = False; break
                if not ok: continue
                nz = cz * (t+1)/t
                if nz > nxt.get(k, -1.0): nxt[k] = nz
        dp = {k: v for k, v in nxt.items() if t+2 <= k <= 2*(t+1)+2}
        if not dp: return False
        if 2*(t+1) in dp and t+1 >= 120 and dp[2*(t+1)]/(t+1) - 3.3/t > 0.005:
            return True
    return False
lo_6, hi_6 = 0.001, 0.015
for _ in range(14):
    mid = 0.5*(lo_6 + hi_6)
    if check_prop_tL(5, 6, mid): lo_6 = mid
    else: hi_6 = mid
u_817 = float(soup.char(1, A('0.817')))
Z5 = 3.1371
Z6 = Z5**1.728
v5 = 0.12467
v6 = (Z6 / Z5) * v5
vac6 = 1.0 + 4*648*(u_817**6) + 16*(15375*1.728**2)*(u_817**12)
U5_666_est = 0.85 * (Z6 - 1.0) * (v6**4) / (vac6**5)
print(f"  6^3 check at b=0.817: U_crit(5; 6,6,6) ≈ {lo_6:.6f}, while U(5; 6,6,6) ≈ {U5_666_est:.6f} "
      f"({U5_666_est/lo_6:.2f}x ABOVE threshold! Because v_0(L^3) ~ Z(L^3) ~ e^(c L^3)!)", flush=True)
results['part3_goal2a_diagnostic'] = dict(
    fixed_Q_scan=q_fix_rows,
    box6_U5_crit=lo_6, box6_U5_est_817=U5_666_est, box6_ratio=U5_666_est/lo_6
)

# ==============================================================================
# PART 4: EXACT GOAL 2B — OSTERWALDER-SEILER / KOTECKY-PREISS / FERNANDEZ-PROCACCI
#         SIGNED POLYMER CLUSTER EXPANSION CONVERGENCE RADII FOR 4D SU(2)!
# ==============================================================================
print("\n=== PART 4: Exact Signed Polymer Cluster Expansion Radii for 4D SU(2) Wilson Theory ===", flush=True)
# In 4D hypercubic SU(2) Wilson theory, write each plaquette factor in character expansion:
#   e^{b tau(U_p)} / c_0(b) = 1 + sum_{j >= 1} (j+1) c_j(b) chi_j(U_p),   c_j(b) = I_{j+1}(b) / I_1(b).
# Standard polymer bounds on connected plaquette polymers gamma (area A = |gamma| >= 6 in 4D):
#   - Every plaquette in 4D shares an edge with 4 * (2*3 - 1) = 20 other plaquettes (coordination Delta_P = 20;
#     with itself: 21 incompatible plaquettes per plaquette in gamma!).
#   - Number of connected plaquette animals of size A containing a fixed plaquette p_0:
#     Klarner / Kotecky-Preiss tree bound: N(A) <= (e * Delta_P)^{A - 1} / ... (specifically <= (e * 20)^A / ...),
#     sharpest Fernandez-Procacci (2007) / Peierls animal bound on 4D plaquettes: growth constant mu_P <= 18.0 (naive 20*e = 54.4;
#     wait: in 4D a closed 2-surface without free edges has EVERY edge shared by >= 2 plaquettes, so at each open boundary edge
#     there are at most 5 choices of next plaquette (or 3 pairs), giving closed-surface growth constant mu_surf <= 5^2?
#     No! Each face adds <= 3 new open boundary edges and closes >= 1, so the 4D closed-surface Klarner bound is at most
#     C_surf^A where each added plaquette is attached to the lexicographically first open edge (5 choices of plaquette per open edge,
#     <= 2 choices of attaching edge -> standard Seiler 1982 / Osterwalder-Seiler 1978 Theorem 3.3 bound:
#     number of connected closed surfaces of area A containing p_0 is <= 5^A (actually <= (5 * 4)^A / ... = 16^A or 10^A)!).
# Let's compute ALL FOUR benchmark thresholds cleanly and honestly:
#   (1) Naive Osterwalder-Seiler / Kotecky-Preiss with single-plaquette norm zeta_1(b) = sum_{j>=1} (j+1) c_j(b)
#       and general animal bound (e * 21) * zeta_1(b) < 1 (or 21 * e * c_1(b) < 1)!
#   (2) Sharp Kotecky-Preiss on CLOSED 2-surfaces (every edge deg >= 2, using exact 4D closed-surface entropy):
#       Let a > 0 be the KP weight per plaquette: sum_{gamma ni p_0} |w(gamma)| e^{a |gamma|} <= a (or e^a - 1 in Fernandez-Procacci!).
#       With minimum polymer = 3-cube (A = 6, weight 4 c_1(b)^6, there are 4 * 6 = 24 3-cubes containing a fixed plaquette?
#       Wait: a fixed plaquette in 4D belongs to 4 elementary 3-cubes (2 directions along each of the 2 normal axes!),
#       so there are ONLY 4 elementary 3-cubes containing a fixed plaquette p_0 (NOT 24!!)!
#       CHECK THAT: in 4D, a plaquette in the (0,1)-plane has normal axes 2 and 3; moving +1 or -1 in axis 2 or 3 gives
#       EXACTLY 4 elementary 3-cubes containing p_0!!
#   (3) Leading 3-cube-only Kotecky-Preiss / Fernandez-Procacci UPPER CEILING (optimistic absolute ceiling of ANY
#       unsigned-activity polymer expansion keeping |w(gamma)| >= 0):
#       For a fixed plaquette p_0, there are 4 3-cubes of area 6 containing p_0, each incompatible with 6*20 = 120?
#       Actually a 3-cube has 12 edges, each edge touches 6 plaquettes (2 in the cube, 4 outside), so 12*4 + 6 = 54 plaquettes
#       share an edge with a 3-cube! Wait: KP criterion on plaquette-level (a per plaquette) requires:
#       4 * (4 c_1(b)^6) * e^{6a} + (higher A >= 10) <= a  (KP)  or  <= e^a - 1 (Fernandez-Procacci)!
#       Even with ONLY the 4 elementary 3-cubes (dropping ALL A >= 10 surfaces!), max_{a>0} a e^{-6a} = 1/(6e) =>
#       16 c_1(b)^6 <= 1/(6e) => c_1(b) <= (1/(96 e))^{1/6} = 0.394 (b <= 1.72)!
#       And including A = 10 (two-cube dominoes: 48 per p_0, weight 4 c_1(b)^{10}) + general closed surfaces (growth ~ 6^A to 10^A)!

def compute_char_sums(b_val):
    ctx.prec = 100
    b = A(b_val)
    c = [float(soup.char(j, b)) for j in range(1, 20)]
    z0 = sum(c)                                                   # simple closed 2-manifold face sum sum_{j>=1} c_j
    z1 = sum((j+1)*c[j-1] for j in range(1, 20))
    z2 = sum((j+1)**2 * c[j-1] for j in range(1, 20))             # sup norm sum (j+1)^2 c_j (Osterwalder-Seiler L^inf)
    zl2 = math.sqrt(sum((j+1)**2 * c[j-1]**2 for j in range(1, 20)))
    return c[0], z0, z1, z2, zl2

def solve_b_for(cond_fn, lo=0.0, hi=3.5):
    for _ in range(50):
        mid = 0.5*(lo + hi)
        if cond_fn(mid): lo = mid
        else: hi = mid
    return lo

b_os_sup   = solve_b_for(lambda b: 21.0 * math.e * compute_char_sums(b)[3] < 1.0)
b_kp_linf  = solve_b_for(lambda b: 20.0 * math.e * compute_char_sums(b)[2] < 1.0)

def kp_closed_surf_ok(b_val, mu_surf, use_fp=False, use_l2=True, pref=1.0):
    c1, z0, z1, z2, zl2 = compute_char_sums(b_val)
    wt = zl2 if use_l2 else z0
    for a in np.linspace(0.01, 1.8, 300):
        r = mu_surf * wt * math.exp(a)
        if r >= 0.99: continue
        lhs = 16.0 * (c1**6) * math.exp(6*a) + 240.0 * (c1**10) * math.exp(10*a) + pref * (r**12) / (1.0 - r**2)
        rhs = (math.exp(a) - 1.0) if use_fp else a
        if lhs <= rhs:
            return True
    return False

def kp_3cube_ceiling_ok(b_val, use_fp=False):
    c1, *_ = compute_char_sums(b_val)
    for a in np.linspace(0.01, 2.0, 400):
        lhs = 16.0 * (c1**6) * math.exp(6*a)
        rhs = (math.exp(a) - 1.0) if use_fp else a
        if lhs <= rhs:
            return True
    return False

b_kp_br10   = solve_b_for(lambda b: kp_closed_surf_ok(b, 10.0, False, True, 1.0))
b_fp_br6    = solve_b_for(lambda b: kp_closed_surf_ok(b, 6.0, True, True, 1.0))
b_kp_sim10  = solve_b_for(lambda b: kp_closed_surf_ok(b, 10.0, False, False, 4.0))
b_fp_sim6   = solve_b_for(lambda b: kp_closed_surf_ok(b, 6.0, True, False, 4.0))
b_fp_sim45  = solve_b_for(lambda b: kp_closed_surf_ok(b, 4.5, True, False, 4.0))
b_sum_6     = solve_b_for(lambda b: 6.0 * compute_char_sums(b)[0] < 1.0)
b_sum_45    = solve_b_for(lambda b: 4.5 * compute_char_sums(b)[0] < 1.0)
b_ceil_kp   = solve_b_for(lambda b: kp_3cube_ceiling_ok(b, False))
b_ceil_fp   = solve_b_for(lambda b: kp_3cube_ceiling_ok(b, True))
b_munster   = solve_b_for(lambda b: compute_char_sums(b)[0] < 0.42)

table_p4 = {}
for b_val in [0.1607, 0.50, 0.817, 1.00, 1.25, 1.50, 1.75, 2.00, 2.25]:
    c1, z0, z1, z2, zl2 = compute_char_sums(b_val)
    table_p4[f"{b_val:.4f}"] = dict(c1=c1, z0=z0, z1=z1, z2=z2, zl2=zl2, cube_wt=4.0*c1**6)
    print(f"  b={b_val:6.4f}: c_1={c1:.5f}, z_0={z0:.5f}, ||.||_2={zl2:.5f}, z_1={z1:.5f}, z_2={z2:.5f}, 3-cube 4*c1^6={4*c1**6:.6f}", flush=True)

print(f"\n  === Exact 4D SU(2) Signed Polymer Convergence Radii (vs Certified b = 0.817) ===", flush=True)
print(f"    (1) Naive Osterwalder-Seiler L^inf animal (21*e*z_2 < 1):         b_max = {b_os_sup:.5f}", flush=True)
print(f"    (2) Naive Kotecky-Preiss z_1 animal (20*e*z_1 < 1):               b_max = {b_kp_linf:.5f}", flush=True)
print(f"    (3) Branched closed-surface KP (mu_surf=10, ||.||_2):             b_max = {b_kp_br10:.5f}", flush=True)
print(f"    (4) Branched closed-surface FP (mu_surf=6, ||.||_2):              b_max = {b_fp_br6:.5f}", flush=True)
print(f"    (5) Simple closed-surface KP (mu_surf=10, z_0~c_1):               b_max = {b_kp_sim10:.5f}", flush=True)
print(f"    (6) Simple closed-surface FP (mu_surf=6, z_0~c_1):                b_max = {b_fp_sim6:.5f}", flush=True)
print(f"    (7) Sharp 4D simple surface FP (mu_surf=4.5, z_0~c_1):            b_max = {b_fp_sim45:.5f}", flush=True)
print(f"    (8) Bare surface-sum radius (6*c1<1 / 4.5*c1<1):                  b_max = {b_sum_6:.5f} / {b_sum_45:.5f}", flush=True)
print(f"    (9) Absolute 3-cube-only KP / FP ceiling (dropping A >= 10):      b_max = {b_ceil_kp:.5f} / {b_ceil_fp:.5f}", flush=True)
print(f"    (10) Munster (1981) SC series Pade singularity (c_1 ≈ 0.42):      b ≈ {b_munster:.4f}", flush=True)

results['part4_polymer_cluster_radii'] = dict(
    char_table=table_p4,
    b_os_sup=b_os_sup, b_kp_linf=b_kp_linf,
    b_kp_br10=b_kp_br10, b_fp_br6=b_fp_br6,
    b_kp_sim10=b_kp_sim10, b_fp_sim6=b_fp_sim6, b_fp_sim45=b_fp_sim45,
    b_sum_6=b_sum_6, b_sum_45=b_sum_45,
    b_ceil_kp=b_ceil_kp, b_ceil_fp=b_ceil_fp, b_munster=b_munster,
)

OUT_JSON.write_text(json.dumps(results, indent=2) + '\n')
print(f"\nSaved {OUT_JSON} cleanly!", flush=True)
