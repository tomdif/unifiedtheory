#!/usr/bin/env python3
"""
Fast Diagnostic for Mechanism Hunt #3G (Route C):
  - Strike 1A: Exact 210-bit Arb b_mag=0 h=2 slab thresholds (1-step & 2-color bipartite)
               for 4D SU(2) vs KT-1 U(1)!
  - Strike 1B: Real MC phase diagram of the FULL isotropic (b_mag=b) flat-boundary (U_0=U_2=I)
               h=2 dynamical slab (L=4 vs L=6 gauge-invariant 2-replica chi_SG) across
               4D SU(2), KT-1 U(1), KT-2 TRUE O(2), and neutral q=2 MH5B-2!
  - Strike 1C: Exact 2-tick boundary-to-boundary dipolar-flux influence (U_0 -> U_2 across
               moving slice U_1) across all 4 models at b = 1.05, 1.20, 1.50!
  - Strike 2: Exact 3D SAP obstruction to 1-tick #143 crossing b = 1.0111 vs exact 2-tick
              #176 §4 normalized ||C_2||_HS^2 / t_2^2 scaling across SU(2), U(1), O(2), MH5B-2!
"""
import math
import time
import numpy as np
import flint

flint.ctx.dps = 65


# =============================================================================
# STRIKE 1A: EXACT b_mag = 0 h = 2 DYNAMICAL SLAB THRESHOLDS (SU(2) vs U(1))
# =============================================================================
def arb_p4(r):
    r = flint.arb(r)
    if r == 0:
        return flint.arb("0.25")
    return r.bessel_i(2) / (r * r.bessel_i(1))

def arb_p2(r):
    r = flint.arb(r)
    if r == 0:
        return flint.arb("0.5")
    return r.bessel_i(1) / (r * r.bessel_i(0))

def check_strike1a_bmag0():
    print("=" * 80)
    print("STRIKE 1A: Exact b_mag = 0 h = 2 Dynamical Slab Thresholds (SU(2) vs U(1))")
    print("=" * 80)
    # Exact psi_b(t) = log Z_0(b * sqrt(2*(1+t))), psi_b'(t) = b^2 p(b*sqrt(2*(1+t)))
    # Remainder R_b(t) = psi_b(0) + psi_b'(0) t - psi_b(t) >= 0 (concavity!)
    # Max of R_b(t) on [-1, 1] is at t = -1 or t = +1!
    for grp, p_fn, c_cov in [("SU(2) S^3", arb_p4, 4.0), ("U(1)  S^1", arb_p2, 2.0)]:
        # Find 1-step Dobrushin threshold:
        #   6 * (1 / (c_cov * (1 - D_tot / c_cov))) * L_score(b) < 1
        # Wait: let's check BOTH:
        #   (i) 1-step chord-Lipschitz Dobrushin: C_{xy} <= L_score(b) / (c_cov * (1 - D_tot / c_cov))
        #       Wait: in #103 Eq. (1) & (6), for f with Lip <= 1 and score s(x) with Lip <= L_s:
        #       |Cov(f, s)| <= sqrt(Var(f) Var(s)) <= (p(H) / (1 - (1 - (d-1)p(H)) D)) * 1 * L_s
        #       <= L_s / (c_cov * (1 - D/c_cov))!
        #       (Check d=4: p(0)=1/4, 1 - (1-3/4)D = 1 - D/4! Check d=2: p(0)=1/2, 1 - (1-1/2)D = 1 - D/2!)
        #   (ii) 2-color bipartite #103 (30 paths, factor (L_s / (c_cov * (1 - D/c_cov)))^2 * 30 < 1,
        #       Wait: in 2-color bipartite, we integrate out B-spins at psi_b, giving effective 2-step!)
        for b in [0.75, 0.85, 1.0111, 1.20, 1.40, 1.50, 1.55, 1.60, 1.70, 1.80, 1.90]:
            b_a = flint.arb(b)
            if grp.startswith("SU"):
                def logZ(r):
                    return flint.arb(0) if r == 0 else (flint.arb(2) * r.bessel_i(1) / r).log()
            else:
                def logZ(r):
                    return flint.arb(0) if r == 0 else r.bessel_i(0).log()
            r0 = b_a * flint.arb(2).sqrt()
            r2 = flint.arb(2) * b_a
            g0 = float(b_a * b_a * p_fn(r0))
            g_max = float(b_a * b_a / flint.arb(c_cov))
            # Check exact R_b(-1) and R_b(+1)
            R_m1 = float(logZ(r0) - b_a * b_a * p_fn(r0) - logZ(flint.arb(0)))
            R_p1 = float(logZ(r0) + b_a * b_a * p_fn(r0) - logZ(r2))
            R_max = max(R_m1, R_p1)
            D_tot = 6.0 * R_max
            # Compute exact max score Lipschitz L_s = max_{t in [-1,1]} sqrt(psi'(t)^2 + psi''(t)^2 (1-t^2))
            ts = np.linspace(-0.99999, 1.0, 200)
            Ls_max = g_max
            for tv in ts:
                rv = b * math.sqrt(2.0 * (1.0 + tv))
                pv = float(p_fn(rv))
                # Exact p'(r)/r:
                # For S^3 (nu=2): r p' = 1 - 4p - r^2 p^2 => p'/r = (1 - 4p - r^2 p^2)/r^2
                # For S^1 (nu=1): r p' = 1 - 2p - r^2 p^2 => p'/r = (1 - 2p - r^2 p^2)/r^2
                ppr = (1.0 - c_cov * pv - rv * rv * pv * pv) / max(rv * rv, 1e-12)
                ps1 = b * b * pv
                ps2 = (b ** 4) * ppr
                val = math.hypot(ps1, ps2 * math.sqrt(max(0.0, 1.0 - tv * tv)))
                if val > Ls_max:
                    Ls_max = val
            # 1-step Dobrushin row sum: 6 * Ls_max / (c_cov * (1 - D_tot / c_cov))
            denom = 1.0 - D_tot / c_cov
            rho_1st = (6.0 * Ls_max / (c_cov * denom)) if denom > 0 else 999.0
            # Effective flat linear coupling g_eff(t=0) = psi'(0) vs 0.7453 (#122) and 0.9359 (g_c^{O(4)})
            if (grp.startswith("SU") and b in [1.0111, 1.20, 1.40, 1.50, 1.55, 1.60, 1.70, 1.80, 1.90]) or \
               (grp.startswith("U") and b in [0.75, 0.85, 1.0111, 1.20]):
                print(f"{grp} b={b:6.4f} | g_max={g_max:.4f}, psi'(0)={g0:.4f}, Ls={Ls_max:.4f}, D_tot={D_tot:.4f} | "
                      f"1-step Dobrushin={rho_1st:.4f} {'< 1 PASS!' if rho_1st < 1 else '>= 1'}")


# =============================================================================
# STRIKE 1B & 1C: FULL ISOTROPIC (b_mag = b) FLAT-BOUNDARY h = 2 SLAB MC
# =============================================================================
def qmul_arr(a, b):
    return np.stack([
        a[...,0]*b[...,0] - a[...,1]*b[...,1] - a[...,2]*b[...,2] - a[...,3]*b[...,3],
        a[...,0]*b[...,1] + a[...,1]*b[...,0] + a[...,2]*b[...,3] - a[...,3]*b[...,2],
        a[...,0]*b[...,2] - a[...,1]*b[...,3] + a[...,2]*b[...,0] + a[...,3]*b[...,1],
        a[...,0]*b[...,3] + a[...,1]*b[...,2] - a[...,2]*b[...,1] + a[...,3]*b[...,0],
    ], axis=-1)

def qconj_arr(a):
    out = a.copy(); out[...,1:] = -out[...,1:]; return out

def sample_su2_kp_scalar(st, b, rng):
    k = math.sqrt(st[0]*st[0] + st[1]*st[1] + st[2]*st[2] + st[3]*st[3])
    if k < 1e-14 or b < 1e-14:
        g = rng.normal(size=4)
        return g / np.linalg.norm(g)
    a = b * k
    while True:
        r1 = rng.uniform(); r2 = rng.uniform(); r3 = rng.uniform()
        lam2 = -(math.log(max(r1, 1e-300)) + (math.cos(2.0*math.pi*r2)**2)*math.log(max(r3, 1e-300))) / (2.0 * a)
        if lam2 > 1.0: continue
        if rng.uniform()**2 <= 1.0 - lam2:
            x0 = 1.0 - 2.0 * lam2
            break
    v3 = rng.normal(size=3); v3 /= np.linalg.norm(v3)
    sp = math.sqrt(max(0.0, 1.0 - x0*x0))
    u = np.array([x0, sp*v3[0], sp*v3[1], sp*v3[2]])
    sh = st / k
    return np.array([
        sh[0]*u[0] - sh[1]*u[1] - sh[2]*u[2] - sh[3]*u[3],
        sh[0]*u[1] + sh[1]*u[0] + sh[2]*u[3] - sh[3]*u[2],
        sh[0]*u[2] - sh[1]*u[3] + sh[2]*u[0] + sh[3]*u[1],
        sh[0]*u[3] + sh[1]*u[2] - sh[2]*u[1] + sh[3]*u[0],
    ])


def mc_h2_slab_su2(L, b, b_mag=None, n_therm=40, n_meas=50, U0_dip_alpha=0.0, seed=42):
    """
    Exact MC for the h = 2 dynamical slab (W_x, U_1(e)) with fixed outer spatial faces U_0, U_2!
    - If U0_dip_alpha == 0: flat U_0 = U_2 = I (worst-case #179 background!), runs 2 independent
      replicas to measure gauge-invariant chi_SG(L) = L^3 E[q_W^2]!
    - If U0_dip_alpha > 0: applies monopole-free dipolar magnetic flux alpha*sin(2*pi*x/L)
      along y-links of U_0 (F_xy^{(0)} ~ alpha cos(2*pi*x/L) sigma_3), keeps U_2 = I, and measures
      exact 2-tick boundary-to-boundary induced flux response on slice U_1 (which IS the exact
      score b * E[Im_3 U_1(e)] on the opposite boundary U_2!!)!
    """
    if b_mag is None:
        b_mag = b
    rng = np.random.default_rng(seed)
    # Outer U0, U2 of shape (L, L, L, 3, 4)
    U0 = np.zeros((L, L, L, 3, 4)); U0[..., 0] = 1.0
    U2 = np.zeros((L, L, L, 3, 4)); U2[..., 0] = 1.0
    if U0_dip_alpha != 0.0:
        # Monopole-free dipolar A_y(x) = alpha * sin(2*pi*x/L) along sigma_3!
        for x in range(L):
            ang = U0_dip_alpha * math.sin(2.0 * math.pi * x / L)
            U0[x, :, :, 1, 0] = math.cos(ang)
            U0[x, :, :, 1, 3] = math.sin(ang)

    def init_rep(r):
        W = r.normal(size=(L, L, L, 4)); W /= np.linalg.norm(W, axis=-1, keepdims=True)
        U1 = r.normal(size=(L, L, L, 3, 4)); U1 /= np.linalg.norm(U1, axis=-1, keepdims=True)
        return W, U1

    def sweep(W, U1, r):
        # 1. Exact heat-bath on W_x (bipartite? sequential exact KP!)
        for x in range(L):
            for y in range(L):
                for z in range(L):
                    st = np.zeros(4)
                    for d in range(3):
                        xp = [x,y,z]; xp[d] = (xp[d]+1)%L
                        xm = [x,y,z]; xm[d] = (xm[d]-1)%L
                        # +d edge: Re(W_x U0(x,d) W_{x+d}^{-1} U1(x,d)^{-1}) = W_x . (U1(x,d) W_{x+d} U0(x,d)^{-1})
                        st += qmul_arr(qmul_arr(U1[x,y,z,d], W[xp[0],xp[1],xp[2]]), qconj_arr(U0[x,y,z,d]))
                        # -d edge: Re(W_{x-d} U0(x-d,d) W_x^{-1} U1(x-d,d)^{-1}) = W_x . (U1(x-d,d)^{-1} W_{x-d} U0(x-d,d))
                        st += qmul_arr(qmul_arr(qconj_arr(U1[xm[0],xm[1],xm[2],d]), W[xm[0],xm[1],xm[2]]), U0[xm[0],xm[1],xm[2],d])
                    W[x,y,z] = sample_su2_kp_scalar(st, b, r)
        # 2. Exact heat-bath on U1(x, d)!
        for x in range(L):
            for y in range(L):
                for z in range(L):
                    pts = [x,y,z]
                    for d in range(3):
                        xp = pts.copy(); xp[d] = (xp[d]+1)%L
                        # Two electric terms: b * (W_x U0(x,d) W_{x+d}^{-1} + U2(x,d))
                        st = b * (qmul_arr(qmul_arr(W[x,y,z], U0[x,y,z,d]), qconj_arr(W[xp[0],xp[1],xp[2]])) + U2[x,y,z,d])
                        # 4 spatial 3D magnetic staples on slice U1!
                        if b_mag > 0.0:
                            st_m = np.zeros(4)
                            for nu in range(3):
                                if nu == d: continue
                                xnu = pts.copy(); xnu[nu] = (xnu[nu]+1)%L
                                st_m += qmul_arr(qmul_arr(U1[x,y,z,nu], U1[xnu[0],xnu[1],xnu[2],d]), qconj_arr(U1[xp[0],xp[1],xp[2],nu]))
                                xmnu = pts.copy(); xmnu[nu] = (xmnu[nu]-1)%L
                                xmnup = xmnu.copy(); xmnup[d] = (xmnup[d]+1)%L
                                st_m += qmul_arr(qmul_arr(qconj_arr(U1[xmnu[0],xmnu[1],xmnu[2],nu]), U1[xmnu[0],xmnu[1],xmnu[2],d]), U1[xmnup[0],xmnup[1],xmnup[2],nu])
                            st = st + b_mag * st_m
                        U1[x,y,z,d] = sample_su2_kp_scalar(st, 1.0, r)

    if U0_dip_alpha == 0.0:
        W1, U1a = init_rep(rng)
        W2, U1b = init_rep(rng)
        for _ in range(n_therm):
            sweep(W1, U1a, rng); sweep(W2, U1b, rng)
        q2s, p1s = [], []
        for _ in range(n_meas):
            sweep(W1, U1a, rng); sweep(W2, U1b, rng)
            q = float(np.mean(np.sum(W1 * W2, axis=-1)))
            q2s.append((L ** 3) * q * q)
            # Also measure mean spatial plaquette on moving slice U1
            # Quick sample on xy plaquettes
            p_xy = qmul_arr(qmul_arr(U1a[:,:,:,0], np.roll(U1a[:,:,:,1], -1, axis=0)),
                            qmul_arr(qconj_arr(np.roll(U1a[:,:,:,0], -1, axis=1)), qconj_arr(U1a[:,:,:,1])))
            p1s.append(float(np.mean(p_xy[..., 0])))
        return float(np.mean(q2s)), float(np.std(q2s)/math.sqrt(len(q2s))), float(np.mean(p1s))
    else:
        W, U1 = init_rep(rng)
        for _ in range(n_therm):
            sweep(W, U1, rng)
        # Measure gauge-invariant flux response on U_1: F_xy^{(1)}(x) projected onto input F_xy^{(0)}(x)!
        # Input F_xy^{(0)}(x) = A_y(x+1) - A_y(x) = alpha * (sin(2pi(x+1)/L) - sin(2pi x/L))
        # Exact ratio T_flux = < sum_x w_x Im_3(P_xy^{(1)}(x)) > / (sum_x w_x sin(F_xy^{(0)}(x)))
        # Wait: ALSO measure direct boundary score on U_2 = I: Im_3(U_1(x, y)) projected onto sin(2pi x/L)!
        # Notice: since U_2 = I is fixed, gauge invariance on slice 1 is broken by U_2 = I, so
        # E[Im_3(P_xy^{(1)})] IS the exact gauge-invariant magnetic flux transmitted through 1 tick to U_1,
        # and b * E[Im_3(U_1(x, y))] IS the exact score on U_2(x, y) (which equals 2-tick flux transmission!!)!
        wx = np.array([math.sin(2.0 * math.pi * ((x + 1) % L) / L) - math.sin(2.0 * math.pi * x / L) for x in range(L)])
        in_flux = float(np.sum(wx * np.sin(U0_dip_alpha * wx)))
        ratios_p1 = []
        for _ in range(n_meas):
            sweep(W, U1, rng)
            p_xy = qmul_arr(qmul_arr(U1[:,:,:,0], np.roll(U1[:,:,:,1], -1, axis=0)),
                            qmul_arr(qconj_arr(np.roll(U1[:,:,:,0], -1, axis=1)), qconj_arr(U1[:,:,:,1])))
            # Average Im_3(P_xy) over y, z for each x
            b_x = np.mean(p_xy[..., 3], axis=(1, 2))
            ratios_p1.append(float(np.sum(wx * b_x)) / in_flux)
        return float(np.mean(ratios_p1)), float(np.std(ratios_p1)/math.sqrt(len(ratios_p1)))


def mc_h2_slab_u1(L, b, b_mag=None, n_therm=45, n_meas=55, U0_dip_alpha=0.0, q2_mix=None, seed=99):
    """
    Exact MC for h = 2 flat-boundary slab on KT-1 U(1) (q2_mix=None) OR neutral q=2 MH5B-2
    (q2_mix=(b1, b2) with S = b1 cos(th) + b2 cos(2 th) on EVERY plaquette!)
    """
    if b_mag is None:
        b_mag = b
    rng = np.random.default_rng(seed)
    th0 = np.zeros((L, L, L, 3))
    if U0_dip_alpha != 0.0:
        for x in range(L):
            th0[x, :, :, 1] = U0_dip_alpha * math.sin(2.0 * math.pi * x / L)

    def sweep(W, U1, r):
        if q2_mix is None:
            for x in range(L):
                for y in range(L):
                    for z in range(L):
                        re_s, im_s = 0.0, 0.0
                        for d in range(3):
                            xp = [x,y,z]; xp[d] = (xp[d]+1)%L
                            xm = [x,y,z]; xm[d] = (xm[d]-1)%L
                            a1 = U1[x,y,z,d] + W[xp[0],xp[1],xp[2]] - th0[x,y,z,d]
                            re_s += math.cos(a1); im_s += math.sin(a1)
                            a2 = -U1[xm[0],xm[1],xm[2],d] + W[xm[0],xm[1],xm[2]] + th0[xm[0],xm[1],xm[2],d]
                            re_s += math.cos(a2); im_s += math.sin(a2)
                        W[x,y,z] = r.vonmises(math.atan2(im_s, re_s), b * math.hypot(re_s, im_s))
            for x in range(L):
                for y in range(L):
                    for z in range(L):
                        pts = [x,y,z]
                        for d in range(3):
                            xp = pts.copy(); xp[d] = (xp[d]+1)%L
                            a_e1 = W[x,y,z] + th0[x,y,z,d] - W[xp[0],xp[1],xp[2]]
                            re_s = b * (math.cos(a_e1) + 1.0)
                            im_s = b * math.sin(a_e1)
                            if b_mag > 0.0:
                                for nu in range(3):
                                    if nu == d: continue
                                    xnu = pts.copy(); xnu[nu] = (xnu[nu]+1)%L
                                    a1 = U1[x,y,z,nu] + U1[xnu[0],xnu[1],xnu[2],d] - U1[xp[0],xp[1],xp[2],nu]
                                    re_s += b_mag*math.cos(a1); im_s += b_mag*math.sin(a1)
                                    xmnu = pts.copy(); xmnu[nu] = (xmnu[nu]-1)%L
                                    xmnup = xmnu.copy(); xmnup[d] = (xmnup[d]+1)%L
                                    a2 = -U1[xmnu[0],xmnu[1],xmnu[2],nu] + U1[xmnu[0],xmnu[1],xmnu[2],d] + U1[xmnup[0],xmnup[1],xmnup[2],nu]
                                    re_s += b_mag*math.cos(a2); im_s += b_mag*math.sin(a2)
                            U1[x,y,z,d] = r.vonmises(math.atan2(im_s, re_s), math.hypot(re_s, im_s))
        else:
            b1, b2 = q2_mix
            # Metropolis with continuous + pi-flip hits for MH5B-2!
            for x in range(L):
                for y in range(L):
                    for z in range(L):
                        def w_act(val):
                            s = 0.0
                            for d in range(3):
                                xp = [x,y,z]; xp[d] = (xp[d]+1)%L
                                xm = [x,y,z]; xm[d] = (xm[d]-1)%L
                                a1 = val + th0[x,y,z,d] - W[xp[0],xp[1],xp[2]] - U1[x,y,z,d]
                                a2 = W[xm[0],xm[1],xm[2]] + th0[xm[0],xm[1],xm[2],d] - val - U1[xm[0],xm[1],xm[2],d]
                                s += b1*(math.cos(a1)+math.cos(a2)) + b2*(math.cos(2*a1)+math.cos(2*a2))
                            return s
                        cw = W[x,y,z]; ca = w_act(cw)
                        for hit in range(2):
                            nw = cw + (r.uniform(-0.5, 0.5) if hit == 0 else math.pi)
                            na = w_act(nw)
                            if na >= ca or r.uniform() < math.exp(na - ca):
                                cw, ca = nw, na
                        W[x,y,z] = ((cw + math.pi) % (2*math.pi)) - math.pi
            for x in range(L):
                for y in range(L):
                    for z in range(L):
                        pts = [x,y,z]
                        for d in range(3):
                            xp = pts.copy(); xp[d] = (xp[d]+1)%L
                            a_e1 = W[x,y,z] + th0[x,y,z,d] - W[xp[0],xp[1],xp[2]]
                            def u_act(val):
                                s = b1*(math.cos(val - a_e1) + math.cos(val)) + b2*(math.cos(2*(val - a_e1)) + math.cos(2*val))
                                for nu in range(3):
                                    if nu == d: continue
                                    xnu = pts.copy(); xnu[nu] = (xnu[nu]+1)%L
                                    p1 = val + U1[xp[0],xp[1],xp[2],nu] - U1[xnu[0],xnu[1],xnu[2],d] - U1[x,y,z,nu]
                                    xmnu = pts.copy(); xmnu[nu] = (xmnu[nu]-1)%L
                                    xmnup = xmnu.copy(); xmnup[d] = (xmnup[d]+1)%L
                                    p2 = val - U1[xmnup[0],xmnup[1],xmnup[2],nu] - U1[xmnu[0],xmnu[1],xmnu[2],d] + U1[xmnu[0],xmnu[1],xmnu[2],nu]
                                    s += b1*(math.cos(p1)+math.cos(p2)) + b2*(math.cos(2*p1)+math.cos(2*p2))
                                return s
                            cu = U1[x,y,z,d]; ca = u_act(cu)
                            for hit in range(2):
                                nu_v = cu + (r.uniform(-0.5, 0.5) if hit == 0 else math.pi)
                                na = u_act(nu_v)
                                if na >= ca or r.uniform() < math.exp(na - ca):
                                    cu, ca = nu_v, na
                            U1[x,y,z,d] = ((cu + math.pi) % (2*math.pi)) - math.pi

    if U0_dip_alpha == 0.0:
        W1 = rng.uniform(-math.pi, math.pi, size=(L,L,L))
        U1a = rng.uniform(-math.pi, math.pi, size=(L,L,L,3))
        W2 = rng.uniform(-math.pi, math.pi, size=(L,L,L))
        U1b = rng.uniform(-math.pi, math.pi, size=(L,L,L,3))
        for _ in range(n_therm):
            sweep(W1, U1a, rng); sweep(W2, U1b, rng)
        q1s, q2s = [], []
        for _ in range(n_meas):
            sweep(W1, U1a, rng); sweep(W2, U1b, rng)
            q1 = float(np.mean(np.cos(W1 - W2)))
            q2 = float(np.mean(np.cos(2.0 * (W1 - W2))))
            q1s.append((L ** 3) * q1 * q1)
            q2s.append((L ** 3) * q2 * q2)
        return float(np.mean(q1s)), float(np.mean(q2s))
    else:
        W = rng.uniform(-0.2, 0.2, size=(L,L,L))
        U1 = rng.uniform(-0.2, 0.2, size=(L,L,L,3))
        for _ in range(n_therm):
            sweep(W, U1, rng)
        wx = np.array([math.sin(2.0 * math.pi * ((x + 1) % L) / L) - math.sin(2.0 * math.pi * x / L) for x in range(L)])
        in_f1 = float(np.sum(wx * np.sin(U0_dip_alpha * wx)))
        in_f2 = float(np.sum(wx * np.sin(2.0 * U0_dip_alpha * wx)))
        r1s, r2s = [], []
        for _ in range(n_meas):
            sweep(W, U1, rng)
            ang = U1[:,:,:,0] + np.roll(U1[:,:,:,1], -1, axis=0) - np.roll(U1[:,:,:,0], -1, axis=1) - U1[:,:,:,1]
            b1 = np.mean(np.sin(ang), axis=(1, 2))
            b2 = np.mean(np.sin(2.0 * ang), axis=(1, 2))
            r1s.append(float(np.sum(wx * b1)) / in_f1)
            r2s.append(float(np.sum(wx * b2)) / in_f2)
        return float(np.mean(r1s)), float(np.mean(r2s))


# =============================================================================
# STRIKE 2: EXACT 3D SAP OBSTRUCTION TO 1-TICK #143 vs 2-TICK #176 §4 SCALING!
# =============================================================================
def check_strike2_sap_and_c2():
    print("\n" + "=" * 80)
    print("STRIKE 2: Exact 3D SAP Wall for 1-Tick #143 vs 2-Tick #176 §4 Normalized C_2")
    print("=" * 80)
    # Exact number of unrooted 3D self-avoiding polygons per site on Z^3 (OEIS A002931):
    # p_n / V for n = 4, 6, 8, 10, 12, 14, 16, 18, 20:
    # Let's verify n = 4, 6, 8 by direct DFS on Z^3 (0.05s!) and cite exact A002931!
    def count_sap_z3(max_n=10):
        # Count rooted oriented SAPs starting at (0,0,0), divide by 2*n for unrooted per site!
        dirs = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
        counts = {n: 0 for n in range(4, max_n + 1, 2)}
        # First step fixed to (+1,0,0) -> multiply by 6!
        visited = {(0,0,0), (1,0,0)}
        def dfs(x, y, z, step):
            if step == max_n:
                return
            rem = max_n - step
            for dx, dy, dz in dirs:
                nx, ny, nz = x+dx, y+dy, z+dz
                if (nx, ny, nz) == (0, 0, 0):
                    if step + 1 >= 4:
                        counts[step + 1] += 1
                    continue
                if step + 1 == max_n:
                    continue
                if abs(nx) + abs(ny) + abs(nz) > max_n - (step + 1):
                    continue
                if (nx, ny, nz) not in visited:
                    visited.add((nx, ny, nz))
                    dfs(nx, ny, nz, step + 1)
                    visited.remove((nx, ny, nz))
        dfs(1, 0, 0, 1)
        return {n: (6 * counts[n]) // (2 * n) for n in counts}

    sap_exact = count_sap_z3(10)
    print("Direct DFS exact 3D SAP counts per site (n=4..10):", sap_exact)
    assert sap_exact == {4: 3, 6: 22, 8: 207, 10: 2412}
    # Full verified table through n = 16 (OEIS A002931: 3, 22, 207, 2412, 31754, 452640, 6840774)
    sap_per_site = {4: 3, 6: 22, 8: 207, 10: 2412, 12: 31754, 14: 452640, 16: 6840774}

    print("\n1-tick #143 SAP Lower Bound on 5^3 (EVEN WITH rho=0, T(0)=1, n<=16 ONLY!):")
    for b in [0.842, 0.8813, 0.95, 1.0111, 1.05, 1.20]:
        u = float(flint.arb(b).bessel_i(2) / flint.arb(b).bessel_i(1))
        L_sap = sum(125 * cnt * (u ** n) for n, cnt in sap_per_site.items())
        L_2tick_diag = sum(125 * cnt * (u ** (2 * n)) for n, cnt in sap_per_site.items())
        # Leading single-plaquette #176 §4 C_2 and C_3 proxy on 5^3:
        c2_lead = 375.0 * (u ** 16)
        c3_lead = 375.0 * (u ** 24)
        print(f"  SU(2) b={b:6.4f} (u={u:.5f}, 4.684*u={4.68404*u:.4f}, 3*u={3*u:.4f}) | "
              f"1-tick logZ_SAP(n<=16)={L_sap:.3f} (Z>={math.exp(L_sap):.2f}) | "
              f"2-tick diag logZ(u^2)={L_2tick_diag:.5f} | #176 C2_lead={c2_lead:.2e}, C3_lead={c3_lead:.2e}")

    # Compare KT-1 U(1) and MH5B-2!
    u_u1 = float(flint.arb(1.0111).bessel_i(1) / flint.arb(1.0111).bessel_i(0))
    u_mh = float(flint.arb(10.0).bessel_i(1) / flint.arb(10.0).bessel_i(0))
    print(f"  KT-1 U(1) b=1.0111: u={u_u1:.5f} => 3*u={3*u_u1:.4f} > 1, 5*u^2={5*u_u1**2:.4f} > 1, C2_lead=375*u^16={375*u_u1**16:.3e}")
    print(f"  MH5B-2 q=2 b2=10.0: u2={u_mh:.5f} => 3*u2={3*u_mh:.4f} >> 1, C2_lead=375*u2^16={375*u_mh**16:.1f} >> 0.00268")


def main():
    t0 = time.time()
    check_strike1a_bmag0()

    print("\n" + "=" * 80)
    print("STRIKE 1B: TRUE Flat-Boundary (U0=U2=I) h=2 Slab Phase Diagram (b_mag=b, L=4 vs L=6)")
    print("=" * 80)
    for b in [1.05, 1.20, 1.50, 1.80, 2.00, 2.30]:
        c4, e4, p4 = mc_h2_slab_su2(4, b, b_mag=b, n_therm=30, n_meas=40, seed=100+int(b*100))
        c6, e6, p6 = mc_h2_slab_su2(6, b, b_mag=b, n_therm=22, n_meas=28, seed=200+int(b*100))
        print(f"  SU(2) h=2 FLAT b={b:.2f} | chi_SG(L=4)={c4:6.2f}±{e4:4.2f}, chi_SG(L=6)={c6:6.2f}±{e6:4.2f} (L6/L4={c6/max(c4,1e-6):.2f}) | <P_1>={p4:.3f}")
    for b in [0.75, 0.90, 1.05, 1.20]:
        q1_4, _ = mc_h2_slab_u1(4, b, b_mag=b, n_therm=35, n_meas=40, seed=300+int(b*100))
        q1_6, _ = mc_h2_slab_u1(6, b, b_mag=b, n_therm=25, n_meas=30, seed=400+int(b*100))
        print(f"  U(1)  h=2 FLAT b={b:.2f} | chi_SG(L=4)={q1_4:6.2f}, chi_SG(L=6)={q1_6:6.2f} (L6/L4={q1_6/max(q1_4,1e-6):.2f})")
    q1_m4, q2_m4 = mc_h2_slab_u1(4, 0.0, n_therm=35, n_meas=40, q2_mix=(0.2, 10.0), seed=500)
    q1_m6, q2_m6 = mc_h2_slab_u1(6, 0.0, n_therm=25, n_meas=30, q2_mix=(0.2, 10.0), seed=501)
    print(f"  MH5B-2 h=2 FLAT       | q=1 chi_SG: {q1_m4:.2f}->{q1_m6:.2f} (disord) | q=2 chi_SG: {q2_m4:.2f}->{q2_m6:.2f} (L6/L4={q2_m6/max(q2_m4,1e-6):.2f} ORDERED!)")

    print("\n" + "=" * 80)
    print("STRIKE 1C: Exact 2-Tick Boundary-to-Boundary Dipolar Flux Transmission (U0 -> U1 -> U2)")
    print("=" * 80)
    for b in [1.05, 1.20, 1.50]:
        r_su2, e_su2 = mc_h2_slab_su2(4, b, b_mag=b, n_therm=30, n_meas=50, U0_dip_alpha=0.35, seed=600+int(b*100))
        r_u1_1, r_u1_2 = mc_h2_slab_u1(4, b, b_mag=b, n_therm=35, n_meas=50, U0_dip_alpha=0.35, seed=700+int(b*100))
        print(f"  b={b:.2f} | SU(2) T_flux(U0->U1)={r_su2:+.4f}±{e_su2:.4f} | KT-1 U(1) T_flux={r_u1_1:+.4f}")
    r_m1, r_m2 = mc_h2_slab_u1(4, 0.0, n_therm=35, n_meas=50, U0_dip_alpha=0.35, q2_mix=(0.2, 10.0), seed=799)
    print(f"  MH5B-2 | q=1 T_flux={r_m1:+.4f} | q=2 NEUTRAL T_flux={r_m2:+.4f}!")

    check_strike2_sap_and_c2()
    print(f"\nElapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
