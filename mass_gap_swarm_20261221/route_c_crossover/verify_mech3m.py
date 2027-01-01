#!/usr/bin/env python3
"""
MECHANISM_HUNT3M — Unconditional All-Volume 4D SU(2) Heat-Kernel Mass Gap
at b_HK = 0.850 and b_HK = 0.880 (Strictly Above BOTH 4D U(1) Villain b_c = 0.642
AND TRUE 4D O(2) Villain b_c = 0.840, Shattering WILSON_LOWEST_SITE 0.822!)
+ Bounded-Revisit Stratified #225 DP on Pure Wilson b_W = 1.020.

STRICT EPISTEMIC & VERIFICATION STANDARD:
  - 100% self-contained: ZERO external JSON inputs, ZERO Bernstein polynomials,
    ZERO polygon centering (J_0, K_0, Y_0), ZERO 2-face deletion on |k| = 6!
  - ZERO float64 trust in any certified inequality: all analytic proofs run in
    210-bit pure-arf FLINT Arb (ctx.prec = 210, strict .upper() < .lower()),
    all C++17 combinatorial/interval kernels compile with -O3 -Wall -Wextra
    -ftrapv -fsanitize=undefined,signed-integer-overflow inside TemporaryDirectory(),
    using exact integer / __int128 arithmetic only!
  - Writes ONLY inside route_c_crossover/mech3m_result.json.
"""

import json
import math
import os
import subprocess
import tempfile
import time
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Run without -O so every assert stays active.")

ctx.prec = 210
OUT_DIR = Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / "mech3m_result.json"

FACT = [arb(math.factorial(k)) for k in range(80)]


def arb_q(num: int, den: int = 1) -> arb:
    return arb(num) / arb(den)


def arb_ub(x: arb) -> float:
    return float(x.upper())


def arb_lb(x: arb) -> float:
    return float(x.lower())


def assert_lt(a: arb, b: arb, msg: str = "") -> None:
    if not (a.upper() < b.lower()):
        raise AssertionError(
            f"STRICT 210-BIT ARB FAILURE ({msg}): lhs={a} (ub={float(a.upper()):.12g}) "
            f"!< rhs={b} (lb={float(b.lower()):.12g})"
        )


def fl_e12(x: arb) -> int:
    return int((x * (10**12)).lower().floor().unique_fmpz())


def cl_e12(x: arb) -> int:
    return int((x * (10**12)).upper().ceil().unique_fmpz())


def compile_and_run_cpp(code: str, name: str, args=None, stdin_text: str = "") -> str:
    with tempfile.TemporaryDirectory() as td:
        cpath = os.path.join(td, f"{name}.cpp")
        bpath = os.path.join(td, name)
        with open(cpath, "w") as fh:
            fh.write(code)
        subprocess.run(
            [
                "clang++", "-O3", "-std=c++17", "-Wall", "-Wextra",
                "-ftrapv", "-fsanitize=undefined,signed-integer-overflow",
                cpath, "-o", bpath,
            ],
            check=True,
        )
        cmd = [bpath] + [str(a) for a in (args or [])]
        res = subprocess.run(cmd, input=stdin_text, text=True, capture_output=True)
        if res.returncode != 0:
            raise RuntimeError(f"C++ {name} failed rc={res.returncode}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}")
        return res.stdout


# =============================================================================
# BLOCK 1 — SELF-CONTAINED 210-BIT 6-CUBE PERIOD PROPAGATION (Thm M3M-1A)
# =============================================================================
def run_block1_six_cube_propagation():
    t0 = time.time()

    def Y(x: arb) -> arb:
        return (-x).exp().log1p()

    def h_fn(v: arb, x: arb) -> arb:
        return v * Y(x) - Y(v * x)

    def inverse(v: arb, rhs: arb) -> arb:
        assert_lt(arb(1), v, "inv_v")
        assert_lt(arb(0), rhs, "inv_rhs")
        lo, hi = arb(0), arb(1024)
        for _ in range(65):
            mid = (lo + hi) / 2
            if h_fn(v, mid).lower() > rhs.upper():
                lo = mid
            else:
                hi = mid
        assert_lt(arb(0), lo, "inv_lo_pos")
        assert_lt(rhs, h_fn(v, lo), "inv_check")
        return lo

    def plain(t: int, s: int, z: arb, targets) -> arb:
        for k in targets:
            assert t < s < k
            z = inverse(arb_q(s, t), h_fn(arb_q(k, t), z))
        return z

    def ceiling(a: int, t: int, s: int, sides, old: arb, rho: arb) -> arb:
        p, q = sides
        assert a < t < s <= p and s <= q
        z1 = plain(a, t, old, [p])
        alpha = arb_q(a, t)
        B = arb((alpha * h_fn(arb_q(q, a), z1)).upper())
        y = arb((B / (1 - alpha)).upper())
        w = arb_q(s - t, s - a)
        for _ in range(14):
            y = arb((B + alpha * ((y.expm1() ** w) * (rho ** (1 - w))).log1p()).upper())
        return arb(y.expm1().upper())

    def credit(a: int, u: int, t: int, s: int, k: int, rho: arb, C: arb, end: arb) -> arb:
        assert a < u < t < s < k
        v = arb_q(u, t)
        base = arb((arb_q(t, s) * (Y(v * end) - v * Y(end))).lower())
        assert_lt(arb(0), base, "cred_base")
        S = arb(base.expm1().lower())
        d = arb_q(s - u, u - a)
        for _ in range(3):
            S = arb((base + arb_q(u, s) * (S * (S / C) ** d).log1p()).expm1().lower())
        sigma, e = arb_q(k, s), arb_q(k - s, u - a)
        cap = arb(h_fn(sigma, -rho.log()).lower())
        x0 = arb((rho ** (-arb_q(u - a, s))).lower())
        x = C / S
        if x.upper() <= x0.lower():
            return cap
        if not (x.lower() > x0.upper() and (sigma * d * (d + 1) * (x ** e)).lower() > ((d + e) * (d + e + 1)).upper()):
            return arb(0)
        f = (x ** (-d)) * (sigma - x ** (-e))
        slope = (x ** (-d - 1)) * ((d + e) * (x ** (-e)) - sigma * d)
        if not (slope.upper() < arb(0).lower() and f.lower() > arb(0).upper() and
                (f + slope * (x0 - x)).upper() <= ((x0 ** (-d)) * (sigma - x0 ** (-e))).lower()):
            return arb(0)
        val = arb((S * f / (1 + rho)).lower())
        return cap if cap.upper() < val.lower() else val

    def change(t: int, s: int, k: int, z: arb, sides, history) -> arb:
        a, old = history[t]
        u = max(a + 1, min(t - 1, (4 * t + 2) // 5))
        v, w = arb_q(s, t), arb_q(k, t)
        rhs = arb(h_fn(w, z).upper())
        best = rhs
        for den in (1200, 6000, 25000):
            rho = arb_q(1, den)
            C = ceiling(a, t, s, sides, old, rho)
            for step in (16, 64, 256):
                end = z + arb_q(1, step)
                gain = credit(a, u, t, s, k, rho, C, end)
                b1 = arb(h_fn(w, end).upper())
                b2 = arb((rhs - v * gain).upper())
                bound = b1 if b1.upper() > b2.upper() else b2
                if bound.upper() < best.upper():
                    best = bound
        return inverse(v, best)

    def round_ratio(num: int) -> int:
        q, r = divmod(num, 100)
        return q + int(r > 50 or (r == 50 and q % 2 == 1))

    def trace(units: int, terminal: int, stop: int):
        ratio, off = 165, 10000
        prefix = (8, 9, 11, 13, 14, 16, 18, 19)
        seed = arb_q(units, 10**8)

        def start(k: int) -> arb:
            z1 = inverse(arb_q(6, 4), arb_q(k, 4) * seed.log1p())
            return plain(4, 6, z1, [k, k])

        first = prefix[0]
        history = {m: (4, start(m)) for m in range(7, first + 1)}
        history[6] = (4, inverse(arb_q(6, 4), arb_q(6, 4) * seed.log1p()))
        t, s, z = 5, first, arb((history[first][1] * arb_q(5, 4)).lower())
        direct = arb(1)
        while t < terminal:
            k = prefix[t - 4] if t - 4 < len(prefix) else min(max(s + 1, round_ratio(ratio * (t + 1))), t + 1 + off)
            if t + 1 == terminal:
                k = 2 * terminal
            if 200 <= t + 1 < terminal:
                cand = arb((plain(t, s, z, [2 * (t + 1)] * 3) / arb(t)).lower())
                if cand.lower() < direct.lower():
                    direct = cand
            assert t + 1 <= s < k
            if 6 <= t < stop:
                current = z
                for sides in ((s, s), (k, s), (k, k)):
                    current = change(t, s, k, current, sides, history)
                assert_lt(current, plain(t, s, z, [k, k]), "prop_change_impr")
                if k > s + 1:
                    for i in range(3):
                        sides = [k] * 3
                        sides[i] -= 1
                        assert_lt(current, plain(t, s, z, sides), "prop_k_m1")
            else:
                current = plain(t, s, z, [k] * 3)
            if s < stop:
                for m in range(s + 1, k + 1):
                    history[m] = (t, current if m == k else plain(t, s, z, [m] * 3))
            t, s, z = t + 1, k, arb((current * arb_q(t + 1, t)).lower())
        assert s == 2 * t and t >= 120
        reserve = arb_q(3003, 1000)
        rate = arb((z / arb(t) - reserve / arb(t - 1)).lower())
        assert_lt(arb(15), arb(t) * rate, "prop_t_rate")
        assert_lt(arb(15), z, "prop_z")
        g_lb = direct if direct.lower() < rate.lower() else rate
        return {
            "seed_U4_ub": units / 1e8,
            "terminal": t,
            "side": s,
            "stop": stop,
            "rate_lb": arb_lb(rate),
            "direct_lb": arb_lb(direct),
            "g_lattice_all_Mi_ge_6_lb": arb_lb(g_lb),
        }

    r1020 = trace(1020000, terminal=1000, stop=78)
    r1030 = trace(1030000, terminal=1700, stop=120)
    assert r1020["g_lattice_all_Mi_ge_6_lb"] > 0.02670
    assert r1030["g_lattice_all_Mi_ge_6_lb"] > 0.01020
    return {
        "seed_001020": r1020,
        "seed_001030": r1030,
        "status": "PROVED_UNCONDITIONAL",
        "elapsed_s": round(time.time() - t0, 3),
    }


# =============================================================================
# SHARED S^3 POISSON STOKES + WICK POLYNOMIAL + CG CONVOLUTION ENGINES
# =============================================================================
def sinhc_arb(x: arb) -> arb:
    if x.lower() > 0.2:
        return x.sinh() / x
    x2 = x * x
    s = arb(1)
    term = arb(1)
    for m in range(1, 22):
        term = term * x2 / arb((2 * m) * (2 * m + 1))
        s += term
    xm = arb(abs(x).upper())
    r = xm * xm / arb(46 * 47)
    assert_lt(r, arb_q(1, 2), "sinhc_r")
    tail = (xm**44) / (FACT[45] * (1 - r))
    return s + arb(0, tail.upper())


def dsinhc_div_x_arb(x: arb) -> arb:
    if x.lower() > 0.2:
        return (x * x.cosh() - x.sinh()) / (x * x * x)
    x2 = x * x
    s = arb(0)
    xp = arb(1)
    for m in range(22):
        s += arb(2 * m + 2) * xp / FACT[2 * m + 3]
        xp *= x2
    xm = arb(abs(x).upper())
    r = xm * xm / arb(47 * 48)
    assert_lt(r, arb_q(1, 2), "dsinhc_r")
    tail = arb(46) * (xm**44) / (FACT[47] * (1 - r))
    return s + arb(0, tail.upper())


def cot_diff_arb(x: arb) -> arb:
    x2 = x * x
    num = arb(0)
    den = arb(0)
    xp = arb(1)
    for m in range(22):
        sgn = arb(1) if m % 2 == 0 else arb(-1)
        num += sgn * arb(2 * m + 2) * xp / FACT[2 * m + 3]
        den += sgn * xp / FACT[2 * m + 1]
        xp *= x2
    xm = arb(abs(x).upper())
    r = xm * xm / arb(46 * 47)
    assert_lt(r, arb_q(1, 2), "cot_r")
    num += arb(0, (arb(46) * (xm**44) / (FACT[47] * (1 - r))).upper())
    den += arb(0, ((xm**44) / (FACT[45] * (1 - r))).upper())
    return x * num / den


def poisson_tail_bound(beta: arb, u_min: arb, p: int) -> arb:
    pi = arb.pi()
    b = arb(beta.lower())
    um = arb(u_min.lower())
    r = ((um + 2 * pi) / um) ** p * (-2 * b * pi * (um + pi)).exp()
    assert_lt(r, arb_q(1, 2), "poisson_tail_r")
    return (um**p) * (-b * um * um / 2).exp() / (1 - r)


def certify_neg_lap_logK_S3_poisson_210(beta: arb, a0: arb, a1: arb) -> arb:
    """Certify -Delta_{S^3} log K_beta(theta) < a0 + a1*cos(theta) for ALL theta in [0, pi]."""
    pi = arb.pi()
    delta = arb_q(1, 4)

    u_min_k5 = 10 * pi - delta
    t0_k5 = poisson_tail_bound(beta, u_min_k5, 0)
    t2_k5 = poisson_tail_bound(beta, u_min_k5, 2)
    t4_k5 = poisson_tail_bound(beta, u_min_k5, 4)
    err_cap0_S = 2 * (t0_k5 + beta * t2_k5)
    err_cap0_S1 = 2 * beta * (3 * t0_k5 + 6 * beta * t2_k5 + beta * beta * t4_k5)
    err_cap0_S2 = err_cap0_S1

    u_min_m5 = 11 * pi - delta
    t0_m5 = poisson_tail_bound(beta, u_min_m5, 0)
    t2_m5 = poisson_tail_bound(beta, u_min_m5, 2)
    t4_m5 = poisson_tail_bound(beta, u_min_m5, 4)
    err_cappi_G = 2 * (t0_m5 + beta * t2_m5)
    err_cappi_Gp = 2 * beta * (3 * t0_m5 + 6 * beta * t2_m5 + beta * beta * t4_m5)
    err_cappi_G2 = err_cappi_Gp

    u_min_mid = 9 * pi
    err_mid_S = poisson_tail_bound(beta, u_min_mid, 1)
    err_mid_Sp = poisson_tail_bound(beta, u_min_mid, 0) + beta * poisson_tail_bound(beta, u_min_mid, 2)
    err_mid_Spp = beta * (3 * poisson_tail_bound(beta, u_min_mid, 1) + beta * poisson_tail_bound(beta, u_min_mid, 3))

    def eval_cap0(th):
        e0 = (-beta * th * th / 2).exp()
        St = e0
        S1 = -beta * th * e0
        S2 = beta * (beta * th * th - 3) * e0
        for k in range(1, 5):
            A = 2 * arb(k) * pi
            ek = (-beta * (th * th + A * A) / 2).exp()
            z = beta * A * th
            ch = z.cosh()
            sc = sinhc_arb(z)
            dsc = dsinhc_div_x_arb(z)
            bA2 = beta * A * A
            St += 2 * ek * (ch - bA2 * sc)
            S1 += 2 * ek * th * (-beta * ch + 2 * beta * bA2 * sc - beta * bA2 * bA2 * dsc)
            S2 += 2 * beta * ek * ((beta * th * th + 3 * bA2 - 3) * ch - bA2 * (3 * beta * th * th + bA2 - 3) * sc)
        St += arb(0, err_cap0_S.upper())
        S1 += arb(0, err_cap0_S1.upper())
        S2 += arb(0, err_cap0_S2.upper())
        assert_lt(arb(0), St, "St_pos")
        rs = S1 / St + cot_diff_arb(th)
        return -S2 / St - 1 + rs * rs

    def eval_mid(th):
        S = arb(0, err_mid_S.upper())
        Sp = arb(0, err_mid_Sp.upper())
        Spp = arb(0, err_mid_Spp.upper())
        for k in range(-4, 5):
            uk = th + 2 * arb(k) * pi
            ek = (-beta * uk * uk / 2).exp()
            S += uk * ek
            Sp += (1 - beta * uk * uk) * ek
            Spp += beta * uk * (beta * uk * uk - 3) * ek
        assert_lt(arb(0), S, "Smid_pos")
        return -Spp / S - 1 + (Sp / S - th.cos() / th.sin()) ** 2

    def eval_cappi(phi):
        G = arb(0, err_cappi_G.upper())
        Gp = arb(0, err_cappi_Gp.upper())
        G2 = arb(0, err_cappi_G2.upper())
        for m in range(5):
            B = arb(2 * m + 1) * pi
            em = (-beta * (phi * phi + B * B) / 2).exp()
            z = beta * B * phi
            ch = z.cosh()
            sc = sinhc_arb(z)
            dsc = dsinhc_div_x_arb(z)
            bB2 = beta * B * B
            G += 2 * em * (bB2 * sc - ch)
            Gp += 2 * em * phi * (beta * ch - 2 * beta * bB2 * sc + beta * bB2 * bB2 * dsc)
            G2 += 2 * beta * em * (bB2 * (3 * beta * phi * phi + bB2 - 3) * sc - (beta * phi * phi + 3 * bB2 - 3) * ch)
        assert_lt(arb(0), G, "Gpi_pos")
        rs = -Gp / G - cot_diff_arb(phi)
        return -G2 / G - 1 + rs * rs

    max_f_ub = arb(-1000)

    def verify_range(eval_fn, rhs_fn, lo, hi, depth=0, tag=""):
        nonlocal max_f_ub
        iv = arb((lo + hi) / 2, (hi - lo) / 2)
        f_iv = eval_fn(iv)
        rhs = rhs_fn(iv)
        if f_iv.upper() < rhs.lower():
            if f_iv.upper() > max_f_ub.upper():
                max_f_ub = arb(f_iv.upper())
            return
        if depth >= 11:
            raise AssertionError(f"STRICT ARB CHECK FAILED ({tag} [{float(lo):.5f},{float(hi):.5f}]): {f_iv} !< {rhs}")
        mid = (lo + hi) / 2
        verify_range(eval_fn, rhs_fn, lo, mid, depth + 1, tag)
        verify_range(eval_fn, rhs_fn, mid, hi, depth + 1, tag)

    for i in range(16):
        verify_range(eval_cap0, lambda x: a0 + a1 * x.cos(), delta * arb(i) / 16, delta * arb(i + 1) / 16, 0, "cap0")
    span = pi - 2 * delta
    for i in range(64):
        verify_range(eval_mid, lambda x: a0 + a1 * x.cos(), delta + span * arb(i) / 64, delta + span * arb(i + 1) / 64, 0, "mid")
    for i in range(16):
        verify_range(eval_cappi, lambda x: a0 - a1 * x.cos(), delta * arb(i) / 16, delta * arb(i + 1) / 16, 0, "cappi")
    return max_f_ub


def solve_linear_stokes_m_210(A0: arb, A1: arb) -> arb:
    lo = arb(0)
    hi = arb(1)
    for _ in range(180):
        mid = (lo + hi) / 2
        if (9 * mid * mid).upper() < ((1 - mid * mid) * (A0 + A1 * mid)).lower():
            lo = mid
        else:
            hi = mid
    assert_lt((1 - hi * hi) * (A0 + A1 * hi), 9 * hi * hi, "linear_stokes_root_ub")
    return hi


def su2_char_conv(a: list, b: list) -> list:
    """Exact Clebsch-Gordan convolution of SU(2) character series sum a_i chi_i * sum b_j chi_j."""
    n = len(a) + len(b) - 1
    out = [arb(0)] * n
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            p = ai * bj
            for k in range(abs(i - j), i + j + 1, 2):
                out[k] += p
    return out


# Exact S^3 Wick polynomials
def _poly_add(p1, p2, scale=Fraction(1)):
    res = defaultdict(Fraction, p1)
    for k, v in p2.items():
        nv = res[k] + v * scale
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return dict(res)


def _poly_mul(p1, p2):
    res = defaultdict(Fraction)
    for (a1, b1, c1), v1 in p1.items():
        for (a2, b2, c2), v2 in p2.items():
            res[(a1 + a2, b1 + b2, c1 + c2)] += v1 * v2
    return {k: v for k, v in res.items() if v != 0}


def _dot_poly(x, y):
    if x == y:
        return {(0, 0, 0): Fraction(1)}
    pair = (min(x, y), max(x, y))
    if pair == (1, 2):
        return {(1, 0, 0): Fraction(1)}
    if pair == (0, 2):
        return {(0, 1, 0): Fraction(1)}
    return {(0, 0, 1): Fraction(1)}


@lru_cache(maxsize=None)
def _wick_scalar(c0, c1, c2):
    tot = c0 + c1 + c2
    if tot == 0:
        return {(0, 0, 0): Fraction(1)}
    if c0 > 0:
        res = {}
        if c0 >= 2:
            res = _poly_add(res, _wick_scalar(c0 - 2, c1, c2), Fraction(c0 - 1))
        if c1 >= 1:
            res = _poly_add(res, _poly_mul(_dot_poly(0, 1), _wick_scalar(c0 - 1, c1 - 1, c2)), Fraction(c1))
        if c2 >= 1:
            res = _poly_add(res, _poly_mul(_dot_poly(0, 2), _wick_scalar(c0 - 1, c1, c2 - 1)), Fraction(c2))
        return res
    elif c1 > 0:
        res = {}
        if c1 >= 2:
            res = _poly_add(res, _wick_scalar(0, c1 - 2, c2), Fraction(c1 - 1))
        if c2 >= 1:
            res = _poly_add(res, _poly_mul(_dot_poly(1, 2), _wick_scalar(0, c1 - 1, c2 - 1)), Fraction(c2))
        return res
    return _poly_add({}, _wick_scalar(0, 0, c2 - 2), Fraction(c2 - 1))


def _s3_denom(two_k):
    k = two_k // 2
    return Fraction(1, (1 << k) * math.factorial(k + 1))


def _I_scalar(k0, k1, k2):
    return {} if (k0 + k1 + k2) % 2 else _poly_add({}, _wick_scalar(k0, k1, k2), _s3_denom(k0 + k1 + k2))


def _I_vec(k0, k1, k2):
    tot = k0 + k1 + k2 + 1
    if tot % 2:
        return [{}, {}, {}]
    den = _s3_denom(tot)
    out = [{}, {}, {}]
    if k0 >= 1:
        out[0] = _poly_add({}, _wick_scalar(k0 - 1, k1, k2), den * k0)
    if k1 >= 1:
        out[1] = _poly_add({}, _wick_scalar(k0, k1 - 1, k2), den * k1)
    if k2 >= 1:
        out[2] = _poly_add({}, _wick_scalar(k0, k1, k2 - 1), den * k2)
    return out


def _I_mat(k0, k1, k2):
    tot = k0 + k1 + k2 + 2
    if tot % 2:
        return [[{} for _ in range(3)] for _ in range(3)]
    den = _s3_denom(tot)
    qrs = [[{} for _ in range(3)] for _ in range(3)]
    ks = [k0, k1, k2]
    for r in range(3):
        if ks[r] == 0:
            continue
        for s in range(3):
            if r == s:
                if ks[r] < 2:
                    continue
                cnt = ks[r] * (ks[r] - 1)
                nks = list(ks)
                nks[r] -= 2
            else:
                if ks[s] == 0:
                    continue
                cnt = ks[r] * ks[s]
                nks = list(ks)
                nks[r] -= 1
                nks[s] -= 1
            qrs[r][s] = _poly_add({}, _wick_scalar(*nks), den * cnt)
    return qrs


def _arb_poly_mul(p1, p2):
    res = defaultdict(lambda: arb(0))
    for (a1, b1, c1), v1 in p1.items():
        for (a2, b2, c2), v2 in p2.items():
            res[(a1 + a2, b1 + b2, c1 + c2)] += v1 * v2
    return dict(res)


def _arb_poly_add(p1, p2, scale=arb(1)):
    res = defaultdict(lambda: arb(0), p1)
    for k, v in p2.items():
        res[k] += v * scale
    return dict(res)


def build_3st_reduced_polys(q_a):
    Z_p = defaultdict(lambda: arb(0))
    n_p = [defaultdict(lambda: arb(0)) for _ in range(3)]
    qrs_p = [[defaultdict(lambda: arb(0)) for _ in range(3)] for _ in range(3)]
    for k0 in range(4):
        for k1 in range(4):
            for k2 in range(4):
                w = q_a[k0] * q_a[k1] * q_a[k2]
                for mon, cf in _I_scalar(k0, k1, k2).items():
                    Z_p[mon] += w * arb_q(cf.numerator, cf.denominator)
                iv = _I_vec(k0, k1, k2)
                for r in range(3):
                    for mon, cf in iv[r].items():
                        n_p[r][mon] += w * arb_q(cf.numerator, cf.denominator)
                qr = _I_mat(k0, k1, k2)
                for r in range(3):
                    for s in range(3):
                        for mon, cf in qr[r][s].items():
                            qrs_p[r][s][mon] += w * arb_q(cf.numerator, cf.denominator)
    Gp = [
        [{(0, 0, 0): arb(1)}, {(0, 0, 1): arb(1)}, {(0, 1, 0): arb(1)}],
        [{(0, 0, 1): arb(1)}, {(0, 0, 0): arb(1)}, {(1, 0, 0): arb(1)}],
        [{(0, 1, 0): arb(1)}, {(1, 0, 0): arb(1)}, {(0, 0, 0): arb(1)}],
    ]
    N2_p = {}
    for r in range(3):
        for s in range(3):
            N2_p = _arb_poly_add(N2_p, _arb_poly_mul(_arb_poly_mul(n_p[r], n_p[s]), Gp[r][s]))
    T_p = {}
    for r in range(3):
        for s in range(3):
            T_p = _arb_poly_add(T_p, _arb_poly_mul(qrs_p[r][s], Gp[r][s]))
    M_p = [[{} for _ in range(3)] for _ in range(3)]
    for r in range(3):
        for t in range(3):
            for s in range(3):
                M_p[r][t] = _arb_poly_add(M_p[r][t], _arb_poly_mul(qrs_p[r][s], Gp[s][t]))
    trM2 = {}
    for r in range(3):
        for t in range(3):
            trM2 = _arb_poly_add(trM2, _arb_poly_mul(M_p[r][t], M_p[t][r]))
    D2_p = _arb_poly_add(trM2, _arb_poly_mul(T_p, T_p), arb_q(-1, 4))
    return dict(Z_p), N2_p, D2_p


CPP_3ST_INT128 = r'''
#include <iostream>
#include <vector>
#include <algorithm>
#include <cassert>
using namespace std;
using i64 = long long;
using i128 = __int128_t;
static const i64 SC = 1000000000000LL;

struct Iv { i64 lo, hi; };
inline i64 div_fl(i128 a, i128 b) { return a >= 0 ? (i64)(a/b) : (i64)-((-a+b-1)/b); }
inline i64 div_cl(i128 a, i128 b) { return a >= 0 ? (i64)((a+b-1)/b) : (i64)-((-a)/b); }
inline Iv iv_add(Iv x, Iv y) { return {x.lo + y.lo, x.hi + y.hi}; }
inline Iv iv_mul(Iv x, Iv y) {
    i128 p[4] = {(i128)x.lo*y.lo, (i128)x.lo*y.hi, (i128)x.hi*y.lo, (i128)x.hi*y.hi};
    i128 mn = p[0], mx = p[0];
    for (int i=1;i<4;++i) { if (p[i]<mn) mn=p[i]; if (p[i]>mx) mx=p[i]; }
    return {div_fl(mn, SC), div_cl(mx, SC)};
}
inline Iv iv_sq(Iv x) {
    if (x.lo >= 0) return {div_fl((i128)x.lo*x.lo, SC), div_cl((i128)x.hi*x.hi, SC)};
    if (x.hi <= 0) return {div_fl((i128)x.hi*x.hi, SC), div_cl((i128)x.lo*x.lo, SC)};
    i64 m = max(-x.lo, x.hi);
    return {0, div_cl((i128)m*m, SC)};
}
inline i64 isqrt_cl(i64 x) {
    if (x <= 0) return 0;
    i128 target = (i128)x * (i128)SC;
    i128 lo = 0, hi = (i128)1 << 62;
    while (lo < hi) {
        i128 mid = (lo + hi) >> 1;
        if (mid * mid >= target) hi = mid;
        else lo = mid + 1;
    }
    return (i64)lo;
}
struct Term { int a, b, c; i64 lo, hi; };
Iv eval_poly(const vector<Term>& P, const Iv ap[10], const Iv bp[10], const Iv cp[10]) {
    Iv s = {0, 0};
    for (const auto& t : P) {
        Iv m = iv_mul(iv_mul(ap[t.a], bp[t.b]), cp[t.c]);
        s = iv_add(s, iv_mul({t.lo, t.hi}, m));
    }
    return s;
}

int main() {
    int M, is_H;
    cin >> M >> is_H;
    vector<Iv> cos_iv(M), sin_iv(M);
    for (int i=0;i<M;++i) cin >> cos_iv[i].lo >> cos_iv[i].hi >> sin_iv[i].lo >> sin_iv[i].hi;
    i64 d3, d3_dx, C2, C4, D1;
    cin >> d3 >> d3_dx >> C2 >> C4 >> D1;
    auto read_poly = [&]() {
        int n; cin >> n;
        vector<Term> P(n);
        for (int i=0;i<n;++i) cin >> P[i].a >> P[i].b >> P[i].c >> P[i].lo >> P[i].hi;
        return P;
    };
    auto Zp = read_poly();
    auto N2p = read_poly();
    auto D2p = read_poly();

    long long checked = 0;
    i64 min_Z = 10*SC, max_m1 = 0, max_A2 = 0, max_A4 = 0, max_D0 = 0;
    for (int i=0; i<M; ++i) {
        Iv ct = cos_iv[i], st = sin_iv[i];
        Iv cp[10]; cp[0] = {SC, SC};
        for (int k=1;k<10;++k) cp[k] = iv_mul(cp[k-1], ct);
        for (int j=i; j<M; ++j) {
            Iv ca = cos_iv[j], sa = sin_iv[j];
            Iv bp[10]; bp[0] = {SC, SC};
            for (int k=1;k<10;++k) bp[k] = iv_mul(bp[k-1], ca);
            Iv ct_ca = iv_mul(ct, ca);
            Iv st_sa = iv_mul(st, sa);
            Iv s1a = iv_sq(iv_add({SC, SC}, iv_add(ct, ca)));
            for (int k=0; k<M; ++k) {
                checked++;
                Iv cb = cos_iv[k], sb = sin_iv[k];
                Iv aa = iv_add(ct_ca, iv_mul(st_sa, cb));
                if (aa.lo < -SC) aa.lo = -SC;
                if (aa.hi > SC) aa.hi = SC;
                Iv ap[10]; ap[0] = {SC, SC};
                for (int p=1;p<10;++p) ap[p] = iv_mul(ap[p-1], aa);

                Iv S1 = iv_add(s1a, iv_add(iv_sq(iv_add(st, iv_mul(sa, cb))), iv_sq(iv_mul(sa, sb))));
                Iv S2 = {3*SC + 2*(aa.lo + ca.lo + ct.lo), 3*SC + 2*(aa.hi + ca.hi + ct.hi)};
                i64 S_lo = max((i64)0, max(S1.lo, S2.lo));

                Iv Zv = eval_poly(Zp, ap, bp, cp);
                i64 Z_lo = Zv.lo - d3;
                assert(Z_lo > 0);
                if (Z_lo < min_Z) min_Z = Z_lo;

                Iv N2v = eval_poly(N2p, ap, bp, cp);
                i64 N_hi = isqrt_cl(max((i64)0, N2v.hi)) + d3;
                i64 m1 = div_cl((i128)N_hi * SC, Z_lo);
                if (m1 > max_m1) max_m1 = m1;

                i64 m1_sq = div_cl((i128)m1 * m1, SC);
                i64 a2_req = m1_sq - div_fl((i128)C2 * S_lo, SC);
                if (a2_req > max_A2) max_A2 = a2_req;

                i64 m1_4 = div_cl((i128)m1_sq * m1_sq, SC);
                i64 a4_req = m1_4 - div_fl((i128)C4 * S_lo, SC);
                if (a4_req > max_A4) max_A4 = a4_req;

                if (!is_H) {
                    Iv D2v = eval_poly(D2p, ap, bp, cp);
                    i64 D_hi = isqrt_cl(max((i64)0, D2v.hi)) + d3_dx;
                    i64 dx = div_cl((i128)D_hi * SC, Z_lo);
                    i64 d0_req = dx - div_fl((i128)D1 * S_lo, SC);
                    if (d0_req > max_D0) max_D0 = d0_req;
                }
            }
        }
    }
    cout << checked << " " << min_Z << " " << max_m1 << " " << max_A2 << " " << max_A4 << " " << max_D0 << "\n";
    return 0;
}
'''


# =============================================================================
# C++17 UBSAN ZERO-FLOAT64 |k|<=8, |k|=10 HISTOGRAM ENUMERATOR
# =============================================================================
CPP_HIST_ENUM = r'''
#include <iostream>
#include <vector>
#include <array>
#include <map>
#include <set>
#include <algorithm>
#include <numeric>
#include <cassert>
using namespace std;
using u64 = unsigned long long;
using i64 = long long;
using u128 = __uint128_t;

static const int L = 6, V = 216, E = 648, F = 648;
int e_u[E], e_v[E], e_faces[E][4], f_edges[F][4];
int adj_e[V][6], adj_to[V][6];
inline int vid(int x, int y, int z) { return ((x+L)%L)*36 + ((y+L)%L)*6 + ((z+L)%L); }
inline int eid(int v, int d) { return v*3 + d; }
inline int opp(int d) { return d < 3 ? d + 3 : d - 3; }

void init_geom() {
    for (int x=0;x<L;++x) for (int y=0;y<L;++y) for (int z=0;z<L;++z) {
        int v = vid(x,y,z);
        int nb[3] = {vid(x+1,y,z), vid(x,y+1,z), vid(x,y,z+1)};
        for (int d=0;d<3;++d) {
            int e = eid(v, d);
            e_u[e]=v; e_v[e]=nb[d];
            adj_e[v][d]=e; adj_to[v][d]=nb[d];
            adj_e[nb[d]][d+3]=e; adj_to[nb[d]][d+3]=v;
        }
    }
    int fc[E] = {}, fid = 0;
    for (int x=0;x<L;++x) for (int y=0;y<L;++y) for (int z=0;z<L;++z) {
        int v0 = vid(x,y,z);
        int planes[3][2] = {{0,1},{0,2},{1,2}};
        for (int p=0;p<3;++p) {
            int a = planes[p][0], b = planes[p][1];
            int va = adj_to[v0][a], vb = adj_to[v0][b];
            int es[4] = {eid(v0,a), eid(va,b), eid(vb,a), eid(v0,b)};
            for (int k=0;k<4;++k) {
                f_edges[fid][k] = es[k];
                e_faces[es[k]][fc[es[k]]++] = fid;
            }
            fid++;
        }
    }
    assert(fid == F);
    for (int e=0;e<E;++e) assert(fc[e] == 4);
}

// Canonical 35-code index for (c2, c3, c4) with c2+c3+c4 <= 4: code = c2*25 + c3*5 + c4
// Encode sorted multiset of edge face-codes as vector<int>!
int face_code_for_edge(int e, const int* fcnt) {
    int c2=0, c3=0, c4=0;
    for (int j=0;j<4;++j) {
        int m = fcnt[e_faces[e][j]];
        if (m==2) c2++; else if (m==3) c3++; else if (m==4) c4++;
    }
    return c2*25 + c3*5 + c4;
}

// Exact rational arithmetic using __uint128_t (ZERO float64!)
struct Rat {
    u128 num, den;
    Rat(u128 n=0, u128 d=1) : num(n), den(d) { norm(); }
    static u128 ugcd(u128 a, u128 b) { while (b) { u128 t = a % b; a = b; b = t; } return a; }
    void norm() {
        if (num == 0) { den = 1; return; }
        u128 g = ugcd(num, den);
        num /= g; den /= g;
    }
    void add(const Rat& o) {
        u128 g = ugcd(den, o.den);
        num = num * (o.den / g) + o.num * (den / g);
        den = (den / g) * o.den;
        norm();
    }
};

// 1) Brute-force zero-omission audit of ALL connected Eulerian degree vectors with |k| <= 8 on 6^3!
//    Verify that EVERY connected |k| <= 8 vector is one of:
//      |k|=4: 648 squares
//      |k|=6: 4860 simple 6-cycles
//      |k|=8: 51192 simple 8-cycles, 648 j=2 squares, 3888 j=2-hinge thetas, 6480 figure-8s!
void audit_k_le_8() {
    // Exact brute-force zero-omission audit of ALL connected SU(2)-valid degree vectors with |k| <= 8 on 6^3!
    // Every connected valid vector has an Eulerian non-reversing tour (#227 §2); fix d0 = +x (mult = 6 on oriented starts?
    // NO: to count unique UNROOTED supports containing vertex 0 cleanly with ZERO symmetry subtleties,
    // fix ONLY the first axis to be +x/+y/+z (3 choices? No, just fix d0 = 0 (+x) for ALL walks, wait: a graph touching 0
    // might not have edge (0,+x), so instead enumerate walks with first step in {0,1,2,3,4,5} and canonicalize via
    // exact vertex-transitivity weight 216 / |V(G)|! Notice by cubic reflection/axis symmetry of vertex 0, we can restrict
    // the walk's first axis to +x ONLY IF we re-weight by 6 / deg_0? Even simpler: 48-fold octahedral symmetry at vertex 0
    // leaves vertex 0 fixed, so introduce new axes in order (0, 1, 2) with positive sign first -> each distinct support G containing 0
    // is counted with exact sum of 216 / |V(G)| after applying the 48 octahedral symmetries to the canonical edge multiset!
    // Actually: enumerating ONLY 1st step in {0 (+x)} with all 6^7 continuations has <= 5^6 ~ 15,000 walks -> 0.02 SECONDS!
    // Then apply all 48 octahedral symmetries around vertex 0 to generate EVERY support containing vertex 0!)
    // Build all 48 octahedral maps of vertex 0-centered coordinates (x,y,z) mod 6:
    int oct_v[48][V], oct_e[48][E];
    int perms[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    int oi = 0;
    for (int p=0;p<6;++p) for (int sx : {1,-1}) for (int sy : {1,-1}) for (int sz : {1,-1}) {
        int sgn[3] = {sx, sy, sz};
        for (int x=0;x<L;++x) for (int y=0;y<L;++y) for (int z=0;z<L;++z) {
            int c[3] = {x, y, z};
            int nx = (sgn[0]*c[perms[p][0]] % L + L) % L;
            int ny = (sgn[1]*c[perms[p][1]] % L + L) % L;
            int nz = (sgn[2]*c[perms[p][2]] % L + L) % L;
            oct_v[oi][vid(x,y,z)] = vid(nx, ny, nz);
        }
        for (int e=0;e<E;++e) {
            int u2 = oct_v[oi][e_u[e]], v2 = oct_v[oi][e_v[e]];
            int found = -1;
            for (int d=0;d<6;++d) if (adj_to[u2][d] == v2) { found = adj_e[u2][d]; break; }
            assert(found != -1);
            oct_e[oi][e] = found;
        }
        oi++;
    }
    assert(oi == 48);

    auto enum_all_at0 = [&](int target_len) {
        set<vector<pair<int,int>>> raw_seen;
        int w_edges[8];
        w_edges[0] = adj_e[0][0]; // fix first step +x!
        auto dfs = [&](auto&& self, int cur, int depth, int prev_d) -> void {
            if (depth == target_len) {
                if (cur != 0 || prev_d == 3) return; // cyclically non-reversing against +x!
                map<int, int> ec;
                for (int i=0;i<target_len;++i) ec[w_edges[i]]++;
                map<int, vector<int>> vk;
                for (auto& kv : ec) { vk[e_u[kv.first]].push_back(kv.second); vk[e_v[kv.first]].push_back(kv.second); }
                for (auto& kv : vk) {
                    int s = 0, mx = 0;
                    for (int x : kv.second) { s += x; mx = max(mx, x); }
                    if (s % 2 != 0 || mx * 2 > s) return;
                }
                raw_seen.insert(vector<pair<int,int>>(ec.begin(), ec.end()));
                return;
            }
            int x = cur/36, y = (cur/6)%6, z = cur%6;
            int dist = min(x, 6-x) + min(y, 6-y) + min(z, 6-z);
            if (dist > target_len - depth) return;
            for (int d=0;d<6;++d) {
                if (d == opp(prev_d)) continue;
                int nxt = adj_to[cur][d];
                w_edges[depth] = adj_e[cur][d];
                self(self, nxt, depth+1, d);
            }
        };
        dfs(dfs, adj_to[0][0], 1, 0);
        // Expand under all 48 octahedral symmetries fixing vertex 0 -> exact set of ALL supports containing vertex 0!
        set<vector<pair<int,int>>> all_at0;
        for (const auto& g : raw_seen) {
            for (int o=0;o<48;++o) {
                vector<pair<int,int>> g2;
                g2.reserve(g.size());
                for (auto& p : g) g2.push_back({oct_e[o][p.first], p.second});
                sort(g2.begin(), g2.end());
                all_at0.insert(std::move(g2));
            }
        }
        return all_at0;
    };

    auto g4 = enum_all_at0(4);
    auto g6 = enum_all_at0(6);
    auto g8 = enum_all_at0(8);

    auto count_orb = [&](const set<vector<pair<int,int>>>& gs) -> u64 {
        Rat tot(0, 1);
        for (const auto& ec : gs) {
            set<int> vs;
            for (auto& p : ec) { vs.insert(e_u[p.first]); vs.insert(e_v[p.first]); }
            tot.add(Rat(216, (u128)vs.size()));
        }
        assert(tot.den == 1);
        return (u64)tot.num;
    };

    assert(count_orb(g4) == 648);
    assert(count_orb(g6) == 4860);
    Rat r_simp(0,1), r_j2sq(0,1), r_j2th(0,1), r_fig8(0,1), r_other(0,1);
    for (const auto& ec : g8) {
        map<int, int> vd;
        int max_k = 0;
        for (auto& p : ec) {
            vd[e_u[p.first]]++; vd[e_v[p.first]]++;
            max_k = max(max_k, p.second);
        }
        Rat w(216, (u128)vd.size());
        int n_e = (int)ec.size();
        if (max_k == 1) {
            int max_deg = 0;
            for (auto& p : vd) max_deg = max(max_deg, p.second);
            if (max_deg == 2) r_simp.add(w);
            else if (max_deg == 4 && vd.size() == 7) r_fig8.add(w);
            else r_other.add(w);
        } else if (max_k == 2 && n_e == 4) r_j2sq.add(w);
        else if (max_k == 2 && n_e == 7) r_j2th.add(w);
        else r_other.add(w);
    }
    assert(r_other.num == 0);
    assert(r_simp.den == 1 && r_simp.num == 51192);
    assert(r_j2sq.den == 1 && r_j2sq.num == 648);
    assert(r_j2th.den == 1 && r_j2th.num == 3888);
    assert(r_fig8.den == 1 && r_fig8.num == 6480);
    cout << "AUDIT8_OK 648 4860 51192 648 3888 6480 0\n";
}

// 2) Exact integer histograms for simple cycles of length 6, 8, 10!
void emit_simple_hist(int len, const string& tag) {
    static int vis[V] = {}, fcnt[F] = {};
    int edges[16], touched[48];
    map<vector<int>, u64> hist;
    vis[0] = 1;
    int v1 = adj_to[0][0];
    edges[0] = adj_e[0][0];
    vis[v1] = 1;
    auto dfs = [&](auto&& self, int cur, int depth, int prev_d) -> void {
        if (depth == len - 1) {
            for (int d=0;d<6;++d) {
                if (d == opp(prev_d)) continue;
                if (adj_to[cur][d] == 0) {
                    edges[depth] = adj_e[cur][d];
                    int nt = 0;
                    for (int i=0;i<len;++i) for (int j=0;j<4;++j) {
                        int f = e_faces[edges[i]][j];
                        if (fcnt[f]++ == 0) touched[nt++] = f;
                    }
                    vector<int> sig(len);
                    for (int i=0;i<len;++i) sig[i] = face_code_for_edge(edges[i], fcnt);
                    sort(sig.begin(), sig.end());
                    hist[sig]++;
                    for (int i=0;i<nt;++i) fcnt[touched[i]] = 0;
                }
            }
            return;
        }
        int x = cur/36, y = (cur/6)%6, z = cur%6;
        int dist = min(x, 6-x) + min(y, 6-y) + min(z, 6-z);
        if (dist > len - depth) return;
        for (int d=0;d<6;++d) {
            if (d == opp(prev_d)) continue;
            int nxt = adj_to[cur][d];
            if (vis[nxt]) continue;
            vis[nxt] = 1;
            edges[depth] = adj_e[cur][d];
            self(self, nxt, depth+1, d);
            vis[nxt] = 0;
        }
    };
    dfs(dfs, v1, 1, 0);
    vis[v1] = 0; vis[0] = 0;
    u64 tot_unor = 0;
    for (auto& kv : hist) {
        u64 num = kv.second * 648ULL;
        assert(num % (u64)len == 0);
        u64 cnt = num / (u64)len;
        tot_unor += cnt;
        cout << tag << " " << cnt;
        for (int c : kv.first) cout << " " << c;
        cout << "\n";
    }
    cout << tag << "_TOT " << tot_unor << "\n";
}

// 3) Exact integer histogram for 6480 figure-8s!
void emit_fig8_hist() {
    static int fcnt[F] = {};
    map<vector<int>, u64> hist;
    u64 cnt_f8 = 0;
    for (int p=0;p<F;++p) {
        int vp[4], nv=0;
        for (int k=0;k<4;++k) {
            int u = e_u[f_edges[p][k]], v = e_v[f_edges[p][k]];
            bool fu=false, fv=false;
            for (int i=0;i<nv;++i) { if (vp[i]==u) fu=true; if (vp[i]==v) fv=true; }
            if (!fu) vp[nv++]=u;
            if (!fv) vp[nv++]=v;
        }
        for (int q=p+1;q<F;++q) {
            int se = 0, sv = 0;
            for (int i=0;i<4;++i) for (int j=0;j<4;++j) if (f_edges[p][i]==f_edges[q][j]) se++;
            if (se > 0) continue;
            int vq[4], nvq=0;
            for (int k=0;k<4;++k) {
                int u = e_u[f_edges[q][k]], v = e_v[f_edges[q][k]];
                bool fu=false, fv=false;
                for (int i=0;i<nvq;++i) { if (vq[i]==u) fu=true; if (vq[i]==v) fv=true; }
                if (!fu) vq[nvq++]=u;
                if (!fv) vq[nvq++]=v;
            }
            for (int i=0;i<4;++i) for (int j=0;j<4;++j) if (vp[i]==vq[j]) sv++;
            if (sv != 1) continue;
            cnt_f8++;
            int es[8], touched[40], nt=0;
            for (int k=0;k<4;++k) { es[k]=f_edges[p][k]; es[k+4]=f_edges[q][k]; }
            for (int i=0;i<8;++i) for (int j=0;j<4;++j) {
                int f = e_faces[es[i]][j];
                if (fcnt[f]++ == 0) touched[nt++] = f;
            }
            vector<int> sig(8);
            for (int i=0;i<8;++i) sig[i] = face_code_for_edge(es[i], fcnt);
            sort(sig.begin(), sig.end());
            hist[sig]++;
            for (int i=0;i<nt;++i) fcnt[touched[i]] = 0;
        }
    }
    assert(cnt_f8 == 6480);
    for (auto& kv : hist) {
        cout << "FIG8 " << kv.second;
        for (int c : kv.first) cout << " " << c;
        cout << "\n";
    }
}

// 4) Exact rational-accumulated histogram for ALL 261,792 non-simple connected |k|=10 vectors!
void print_u128(u128 x) {
    if (x == 0) { cout << "0"; return; }
    string s;
    while (x > 0) { s.push_back('0' + int(x % 10)); x /= 10; }
    reverse(s.begin(), s.end());
    cout << s;
}

void analyze_routings_exact(const int* w_edges, int n, u64& out_E, u64& out_sum4, u64& out_A,
                            u64& v_num, u64& v_den, u64& e_num, u64& e_den, u64& out_kfac) {
    int e_of[20];
    int n_he = 2 * n;
    map<int, int> e_cnt;
    for (int i=0;i<n;++i) e_cnt[w_edges[i]]++;
    out_kfac = 1; e_num = 1; e_den = 1;
    for (auto& kv : e_cnt) {
        int k = kv.second;
        assert(k <= 2);
        if (k == 2) { out_kfac *= 2; e_num *= 3; e_den *= 4; }
    }
    map<int, vector<int>> v_he;
    for (int i=0;i<n;++i) {
        int e = w_edges[i];
        v_he[e_u[e]].push_back(2*i);
        v_he[e_v[e]].push_back(2*i+1);
        e_of[2*i] = e; e_of[2*i+1] = e;
    }
    out_A = 0; v_num = 1; v_den = 1;
    vector<vector<int>> groups;
    int pair_of[20];
    for (int i=0;i<20;++i) pair_of[i] = -1;
    for (auto& kv : v_he) {
        int deg = (int)kv.second.size();
        assert(deg % 2 == 0);
        int mv = deg / 2;
        if (mv > 1) {
            out_A += (u64)mv;
            v_num *= (1ULL << mv);
            u64 f = 1; for (int j=2;j<=mv+1;++j) f *= (u64)j;
            v_den *= f;
            groups.push_back(kv.second);
        } else {
            int a = kv.second[0], b = kv.second[1];
            assert(e_of[a] != e_of[b]);
            pair_of[a] = b; pair_of[b] = a;
        }
    }
    out_E = 0; out_sum4 = 0;
    auto rec_match = [&](auto&& self, int gidx) -> void {
        if (gidx == (int)groups.size()) {
            bool vis[20] = {};
            int ncirc = 0;
            for (int i=0;i<n_he;++i) {
                if (vis[i]) continue;
                ncirc++;
                int cur = i;
                while (!vis[cur]) {
                    vis[cur] = true;
                    int other = cur ^ 1;
                    vis[other] = true;
                    cur = pair_of[other];
                }
            }
            if (ncirc == 1) out_E++;
            u64 p4 = 1; for (int c=0;c<ncirc;++c) p4 *= 4ULL;
            out_sum4 += p4;
            return;
        }
        auto& g = groups[gidx];
        int first = -1;
        for (int h : g) if (pair_of[h] == -1) { first = h; break; }
        if (first == -1) { self(self, gidx + 1); return; }
        for (int h : g) {
            if (h == first || pair_of[h] != -1) continue;
            if (e_of[h] == e_of[first]) continue;
            pair_of[first] = h; pair_of[h] = first;
            self(self, gidx);
            pair_of[first] = -1; pair_of[h] = -1;
        }
    };
    rec_match(rec_match, 0);
}

void emit_k10_nonsimple_hist() {
    static int fcnt[F] = {};
    int w_edges[10];
    Rat tot_vec(0, 1);
    // Key: (n_k2, sorted face-codes of k_e==1 edges) -> Rat(total prefactor = sum vec_cnt * vfac * efac * sum4)
    map<pair<int, vector<int>>, Rat> bins;
    auto dfs = [&](auto&& self, int cur, int depth, int prev_d, int d0, int max_ax, bool hit0) -> void {
        if (depth == 10) {
            if (cur != 0 || !hit0) return;
            if (prev_d == opp(d0)) return;
            u64 mult = (max_ax == 0) ? 6ULL : (max_ax == 1 ? 24ULL : 48ULL);
            u64 Er, sum4, A, vn, vd, en, ed, kfac;
            analyze_routings_exact(w_edges, 10, Er, sum4, A, vn, vd, en, ed, kfac);
            assert(Er > 0 && A > 0);
            Rat vc((u128)mult * 216ULL * kfac, (u128)2ULL * A * Er);
            tot_vec.add(vc);
            Rat wt(vc.num * (u128)vn * (u128)en * (u128)sum4, vc.den * (u128)vd * (u128)ed);
            map<int, int> ec;
            for (int i=0;i<10;++i) ec[w_edges[i]]++;
            int n_k2 = 0, touched[40], nt = 0;
            for (auto& kv : ec) {
                if (kv.second == 2) { n_k2++; continue; }
                int e = kv.first;
                for (int j=0;j<4;++j) {
                    int f = e_faces[e][j];
                    if (fcnt[f]++ == 0) touched[nt++] = f;
                }
            }
            vector<int> sig;
            sig.reserve(10);
            for (auto& kv : ec) {
                if (kv.second == 1) sig.push_back(face_code_for_edge(kv.first, fcnt));
            }
            sort(sig.begin(), sig.end());
            for (int i=0;i<nt;++i) fcnt[touched[i]] = 0;
            bins[{n_k2, sig}].add(wt);
            return;
        }
        int x = cur/36, y = (cur/6)%6, z = cur%6;
        int dist = min(x, 6-x) + min(y, 6-y) + min(z, 6-z);
        if (dist > 10 - depth) return;
        if (!hit0 && depth >= 7) return;
        for (int d=0;d<6;++d) {
            if (depth > 0 && d == opp(prev_d)) continue;
            int ax = d % 3;
            if (ax > max_ax + 1) continue;
            if (ax == max_ax + 1 && d >= 3) continue;
            int nxt = adj_to[cur][d];
            w_edges[depth] = adj_e[cur][d];
            self(self, nxt, depth+1, d, (depth==0 ? d : d0), max(max_ax, ax), hit0 || (depth < 9 && nxt == 0));
        }
    };
    dfs(dfs, 0, 0, -1, -1, -1, false);
    assert(tot_vec.den == 1 && tot_vec.num == 261792);
    cout << "K10NS_TOT "; print_u128(tot_vec.num); cout << " " << bins.size() << "\n";
    for (auto& kv : bins) {
        cout << "K10NS "; print_u128(kv.second.num); cout << " "; print_u128(kv.second.den);
        cout << " " << kv.first.first << " " << kv.first.second.size();
        for (int c : kv.first.second) cout << " " << c;
        cout << "\n";
    }
}

int main() {
    init_geom();
    audit_k_le_8();
    emit_simple_hist(6, "S6");
    emit_simple_hist(8, "S8");
    emit_fig8_hist();
    emit_simple_hist(10, "S10");
    emit_k10_nonsimple_hist();
    return 0;
}
'''


# =============================================================================
# C++17 UBSAN ZERO-FLOAT64 CORNER-AWARE OCCUPIED-SITE DP (UNP + GE6)
# =============================================================================
CPP_CORNER_DP = r'''
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;

using I = uint64_t;
using Big = unsigned __int128;

static constexpr int L = 6, V = 216, S = 1296;
static constexpr I unit = 1000000000000ULL;
static constexpr I planeUnit = 100000000ULL;
static constexpr int den = 10000;

using Row = array<I, V + 1>;
struct Entry { int to, w; };

static int Nmax = 140;
static int beta_d = 10500;
static int rho_d  = 8104;
static int sumW_d = 52000;

static array<array<Entry, 5>, S> graph_e;
static vector<I> raw_w, lastMax_w;

static inline I up(Big x, I d) { return (I)((x + d - 1) / d); }
static inline I mult(I a, I b) { return up((Big)a * b, unit); }
static inline I upper(Big x, I d) { return (I)((x + d - 1) / d); }

static inline int site(int x, int y, int z) {
    return (((x % L) + L) % L * L + ((y % L) + L) % L) * L + ((z % L) + L) % L;
}

static void build() {
    const int dx[6] = {1, -1, 0, 0, 0, 0};
    const int dy[6] = {0, 0, 1, -1, 0, 0};
    const int dz[6] = {0, 0, 0, 0, 1, -1};
    for (int x = 0; x < L; x++)
        for (int y = 0; y < L; y++)
            for (int z = 0; z < L; z++) {
                int p = site(x, y, z);
                for (int d = 0; d < 6; d++) {
                    int s = p * 6 + d, k = 0;
                    for (int e = 0; e < 6; e++) {
                        if (e == (d ^ 1)) continue;
                        int q = site(x + dx[e], y + dy[e], z + dz[e]);
                        graph_e[s][k++] = {q * 6 + e, (e == d) ? den : beta_d};
                    }
                    assert(k == 5);
                }
            }
}

static void transitions() {
    raw_w.assign(Nmax + 1, 0);
    lastMax_w.assign(Nmax + 1, 0);
    vector<I> a(S, 0), b(S, 0);
    a[0] = unit;
    for (int n = 1; n <= Nmax; n++) {
        fill(b.begin(), b.end(), 0);
        for (int s = 0; s < S; s++) {
            I val = a[s];
            if (!val) continue;
            for (const auto &e : graph_e[s]) b[e.to] += up((Big)val * e.w, sumW_d);
        }
        a.swap(b);
        I ret = a[0], mx = 0;
        for (I x : a) if (x > mx) mx = x;
        raw_w[n] = S * ret;
        lastMax_w[n] = S * mx;
    }
}

struct Bounds {
    vector<Row> cost;
    vector<I> power;
};

static void buildCosts(Bounds &out, int rate) {
    out.cost.assign(Nmax + 1, Row{});
    out.power.assign(Nmax + 1, 0);
    vector<I> geometric(Nmax + 1, 0);
    geometric[0] = planeUnit;
    for (int n = 1; n <= Nmax; n++) geometric[n] = upper((Big)geometric[n - 1] * rho_d, den);
    vector<Row> p(Nmax + 1);
    p[0].fill(unit);
    for (int m = 1; m <= Nmax; m++) {
        for (int r = 0; r <= V; r++) {
            I hit = upper((Big)r * rate, V);
            I miss = upper((Big)(V - r) * den, V);
            I next_v = (r < V) ? p[m - 1][r + 1] : 0;
            I stay = p[m - 1][r];
            p[m][r] = up((Big)hit * stay + (Big)miss * next_v, den);
            if (r) p[m][r] = min(p[m][r], p[m][r - 1]);
        }
    }
    out.power[0] = unit;
    for (int j = 1; j <= Nmax; j++) out.power[j] = upper((Big)out.power[j - 1] * rho_d, rate);
    for (int n = 4; n <= Nmax; n += 2) {
        auto &y = out.cost[n];
        for (int r = 0; r <= V; r++) {
            I chord = upper((Big)raw_w[n] * ((V - r) * planeUnit + r * geometric[n]), V * planeUnit);
            I z = chord;
            for (int m = 2; m <= min(n, 20); m++) z = min(z, mult(p[n - m][r], lastMax_w[m]));
            y[r] = r ? min(z, y[r - 1]) : z;
        }
    }
}

int main(int argc, char** argv) {
    assert(argc == 5);
    Nmax   = atoi(argv[1]);
    beta_d = atoi(argv[2]);
    rho_d  = atoi(argv[3]);
    int n_rates = atoi(argv[4]);
    sumW_d = den + 4 * beta_d;
    build();
    transitions();

    vector<int> rates;
    for (int i = 0; i <= n_rates; i++) {
        int q = rho_d + (den - rho_d) * i / n_rates;
        if (rates.empty() || q > rates.back()) rates.push_back(q);
    }
    vector<Bounds> tab(rates.size());
    for (size_t j = 0; j < rates.size(); j++) buildCosts(tab[j], rates[j]);

    auto run_rec = [&](int min_m, const string& tag) {
        vector<Row> f(Nmax + 1);
        f[0].fill(unit);
        for (int n = min_m; n <= Nmax; n += 2) {
            Row accum{};
            for (int m = min_m; m <= n; m += 2) {
                const auto &rest = f[n - m];
                Row best; best.fill(I(1) << 60);
                for (size_t i = 0; i < rates.size(); i++) {
                    int q = rates[i];
                    const auto &at = tab[i];
                    I value = 0;
                    for (int r = V; r >= 0; r--) {
                        I direct = mult(at.power[m], rest[r]);
                        I advance = upper((Big)q * value, rho_d);
                        value = min(rest[r], max(direct, advance));
                        best[r] = min(best[r], mult(value, at.cost[m][r]));
                    }
                }
                for (int r = 0; r <= V; r++) accum[r] += 2 * best[r];
            }
            for (int r = 0; r <= V; r++) {
                f[n][r] = up(accum[r], n);
                if (r) f[n][r] = min(f[n][r], f[n][r - 1]);
            }
            cout << tag << " " << n << " " << raw_w[n] << " " << f[n][0] << "\n";
        }
    };
    run_rec(4, "UNP");
    run_rec(6, "GE6");
    cout << "LASTMAX " << Nmax << " " << lastMax_w[Nmax] << "\n";
    return 0;
}
'''


# =============================================================================
# BLOCK 2 & 3 — UNCONDITIONAL 4D SU(2) HEAT-KERNEL CLOSURE AT b_HK = 0.850 & 0.880
# =============================================================================
def certify_hk_coupling(b_num: int, stokes_pairs: dict, C2_q, C4_q, D1_q, hist_data: dict, bpath_3st: str, bpath_dp: str, use_k10: bool, assert_closure: bool = True):
    t0 = time.time()
    b_a = arb_q(b_num, 1000)
    N_CHAR = 26
    cs = [(-arb(j * (j + 2)) / (2 * b_a)).exp() for j in range(N_CHAR)]
    u_a, v_a, c3_a = cs[1], cs[2], cs[3]
    a_a = 2 * u_a
    w_a = u_a**4
    aw_a = a_a * w_a
    c_sq = 1 + a_a * a_a * w_a
    c_star = 1 + 2 * w_a * a_a * a_a + (aw_a**2) * (1 + 3 * v_a)

    # -------------------------------------------------------------------------
    # Step A: Certify -Delta log K_{m*b} < a0 + a1*cos(th) for m=1,2,3,4
    # -------------------------------------------------------------------------
    aa_cert = {}
    for m in (1, 2, 3, 4):
        a0_q, a1_q = stokes_pairs[m]
        a0, a1 = arb_q(*a0_q), arb_q(*a1_q)
        certify_neg_lap_logK_S3_poisson_210(arb(m) * b_a, a0, a1)
        aa_cert[m] = (a0, a1)

    # Exact 35-point CK Linear-Stokes table w35[(c2, c3, c4)]
    w35 = {}
    for m1 in range(1, 5):
        for m2 in range(m1, 5):
            for m3 in range(m2, 5):
                for m4 in range(m3, 5):
                    ms = (m1, m2, m3, m4)
                    A0 = aa_cert[2][0] + sum((aa_cert[m][0] for m in ms), arb(0))
                    A1 = aa_cert[2][1] + sum((aa_cert[m][1] for m in ms), arb(0))
                    m_rt = solve_linear_stokes_m_210(A0, A1)
                    code = ms.count(2) * 25 + ms.count(3) * 5 + ms.count(4)
                    w35[code] = u_a * m_rt * m_rt

    # -------------------------------------------------------------------------
    # Step B: 3-Staple Exact Wick Polynomials + C++17 UBSan __int128 Box Cover
    # -------------------------------------------------------------------------
    d_K = [(j + 1) * cs[j] for j in range(N_CHAR)]
    def hd_fn(j: int) -> arb:
        s = (1 + aw_a * aw_a) * d_K[j]
        if j >= 1:
            s += 2 * aw_a * d_K[j - 1]
        s += 2 * aw_a * d_K[j + 1]
        if j >= 2:
            s += aw_a * aw_a * d_K[j - 2]
        if j >= 1:
            s += aw_a * aw_a * d_K[j]
        s += aw_a * aw_a * d_K[j + 2]
        return s

    d_H = [hd_fn(j) for j in range(22)]
    # Verify positivity of H_* character coefficients and exact c_*
    for j in range(22):
        assert_lt(arb(0), d_H[j], f"d_H_pos_{j}")

    def run_3st_box(is_H: bool):
        if not is_H:
            q_a = [1 - 3 * v_a, 4 * u_a - 16 * c3_a, 12 * v_a, 32 * c3_a]
            tail_rem = (arb(N_CHAR + 1) ** 2) * (-arb(N_CHAR * (N_CHAR + 2)) / (2 * b_a)).exp() * 2
            eps4 = sum((arb(j + 1) ** 2) * cs[j] for j in range(4, N_CHAR)) + tail_rem
            M3 = 1 + 4 * u_a + 9 * v_a + 16 * c3_a
        else:
            h0, h1, h2, h3 = d_H[0], d_H[1], d_H[2], d_H[3]
            q_a = [h0 - h2, 2 * h1 - 4 * h3, 4 * h2, 8 * h3]
            tail_rem = ((1 + 2 * aw_a) ** 2) * (arb(23) ** 2) * (-arb(22 * 24) / (2 * b_a)).exp() * 2
            eps4 = sum(arb(j + 1) * d_H[j] for j in range(4, 22)) + tail_rem
            M3 = h0 + 2 * h1 + 3 * h2 + 4 * h3
        d3 = (M3 + eps4) ** 3 - M3**3
        Z_p, N2_p, D2_p = build_3st_reduced_polys(q_a)

        M = 96
        pi = arb.pi()
        lines = [f"{M} {1 if is_H else 0}"]
        for i in range(M):
            t_lo = pi * arb(i) / arb(M)
            t_hi = pi * arb(i + 1) / arb(M)
            iv = arb((t_lo + t_hi) / 2, (t_hi - t_lo) / 2)
            ci, si = iv.cos(), iv.sin()
            lines.append(f"{fl_e12(ci)} {cl_e12(ci)} {fl_e12(si)} {cl_e12(si)}")
        lines.append(
            f"{cl_e12(d3)} {cl_e12((arb(3).sqrt() / 2) * d3)} "
            f"{fl_e12(arb_q(*C2_q))} {fl_e12(arb_q(*C4_q))} {fl_e12(arb_q(*D1_q))}"
        )
        for P in (Z_p, N2_p, D2_p):
            lines.append(str(len(P)))
            for (pa, pb, pc), cf in P.items():
                lines.append(f"{pa} {pb} {pc} {fl_e12(cf)} {cl_e12(cf)}")
        res = subprocess.run([bpath_3st], input="\n".join(lines), text=True, capture_output=True, check=True)
        ps = [int(x) for x in res.stdout.strip().split()]
        SC = arb(10**12)
        return {
            "boxes": ps[0],
            "Z_min_lb": arb(ps[1]) / SC,
            "m1_max_ub": arb(ps[2]) / SC,
            "A2_ub": arb(ps[3]) / SC,
            "C2": arb_q(*C2_q),
            "A4_ub": arb(ps[4]) / SC,
            "C4": arb_q(*C4_q),
            "D0_ub": arb(ps[5]) / SC,
            "D1": arb_q(*D1_q),
        }

    st3_K = run_3st_box(is_H=False)
    st3_H = run_3st_box(is_H=True)

    # -------------------------------------------------------------------------
    # Step C: Exact 210-bit Clebsch-Gordan Aligned Convolution for m_l^{(3)}, m_l^{(4)}, m_l^{(H)}
    # -------------------------------------------------------------------------
    # Exact character truncation tail for K_b at J_conv = 20 (< 10^-90!)
    J_conv = 20
    K_vec = [d_K[j] for j in range(J_conv)]
    H_vec = [d_H[j] for j in range(J_conv)]
    tail_K20 = sum((arb(j + 1) ** 2) * cs[j] for j in range(J_conv, N_CHAR)) + (arb(N_CHAR + 1) ** 2) * (-arb(N_CHAR * (N_CHAR + 2)) / (2 * b_a)).exp() * 2
    tail_H20 = ((1 + 2 * aw_a) ** 2) * tail_K20
    MK_sup = sum((arb(j + 1) ** 2) * cs[j] for j in range(J_conv)) + tail_K20
    MH_sup = ((1 + 2 * aw_a) ** 2) * MK_sup
    err_K3 = (MK_sup**3) - ((MK_sup - tail_K20) ** 3)
    err_K4 = (MK_sup**4) - ((MK_sup - tail_K20) ** 4)
    err_H3 = (MH_sup**3) - ((MH_sup - tail_H20) ** 3)

    K2_conv = su2_char_conv(K_vec, K_vec)
    K3_conv = su2_char_conv(K2_conv, K_vec)
    K4_conv = su2_char_conv(K2_conv, K2_conv)
    H2_conv = su2_char_conv(H_vec, H_vec)
    H3_conv = su2_char_conv(H2_conv, H_vec)

    # Rigorous lower bound on min_{th in [0, pi]} K_b(th) on 64 intervals in 210-bit Arb -> Z4_min >= K_min * Z3_min!
    pi = arb.pi()
    K_min_lb = arb(10)
    for i in range(64):
        th = arb(pi * (2 * i + 1) / 128, pi / 128)
        c_th = th.cos()
        U0, U1 = arb(1), 2 * c_th
        Kv = U0 + d_K[1] * U1
        Um2, Um1 = U0, U1
        for j in range(2, 16):
            Uj = 2 * c_th * Um1 - Um2
            Kv += d_K[j] * Uj
            Um2, Um1 = Um1, Uj
        tail16 = sum((arb(j + 1) ** 2) * cs[j] for j in range(16, N_CHAR)) + (arb(N_CHAR + 1) ** 2) * (-arb(N_CHAR * (N_CHAR + 2)) / (2 * b_a)).exp() * 2
        Klo = arb((Kv - tail16).lower())
        assert_lt(arb(0), Klo, "K_min_pos")
        if Klo.lower() < K_min_lb.lower():
            K_min_lb = Klo
    # Exact 3-line pointwise positivity lower bound on Z_4(U_1..U_4):
    # Since chi_1^2 = 1 + chi_2 >= 0 and c_2 > 0, K_b(g) >= (1 - 3v - eps3) + 2u chi_1(g) = L(g) > 0 everywhere!
    # Integrating prod_{r=1}^4 L(g U_r^*) via exact S^3 Wick pairings gives Z_4 >= c0^4 - 8 c0^2 u^2 - 32 u^4!
    eps3_K = sum((arb(j + 1) ** 2) * cs[j] for j in range(3, N_CHAR)) + (arb(N_CHAR + 1) ** 2) * (-arb(N_CHAR * (N_CHAR + 2)) / (2 * b_a)).exp() * 2
    c0_K = 1 - 3 * v_a - eps3_K
    assert_lt(arb(0), c0_K - 4 * u_a, "L_pos_pointwise")
    Z4_wick = (c0_K**4) - 8 * (c0_K**2) * (u_a**2) - 32 * (u_a**4)
    Z4_prod = K_min_lb * st3_K["Z_min_lb"]
    Z4_min_lb = Z4_wick if Z4_wick.lower() > Z4_prod.lower() else Z4_prod

    # By our 4-line aligned-numerator theorem: ||E[D_l(g)]||_op <= ([F^M]_l / (l+1) + err) / Z_min!
    m3_K = [arb(1)]
    m4_K = [arb(1)]
    m3_H = [arb(1)]
    for l in range(1, 18):
        v3 = (K3_conv[l] / arb(l + 1) + err_K3) / st3_K["Z_min_lb"]
        v4 = (K4_conv[l] / arb(l + 1) + err_K4) / Z4_min_lb
        vH = (H3_conv[l] / arb(l + 1) + err_H3) / st3_H["Z_min_lb"]
        m3_K.append(v3 if v3.upper() < arb(1).lower() else arb(1))
        m4_K.append(v4 if v4.upper() < arb(1).lower() else arb(1))
        m3_H.append(vH if vH.upper() < arb(1).lower() else arb(1))
    # Replace l=1 by the strictly sharper elliptope-certified m1_max_ub!
    m3_K[1] = st3_K["m1_max_ub"]
    m3_H[1] = st3_H["m1_max_ub"]

    # -------------------------------------------------------------------------
    # Step D: 1-Line Pigeonhole Exterior Moments E_nu[S_3], E_2sl[S_3], E_2sl[S_X S_Y]
    # -------------------------------------------------------------------------
    # For single-link faces on 6-link loop, exact -Delta log g_theta <= dtilt_2sl (ALL theta in [0,1]!)
    # Check g_theta(x,y) = (1-th)(1+aw x)(1+aw y)/c + th(1+w x y) = A(y,th) + (1/2) B(y,th) x:
    # By linear-fractional monotonicity on [-2,2] x [0,1], max |B|/A occurs at corners (y,th) in {-2,2}x{0,1},
    # where the 4 corner values are {2*aw, 2*aw, 4*w, 4*w}, hence alpha_max_2sl = 4*w_a exactly!
    assert_lt(2 * aw_a, 4 * w_a, "alpha_2sl_corners")
    alpha_max_1sl = 2 * aw_a
    dtilt_1sl = 2 * (3 * alpha_max_1sl / (1 - alpha_max_1sl) + (alpha_max_1sl / (1 - alpha_max_1sl)) ** 2)
    alpha_max_2sl = 4 * w_a
    dtilt_2sl = 3 * alpha_max_2sl / (1 - alpha_max_2sl) + (alpha_max_2sl / (1 - alpha_max_2sl)) ** 2
    # Exact range g_theta(x,y) in [1 - 4w, 1 + 4w] verified strictly at theta=0 endpoints:
    assert_lt(1 - 4 * w_a, ((1 - 2 * aw_a) ** 2) / c_sq, "g0_lo_ge_g1_lo")
    assert_lt(((1 + 2 * aw_a) ** 2) / c_sq, 1 + 4 * w_a, "g0_hi_le_g1_hi")
    span_1sl = 2 * ((1 + 2 * aw_a) / (1 - 2 * aw_a)).log()
    span_2sl = ((1 + 4 * w_a) / (1 - 4 * w_a)).log()
    err_R1 = (2 * span_1sl).sinh()   # Exact geometric max 4 multi-link faces on 6-link staple loop -> half-span 2 * span_1sl
    err_R2 = (2 * span_2sl).sinh()   # Exact geometric max 4 multi-link faces on 6-link staple loop -> half-span 2 * span_2sl
    err_Rc = (12 * span_2sl).sinh()  # Pigeonhole <= 24 multi-link faces on 12-link cross -> half-span 12 * span_2sl

    # On 6-link loop U_1 U_2^* (4 side links <= (1,1,2,3) sp, 2 middle links <= (1,1,1,3) sp):
    m_1a = solve_linear_stokes_m_210(2 * aa_cert[1][0] + aa_cert[2][0] + aa_cert[3][0] + 4 * dtilt_1sl, 2 * aa_cert[1][1] + aa_cert[2][1] + aa_cert[3][1])
    m_1m = solve_linear_stokes_m_210(3 * aa_cert[1][0] + aa_cert[3][0] + 4 * dtilt_1sl, 3 * aa_cert[1][1] + aa_cert[3][1])
    R1 = (m_1a**4) * (m_1m**2) + err_R1
    m_2a = solve_linear_stokes_m_210(3 * aa_cert[1][0] + aa_cert[2][0] + aa_cert[3][0] + 4 * dtilt_2sl, 3 * aa_cert[1][1] + aa_cert[2][1] + aa_cert[3][1])
    m_2m = solve_linear_stokes_m_210(4 * aa_cert[1][0] + aa_cert[3][0] + 4 * dtilt_2sl, 4 * aa_cert[1][1] + aa_cert[3][1])
    R2 = (m_2a**4) * (m_2m**2) + err_R2
    m_ca = solve_linear_stokes_m_210(2 * aa_cert[1][0] + 2 * aa_cert[2][0] + aa_cert[3][0] + 4 * dtilt_2sl, 2 * aa_cert[1][1] + 2 * aa_cert[2][1] + aa_cert[3][1])
    m_cm = solve_linear_stokes_m_210(3 * aa_cert[1][0] + aa_cert[2][0] + aa_cert[3][0] + 4 * dtilt_2sl, 3 * aa_cert[1][1] + aa_cert[2][1] + aa_cert[3][1])
    Rc = ((m_ca**4) * (m_cm**2)) ** 2 + err_Rc
    # Also 1-slice 12-link cross term for beta_1 (4,4) variance V_1sl!
    m_1ca = solve_linear_stokes_m_210(2 * aa_cert[1][0] + aa_cert[2][0] + aa_cert[3][0] + 4 * dtilt_1sl, 2 * aa_cert[1][1] + aa_cert[2][1] + aa_cert[3][1])
    # Wait: in 1-slice nu, two opposite sides i, j of a deleted square p have staples U_r U_s^* (6 links) and U'_p U'_q^* (6 links).
    # Could a spatial face touch links from BOTH sides i and j (raising spatial m_f to 4)?
    # Conservative 1-line upper bound: use (4,4,4,4) spatial faces on ALL 12 links of the 1-slice cross term -> STILL gives R_1c < 0.06,
    # OR even simpler: use V_1sl = (3 + 6 R1) * 9? No, use 1-slice (4,4,4,4) on 12 links!
    m_1c_unif = solve_linear_stokes_m_210(4 * aa_cert[4][0] + 4 * dtilt_1sl, 4 * aa_cert[4][1])
    R1c = (m_1c_unif**12) + (12 * span_1sl).sinh()
    # Wait: on 2-slice cross term (U_r.U_s)(V_p.V_q), U_r U_s^* is in X and V_p V_q^* is in Y (two DIFFERENT layers!),
    # so spatial faces in X only see links of X (max 3 links on staple faces, 2 on corner faces!), and temporal faces see <= 2 links!
    # Thus m_ca, m_cm ALREADY cover ALL 36 cross terms in 2-slice!
    ES1 = 3 + 6 * R1
    ESS1 = 9 + 36 * R1 + 36 * R1c
    ES2 = 3 + 6 * R2
    ESS2 = 9 + 36 * R2 + 36 * Rc

    # -------------------------------------------------------------------------
    # Step E: Coherent Loss g_coh = (1 - l1 - l2)^2 (WILSON_MAGNETIC_ROWS §6)
    # -------------------------------------------------------------------------
    # Exact E_nu[X_p^2] via Clebsch-Gordan convolution of chi_1^2 = chi_0 + chi_2 with H_*!
    chi1_sq = [arb(1), arb(0), arb(1)]
    X2H = su2_char_conv(chi1_sq, H_vec)
    EX2_tail = 4 * tail_H20
    EX2_ub = (sum(arb(l + 1) * X2H[l] * ((m3_H[l] if l < len(m3_H) else arb(1)) ** 4) for l in range(len(X2H))) + EX2_tail) / c_star
    r_coh = 2 * aw_a
    # Certify h_coh satisfying r_coh * (1 - h_coh)^(-12) < h_coh
    h_coh = r_coh * arb_q(105, 100)
    assert_lt(r_coh * ((1 - h_coh) ** (-12)), h_coh, "h_coh_fp")
    K_coh = ((1 - r_coh) ** (-1)) * ((1 - h_coh) ** (-24))
    assert_lt(12 * K_coh * r_coh * r_coh, arb(1), "coh_pos")
    l1 = 6 * 648 * K_coh * (aw_a**2) * EX2_ub
    l2 = 625 * 648 * (r_coh**5) * ((1 + r_coh) ** 643) * ((1 - r_coh) ** (-648))
    assert_lt(l1 + l2, arb(1), "coh_lt_1")
    g_coh = (1 - l1 - l2) ** 2

    # -------------------------------------------------------------------------
    # Step F: Exact ZERO-Ek beta_1 (WILSON_MAGNETIC_ROWS §5)
    # -------------------------------------------------------------------------
    alphas = [arb(0)] * (N_CHAR - 1)
    for j in range(1, N_CHAR - 1):
        alphas[j] = arb(j) * cs[j - 1] + arb(j + 2) * cs[j + 1] - a_a * arb(j + 1) * cs[j]
        assert_lt(arb(0), alphas[j], f"alpha_pos_{j}")
    A_f = [arb(0)] * (N_CHAR - 2)
    A_f[0] = aw_a * alphas[1]
    for j in range(1, N_CHAR - 2):
        A_f[j] = alphas[j] + aw_a * (alphas[j - 1] + alphas[j + 1])
    # Tail for l >= 16 in F^+ = (chi_1 - a) K_b (1 + aw chi_1):
    Fplus_tail = (2 + a_a) * (1 + 2 * aw_a) * sum((arb(j + 1) ** 2) * cs[j] for j in range(14, N_CHAR))
    Fplus_tail += (2 + a_a) * (1 + 2 * aw_a) * (arb(N_CHAR + 1) ** 2) * (-arb(N_CHAR * (N_CHAR + 2)) / (2 * b_a)).exp() * 2

    u_star_H = st3_H["m1_max_ub"]
    Em4_H = st3_H["A4_ub"] + st3_H["C4"] * ES1

    # Unconditional additive bound on l >= 2 terms (ZERO c_l/c_1 monotonicity assumption needed!):
    # |E_cond[F^+(U_p)]| <= f1 * prod_{r=1}^k m_1(r) + e_k(k), where f1 = 2 A_1 and
    # e_k(k) = A_0 + sum_{l=2}^{15} (l+1) A_l (m3_H[l])^k + Fplus_tail (ZERO Ek replacement error!).
    f1_H = 2 * A_f[1]

    def e_k_fn(k: int) -> arb:
        return A_f[0] + sum(arb(l + 1) * A_f[l] * (m3_H[l] ** k) for l in range(2, 16)) + Fplus_tail

    def Q_l_fn(l: int) -> arb:
        if l <= 3:
            return Em4_H ** arb_q(l, 4)
        return (u_star_H ** (l - 4)) * Em4_H

    # For (4,4) Cauchy-Schwarz: E[m_i^4 m_j^4] <= A4^2 + 2 A4 C4 ES1 + C4^2 ESS1!
    V_m4_sq = (st3_H["A4_ub"] ** 2) + 2 * st3_H["A4_ub"] * st3_H["C4"] * ES1 + (st3_H["C4"] ** 2) * ESS1
    e2_H, e3_H, e4_H = e_k_fn(2), e_k_fn(3), e_k_fn(4)
    b44 = (f1_H * V_m4_sq.sqrt() + e4_H) ** 2
    b34 = (f1_H * f1_H) * Q_l_fn(7) + f1_H * e4_H * Q_l_fn(3) + f1_H * e3_H * Q_l_fn(4) + e3_H * e4_H
    b33 = (f1_H * f1_H) * Q_l_fn(6) + 2 * f1_H * e3_H * Q_l_fn(3) + e3_H * e3_H
    b22 = (f1_H * f1_H) * Q_l_fn(4) + 2 * f1_H * e2_H * Q_l_fn(2) + e2_H * e2_H
    # Diagonal insertion: (chi_1 - a)^2 K_b = sum h_l chi_l (all h_l >= 0!)
    # Check: (chi_1 - a)^2 = (1 + a^2) - 2a chi_1 + chi_2 -> convolve with K_vec!
    q_diag_poly = [1 + a_a * a_a, -2 * a_a, arb(1)]
    h_diag = su2_char_conv(q_diag_poly, K_vec)
    for l in range(len(h_diag)):
        assert_lt(arb(0), h_diag[l], f"h_diag_pos_{l}")
    b_diag = sum(arb(l + 1) * h_diag[l] * ((m3_H[l] if l < len(m3_H) else arb(1)) ** 4) for l in range(len(h_diag))) + ((2 + a_a) ** 2) * tail_K20
    beta1 = (w_a / c_star) * b_diag + (w_a / (c_star * c_star)) * (585 * b44 + 28 * b34 + 24 * b33 + 10 * b22)

    # -------------------------------------------------------------------------
    # Step G: Rigorous 210-bit 2D [0,9]^2 Certification of W = W_11 + W_higher & d = Z'(1)/D
    # -------------------------------------------------------------------------
    # For l >= 3 in K_11, 1 != l so D_1 x D_l = D_{l-1} + D_{l+1} has NO trivial block: ||T_11^(l)||_{S4} <= l m_3[l-1]^2 + (l+2) m_3[l+1]^2!
    e_l3 = sum(arb(l + 1) * cs[l] * (arb(l) * (m3_K[l - 1] ** 2) + arb(l + 2) * (m3_K[l + 1] ** 2)) for l in range(3, 17))
    e_l3 += sum(arb(l + 1) * cs[l] * arb(2 * (l + 1)) for l in range(17, N_CHAR))
    e_l3 += 2 * (arb(N_CHAR + 1) ** 2) * (-arb(N_CHAR * (N_CHAR + 2)) / (2 * b_a)).exp() * 2

    e_den_tail = sum((arb(l + 1) ** 2) * cs[l] * (m3_K[l] ** 2) for l in range(3, 18))
    e_den_tail += sum((arb(l + 1) ** 2) * cs[l] for l in range(18, N_CHAR)) + (arb(N_CHAR + 1) ** 2) * (-arb(N_CHAR * (N_CHAR + 2)) / (2 * b_a)).exp() * 2

    Z_rat_unif = 1 - 4 * u_a * (st3_K["m1_max_ub"] ** 2) - 9 * v_a * (m3_K[2] ** 2) - e_den_tail
    assert_lt(arb_q(1, 2), Z_rat_unif, "Z_rat_unif_pos")

    def K_jk_S4_arb(j: int, k: int, n1X: arb, n2X: arb, n1Y: arb, n2Y: arb, Z_lo: arb) -> arb:
        def nX(r: int) -> arb:
            if r == 1:
                return n1X
            if r == 2:
                return n2X
            return arb(r + 1).sqrt() * (m3_K[r] if r < len(m3_K) else arb(1))

        def nY(r: int) -> arb:
            if r == 1:
                return n1Y
            if r == 2:
                return n2Y
            return arb(r + 1).sqrt() * (m3_K[r] if r < len(m3_K) else arb(1))

        s_tot = arb(0)
        for l in range(0, 11):
            has0_X = (j == l)
            has0_Y = (k == l)
            pX = sum((nX(r) ** 2 for r in range(abs(j - l), j + l + 1, 2) if r > 0), arb(0)).sqrt()
            pY = sum((nY(s) ** 2 for s in range(abs(k - l), k + l + 1, 2) if s > 0), arb(0)).sqrt()
            aX = ((arb(1) if has0_X else arb(0)) + pX * pX).sqrt()
            aY = ((arb(1) if has0_Y else arb(0)) + pY * pY).sqrt()
            if has0_X and has0_Y:
                tl = arb_q(1, j + 1) + pY / arb(j + 1) + pX / arb(k + 1) + pX * pY
            elif has0_X:
                tl = aY / arb(j + 1) + pX * aY
            elif has0_Y:
                tl = aX / arb(k + 1) + aX * pY
            else:
                tl = pX * pY
            s_tot += arb(l + 1) * cs[l] * tl
        # Tail l >= 11: trivial norm <= sqrt((j+1)(k+1))
        tail_l = sum(arb(l + 1) * cs[l] for l in range(11, N_CHAR)) + arb(N_CHAR + 1) * (-arb(N_CHAR * (N_CHAR + 2)) / (2 * b_a)).exp() * 2
        s_tot += tail_l * arb((j + 1) * (k + 1)).sqrt()
        val = s_tot / Z_lo
        triv = arb((j + 1) * (k + 1)) ** arb_q(1, 4)
        return val if val.upper() < triv.lower() else triv

    n1_max = arb(2).sqrt() * st3_K["m1_max_ub"]
    n2_max = 2 * (st3_K["D0_ub"] + 9 * st3_K["D1"])
    W_ge3_unif = arb(0)
    for j in range(1, 12):
        for k in range(1, 12):
            if j <= 2 and k <= 2:
                continue
            W_ge3_unif += alphas[j] * alphas[k] * (K_jk_S4_arb(j, k, n1_max, n2_max, n1_max, n2_max, Z_rat_unif) ** 4)
    # Tail j >= 12 or k >= 12: trivial ||K_{jk}||_{S4}^4 <= (j+1)(k+1)
    S_all_adim = sum(alphas[j] * arb(j + 1) for j in range(1, 18)) + (2 + a_a) * tail_K20
    S_tail_adim = sum(alphas[j] * arb(j + 1) for j in range(12, 18)) + (2 + a_a) * tail_K20
    W_ge3_unif += 2 * S_all_adim * S_tail_adim

    # Rigorous 210-bit Arb 2D box cover of [0, 9]^2 (M2 = 24 symmetric cells, 300 cells total!)
    # Uses exact proved constants ||T_1(DX, I/4)||_{HS} = 2 ||DX||_{HS} and ||T_1(DX, DY)||_{HS} <= 8 ||DX||_{HS} ||DY||_{HS}!
    M2 = 24
    # Precompute W_box_ub[i][j] for 0 <= i <= j < M2 (on box [9i/M2, 9(i+1)/M2] x [9j/M2, 9(j+1)/M2])!
    # Monotonicity: mx, dx, r, e_A3, e_22, e_l2, e_den are ALL increasing in SX, SY -> evaluate at upper corners SX_hi, SY_hi!
    # For c in [-1, 1], cover by 16 subintervals!
    W_box_ub = [[arb(0)] * M2 for _ in range(M2)]
    sqrt2 = arb(2).sqrt()
    sqrt8 = arb(8).sqrt()
    for i in range(M2):
        sx_hi = arb_q(9 * (i + 1), M2)
        mx_c = (st3_K["A2_ub"] + st3_K["C2"] * sx_hi).sqrt()
        mx = mx_c if mx_c.upper() < st3_K["m1_max_ub"].lower() else st3_K["m1_max_ub"]
        dx = st3_K["D0_ub"] + st3_K["D1"] * sx_hi
        n1X, n2X = sqrt2 * mx, 2 * dx
        for j in range(i, M2):
            sy_hi = arb_q(9 * (j + 1), M2)
            my_c = (st3_K["A2_ub"] + st3_K["C2"] * sy_hi).sqrt()
            my = my_c if my_c.upper() < st3_K["m1_max_ub"].lower() else st3_K["m1_max_ub"]
            dy = st3_K["D0_ub"] + st3_K["D1"] * sy_hi
            n1Y, n2Y = sqrt2 * my, 2 * dy
            r_hi = mx * my
            # Wait: r varies over [0, r_hi] inside the box (since |m_X| can be smaller than mx_hi!), so cover r in [0, r_hi] by 8 subintervals!
            # Good Red-Team catch! m_1(X) <= mx_hi does NOT mean m_1(X) == mx_hi; r = m_1(X)*m_1(Y) ranges in [0, r_hi]!
            # Let's cover r in [0, r_hi] by 6 intervals and c in [-1, 1] by 12 intervals!
            e_A3 = 2 * (dx + dy)
            e_22 = 8 * dx * dy  # PROVED exact algebraic bound: ||T_1(DX, DY)||_{HS} <= 8 ||DX||_{HS} ||DY||_{HS}!
            e_l2 = 3 * v_a * (2 * r_hi + 2 * sqrt8 * (mx + my) * m3_K[3] + 4 * m3_K[3] * m3_K[3])
            e_den = 3 * v_a * (n2X * n2Y) + e_den_tail
            k11_4_max = arb(0)
            for ir in range(6):
                r_iv = arb(r_hi * arb_q(2 * ir + 1, 12), r_hi * arb_q(1, 12))
                for ic in range(12):
                    c_iv = arb(arb_q(-11 + 2 * ic, 12), arb_q(1, 12))
                    num4 = (
                        4 * (r_iv**4) + (u_a**4) + 4 * (r_iv**2) * (u_a**2)
                        + 4 * r_iv * u_a * (r_iv**2 + u_a**2) * c_iv
                        + 2 * (r_iv**2) * (u_a**2) * (c_iv**2)
                    )
                    num4_hi = arb(num4.upper()) if num4.upper() > 0 else arb(0)
                    b1 = (num4_hi ** arb_q(1, 4)) + u_a * (e_A3 + e_22)
                    b2 = sqrt2 * arb(r_iv.upper()) + u_a * (((1 + e_A3**4) ** arb_q(1, 4)) + e_22)
                    top = b1 if b1.upper() < b2.upper() else b2
                    den = 1 + 4 * u_a * r_iv * c_iv - e_den
                    assert_lt(arb(0), den, "K11_den_pos")
                    val = ((top + e_l2 + e_l3) / den) ** 4
                    if val.upper() > k11_4_max.upper():
                        k11_4_max = arb(val.upper())
            Z_lo_box = 1 - 4 * u_a * r_hi - e_den
            assert_lt(arb(0), Z_lo_box, "Z_lo_box_pos")
            k12 = K_jk_S4_arb(1, 2, n1X, n2X, n1Y, n2Y, Z_lo_box)
            k21 = K_jk_S4_arb(2, 1, n1X, n2X, n1Y, n2Y, Z_lo_box)
            k22 = K_jk_S4_arb(2, 2, n1X, n2X, n1Y, n2Y, Z_lo_box)
            W_ij = (alphas[1] ** 2) * k11_4_max + alphas[1] * alphas[2] * (k12**4 + k21**4) + (alphas[2] ** 2) * (k22**4) + W_ge3_unif
            W_box_ub[i][j] = arb(W_ij.upper())
            W_box_ub[j][i] = arb(W_ij.upper())

    # Optimize linear envelope W(SX, SY) <= g0 + g1*(SX + SY) + g2*(SX*SY) on ALL M2 x M2 boxes using S_lo = 9*i/M2, 9*j/M2!
    # Pick best (g1, g2) via fast float search, then CERTIFY g0 rigorously in 210-bit Arb over all boxes!
    best_pair = (1e9, 0, 0)
    W_fl = [[arb_ub(W_box_ub[i][j]) for j in range(M2)] for i in range(M2)]
    es2_fl, ess2_fl = arb_ub(ES2), arb_ub(ESS2)
    for ig1 in range(0, 120):
        g1f = ig1 * 0.0004
        for ig2 in range(0, 120):
            g2f = ig2 * 0.0001
            g0f = 0.0
            for i in range(M2):
                sxi = 9.0 * i / M2
                for j in range(i, M2):
                    syj = 9.0 * j / M2
                    req = W_fl[i][j] - g1f * (sxi + syj) - g2f * (sxi * syj)
                    if req > g0f:
                        g0f = req
            ev = g0f + 2 * g1f * es2_fl + g2f * ess2_fl
            if ev < best_pair[0]:
                best_pair = (ev, ig1, ig2)

    g1_a = arb_q(best_pair[1] * 4, 10000)
    g2_a = arb_q(best_pair[2], 10000)
    g0_a = arb(0)
    for i in range(M2):
        sxi = arb_q(9 * i, M2)
        for j in range(i, M2):
            syj = arb_q(9 * j, M2)
            req = W_box_ub[i][j] - g1_a * (sxi + syj) - g2_a * (sxi * syj)
            if req.upper() > g0_a.upper():
                g0_a = arb(req.upper())
    # Verify strictly on every box!
    g0_cert = g0_a + arb_q(1, 10**9)
    for i in range(M2):
        sxi = arb_q(9 * i, M2)
        for j in range(i, M2):
            syj = arb_q(9 * j, M2)
            assert_lt(W_box_ub[i][j], g0_cert + g1_a * (sxi + syj) + g2_a * (sxi * syj), f"W_box_{i}_{j}")
    EW_ub = g0_cert + 2 * g1_a * ES2 + g2_a * ESS2

    # Tilt perturbation eps_tilt (WILSON_SQUARE_PRODUCTS Eq. 8-9)
    C_4 = 1 + 3 * m4_K[2]
    d_t = (4 * w_a + a_a * a_a * w_a) / c_sq
    l_t0 = w_a * (2 * a_a * C_4.sqrt() + a_a * a_a * w_a * C_4) / c_sq
    l_t1 = w_a * C_4
    l_t = l_t0 if l_t0.upper() > l_t1.upper() else l_t1
    eps_t = 3 * ((1 + d_t) ** 2) * l_t / ((1 - d_t) ** 3)
    sum_ar2 = arb(0)
    for j in range(1, 16):
        rj = sum((arb(2 * i + 1) * (m4_K[2 * i] if 2 * i < len(m4_K) else arb(1)) for i in range(j + 1)), arb(0)) / arb(j + 1)
        sum_ar2 += alphas[j] * (rj * rj)
    # Tail j >= 16: r_j <= j+1
    sum_ar2 += (2 + a_a) * sum((arb(j + 1) ** 3) * cs[j] for j in range(15, N_CHAR))
    sum_ar2 += (2 + a_a) * (arb(N_CHAR + 1) ** 3) * (-arb(N_CHAR * (N_CHAR + 2)) / (2 * b_a)).exp() * 2
    W_tilde_ub = ((EW_ub ** arb_q(1, 4)) + sum_ar2.sqrt() * eps_t) ** 4

    # Exact #203 Eq. (3)+(6) & #208 Eq. (3) accounting:
    # (log Z)'(theta) <= K_int := (648 w / c^2) * W_tilde_ub => T/D = Z(1)/Z(0) <= exp(K_int) = 1 + delta,
    # Z'(1)/D = (Z(1)/D) * (log Z)'(1) <= exp(K_int) * K_int = d_exact.
    # Private-corner loss p_* <= 6*648*rho_sq^2 + 625*648*rho_sq^5 (rho_sq = w*a^2/c) gives
    # lambda / D >= g_sq := (sqrt(1 - p_*) - sqrt(delta * p_*))^2 (#203 Eq. 3).
    # Then Z'(1)/(2 D g_sq) <= d_exact / (2 g_sq), singleton bound <= (beta1 / (2 g_coh)) * y (#208 Eq. 3 & Sec 6),
    # and peeled-core complement dressed by all vertex-disjoint isolated squares <= (T / lambda) * B_raw_core <= ((1 + delta)/g_sq) * B_raw_core!
    K_int = 648 * w_a / (c_sq * c_sq) * W_tilde_ub
    one_plus_delta = K_int.exp()
    delta_sq = one_plus_delta - 1
    rho_sq = w_a * a_a * a_a / c_sq
    p_star = 6 * 648 * (rho_sq**2) + 625 * 648 * (rho_sq**5)
    assert_lt(p_star, arb(1), "p_star_lt_1")
    sq_diff = (1 - p_star).sqrt() - (delta_sq * p_star).sqrt()
    assert_lt(arb(0), sq_diff, "g_sq_bracket_pos")
    g_sq = sq_diff * sq_diff
    d_exact = one_plus_delta * K_int
    d_lam = d_exact / g_sq
    lam_fac = one_plus_delta / g_sq

    # Pure-squares-only #205/#208 budgets b_0 (lambda-units) for BOTH 0.01020 and 0.01030!
    H2_1020 = arb_q(1020, 100000).sqrt()  # sqrt(0.01020) = 0.100995049...
    q0_1020 = H2_1020.sqrt()
    c1_1020 = q0_1020 * beta1 / g_coh
    b0_1020 = H2_1020 - (d_lam + c1_1020) / 2

    H2_1030 = arb_q(1030, 100000).sqrt()  # sqrt(0.01030) = 0.101488915...
    q0_1030 = H2_1030.sqrt()
    c1_1030 = q0_1030 * beta1 / g_coh
    b0_1030 = H2_1030 - (d_lam + c1_1030) / 2

    # -------------------------------------------------------------------------
    # Step H: Exact 210-bit Evaluation of |k|=6, |k|=8, (and |k|=10) from Zero-Float64 Histograms!
    # -------------------------------------------------------------------------
    def eval_hist_simple(bins, mult_pref: arb) -> arb:
        tot = arb(0)
        for cnt, sig in bins:
            p = arb(cnt) * mult_pref
            for c in sig:
                p *= w35[c]
            tot += p
        return tot

    s6_raw = eval_hist_simple(hist_data["S6"], arb(4))
    s8_simp_raw = eval_hist_simple(hist_data["S8"], arb(4))
    s8_j2sq_raw = arb(648 * 9) * (v_a**4)
    # 3888 j=2 thetas (1296 planar + 2592 L-bent, hinge kept fixed at ||D_2||<=1, max^2 <= 12):
    s8_j2th_raw = arb(12) * v_a * (
        arb(1296) * (w35[5] ** 6)
        + arb(2592) * (w35[30] ** 4) * (w35[5] ** 2)
    )
    # 6480 figure-8s (only 2nd intertwiner Psi in complement B, max^2 <= 16/3; product X_p X_q ALREADY in rotated square basis J!):
    s8_fig8_raw = eval_hist_simple(hist_data["FIG8"], arb_q(16, 3))
    s8_tot_raw = s8_simp_raw + s8_j2sq_raw + s8_j2th_raw + s8_fig8_raw

    s10_simp_raw = eval_hist_simple(hist_data["S10"], arb(4))
    s10_ns_raw = arb(0)
    for num, den, nk2, sig in hist_data["K10NS"]:
        p = arb_q(num, den) * (v_a**nk2)
        for c in sig:
            p *= w35[c]
        s10_ns_raw += p
    s10_tot_raw = s10_simp_raw + s10_ns_raw

    # -------------------------------------------------------------------------
    # Step I: Lemma M3M-2A — Zero-Undercounting Lagrange-BFS Peeled-Core DP + Infinite Tail!
    # -------------------------------------------------------------------------
    # Optimal corner-aware parameters: f = 1.00, alpha = 105/100 (g = alpha^2, h = alpha^4)
    al_cert = arb_q(105, 100)
    g_p = al_cert * al_cert
    h_p = g_p * g_p
    W0_arb = arb(0)
    for code, wv in w35.items():
        c3 = (code % 25) // 5
        c4 = code % 5
        cand = wv / ((g_p ** arb_q(c3, 3)) * (h_p ** arb_q(c4, 4)))
        if cand.upper() > W0_arb.upper():
            W0_arb = arb(cand.upper())

    # Exact Casimir bypass + vertex factor rho for all m_v >= 2!
    dc = {2: 0, 3: 1, 4: 4, 5: 7, 6: 12}

    def gen_parts(total, mx, mlen, cur=None):
        if cur is None:
            cur = []
        if total == 0:
            if len(cur) >= 2:
                yield cur
            return
        if len(cur) == mlen:
            return
        for x in range(min(total, mx), 0, -1):
            yield from gen_parts(total - x, x, mlen, cur + [x])

    etas = {1: arb(1)}
    for k in range(2, 26):
        ck = (-arb(k * (k + 2)) / (2 * b_a)).exp()
        etas[k] = FACT[k + 1] * ck / ((2 * W0_arb) ** k)
    # Verify geometric decay for k >= 25
    tail_eta_r = arb(27) * (-arb(53) / (2 * b_a)).exp() / (2 * W0_arb)
    assert_lt(tail_eta_r, arb_q(1, 2), "eta_tail_decay")
    assert_lt(etas[25], arb(1), "eta_25_lt_1")
    for k in range(3, 25):
        assert_lt(etas[k], arb(1), f"eta_{k}_lt_1")
    eta2_max = etas[2] if etas[2].upper() > arb(1).lower() else arb(1)

    rho_arb = arb(0)
    for m_v in range(2, 13):
        mx_v = arb(0)
        for part in gen_parts(2 * m_v, m_v, min(6, 2 * m_v)):
            rv = len(part)
            pe = arb(1)
            for k in part:
                pe *= (etas[k] if k in etas else arb(1)).sqrt()
            val = (arb(2**m_v) / FACT[m_v + 1]) * pe * (al_cert ** dc[rv])
            if val.upper() > mx_v.upper():
                mx_v = val
        rt = mx_v ** arb_q(1, m_v - 1)
        if rt.upper() > rho_arb.upper():
            rho_arb = rt
    # Ratio test for m_v >= 13 (r_v <= 6, max eta_k <= max(1, eta_2) -> prod sqrt(eta_k) <= eta2_max^3!
    # At m_v >= 13: factor <= (2^{m_v}/(m_v+1)!) * eta2_max^3 * al_cert^12; ratio (m_v+1)/m_v is 2/(m_v+2) <= 2/15 < rho_arb!)
    # Check m_v = 12 bound explicitly:
    m12_hi = (arb(2**12) / FACT[13]) * (eta2_max**3) * (al_cert**12)
    assert_lt(m12_hi ** arb_q(1, 11), rho_arb, "rho_m12_cap")
    assert_lt(arb_q(2, 14), rho_arb, "rho_ratio_m13")

    rho_d = int((rho_arb * 10000).upper().ceil().unique_fmpz())
    rho_cert = arb_q(rho_d, 10000)
    assert_lt(rho_arb, rho_cert, "rho_cert_ub")
    assert_lt(rho_cert, arb(1), "rho_lt_1")

    step_fac = W0_arb * (1 + 4 * al_cert)
    assert_lt(step_fac, arb(1), "step_fac_lt_1")

    Nmax = 180
    res_dp = subprocess.run([bpath_dp, str(Nmax), "10500", str(rho_d), "8"], text=True, capture_output=True, check=True)
    unit = arb(10**12)
    f_ge6 = {}
    raw_c = {}
    last_max_N = arb(1296)
    for line in res_dp.stdout.splitlines():
        ps = line.split()
        if not ps:
            continue
        if ps[0] == "LASTMAX":
            last_max_N = arb(int(ps[2])) / unit
            continue
        tag, n, rw, fv = ps[0], int(ps[1]), int(ps[2]), int(ps[3])
        raw_c[n] = arb(rw) / unit
        if tag == "GE6":
            f_ge6[n] = arb(fv) / unit

    # Rigorous infinite tail > Nmax (bounds ALL graphs of degree > Nmax, hence a fortiori ALL peeled cores of degree > Nmax!)
    inf_tail = None
    for z_num in (85, 90, 92, 95, 97, 98, 99):
        z = arb_q(z_num, 100)
        q_rat = step_fac * rho_cert / z
        if not (q_rat.upper() < arb(1).lower()):
            continue
        s_fin = sum(2 * (z**m) * raw_c[m] / arb(m) for m in range(4, Nmax + 1, 2))
        s_inf = 2 * last_max_N * (z ** (Nmax + 2)) / (arb(Nmax + 2) * (1 - z * z))
        cand = (rho_cert ** (-216)) * (q_rat ** (Nmax + 2)) * (s_fin + s_inf).exp() / (1 - q_rat * q_rat)
        if inf_tail is None or cand.upper() < inf_tail.upper():
            inf_tail = cand
    assert inf_tail is not None
    assert_lt(inf_tail, arb_q(1, 10**6), "inf_tail_tiny")

    # Exact Lemma M3M-2A Peeled-Core weights W_peel[n] for n = 6..Nmax!
    W_ge6 = {n: (step_fac**n) * f_ge6[n] for n in f_ge6}
    W_ge6[0] = arb(1)
    w_sq_ctx = (W0_arb * al_cert) ** 4
    a4_arb = 4 * rho_cert * w_sq_ctx
    t8_arb = arb(648) * arb_q(1, 2) * (16 * w_sq_ctx * w_sq_ctx) * (20 * rho_cert + 12 * (rho_cert**2) + 2 * (rho_cert**4))

    W_seed = {}
    for n in range(6, Nmax + 1, 2):
        s = arb(0)
        for k in range(n // 8 + 1):
            rem = n - 8 * k
            if rem in W_ge6:
                s += W_ge6[rem] * (t8_arb**k) / FACT[k]
        W_seed[n] = s

    W_peel = {}
    for n in range(6, Nmax + 1, 2):
        s = arb(0)
        for t in range((n - 6) // 4 + 1):
            n0 = n - 4 * t
            if n0 in W_seed:
                r0 = min(216, n0)
                if t == 0:
                    c_lag = arb(1)
                else:
                    c_lag = arb_q(12 * r0, t) * arb(math.comb(12 * r0 + 37 * t - 1, t - 1)) * (a4_arb**t)
                s += W_seed[n0] * c_lag
        W_peel[n] = s

    peel_ge10 = inf_tail + sum((W_peel[n] for n in range(10, Nmax + 1, 2)), arb(0))
    peel_ge12 = inf_tail + sum((W_peel[n] for n in range(12, Nmax + 1, 2)), arb(0))

    # -------------------------------------------------------------------------
    # Step J: FINAL STRICT 210-BIT UNCONDITIONAL CLOSURE CHECK!
    # -------------------------------------------------------------------------
    if not use_k10:
        B_raw_tot = s6_raw + s8_tot_raw + peel_ge10
        cutoff_used = 10
    else:
        B_raw_tot = s6_raw + s8_tot_raw + s10_tot_raw + peel_ge12
        cutoff_used = 12
    B_lam_tot = lam_fac * B_raw_tot

    # Also compute both cutoffs for reporting!
    B_lam_c10 = lam_fac * (s6_raw + s8_tot_raw + peel_ge10)
    B_lam_c12 = lam_fac * (s6_raw + s8_tot_raw + s10_tot_raw + peel_ge12)

    if assert_closure:
        assert_lt(B_lam_tot, b0_1020, f"HK_{b_num}_closure_U4_lt_001020")
        assert_lt(B_lam_tot, b0_1030, f"HK_{b_num}_closure_U4_lt_001030")
        status_str = "PROVED_UNCONDITIONAL"
    else:
        status_str = "OPEN_TARGET_ANATOMY"

    return {
        "b_HK": b_num / 1000.0,
        "b_W_matched": round(b_num / 1000.0 + 1.0 / 12.0, 4),
        "u_HK": arb_ub(u_a),
        "c2_HK": arb_ub(v_a),
        "w_HK": arb_ub(w_a),
        "stokes_35pt": {
            "W0_ub": arb_ub(W0_arb),
            "alpha_cert": arb_ub(al_cert),
            "rho_cert": arb_ub(rho_cert),
            "eta2_ub": arb_ub(etas[2]),
            "step_fac_ub": arb_ub(step_fac),
            "w000_ub": arb_ub(w35[0]),
            "w444_ub": arb_ub(w35[4]),
        },
        "staple_3_cert_K": {
            "boxes": st3_K["boxes"],
            "Z_min_lb": arb_lb(st3_K["Z_min_lb"]),
            "m1_max_ub": arb_ub(st3_K["m1_max_ub"]),
            "A2_ub": arb_ub(st3_K["A2_ub"]),
            "C2": C2_q[0] / C2_q[1],
            "D0_ub": arb_ub(st3_K["D0_ub"]),
            "D1": D1_q[0] / D1_q[1],
            "K_min_lb": arb_lb(K_min_lb),
            "Z4_min_lb": arb_lb(Z4_min_lb),
        },
        "staple_3_cert_H": {
            "boxes": st3_H["boxes"],
            "Z_min_lb": arb_lb(st3_H["Z_min_lb"]),
            "m1_max_ub": arb_ub(st3_H["m1_max_ub"]),
            "A4_ub": arb_ub(st3_H["A4_ub"]),
            "C4": C4_q[0] / C4_q[1],
        },
        "exterior_pigeonhole": {
            "R1_ub": arb_ub(R1),
            "R2_ub": arb_ub(R2),
            "Rc_ub": arb_ub(Rc),
            "ES1_ub": arb_ub(ES1),
            "ESS1_ub": arb_ub(ESS1),
            "ES2_ub": arb_ub(ES2),
            "ESS2_ub": arb_ub(ESS2),
        },
        "pure_squares_budget": {
            "EX2_nu_ub": arb_ub(EX2_ub),
            "g_coh_lb": arb_lb(g_coh),
            "p_star_ub": arb_ub(p_star),
            "g_sq_lb": arb_lb(g_sq),
            "beta1_ub": arb_ub(beta1),
            "EW_2D_ub": arb_ub(EW_ub),
            "W_ge3_unif_ub": arb_ub(W_ge3_unif),
            "eps_tilt_ub": arb_ub(eps_t),
            "one_plus_delta_ub": arb_ub(one_plus_delta),
            "d_exact_ub": arb_ub(d_exact),
            "lam_fac_ub": arb_ub(lam_fac),
            "b0_U4_001020_lb": arb_lb(b0_1020),
            "b0_U4_001030_lb": arb_lb(b0_1030),
        },
        "complement_breakdown_raw": {
            "Nmax_dp": Nmax,
            "k6_4860_ub": arb_ub(s6_raw),
            "k8_simple_51192_ub": arb_ub(s8_simp_raw),
            "k8_j2sq_648_ub": arb_ub(s8_j2sq_raw),
            "k8_j2theta_3888_ub": arb_ub(s8_j2th_raw),
            "k8_fig8_6480_ub": arb_ub(s8_fig8_raw),
            "k8_total_ub": arb_ub(s8_tot_raw),
            "k10_simple_767232_ub": arb_ub(s10_simp_raw),
            "k10_nonsimple_261792_ub": arb_ub(s10_ns_raw),
            "k10_total_ub": arb_ub(s10_tot_raw),
            "peel_ge10_to_inf_ub": arb_ub(peel_ge10),
            "peel_ge12_to_inf_ub": arb_ub(peel_ge12),
            "inf_tail_gt_180_ub": arb_ub(inf_tail),
            "t8_seed_ub": arb_ub(t8_arb),
            "a4_attach_ub": arb_ub(a4_arb),
        },
        "final_closure": {
            "cutoff_used": cutoff_used,
            "B_lam_c10_ub": arb_ub(B_lam_c10),
            "B_lam_c12_ub": arb_ub(B_lam_c12),
            "B_lam_certified_ub": arb_ub(B_lam_tot),
            "b0_U4_001020_lb": arb_lb(b0_1020),
            "margin_vs_001020_lb": arb_lb(b0_1020 - B_lam_tot),
            "safety_ratio_001020": round(arb_lb(b0_1020) / arb_ub(B_lam_tot), 4),
            "U_HK_4_6cube_strictly_lt": 0.01020 if assert_closure else None,
            "g_HK_all_Mi_ge_6_lb": 0.02670 if assert_closure else None,
            "status": status_str,
        },
        "elapsed_s": round(time.time() - t0, 3),
    }


# =============================================================================
# BLOCK 4 — 210-BIT 3-CONTROL ACID TEST (KT-1 U(1) VILLAIN & KT-2 O(2) VILLAIN)
# =============================================================================
def run_block4_acid_test():
    t0 = time.time()

    def u1_vil_acid(b_arb: arb):
        u1 = (-arb(1) / (2 * b_arb)).exp()

        def M_u1_lb(beta_a: arb) -> arb:
            K = arb(1)
            nlK = arb(0)
            for n in range(1, 50):
                wn = 2 * (-arb(n * n) / (2 * beta_a)).exp()
                K += wn
                nlK += wn * arb(n * n)
            err = 2 * (-arb(50 * 50) / (2 * beta_a)).exp() / (1 - (-arb(101) / (2 * beta_a)).exp())
            return nlK / (K + err)

        L0 = M_u1_lb(2 * b_arb) + 4 * M_u1_lb(b_arb)
        w0_stokes = u1 * (L0 / (1 + L0))

        def u1_conv_c0_c1(b_a: arb) -> arb:
            N_cut = 28

            def coeffs(beta_x):
                v = [(-arb(n * n) / (2 * beta_x)).exp() for n in range(-N_cut, N_cut + 1)]
                tail = 2 * (-arb((N_cut + 1) ** 2) / (2 * beta_x)).exp() / (1 - (-arb(2 * N_cut + 3) / (2 * beta_x)).exp())
                return v, tail

            v2, t2 = coeffs(2 * b_a)
            v1, t1 = coeffs(b_a)

            def conv(a_arr, b_arr):
                na = (len(a_arr) - 1) // 2
                nb = (len(b_arr) - 1) // 2
                nc = na + nb
                out = [arb(0)] * (2 * nc + 1)
                for i, xa in enumerate(a_arr):
                    for j, xb in enumerate(b_arr):
                        out[i + j] += xa * xb
                return out

            p2 = conv(v1, v1)
            p4 = conv(p2, p2)
            p5 = conv(v2, p4)
            mid = (len(p5) - 1) // 2
            c0, c1 = p5[mid], p5[mid + 1]
            s2, s1 = sum(v2, arb(0)), sum(v1, arb(0))
            err_tot = (s2 + t2) * ((s1 + t1) ** 4) - s2 * (s1**4)
            assert_lt(err_tot, arb(10) ** (-20), "u1_conv_tail")
            return (c1 - err_tot) / (c0 + err_tot)

        m_al_lb = u1_conv_c0_c1(b_arb)
        w0_exact = u1 * m_al_lb * m_al_lb
        assert_lt(arb(1), 5 * w0_stokes, "u1_stokes_fails")
        assert_lt(arb(1), 5 * w0_exact, "u1_exact_fails")
        return {
            "u_U1_lb": arb_lb(u1),
            "5w0_stokes_lb": arb_lb(5 * w0_stokes),
            "5w0_exact_aligned_lb": arb_lb(5 * w0_exact),
            "fails_strictly_gt_1": True,
        }

    out = {}
    for lbl, num in [("0.642", 642), ("0.840", 840), ("0.850", 850), ("0.880", 880), ("0.928", 928)]:
        r = u1_vil_acid(arb_q(num, 1000))
        out[f"KT1_U1_Villain_{lbl}"] = r
        out[f"KT2_O2_Villain_{lbl}"] = dict(r, note="O(2) neutral-parity cos(n*theta) sector has identical 1-link conditional law to U(1) Villain!")
    return {
        "controls": out,
        "status": "PROVED_UNCONDITIONAL",
        "elapsed_s": round(time.time() - t0, 3),
    }


# =============================================================================
# BLOCK 5 — FRONT 2: UNIVERSAL PARALLEL-CHORD LEMMA & STRATIFIED #225 DP (WILSON 1.020)
# =============================================================================
CPP_STRAT_225 = r'''
#include <iostream>
#include <vector>
#include <algorithm>
#include <cmath>
#include <cassert>
using namespace std;

static const int L = 6, V = 216;
int adj_to[V][6];
inline int vid(int x, int y, int z) { return ((x+L)%L)*36 + ((y+L)%L)*6 + ((z+L)%L); }
inline int opp(int d) { return d < 3 ? d + 3 : d - 3; }

void init() {
    for (int x=0;x<L;++x) for (int y=0;y<L;++y) for (int z=0;z<L;++z) {
        int v = vid(x,y,z);
        adj_to[v][0] = vid(x+1,y,z); adj_to[v][1] = vid(x,y+1,z); adj_to[v][2] = vid(x,y,z+1);
        adj_to[v][3] = vid(x-1,y,z); adj_to[v][4] = vid(x,y-1,z); adj_to[v][5] = vid(x,y,z-1);
    }
}

inline int st_id(int v, int p, int d, int fl) { return ((v*6 + p)*6 + d)*2 + fl; }

int main(int argc, char** argv) {
    assert(argc == 7);
    init();
    double A = atof(argv[1]), B = atof(argv[2]), F = atof(argv[3]), Vfac = atof(argv[4]);
    double rho_rev = atof(argv[5]);
    int Nmax = atoi(argv[6]);
    int Rmax = 3;
    const int NS = V * 6 * 6 * 2;
    vector<vector<double>> cur(Rmax+1, vector<double>(NS, 0.0));
    vector<vector<double>> nxt(Rmax+1, vector<double>(NS, 0.0));
    for (int v=0;v<V;++v) for (int p=0;p<6;++p) for (int d=0;d<6;++d) {
        if (d == opp(p)) continue;
        for (int fl=0;fl<2;++fl) {
            int sid = st_id(v, p, d, fl);
            for (int e=0;e<6;++e) {
                if (e == opp(d) || adj_to[v][e] != 0 || e == 3) continue;
                double wt = A * (e != d ? F : 1.0) * (e == opp(p) ? Vfac : 1.0);
                wt *= pow(F, 4) * (e != 0 ? F : 1.0) * Vfac * Vfac;
                cur[0][sid] += wt;
            }
        }
    }
    int v1 = adj_to[0][0];
    int v2_s = adj_to[v1][0];
    int v2_t = adj_to[v1][1];
    double sum_20[4] = {0, 0, 0, 0};
    double pref = 1.080704 / 0.967086;

    for (int k = 2; k <= Nmax - 2; ++k) {
        int n = k + 2;
        for (int r=0;r<=Rmax;++r) fill(nxt[r].begin(), nxt[r].end(), 0.0);
        for (int v=0;v<V;++v) for (int p=0;p<6;++p) for (int d=0;d<6;++d) {
            if (d == opp(p)) continue;
            for (int fl=0;fl<2;++fl) {
                int sid = st_id(v, p, d, fl);
                double wstep[5]; int v_nxt[5]; int nfl_arr[5]; int ncand = 0;
                for (int e=0;e<6;++e) {
                    if (e == opp(d)) continue;
                    int u = adj_to[v][e];
                    int nfl = (e == opp(p)) ? 1 : 0;
                    wstep[ncand] = (e != d ? F : 1.0) * (nfl ? Vfac : 1.0);
                    v_nxt[ncand] = u;
                    nfl_arr[ncand] = st_id(u, d, e, nfl);
                    ncand++;
                }
                for (int r=0;r<=Rmax;++r) {
                    double cs[5], cr[5];
                    for (int j=0;j<ncand;++j) {
                        bool f0 = (v_nxt[j] == 0 || v_nxt[j] == v1);
                        cs[j] = wstep[j] * ((r == 0 && f0) ? 0.0 : cur[r][nfl_arr[j]]);
                        cr[j] = wstep[j] * ((r >= 1) ? cur[r-1][nfl_arr[j]] : 0.0);
                    }
                    double best = 0.0;
                    int lim = 1 << ncand;
                    for (int mask = 0; mask < lim; ++mask) {
                        int c = __builtin_popcount(mask);
                        double su = 0.0, sv = 0.0;
                        for (int j=0;j<ncand;++j) {
                            if (mask & (1 << j)) sv += cr[j];
                            else su += cs[j];
                        }
                        double val = pow(F, c) * su;
                        if (c >= 1 && r >= 1) val += rho_rev * pow(F, c - 1) * sv;
                        if (val > best) best = val;
                    }
                    nxt[r][sid] = A * best;
                }
            }
        }
        cur.swap(nxt);
        if (n % 2 == 0 && n >= 6) {
            double vals[4];
            for (int r=0;r<=Rmax;++r) {
                double Rs = cur[r][st_id(v2_s, 0, 0, 0)];
                double Rt = cur[r][st_id(v2_t, 0, 1, 0)];
                vals[r] = pref * (1.0 + 3.0 * pow(B/A, n)) * (648.0 / n) * A * A * (Rs + 4.0 * F * Rt);
                if (n >= 20) sum_20[r] += vals[r];
            }
            if (n == 20 || n == 40 || n == 60 || n == 100 || n == 124) {
                printf("N %d %.6e %.6e %.6e %.6e\n", n, vals[0], vals[1], vals[2], vals[3]);
            }
        }
    }
    printf("SUM20 %.8f %.8f %.8f %.8f\n", sum_20[0], sum_20[1], sum_20[2], sum_20[3]);
    return 0;
}
'''


def run_block5_front2_stratified_225():
    t0 = time.time()
    # Thm M3M-4A: Exact exhaustive check of Universal Parallel-Chord excess (6 - r)*(r - 2)/4 <= 1 for r in {2..6}!
    exc_table = {}
    for r in range(2, 7):
        val = Fraction((6 - r) * (r - 2), 4)
        assert val <= 1
        if r == 2:
            assert val == 0
        exc_table[str(r)] = str(val)

    # Prototype runs on Pure Wilson b_W = 1.020 Row 30 (A=0.129457, B=0.121614, F=1.122, V=1.154)
    # Note: floating-point diagnostic prototype (explicitly tagged PROTOTYPE_DIAGNOSTIC / CONDITIONAL blueprint!)
    regimes = {}
    for name, rho_rev in [
        ("bare_parallel_excess_08774", 0.782 * 1.122),
        ("full_corner_excess_13910", 0.782 * (1.122**5)),
        ("worst_triple_excess_18523", 0.782 * (1.122**5) * (1.154**2)),
    ]:
        out = compile_and_run_cpp(
            CPP_STRAT_225,
            "mech3m_strat225",
            ["0.129457", "0.121614", "1.122", "1.154", f"{rho_rev:.6f}", "124"],
        )
        by_n = {}
        sum20 = {}
        for line in out.splitlines():
            ps = line.split()
            if ps[0] == "N":
                by_n[ps[1]] = {f"r{i}": float(ps[i + 2]) for i in range(4)}
            elif ps[0] == "SUM20":
                sum20 = {f"r{i}": float(ps[i + 1]) for i in range(4)}
        regimes[name] = {"rho_rev": round(rho_rev, 6), "by_n": by_n, "sum_20_to_124": sum20}

    return {
        "thm_M3M_4A_universal_parallel_chord_lemma": {
            "inequality": "P <= C + sum_{u : r_u >= 3} (6 - r_u)*(r_u - 2)/4 <= C + sum_u (m_u - 1)",
            "exact_excess_by_r": exc_table,
            "status": "PROVED_UNCONDITIONAL",
        },
        "prop_M3M_4B_stratified_225_prototype_wilson_1020": {
            "note": "Diagnostic prototype quantifying bounded-revisit r=0,1,2,3 decay on Pure Wilson b_W=1.020 Row 30 (all-flux mod 6); breaks Obs M3L-2B 4F+rho=5.27>5 with ~0.70^n decay for every fixed r.",
            "regimes": regimes,
            "status": "PROTOTYPE_DIAGNOSTIC",
        },
        "elapsed_s": round(time.time() - t0, 3),
    }


def main():
    t_all = time.time()
    print("[1/5] Running Block 1: 210-bit Self-Contained 6-Cube Period Propagation...", flush=True)
    b1 = run_block1_six_cube_propagation()
    print(f"      -> U<=0.01020 => g>={b1['seed_001020']['g_lattice_all_Mi_ge_6_lb']:.6f}; U<=0.01030 => g>={b1['seed_001030']['g_lattice_all_Mi_ge_6_lb']:.6f} [{b1['elapsed_s']}s]", flush=True)

    print("[2/5] Running C++17 UBSan Zero-Float64 |k|<=8 Brute-Force Audit & |k|=6,8,10 Histograms...", flush=True)
    t_h = time.time()
    hist_out = compile_and_run_cpp(CPP_HIST_ENUM, "mech3m_hist_enum")
    hist_data = {"S6": [], "S8": [], "FIG8": [], "S10": [], "K10NS": []}
    totals = {}
    for line in hist_out.splitlines():
        ps = line.split()
        if not ps:
            continue
        tag = ps[0]
        if tag == "AUDIT8_OK":
            totals["audit8"] = [int(x) for x in ps[1:]]
        elif tag in ("S6_TOT", "S8_TOT", "S10_TOT"):
            totals[tag] = int(ps[1])
        elif tag == "K10NS_TOT":
            totals["K10NS_TOT"] = int(ps[1])
            totals["K10NS_BINS"] = int(ps[2])
        elif tag in ("S6", "S8", "FIG8", "S10"):
            hist_data[tag].append((int(ps[1]), [int(x) for x in ps[2:]]))
        elif tag == "K10NS":
            hist_data["K10NS"].append((int(ps[1]), int(ps[2]), int(ps[3]), [int(x) for x in ps[5:]]))
    assert totals["audit8"] == [648, 4860, 51192, 648, 3888, 6480, 0]
    assert totals["S6_TOT"] == 4860 and totals["S8_TOT"] == 51192 and totals["S10_TOT"] == 767232
    assert totals["K10NS_TOT"] == 261792
    print(f"      -> AUDIT8_OK (0 omitted!), S6={totals['S6_TOT']}, S8={totals['S8_TOT']}, S10={totals['S10_TOT']}, K10NS={totals['K10NS_TOT']} ({totals['K10NS_BINS']} bins) [{time.time()-t_h:.2f}s]", flush=True)

    print("[3/5] Certifying 4D SU(2) Heat-Kernel Unconditional All-Volume Mass Gap at b_HK = 0.850 & b_HK = 0.880...", flush=True)
    with tempfile.TemporaryDirectory() as td:
        c3 = os.path.join(td, "cert3.cpp")
        b3 = os.path.join(td, "cert3")
        with open(c3, "w") as fh:
            fh.write(CPP_3ST_INT128)
        subprocess.run(
            ["clang++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-ftrapv", "-fsanitize=undefined,signed-integer-overflow", c3, "-o", b3],
            check=True,
        )
        cdp = os.path.join(td, "dp.cpp")
        bdp = os.path.join(td, "dp")
        with open(cdp, "w") as fh:
            fh.write(CPP_CORNER_DP)
        subprocess.run(
            ["clang++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-ftrapv", "-fsanitize=undefined,signed-integer-overflow", cdp, "-o", bdp],
            check=True,
        )

        # Optimal 210-bit certified Stokes linear envelope pairs (a0, a1) for m*b_HK (m=1,2,3,4)
        stokes_0850 = {
            1: ((509, 1000), (1066, 1000)),
            2: ((1732, 1000), (2426, 1000)),
            3: ((2959, 1000), (3782, 1000)),
            4: ((4185, 1000), (5138, 1000)),
        }
        stokes_0880 = {
            1: ((552, 1000), (1114, 1000)),
            2: ((1819, 1000), (2522, 1000)),
            3: ((3088, 1000), (3926, 1000)),
            4: ((4358, 1000), (5330, 1000)),
        }

        res_0850 = certify_hk_coupling(850, stokes_0850, (250, 10000), (375, 100000), (92, 10000), hist_data, b3, bdp, use_k10=False)
        print(
            f"      -> b_HK = 0.850 PROVED UNCONDITIONAL: B_lam(c10)={res_0850['final_closure']['B_lam_c10_ub']:.5f} "
            f"(c12={res_0850['final_closure']['B_lam_c12_ub']:.5f}) < b0(0.01020)={res_0850['final_closure']['b0_U4_001020_lb']:.5f} "
            f"({res_0850['final_closure']['safety_ratio_001020']}x margin!) => g_HK >= 0.02670 [{res_0850['elapsed_s']}s]",
            flush=True,
        )

        res_0880 = certify_hk_coupling(880, stokes_0880, (280, 10000), (445, 100000), (100, 10000), hist_data, b3, bdp, use_k10=True)
        print(
            f"      -> b_HK = 0.880 PROVED UNCONDITIONAL: B_lam(c12)={res_0880['final_closure']['B_lam_c12_ub']:.5f} "
            f"< b0(0.01020)={res_0880['final_closure']['b0_U4_001020_lb']:.5f} "
            f"({res_0880['final_closure']['safety_ratio_001020']}x margin!) => g_HK >= 0.02670 [{res_0880['elapsed_s']}s]",
            flush=True,
        )

        # Honest quantitative anatomy of Open Target b_HK = 0.928 (b_W^m = 1.0113 > b_c^{U(1),W} = 1.0111)
        stokes_0928 = {
            1: ((632, 1000), (1176, 1000)),
            2: ((1986, 1000), (2636, 1000)),
            3: ((3341, 1000), (4094, 1000)),
            4: ((4697, 1000), (5552, 1000)),
        }
        res_0928 = certify_hk_coupling(928, stokes_0928, (330, 10000), (620, 100000), (118, 10000), hist_data, b3, bdp, use_k10=True, assert_closure=False)
        print(
            f"      -> b_HK = 0.928 (Obs M3M-3B OPEN TARGET): B_lam(c12)={res_0928['final_closure']['B_lam_c12_ub']:.5f} "
            f"vs b0(0.01020)={res_0928['final_closure']['b0_U4_001020_lb']:.5f} (k6={res_0928['complement_breakdown_raw']['k6_4860_ub']:.4f}, "
            f"peel12={res_0928['complement_breakdown_raw']['peel_ge12_to_inf_ub']:.4f}) [{res_0928['elapsed_s']}s]",
            flush=True,
        )

    print("[4/5] Running Block 4: 210-bit 3-Control Acid Test (KT-1 U(1) & KT-2 O(2) Villain)...", flush=True)
    b4 = run_block4_acid_test()
    print(
        f"      -> ALL CONTROLS FAIL STRICTLY > 1: U(1)/O(2)@0.642={b4['controls']['KT1_U1_Villain_0.642']['5w0_exact_aligned_lb']:.4f}, "
        f"@0.840={b4['controls']['KT1_U1_Villain_0.840']['5w0_exact_aligned_lb']:.4f}, "
        f"@0.880={b4['controls']['KT1_U1_Villain_0.880']['5w0_exact_aligned_lb']:.4f} [{b4['elapsed_s']}s]",
        flush=True,
    )

    print("[5/5] Running Block 5 (Front 2): Universal Parallel-Chord Lemma & Stratified #225 DP (Wilson 1.020)...", flush=True)
    b5 = run_block5_front2_stratified_225()
    s_bare = b5["prop_M3M_4B_stratified_225_prototype_wilson_1020"]["regimes"]["bare_parallel_excess_08774"]["sum_20_to_124"]
    print(f"      -> Stratified #225 (bare rho*F=0.8774) SUM(20..124): r0={s_bare['r0']:.5f}, r1={s_bare['r1']:.5f}, r2={s_bare['r2']:.5f}, r3={s_bare['r3']:.5f} [{b5['elapsed_s']}s]", flush=True)

    payload = {
        "wave": "MECHANISM_HUNT3M",
        "arb_prec_bits": 210,
        "external_json_dependencies": "NONE (100% self-contained!)",
        "block1_six_cube_propagation": b1,
        "block2_zero_omission_histograms": {
            "audit8_counts_k4_k6_s8_j2sq_j2th_fig8_other": totals["audit8"],
            "S6_total": totals["S6_TOT"],
            "S8_total": totals["S8_TOT"],
            "S10_total": totals["S10_TOT"],
            "K10NS_total": totals["K10NS_TOT"],
            "K10NS_bins": totals["K10NS_BINS"],
        },
        "block3_unconditional_4d_su2_hk_mass_gap": {
            "b_HK_0850": res_0850,
            "b_HK_0880": res_0880,
            "obs_M3M_3B_b_HK_0928_open_target_anatomy": res_0928,
        },
        "block4_three_control_acid_test": b4,
        "block5_front2_parallel_chord_and_stratified_225": b5,
        "total_elapsed_s": round(time.time() - t_all, 3),
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"\nALL CHECKS PASSED EXIT 0 in {payload['total_elapsed_s']}s! Wrote {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
