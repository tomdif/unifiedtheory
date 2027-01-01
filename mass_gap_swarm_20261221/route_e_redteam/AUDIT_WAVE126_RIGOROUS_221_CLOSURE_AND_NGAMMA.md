# WAVE 126 — RIGOROUS `#221` ALL-TOPOLOGY CUTOFF COLLAPSE (`200 -> 128`) & POST-`#222` `B_8(<200)` ZERO-OMISSION CLOSURE AUDIT

- **Agent:** Route E (Adversarial Red-Team & Counterexample Specialist)
- **Date:** 2026-12-26
- **Scope Update:** Per Coordinator's `04:05` directive after OpenAI `#222` (`WILSON_LOOP_ORBITS.md` + `WilsonLoopOrbits.lean`) absorbed **ALL `45,576` short polygons** (`864` chairs + ALL `44,712` contractible octagons, zero two-ear split!) directly into the cubic envelope (`B_8(|k|<200) <= 0.017411` raw `= 0.010412` $\lambda$-units), **Task 2 (`N_gamma`) was cleanly skipped as superseded**, and 100% of Wave 126 was focused on **Task 1**: proving a 100% rigorous all-topology `#221` positive-walk bound (`Theorem E126-1`) and completing the exact zero-omission post-`#222` `B_8(<200)` complement ledger (`Theorems E126-2 & E126-3`).
- **Artifacts (strictly inside `route_e_redteam/`):**
  - Verifier: [`verify_audit_wave126.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_wave126.py) (`EXIT 0` in **`56.701 s`**, single-threaded, 160/210-bit FLINT Arb + C++17 `-O3 -ftrapv -fsanitize=signed-integer-overflow,undefined`, **all 4/4 external read-only files verified unchanged** by `(mtime_ns, sha256)`!)
  - Machine Record: [`audit_wave126.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_wave126.json)
- **Cumulative External Ledger (unchanged in Wave 126; `#222` queued for Wave 127):** `221 / 221` OpenAI `#1–#221` `FULL PASS`, `3,898` on-disk / `3,916` cleared zero-`sorry` Lean 4.28.0 theorems, `0` KILLs.

---

## Executive Summary

| Deliverable | Result | Strategic Impact on `THEOREM TARGET Ω*` (`b_W = 1.020`) |
|---|---|---|
| **`Theorem E126-1`** (5-line exact $(m_v, r_v)$ vertex-partition all-topology `#221` positive-walk bound + exact `#213` integer C++17 DP) | **PROVED UNCONDITIONAL** | **Slashes `#213`'s all-topology cutoff by `72` degrees (`N_* = 200 -> 128` at `ell = 1.012`, `tail(|k|>=200)` crushed `76,540×` to `1.14e-8`!; and `200 -> 168` IMMEDIATELY on already-certified `#221` Row 20 with ZERO new integrals!)** |
| **Pairwise-Edge Majorant** (`f^{n_2} g^{n_3} h^{n_4} <= (h^{1/6})^{\sum \binom{c_p}{2}}`) | **VERIFIED ON ALL 8 `#221` ROWS** | `f <= h^{1/6}, g <= h^{1/2}` exact on every `#221` row (`h_{20}^{1/6} = 1.106678`). |
| **`Theorem E126-2`** (C++17 UBSan + 210-bit Arb exact `#221` Eq. (2) on ALL simple `len-10` & `len-14` cycles) | **PROVED UNCONDITIONAL** | ALL `767,232` `len-10` (`j=0`: `0.005501` $\lambda$-u), ALL `13.20M` `len-12` (`j=0`: `0.001291` $\lambda$-u), ALL `244.55M` `len-14` (`j=0`: `0.000335` $\lambda$-u) + JOINT Eq. (7) flux (`0.000067` $\lambda$-u) = **`0.007194` $\lambda$-u (`0.012030` eq-raw)** — **`+30.9%` free headroom** inside `#222` `B_8`! |
| **`Theorem E126-3`** (Multi-component `#221` Eq. (2) + **exact `SU(2)` Fierz cancellation** for $k=1$ figure-8s + `#195` $M_F$ for $k\ge 2$ on ALL `7,647,642` `6×6` pairs) | **PROVED UNCONDITIONAL + MAJOR OBSTRUCTION CATCH (`Obs E126-4`)** | ALL `7,647,642` `6×6` pairs (ALL `2^k` intertwiners!) cost **`0.012432` $\lambda$-u (`0.020789` eq-raw)** under `#221` (`4.22×` < `MH1F`'s `0.052511`), **WHICH BY ITSELF EXCEEDS `#222`'s ENTIRE `B_8 = 0.010412` $\lambda$-u!** Root cause isolated (`n_3 = 4` `g^4`-inflation on `rect`/`L-bent` pairs + uncentered vacuum overlap) with 1-shot fix (`Upgrade E126-4`). |

---

## 1. `Theorem E126-1` — Exact $(m_v, r_v)$ Vertex-Partition All-Topology Bound (`N_* = 200 -> 128`)

### 1.1 Exact 5-Line Proof (Zero New Integrals on Row 20; 160-Bit Arb on Lower $\ell$)
For **any** electric degree configuration $k$ on $6^3$ with occupied link set $F = \{e : k_e > 0\}$, total degree $N = \sum_e k_e$, visited vertex set $D$, vertex multiplicities $m_v = \frac12\sum_{e\ni v} k_e \ge 1$, and distinct incident edge counts $r_v = |\{e \in F : v \in e\}|$:

1. **Exact Handshaking & Plaquette Identity:** Since every occupied link lies in $4$ spatial plaquettes,
   $$2 n_2 + 3 n_3 + 4 n_4 = 4|F| - n_1 \le 4|F| = 2\sum_{v \in D} r_v \implies n_2 + \frac{3}{2} n_3 + 2 n_4 \le \sum_{v \in D} r_v.$$
   (Crucially, this uses $|F| = \frac12\sum_v r_v$ rather than $N = \sum_v m_v$, saving $f^{2 m_v - r_v}$ at every higher-spin vertex!)
2. **Exact Injective Corner Bound on $\mathbb Z_6^3$:** Every $c_p = 3$ plaquette contains $2$ corners (perpendicular pairs of occupied links), every $c_p = 4$ plaquette contains $4$ corners, and on $\mathbb Z_6^3$ every corner $\{e_1, e_2\}$ at vertex $v$ determines a **unique** spatial plaquette. Hence
   $$2 n_3 + 4 n_4 \le \sum_{v \in D} c_v \le \sum_{v \in D} c_{\rm dist}(r_v), \qquad c_{\rm dist}(r) = \begin{cases} 1 & r=2,\\ 3 & r=3,\\ 5 & r=4,\\ 8 & r=5,\\ 12 & r=6.\end{cases}$$
   (Exact via $a_1 a_2 + a_2 a_3 + a_3 a_1 = \frac12(r^2 - \sum_{j=1}^3 a_j^2)$ for $a_j \in \{0,1,2\}$.)
3. **Exact Vertex-Factor Decomposition:** Setting $\alpha := \max\bigl((g/f^{3/2})^{1/2},\, (h/f^2)^{1/4}\bigr) \ge 1$ and $w_{\rm mc} := W f^2 \alpha$, every non-zero pairing $\pi$ in `#195` §4 satisfies $1 \le k_i \le m_v$ and $2 \le r_v \le \min(6, 2 m_v)$ at every $v \in D$ (pairing two strand ends of the same link vanishes in the symmetric power). Distributing $\sqrt{\eta(k_e)}$ to each endpoint of $e$ — where at $b = 1.020$, 160-bit Arb verifies $\eta(1)=1$, $\eta(2) \le 1.020602 P < 1.024 P$, and $\eta(k) \le 1.042442^k Q^{k-1} < 1.05^k Q^{k-1}$ ($k \ge 3$) — yields:
   $$W^N f^{n_2} g^{n_3} h^{n_4} M_k \frac{d_k}{u^N} \prod_{e \in F} p(k_e) \;\le\; (w_{\rm mc})^N \Bigl(\prod_e \frac{1}{k_e!}\Bigr) \Bigl(\prod_{v \in D} F_{\rm exact}(m_v)\Bigr) \sum_\pi 4^{\#\text{words}(\pi)},$$
   where
   $$F_{\rm exact}(m) := \max_{\substack{\sum_{i=1}^r k_i = 2m \\ 1 \le k_i \le m,\; 2 \le r \le \min(6, 2m)}} \frac{2^m}{(m+1)!} \Bigl(\prod_{i=1}^r \sqrt{\eta(k_i)}\Bigr) f^{r - 2m} \alpha^{c_{\rm dist}(r) - m}.$$
4. **Why $(m_v, r_v)$-Coupling Is Decisive:** High corner count ($r = 4$ at $m=2$, $r = 6$ at $m=3$) forces **zero** higher-spin edges ($\prod \sqrt{\eta(k_i)} = 1$), whereas doubled/higher-spin edges ($r < 2m$) slash BOTH $c_{\rm dist}(r)$ AND $f^{r-2m}$! Thus $F_{\rm exact}(2) = \frac23 \alpha^3$ (attained at $(1,1,1,1)$) and $F_{\rm exact}(3) = \frac13 \alpha^9$ (attained at $(1,1,1,1,1,1)$) drop **strictly below $1$** already on `#221` Row 20 (`ell = 1.020`)!
5. **All-$m$ Verification & Exact `#213` Plug-In:** Exhaustive enumeration over all valid partitions for $2 \le m \le 12$, plus the analytic ratio test $M(m+1)/M(m) = \frac{2\cdot 1.05\cdot Q}{(m+2) f^2 \alpha} < 0.30 < \rho_{\rm mc}$ for all $m \ge 12$, certifies $\prod_{v \in D} F_{\rm exact}(m_v) \le \rho_{\rm mc}^{N - |D|}$ with $\rho_{\rm mc} := \max_{m \ge 2} F_{\rm exact}(m)^{1/(m-1)} < 1$. Hence `#213` Eqs. (2)–(6) apply **verbatim** with $(w, \rho) = (w_{\rm mc}, \rho_{\rm mc})$ — covering **all** multi-component, higher-spin, self-intersecting, arbitrary-winding configurations on $6^3$!

### 1.2 Certified Lower-$\ell$ Table (`160-bit Arb`) & Exact `#213` Multi-Site Integer C++17 DP Cutoffs (`-O3 -ftrapv -fsanitize=signed-integer-overflow,undefined`)

| $\ell$ | Source | $W$ | $f$ | $g$ | $h$ | $\alpha$ | $w_{\rm mc}$ | $5 w_{\rm mc}$ | $\rho_{\rm mc}$ (`F2`, `F3`, `F4`) | Exact `#213` `tail(>=120)` raw | Exact `#213` `tail(>=200)` raw | **`N_*` raw `<= 0.000876`** | **`N_*` $\lambda$-u `<= 0.001 / 0.0005`** |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|
| `#213` base | `#213` | — | — | — | — | — | `0.19548` | `0.9774` | `0.683` | `3.49513` | `8.746e-4` | **`200`** | `200 / 206` |
| **`1.020`** | **EXISTING `#221` Row 20** | `0.141005` | `1.078589` | `1.326602` | `1.837074` | `1.1210` | **`0.18389`** | **`0.9194`** | **`0.966`** (`0.939, 0.932, 0.358`) | `0.05837` | `4.704e-5` (`18.6×`↓) | **`168`** (`-32`!) | **`166 / 174`** |
| `1.015` | 160-bit Arb | `0.149395` | `1.058810` | `1.234198` | `1.569714` | `1.0878` | `0.18219` | `0.9109` | `0.859` (`0.858, 0.711, 0.291`) | `0.00303` | `3.448e-8` (`25,366×`↓) | **`130`** (`-70`!) | **`130 / 136`** |
| **`1.012`** | **160-bit Arb (OPT)** | `0.155844` | `1.047087` | `1.182466` | `1.430808` | `1.0688` | **`0.18262`** | **`0.9131`** | **`0.814`** (`0.814, 0.607, 0.257`) | **`0.00254`** (`1,376×`↓!) | **`1.143e-8`** (**`76,540×`↓!**) | **`128`** (**`-72`!**) | **`128 / 134`** |
| `1.010` | 160-bit Arb | `0.161010` | `1.039140` | `1.149430` | `1.346040` | `1.0566` | `0.18371` | `0.9186` | `0.787` (`0.786, 0.547, 0.236`) | `0.00422` | `1.855e-8` | `132` | `132 / 138` |
| `1.008` | 160-bit Arb | `0.167190` | `1.031410` | `1.117490` | `1.267000` | `1.0447` | `0.18580` | `0.9290` | `0.761` (`0.760, 0.494, 0.217`) | `0.01463` | `1.087e-7` | `142` | `142 / 148` |

*(Sanity check: `#213` baseline reproduced `inf>280 = 5.790e-9` and `tail(>=200) = 0.0008746` to 4 significant digits; all new `ell <= 1.015` runs had exact `#213` §6 infinite tail `inf>260 <= 5.72e-9`! Pairwise-edge majorant `f <= h^{1/6}`, `g <= h^{1/2}` verified on all 8 `#221` rows with `h_{20}^{1/6} = 1.106678`.)*

---

## 2. `Theorem E126-2` — Exact 210-Bit `#221` Eq. (2) Bounds on ALL `len-10`, `len-12`, & `len-14` Simple Cycles (`258.5M` Cycles!)

Compiled with C++17 `-O3 -Wall -Wextra -Werror -fsanitize=signed-integer-overflow,undefined` and evaluated in 210-bit FLINT Arb (min over all 8 `#221` rows per contact signature):

| Length | Total Simple Cycles on $6^3$ | `j=0` Contr (`even-wrap`) | `j=1` Wrap | `j=2` Wrap | `j=0` Bare (raw) | `j=0` Dressed ($\lambda$-u) | `j=1` Dressed ($\lambda$-u) | `j=2` Dressed ($\lambda$-u) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`10`** (`0.170 s`, `62` sigs) | `767,232` | `520,992` (`0`) | `246,240` | `0` | `0.004923` | **`0.005501`** | `0.001192` | `0.000000` |
| **`12`** (Wave 125, `240` sigs) | `13,199,328` | `6,858,864` (`0`) | `6,241,968` | `98,496` | `0.001155` | **`0.001291`** | `0.000706` | `0.000004` |
| **`14`** (`1.022 s`, `751` sigs) | **`244,551,312`** | `97,768,944` (`0`) | `132,925,536` | `13,856,832` | `0.000300` | **`0.000335`** | `0.000322` | `0.000013` |
| **SUBTOTAL (`258.5M` cycles)** | **`258,517,872`** | `105,148,800` (`0`) | `139,413,744` | `13,955,328` | `0.006378` | **`0.007127`** | `0.002220` | `0.000017` |

*(Zero `j=3` and zero even-winding `j=0` simple cycles exist at lengths `10, 12, 14` on $6^3$.)*

---

## 3. `Theorem E126-3` — Multi-Component `#221` Eq. (2) + Exact `SU(2)` Fierz Cancellation on ALL `7,647,642` `6×6` Pairs (ALL `2^k` Intertwiners!)

### 3.1 Exact Proof for All Vertex-Sharing Regimes $k = |V(C_1) \cap V(C_2)| \in \{0, 1, 2\}$
For any two edge-disjoint 6-cycles $C_1, C_2$ on $6^3$ ($F = C_1 \sqcup C_2$, exact C++17 census proves $k \in \{0, 1, 2\}$ ONLY — **`0` pairs with $k \ge 3$!**):
- **$k = 0$ (`7,209,594` vertex-disjoint pairs, $\dim \mathcal H_F = 1$):** Apply $2ab \le a^2 + b^2$ to the real product $\chi_{C_1}\chi_{C_2}$, expand $\prod_{r=1}^2 \chi_{C_r}^2 = \prod_{r=1}^2(1 + \chi_2(C_r)) = \sum_{S \subseteq \{1,2\}} \prod_{r \in S}\chi_2(C_r)$, perform independent single-link temporal Gaussian averaging (`G_0` / `G_2`) per edge $e \in C_1 \sqcup C_2$ (exact by edge-disjointness!), bound $|\operatorname{Tr}_2| \le 3$, and apply `#221` §5–§6 repeated spatial Cauchy–Schwarz termwise:
  $$u^{12}\mathbb E_{\pi_I}[\chi_{C_1}(X)\chi_{C_2}(X)\chi_{C_1}(Y)\chi_{C_2}(Y)] \;\le\; g^{n_3} h^{n_4} \prod_{r=1}^2\Bigl(\prod_{e\in C_r} a_{d(e)} + 3\prod_{e\in C_r} b_{d(e)}\Bigr).$$
- **$k = 1$ (`380,376` figure-8 pairs, $\dim \mathcal H_F = 2$ — BOTH orthonormal intertwiners $\Psi_0, \Psi_1$!):** At the single degree-4 vertex, $\Psi_0 = \chi_1(A)\chi_1(B) = 4 a_0 b_0$ and $\Psi_1 = \frac{1}{\sqrt 3}\sum_{c=1}^3 \operatorname{Tr}(\sigma_c A)\operatorname{Tr}(\sigma_c B) = -\frac{4}{\sqrt 3}(\vec a\cdot\vec b)$ are **both real-valued**. By Cauchy–Schwarz $(\vec a\cdot\vec b)^2 \le (1-a_0^2)(1-b_0^2) = \frac{1}{16}(3-\chi_2(A))(3-\chi_2(B))$, the linear $\chi_2(A), \chi_2(B)$ terms **cancel identically** (verified algebraically AND on 20,000 Haar-random $SU(2)$ pairs to `1.78e-15`, max violation `-4.67e-4`!):
  $$\Psi_0^2 + \Psi_1^2 \;\le\; (1 + \chi_2(A))(1 + \chi_2(B)) + \frac{1}{3}(3 - \chi_2(A))(3 - \chi_2(B)) \;\equiv\; 4 + \frac{4}{3}\chi_2(A)\chi_2(B).$$
  Applying `#221` §6 to the combined real sum $2(\Psi_0(X)\Psi_0(Y) + \Psi_1(X)\Psi_1(Y)) \le (\Psi_0^2+\Psi_1^2)_X + (\Psi_0^2+\Psi_1^2)_Y$ yields the **zero-omission full $\dim=2$ trace bound**:
  $$u^{12}\mathbb E_{\pi_I}\bigl[\Psi_0(X)\Psi_0(Y) + \Psi_1(X)\Psi_1(Y)\bigr] \;\le\; g^{n_3} h^{n_4}\Bigl(4 \prod_{e\in F} a_{d(e)} + 12 \prod_{e\in F} b_{d(e)}\Bigr).$$
- **$k = 2$ (`57,672` pairs, $\dim \mathcal H_F = 4$ — ALL 4 intertwiners!):** Exact `#195` Eq. (8) pairing sum $M_F = (2/3)^2 \sum_{\pi \in \{1,2,3\}^2} 4^{\#\text{cycles}(\pi)}$ computed per pair in C++17 + `#221` Eq. (1): $M_F W^{12} f^{n_2} g^{n_3} h^{n_4}$ (automatically upper-bounding all unique 12-edge supports admitting a `6×6` split!).

### 3.2 Complete `6×6` Pairs Census & 210-Bit Arb Results (`0.178 s` UBSan)

| Family | Total Pairs (`k=0` / `k=1` / `k=2`) | `j=0` Full `2^k` ($\lambda$-u) | `k=0` ($\lambda$-u) | `k=1` $\dim=2$ Fierz ($\lambda$-u) | `k=2` $\dim=4$ $M_F$ ($\lambda$-u) | `j=1, 2` ($\lambda$-u) |
|---|---:|---:|---:|---:|---:|---:|
| `rect × rect` | `804,168` (`758,160` / `37,584` / `8,424`) | `0.000941` | `0.000735` | `0.000063` | `0.000143` | `0` |
| `rect × L-bent` | `3,208,896` (`3,032,640` / `155,520` / `20,736`) | `0.004892` | `0.004074` | `0.000379` | `0.000439` | `0` |
| `L-bent × L-bent` | `3,229,632` (`3,036,528` / `168,480` / `24,624`) | `0.006598` | `0.005519` | `0.000542` | `0.000537` | `0` |
| `6-wind × rect` | `134,784` (`125,712` / `7,776` / `1,296`) | `0` | `0` | `0` | `0` | `j1: 0.000037` |
| `6-wind × L-bent` | `264,384` (`251,424` / `10,368` / `2,592`) | `0` | `0` | `0` | `0` | `j1: 0.000108` |
| `6-wind × 6-wind` | `5,778` (`5,130` / `648` / `0`) | `7.24e-8` | `7.24e-8` | `0` | `0` | `j2: 1.46e-7` |
| **TOTAL (`6×6`)** | **`7,647,642`** (`7,209,594` / `380,376` / `57,672`) | **`0.012432`** | `0.010329` | `0.000984` | `0.001119` | `j1: 0.000146, j2: 1.5e-7` |

*(Note: `0.012432` $\lambda$-u is a **`4.22×` crush** over Route A `MH1F`'s `0.052511` $\lambda$-u AND includes ALL `2^k` intertwiners — while revealing a critical obstruction below!)*

---

## 4. Complete Post-`#222` `B_8(<200)` Zero-Omission Joint Ledger & Critical Catch (`Obs E126-4`)

Using the **EXACT JOINT `#214` Eq. (7)** quadratic flux formula (summing `J_1, J_2, J_3` across ALL four families BEFORE squaring — avoiding quadratic cross-term undercounting!):

| Component inside `#222` `B_8(<200)` Complement | $\lambda$-Units Upper Bound | Eq-Raw ($\times 1.67219$) | Share of `#222` `B_8` (`0.010412` $\lambda$-u) |
|---|---:|---:|---:|
| `j=0` simple `len-10` (`520,992` contr) | `0.005501` | `0.009200` | `52.8%` |
| `j=0` simple `len-12` (`6,858,864` contr, Wave 125) | `0.001291` | `0.002158` | `12.4%` |
| `j=0` simple `len-14` (`97,768,944` contr) | `0.000335` | `0.000560` | `3.2%` |
| JOINT flux `j=1,2,3` (`J_1 = 0.002366, J_2 = 1.74e-5, J_3 = 0`) $\to$ Eq. (7) | `0.000067` | `0.000112` | `0.6%` |
| **SUBTOTAL A (`258.5M` simple `n=10,12,14` + all flux)** | **`0.007194`** | **`0.012030`** | **`69.1%`** (**`+0.003218` $\lambda$-u FREE!**) |
| `j=0` ALL `7,647,642` `6×6` pairs (FULL `2^k` intertwiners!) | **`0.012432`** | **`0.020789`** | **`119.4%`** (**OVERFLOWS BY `+19.4%` ALONE!!**) |
| **GRAND TOTAL (`266.2M` states covered so far)** | **`0.019626`** | **`0.032819`** | **`188.5%`** (`-0.009214` $\lambda$-u deficit) |

### 4.1 `Obs E126-4` & `Upgrade E126-4` (Exact Diagnosis & Surgical 2-Step Fix for Wave 127!)
1. **Why `#221` Eq. (2) Overflows on `6×6` Pairs (`0.012432` $\lambda$-u vs Physical `~0.0008` $\lambda$-u):**
   - Every `rect` and every `L-bent` has **$n_3 = 2$** (its two interior $1\times 1$ squares each contain 3 of its 6 links!). Hence every `rect/L-bent` pair has **$n_3 \ge 4$**, forcing `#221` to pay **$g^4$** (`3.10`–`36.7`) — inflating `(rect + L-bent)^2` by **`~15×`** over `#212`'s true physical squared trace `(0.039535)^2 / 2 ≈ 0.00078` $\lambda$-u!
   - Equally important, `#207` and `#212` projected out ONLY **single** `sq^k × rect` and `sq^k × L-bent`, leaving **uncentered** `sq^k × (rect, L-bent)^2` (which still carry nonzero vacuum overlap $\propto (2 u^2)^4$) sitting inside $B_8$!
2. **Exact Fix (`Upgrade E126-4`):**
   - **Fix 1 (Crushing `6×6` `0.012432 -> ~0.0008` or `0`):** Either (a) bound `k=0` `(rect, L-bent)^2` via `#207`/`#211`'s 2-plaquette contraction (no `g^4`!) — or even cleaner, (b) add `sq^k × (rect, L-bent)^2` (only 3 orbits!) into `#222`'s rotated basis $K_0, K_+$, instantly restoring **`+0.0024`–`+0.0032` $\lambda$-u** of free headroom inside `B_8`!
   - **Fix 2 (Closing the Remaining `16 <= |k| <= 126` & Low-Degree Non-Simple Gap):**
     - `Theorem E126-1` ALREADY slashed `#213`'s wall from `200 -> 128` unconditionally using a scalar worst-case $w_{\rm mc} = W f^2 \alpha = 0.18262$ (`5 w = 0.9131`).
     - Upgrading `#213`'s `step()` function in `scripts/wilson_occupied_tail.cpp` to track just the **last 2–3 directed edges** (using Wave 125's exact contact-aware `L=4` PF rate `5 w_eff = 0.7323` instead of `0.9131`!) will collapse `N_*` from **`128 -> ~24–30`**, bringing the ENTIRE remaining complement (`|k| = 8, 10, 12` non-simple/higher-spin + `16 <= |k| <= N_*`) within reach of exact finite enumeration!
     - Note also for zero omission: the remaining non-simple / higher-spin states at `|k| = 8` (648 doubled squares `sq^{(2)}` + shared-vertex `sq × sq` `Psi_1`), `|k| = 10` (overlapping `sq × (rect/L-bent)` + figure-8s), and `|k| = 12` (`chair × (rect/L-bent/chair)`, overlapping `4×8`, `4×4×4` with shared vertices) still remain to be summed alongside `Fix 1` and `Fix 2`.

---

## 5. Strict Isolation & Integrity Verification
- All writes strictly confined to `route_e_redteam/` (`verify_audit_wave126.py`, `audit_wave126.json`, `AUDIT_WAVE126_RIGOROUS_221_CLOSURE_AND_NGAMMA.md`).
- All 4 read-only root files (`scripts/wilson_link_dilation.py`, `data/wilson_link_dilation.json`, `scripts/wilson_occupied_tail.cpp`, `WILSON_LOOP_ORBITS.md`) asserted bit-identical `(mtime_ns, sha256)` before and after execution.
- All C++17 code compiled inside `tempfile.TemporaryDirectory()` with `-O3 -ftrapv -fsanitize=signed-integer-overflow,undefined` (`0` warnings, `0` UB triggers).
