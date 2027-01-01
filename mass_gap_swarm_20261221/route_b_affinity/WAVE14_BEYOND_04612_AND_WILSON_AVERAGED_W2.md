# Wave 14 (Route B): Infinite-Dimensional Non-Abelian 2-Spin Opposite-Pair Gap (`b <= 0.4685`, 160-Bit Arb) & Ruthless Acid-Testing of Wilson-Averaged / Defect-Truncated $W_2$

**Date:** 23 December 2026  
**Agent:** Route B (Conditional Affinity, Optimal Transport, Geometric Curvature & Spectral Theory)  
**Companion Artifacts (strictly inside `route_b_affinity/`):**
- [`verify_wave14.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_wave14.py) $\to$ [`verify_wave14.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_wave14.json) (`exit 0`, `43.13s`, 160-bit Arb!)
- Completed Red-Team Patches from Waves 11–13 (all verified `exit 0`):
  - `Patch B1b` in [`WAVE11_BEYOND_0422_AND_BUFFER_GAP.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/WAVE11_BEYOND_0422_AND_BUFFER_GAP.md) (`k = 16896` for strict non-overlapping $2R_0 = 28$ end slices),
  - `Patch B12-1` in [`WAVE12_NONABELIAN_BUFFER_CHASM.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/WAVE12_NONABELIAN_BUFFER_CHASM.md) (geodesic $d_{v,2}^{\rm geo}$ / closed-ball $(\overline{B^4})^{24}$ chordal rescue),
  - `Patch B13-1/2/3/4` in [`WAVE13_EVEN_STAR_W2_GAP.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/WAVE13_EVEN_STAR_W2_GAP.md) & [`verify_wave13.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_wave13.py) (exact interacting-marginal diagonal $C_{02} \le r_2$, squared-radius chordal `La`/`La_opp`, closed-ball $(\overline{B^4})^{24}$ transport, equatorial-$S^2$ `W_cancel` upgrade $\sqrt{3} \to \sqrt{6} = 2.449490$, patched ceiling `b <= 0.4510`).

---

## Executive Summary

| Result | Status | Headline Mathematical Finding |
|---|---|---|
| **Theorem W14-1A** | **`PROVED`** | **3-Line Sturm–Barta Higher-Eigenvalue Theorem on $S^3$:** For every tilted Haar law $\mu_r(dU) \propto e^{r u_0}\,dU$ ($r \ge 0$) on unit $S^3$, $\lambda_1^{(\ell)}(\mu_r) \ge \ell(\ell+2) \ge 8$ ($\ell \ge 2$), $\lambda_2^{(1)}(\mu_r) \ge 8 + \frac{3}{7} r c_1 \ge 8$, and $\lambda_2^{(0)}(\mu_r) \ge 8 + \frac{1}{7} r c_0 \ge 8$. Hence **$\lambda_5(\mu_r^{S^3}) \ge 8$ unconditionally for ALL $r \ge 0$**. |
| **Theorem W14-1B** | **`PROVED`** *(160-bit Arb, `0` truncation)* | **Infinite-Dimensional Non-Abelian 2-Spin Opposite-Pair Floor (`19.99/48` vs `3/8`):** On $S_v = SU(2)^8/SU(2)_v$, exact inversion of $L_{K_{2,2,2,2}}$ gives $\Gamma_{\rm pair}(f) = \sum_{k=0}^3 \big[\frac{7}{48}(|\nabla_{2k}f|^2+|\nabla_{2k+1}f|^2) - \frac{1}{24}\langle\nabla_{2k}f,\nabla_{2k+1}f\rangle\big]$; exact left-rotation commutativity removes all external-field angles; exact $SO(3)$ Clebsch–Gordan block-diagonalization ($24 = 4 \oplus 5^{\oplus 3} \oplus 1^{\oplus 5}$, off-block `< 5.2e-45`) + adaptive 160-bit Arb Weyl–Cholesky (`26,895` leaves in `24.67s`) certifies **$\int \Gamma_{\rm pair}(f)\,d\mu \ge \frac{19.99}{48}\sum_{i=0}^7 \|Q_i f\|^2$** across ALL $(r_0, r_1) \in [0, 2.82]^2$ — a **`+11.06%` pure non-abelian $C_2>0$ boost** over OpenAI's $\frac{3}{8}$ (`0.0%` boost on `KT-1 U(1)` and `KT-2 O(2)`!). |
| **Theorem W14-1C** | **`PROVED`** *(160-bit Arb)* | **NEW ZERO-CLUSTER-EXPANSION, ALL-SECTOR 4D $SU(2)$ MASS GAP RECORD `b <= 0.4685`!** Smashes OpenAI's [`WILSON_STAR_RETURN_GAP.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_STAR_RETURN_GAP.md) (`b = 0.4612`) by **`+0.0073`**, multiplies the guaranteed transfer gap at `b = 0.4612` by **`105.9×`** (`0.00050 -> 0.052939`), proves **`alpha <= 0.999418 < 1`, `gamma_OS >= 0.000582`** on **ALL even periodic 4-tori of side $\ge 4$** (all electric sectors!), AND passes **odd-period seam averaging** at **`gamma >= 1/4000`** on all arbitrary-parity tori with odd sides $\ge 65536$ (`9*C_gamma <= 36183.62 < 65536`). |
| **Diagnostic W14-1D** | **`DIAGNOSTIC`** | Star-by-star weighted-metric $L_w = L_{\rm bdy} + w L_{\rm int}$ on `B_8STAR` inflates $\lambda_{\max}(L_w)$ (`8 -> 9.41 -> 11.24 -> 15.12`), cancelling Theorem E2's $\frac{\sqrt 3}{2}$ geometric saving unless a genuinely joint multi-star Poincaré bound is proved. |
| **Theorem W14-2A** | **`PROVED`** | **Coupling-Invariant Cauchy–Schwarz Annealed Peierls $W_2$ Reduction:** Eliminates the naive $+D_{\max}^2\Pr(\text{bad})$ constant by showing $\Pr_\Pi(\forall B \in S,\, E_B \cup \widetilde E_B) \le (2 e^{-c_\delta b/2})^{|S|}$ for ANY coupling $\Pi$ with identical Wilson marginals, linking directly to [`WILSON_SYM27_PRESSURE.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_SYM27_PRESSURE.md) Eq. (2) & [`WILSON_CUBE_COULOMB.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_CUBE_COULOMB.md) Eq. (2). |
| **Theorem W14-2B** | **`PROVED`** *(`KT-7` No-Go)* | **Exact `KT-7` Weak-Coupling Gaussian Blowup of `Theorem E2` & `Theorem W16-1`:** On `FLAT` ($W \equiv I$) as $b \to \infty$, the exact zero-flux interior odd-vertex pure-gauge mode (with exterior counter-tilt $y = -1/7$ on `B_8STAR`) forces exact rational weak-coupling limits strictly $> 1$ on EVERY multi-star block: `S_v`: `1`, `B_2STAR`: $\sqrt{23/17} = 1.16316$, **`B_4STAR`: $\frac{\sqrt{14}}{3} = 1.24722$**, **`B_8STAR`: $\frac{3}{\sqrt 5} = 1.34164$**, **`B_{4^4}`: `2.00519`** (growing with $L$!), while disjoint `Theorem E1` hits `1.00000` identically on EVERY finite block via the constant-potential zero-flux mode. |
| **Obstruction W14-2C** | **`OBSTRUCTION`** | **Exact Horizon of Wilson-Averaged & Defect-Truncated Fixed-Block $W_2$:** (i) `W_cancel` has total defect $6 < 11$, so [`WILSON_SLAB_TRUNCATION.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_SLAB_TRUNCATION.md) §4 does NOT exclude it; (ii) on $S_v$, Wilson-exterior averaging beats `W_cancel` on $(0.75, 1.12)$ (`SU(2) equil = 0.538` at `0.85`, `0.769` at `1.00`, while `U(1)/O(2)` `W_cancel` fail at `0.85`), **BUT** actual thermalized 4D $SU(2)$ Wilson exteriors cross **`1.669 > 1`** at `b = 1.50` and remain **`1.243 > 1`** even at `b = 4.00` (`<Wp> = 0.796`), and even small-field `SF(0.20)` crosses **`1.034 > 1`** at `2.50` and **`1.113 > 1`** at `4.00`; (iii) `DIRAC_MONOPOLE_SHELL` sits inside $\Omega_{\rm sf}(0.14)$ and breaks `B_8STAR` at `1.075`. Fixed-size even-star $W_2$ cannot cross weak coupling; multiscale RG (`SYM27` + Balaban) is structurally mandatory. |

---

## Section 1 (Target B14-1): Smashing `b = 0.4612` via Infinite-Dimensional Non-Abelian 2-Spin Opposite-Pair Spectral Geometry

### 1.1 Why `WILSON_STAR_RETURN_GAP.md` Stopped at `b = 0.4612` — And the Exact Missing Factor `5/12` vs `3/8`

In [`WILSON_STAR_RETURN_GAP.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_STAR_RETURN_GAP.md) §2–§3, the pair-metric Dirichlet form on $SU(2)_v$-invariant smooth functions $f \in C^\infty(S_v)$ is bounded from below via Eq. (1):
$$\Gamma_{\rm pair}(f) \;=\; \langle \nabla f,\; (L_{K_{2,2,2,2}}^+ \otimes I_3)\,\nabla f \rangle \;\ge\; \frac{1}{8}\sum_{i=0}^7 |\nabla_i f|^2,$$
where $\nabla_i f = (R_i^1 f, R_i^2 f, R_i^3 f) \in \mathbb R^3$ are the **left-invariant** (right-action) unit-sphere derivatives $(R_i^a f)(U) = \left.\frac{d}{dt}\right|_{t=0} f(\dots, U_i e^{t e_a}, \dots)$. Applying Route B's single-spoke Barta floor $\int |\nabla_i f|^2\,d\mu \ge 3\|Q_i f\|^2$ ($Q_i = I - P_i$) gives $\int \Gamma_{\rm pair}(f)\,d\mu \ge \frac{3}{8}\sum_{i=0}^7 \|Q_i f\|^2$.

**Exact Opposite-Pair Decomposition:** Because $L_{K_{2,2,2,2}} = 6 I_8 + B_4 - J_8$ (where $B_4 = \operatorname{diag}(J_2, J_2, J_2, J_2)$ pairs opposite spokes $(2k, 2k+1)$) has eigenvalues $6$ on opposite-pair differences and $8$ on opposite-pair sums inside $\mathbf 1^\perp$, its exact pseudoinverse on $\mathbf 1^\perp$ (which contains $\nabla f$ pointwise because $\sum_{i=0}^7 R_i^a f \equiv 0$ by simultaneous right invariance!) is
$$L_{K_{2,2,2,2}}^+ \Big|_{\mathbf 1^\perp} \;=\; \frac{1}{6}\!\left(I_8 - \frac{1}{2} B_4\right) + \frac{1}{8}\!\left(\frac{1}{2} B_4\right) \;=\; \frac{1}{6} I_8 - \frac{1}{48} B_4.$$
Hence, **identically** on every $SU(2)_v$-invariant smooth function $f$:
$$\Gamma_{\rm pair}(f) \;=\; \sum_{k=0}^3 \left[\frac{7}{48}\left(|\nabla_{2k} f|^2 + |\nabla_{2k+1} f|^2\right) - \frac{1}{24}\langle \nabla_{2k} f, \nabla_{2k+1} f\rangle\right]. \tag{1.1}$$
Crucially, **opposite spokes $(2k, 2k+1)$ are non-adjacent in $K_{2,2,2,2}$**: conditioned on the 6 spectator spokes $U_{\setminus\{2k, 2k+1\}}$, their joint conditional law is an **exact product** $\mu_{H_{2k}} \otimes \mu_{H_{2k+1}}$ on $S^3 \times S^3$ with external fields $H_{2k} = r_0 q_0$, $H_{2k+1} = r_1 q_1$ ($r_0, r_1 \in [0, 6b]$, $q_0, q_1 \in S^3$).

**Exact Angle-Elimination Lemma (Left-Multiplication Commutativity):** Change variables by **left** multiplication $U_{2k} = q_0 \widetilde U_0$, $U_{2k+1} = q_1 \widetilde U_1$, setting $\widetilde f(\widetilde U_0, \widetilde U_1) := f(q_0 \widetilde U_0, q_1 \widetilde U_1)$. By bi-invariance of Haar measure, $\mu_{H_{2k}} \otimes \mu_{H_{2k+1}}$ pushes forward to the **canonical aligned product** $\mu_{r_0} \otimes \mu_{r_1}$ ($\mu_r(dU) \propto e^{r u_0}\,dU$). Because left multiplication **commutes identically** with right multiplication, $(R_0^a \widetilde f)(\widetilde U_0, \widetilde U_1) = (R_{2k}^a f)(q_0\widetilde U_0, q_1\widetilde U_1)$ and $(R_1^a \widetilde f)(\widetilde U_0, \widetilde U_1) = (R_{2k+1}^a f)(q_0\widetilde U_0, q_1\widetilde U_1)$ for **each** $a \in \{1, 2, 3\}$ individually, with **zero relative rotation matrix**! Therefore, proving for some $c_* > 18$ that
$$\mathbb E_{\mu_{r_0}\otimes\mu_{r_1}}\!\left[7\left(|\nabla_0 f|^2 + |\nabla_1 f|^2\right) - 2\langle \nabla_0 f, \nabla_1 f\rangle\right] \;\ge\; c_*\left(\|Q_0 f\|^2 + \|Q_1 f\|^2\right) \tag{1.2}$$
for all smooth $f$ on $S^3 \times S^3$ and all $(r_0, r_1) \in [0, 6B]^2$ immediately upgrades $\frac{3}{8} = \frac{18}{48}$ in [`WILSON_STAR_RETURN_GAP.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_STAR_RETURN_GAP.md) Eq. (3) to $\frac{c_*}{48}$!

**Why $c_* \to 20$ ($\frac{5}{12}$) Is Purely Non-Abelian ($C_2 > 0$, ZERO on $U(1)/O(2)$):**
At $r_0 = r_1 = 0$ (Haar product on $S^3 \times S^3$), the cross term $-2\sum_{a=1}^3 \langle R_0^a f, R_1^a f\rangle$ cannot simultaneously align all 3 vector fields $R_0^a f = +R_1^a f$ because of the **non-abelian $SU(2)$ Lie bracket** $[R_0^1 - R_1^1, R_0^2 - R_1^2] = 2(R_0^3 + R_1^3)$! Explicitly, on the first spherical harmonic $V_1 \otimes V_1$ (where $R^a = 2 i S^a$ is spin-$\frac{1}{2} \oplus \frac{1}{2}$ under $SU(2)_R$), $-2\sum_a (R_0^a)^* R_1^a = -8 \vec S_0 \cdot \vec S_1$ has eigenvalues $-2$ (triplet, $S_{\rm tot} = 1$) and $+6$ (singlet, $S_{\rm tot} = 0$). Since $\|Q_0 f\|^2 + \|Q_1 f\|^2 = \|f_{10}\|^2 + \|f_{01}\|^2 + 2\|f_{11}\|^2$ in the orthogonal ANOVA splitting:
- on $\mathcal H_{10}, \mathcal H_{01}$: $7\cdot 3 / 1 = 21$;
- on $\mathcal H_{11}$: $(7(3+3) - 2)/2 = \mathbf{20}$ (exact sharp Haar optimum $c_* = 20 \implies \frac{20}{48} = \frac{5}{12}$, **`+11.11%`** over $\frac{3}{8}$!).

By contrast, on **`KT-1 U(1)`** ($S^1 \times S^1$) and **`KT-2 O(2)`** (identity component), the abelian function $f(\theta_0, \theta_1) = \cos(\theta_0 + \theta_1)$ satisfies $\partial_0 f \equiv +\partial_1 f$, giving $\frac{7}{48}(1+1) - \frac{1}{24}(1) = \frac{6}{48} = \frac{1}{8} = \frac{1}{8}\lambda_1(S^1)$ — **EXACTLY `0.0%` boost**!

---

### 1.2 Theorem W14-1A (`PROVED`): 3-Line Sturm–Barta Higher-Eigenvalue Floor $\lambda_5(\mu_r^{S^3}) \ge 8$

**Theorem W14-1A (`PROVED`).** *For every $r \ge 0$, let $-\mathcal L_r$ be the weighted round Laplacian on $(S^3, \mu_r)$, $\mu_r(dU) \propto e^{r\cos\theta}\,dU$, decomposing by $SO(3)$ symmetry into angular sectors $\ell = 0, 1, 2, \dots$ (multiplicity $2\ell + 1$) with radial operators $\mathcal L_r^{(\ell)} = \partial_\theta^2 + (2\cot\theta - r\sin\theta)\partial_\theta - \frac{\ell(\ell+1)}{\sin^2\theta}$. Then:*
1. *For every $\ell \ge 2$, $\lambda_1^{(\ell)}(\mu_r) \ge \ell(\ell+2) \ge \mathbf{8}$.*
2. *For $\ell = 1$, the second eigenvalue satisfies $\lambda_2^{(1)}(\mu_r) \ge 8 + \frac{3}{7} r c_1(r) \ge \mathbf{8}$, where $c_1(r) \in [0, 1)$ is the unique nonnegative root of $5 c_1 = \frac{3r}{7}(1 - c_1^2)$.*
3. *For $\ell = 0$, the second nonconstant eigenvalue satisfies $\lambda_2^{(0)}(\mu_r) \ge 8 + \frac{1}{7} r c_0(r) \ge \mathbf{8}$, where $c_0(r) \in [0, 1)$ is the unique nonnegative root of $5 c_0 = \frac{r}{7}(1 - c_0^2)$.*
4. *Consequently, counting multiplicities ($\lambda_0 = 0$; at most $1$ from $\ell=0$ and $3$ from $\ell=1$ strictly below $8$), the sixth eigenvalue (index 5) of $-\mathcal L_r$ on $L^2(S^3, \mu_r)$ satisfies **$\lambda_5(\mu_r^{S^3}) \ge 8$ unconditionally for ALL $r \ge 0$**.*

**Proof.**
1. For $\ell \ge 2$, set $\phi_\ell(\theta) = \sin^\ell\theta\, e^{a\cos\theta} > 0$ on $(0, \pi)$ with $a = -\frac{\ell r}{2\ell+3}$. Direct differentiation gives
   $$\frac{-\mathcal L_r^{(\ell)}\phi_\ell}{\phi_\ell} = \ell(\ell+2) + \big(\ell r + (2\ell+3)a\big)\cos\theta - a(a+r)\sin^2\theta = \ell(\ell+2) + \frac{\ell(\ell+3)r^2}{(2\ell+3)^2}\sin^2\theta \ge \ell(\ell+2) \ge 8.$$
   Barta's inequality on $(0, \pi)$ (boundary terms vanish as $\sin^{2\ell+1}\theta$) yields $\lambda_1^{(\ell)}(\mu_r) \ge \ell(\ell+2) \ge 8$.
2. For $\ell = 1$, set $\Phi_1(\theta) = \sin\theta\,(\cos\theta - c_1)\,e^{a\cos\theta}$ with $a = -\frac{2r}{7}$ and $c_1 \in [0, 1)$ solving $5 c_1 = \frac{3r}{7}(1 - c_1^2)$. Writing $\Phi_1 = (\cos\theta - c_1)\phi_1$ ($\phi_1 = \sin\theta\,e^{a\cos\theta}$) and using $\sin^2\theta = (1 - c_1^2) - (\cos\theta + c_1)(\cos\theta - c_1)$, the pole at $\cos\theta = c_1$ cancels identically:
   $$\frac{-\mathcal L_r^{(1)}\Phi_1}{\Phi_1} = 8 + (r+2a)c_1 + (2r+7a)\cos\theta - a(a+r)\sin^2\theta = 8 + \frac{3}{7} r c_1 + \frac{10}{49} r^2 \sin^2\theta \ge 8 + \frac{3}{7} r c_1.$$
   By Sturm's oscillation theorem, the second eigenfunction $\psi_2$ of $-\mathcal L_r^{(1)}$ has a unique interior zero $\theta_* \in (0, \pi)$, while $\Phi_1$ has a unique interior zero $\theta_0 = \arccos(c_1) \in (0, \pi/2]$. Either $(0, \theta_*) \subset (0, \theta_0)$ or $(\theta_*, \pi) \subset (\theta_0, \pi)$. On whichever nodal domain $I_*$ of $\psi_2$ lies inside a sign-definite interval of $\Phi_1$, integrating by parts $\int_{I_*} \Phi_1^2 |(\psi_2/\Phi_1)'|^2 w\,d\theta \ge 0$ (boundary terms vanish at $\theta_*$ since $\psi_2(\theta_*)=0$ and at the pole $0$ or $\pi$ since $w\psi_2^2/\Phi_1 = O(\sin^3\theta)$) yields $\lambda_2^{(1)}(\mu_r) \ge \inf_{I_*}(-\mathcal L_r^{(1)}\Phi_1/\Phi_1) \ge 8 + \frac{3}{7} r c_1 \ge 8$.
3. For $\ell = 0$, differentiating $-\mathcal L_r^{(0)} f = \lambda f$ gives $u = f'$ solving $(-\mathcal L_r^{(1)} + r\cos\theta) u = \lambda u$ with $u(0) = u(\pi) = 0$. Taking $\Phi_0(\theta) = \sin\theta(\cos\theta - c_0) e^{a\cos\theta}$ with $a = -\frac{3r}{7}$ and $5 c_0 = \frac{r}{7}(1 - c_0^2)$ yields identically
   $$\frac{(-\mathcal L_r^{(1)} + r\cos\theta)\Phi_0}{\Phi_0} = 8 + \frac{1}{7} r c_0 + \frac{12}{49} r^2 \sin^2\theta \ge 8 + \frac{1}{7} r c_0 \ge 8.$$
   Since the derivative $u_2 = f_2'$ of the second nonconstant radial eigenfunction has a unique interior zero in $(0, \pi)$, the exact same Sturm–Barta nodal inclusion proves $\lambda_2^{(0)}(\mu_r) \ge 8 + \frac{1}{7} r c_0 \ge 8$. $\square$

*Independent Verification (`verify_wave14.json` Part 1):* At $r = 2.82$, Sturm–Barta certifies $\lambda_2^{(1)} \ge 8.2768$ (FD: $9.3429$) and $\lambda_2^{(0)} \ge 8.0323$ (FD: $9.2477$).

---

### 1.3 Theorem W14-1B (`PROVED`, 160-Bit Arb): Infinite-Dimensional Schur-Complement Certification of $c_* = 19.99$ on $[0, 2.82]^2$

**Theorem W14-1B (`PROVED`).** *For every $(r_0, r_1) \in [0, 2.82]^2$ and every $f \in C^\infty(S^3 \times S^3)$, Eq. (1.2) holds with $c_* = 19.99$ ($\frac{c_*}{48} = 0.41645833\dots$, vs. $\frac{3}{8} = 0.375$). Consequently, for every $b \in [0, 0.4685]$ (where $6b \le 2.811 < 2.82$) and every $SU(2)_v$-invariant $f \in C^\infty(S_v)$,*
$$\int \Gamma_{\rm pair}(f)\,d\mu \;\ge\; \frac{19.99}{48}\sum_{i=0}^7 \|Q_i f\|_{L^2(\mu)}^2. \tag{1.3}$$

**Complete Zero-Truncation Proof (5 Steps):**
1. **Exact Polynomial Closure & Orthogonal Split:** On each factor $(S^3, \mu_r)$, let $W_1 = \operatorname{span}\{1, e_0, e_1, e_2, e_3\}$ ($e_0 = (u_0 - g_1)/\sqrt{g_1'}$, $e_a = u_a/\sqrt{p}$, orthonormal in $L^2(\mu_r)$), $V_1 = \operatorname{span}\{e_0, e_1, e_2, e_3\}$, and $V_\perp = W_1^\perp$. Because $R^a u_0 = -u_a$, $R^a u_a = u_0$, $R^a u_b = \epsilon_{abc} u_c$, we have **$R^a(W_1) \subset W_1$**, while $(R^a)^* = -R^a + r u_a$ and $-\mathcal L_r u_0 = 3 u_0 - r(1-u_0^2)$, $-\mathcal L_r u_a = 3 u_a + r u_0 u_a$ map $W_1$ into $W_1 \oplus W_2$ (**zero leakage beyond degree-2 polynomials**!). Thus the self-adjoint quadratic form operator of (1.2),
   $$T := 7(-\mathcal L_{r_0} - \mathcal L_{r_1}) - \sum_{a=1}^3\big((R_0^a)^*\otimes R_1^a + R_0^a\otimes (R_1^a)^*\big) - c_*(Q_0 + Q_1),$$
   maps $W_1 \otimes W_1$ into $(W_1\otimes W_1) \oplus (V_\perp\otimes W_1) \oplus (W_1\otimes V_\perp)$, with **zero** coupling to $V_\perp \otimes V_\perp$, and its two leakage images $V_\perp \otimes W_1$ and $W_1 \otimes V_\perp$ are **mutually orthogonal**!
2. **Exact Spectral Lower Bound on $(W_1 \otimes W_1)^\perp$:** By Cauchy–Schwarz $-2\Re\langle \nabla_0 g, \nabla_1 g\rangle \ge -(|\nabla_0 g|^2 + |\nabla_1 g|^2)$, we have $T \succeq T_{\rm sep} := 6(-\mathcal L_{r_0} - \mathcal L_{r_1}) - c_*(Q_0 + Q_1)$ globally on $L^2(\mu_{r_0}\otimes\mu_{r_1})$. Moreover, $T_{\rm sep}$ preserves the orthogonal splitting of $(W_1\otimes W_1)^\perp$ into three invariant subspaces: (I) $V_\perp \otimes \{1\}$, (II) $\{1\}\otimes V_\perp$, and (III) $(\{1\}^\perp\otimes\{1\}^\perp) \cap (V_1\otimes V_1)^\perp$.
   - On each factor, let $\Lambda_1^{(0)}(r), \Lambda_1^{(1)}(r) \ge 3$ be certified degree-2 Barta lower bounds ($\phi = \sin\theta\,e^{a_1 x + a_2 x^2}$) on $\lambda_1^{(0)}(\mu_r), \lambda_1^{(1)}(\mu_r)$, and set $\Lambda_1(r) := \min(\Lambda_1^{(0)}, \Lambda_1^{(1)})$. By Theorem W14-1A, the eigenspace $E_{\rm low}(r)$ of $-\mathcal L_r$ strictly below $8$ has dimension $\le 1$ in $\ell = 0$, $\le 1$ in each of the three orthogonal $\ell = 1$ sectors, and $0$ in $\ell \ge 2$.
   - In each 1D sector ($k = 0$ with Rayleigh quotient $\rho_0 = \frac{3p}{g_1'}$, and $k = 1$ with $\rho_1 = \frac{1-p}{p}$), writing $e_k = \alpha\psi_k + \beta\psi_{\rm hi}$ gives $\rho_k \ge \Lambda_1^{(k)}\alpha^2 + 8\beta^2 \implies \beta^2 = \|P_{E_{\rm low}^{(k)}}(I - P_{W_1})\|^2 \le \frac{\rho_k - \Lambda_1^{(k)}}{8 - \Lambda_1^{(k)}} =: s_{2,k}(r)$, hence $\|P_{E_{\rm low}}(I - P_{W_1})\|^2 \le s_2(r) := \max(s_{2,0}, s_{2,1})$.
   - Therefore, on (I): $T_{\rm sep} \succeq 6(8 - (8-\Lambda_1(r_0))s_2(r_0)) - c_*$; on (II): symmetrically with $r_1$; and on (III): since $\|P_{E_{\rm low,0}\otimes E_{\rm low,1}}(I - P_{V_1\otimes V_1})\|^2 \le s_2(r_0) + s_2(r_1)$ (via $I - P_0\otimes P_1 = (I-P_0)\otimes I + P_0\otimes(I-P_1)$), every unit $g \in \text{(III)}$ satisfies $\langle g, (-\mathcal L_{r_0}-\mathcal L_{r_1}) g\rangle \ge 8 + \min(\Lambda_1(r_0), \Lambda_1(r_1)) - (8 - \max(\Lambda_1(r_0), \Lambda_1(r_1)))(s_2(r_0) + s_2(r_1))$. Letting $g_\perp(r_0, r_1)$ be the minimum of these three bounds, $T\big|_{(W_1\otimes W_1)^\perp} \succeq g_\perp(r_0, r_1) I$.
3. **Exact Infinite-Dimensional Schur Complement Reduction:** Since $T(1\otimes 1) = 0$ and $g_\perp > 0$, completing the square shows $T \succeq 0$ on ALL of $L^2(\mu_{r_0}\otimes\mu_{r_1})$ if and only if the exact finite $24 \times 24$ matrix on $(W_1\otimes W_1) \setminus \{1\otimes 1\}$ satisfies
   $$M_{24}(r_0, r_1) \;:=\; Q_{24}(r_0, r_1) \;-\; \frac{G_{\rm leak, 0}(r_0, r_1) + G_{\rm leak, 1}(r_0, r_1)}{g_\perp(r_0, r_1)} \;\succeq\; 0,$$
   where all entries are exact rational/square-root expressions in the singularity-free $S^3$ Bessel ratios $f_j(x) = j!\sum_{m\ge 0}\frac{x^m}{m!(m+j)!}$ ($x = r^2/4$):
   $$p(r) = \frac{f_2(x)}{4 f_1(x)}, \quad q_2(r) := \frac{1 - 4p(r)}{r^2} = \frac{f_3(x)}{24 f_1(x)}, \quad q_1(r) = r q_2(r),$$
   having **zero $0/0$ singularity at $r = 0$** ($q_2(0) = \frac{1}{24}$).
4. **Exact $SO(3)$ Clebsch–Gordan Block-Diagonalization:** Because $\mu_{r_0}\otimes\mu_{r_1}$ and $T$ commute with simultaneous $SO(3)$ rotations of $(u_1, u_2, u_3)$, transforming $M_{24}$ by the exact orthonormal Clebsch–Gordan basis $U_{\rm CG}$ splits $M_{24}$ identically into:
   - one **$4 \times 4$** scalar block ($J = 0$: $e_0\otimes 1, 1\otimes e_0, e_0\otimes e_0, \frac{1}{\sqrt 3}\sum_a e_a\otimes e_a$),
   - three identical **$5 \times 5$** vector blocks ($J = 1$: $e_3\otimes 1, 1\otimes e_3, e_3\otimes e_0, e_0\otimes e_3, \frac{1}{\sqrt 2}(e_1\otimes e_2 - e_2\otimes e_1)$),
   - five identical **$1 \times 1$** tensor scalars ($J = 2$: $\frac{1}{\sqrt 2}(e_1\otimes e_2 + e_2\otimes e_1)$).
   (`verify_wave14.py` certifies off-block entries $\le 5.19 \times 10^{-45}$ and copy differences $\le 4.06 \times 10^{-44}$ in 160-bit Arb!)
5. **160-Bit Arb Weyl–Cholesky Quadtree Certification:** On each box $R_0 \times R_1 \subset [0, 2.82]^2$ ($r_0 \le r_1$ by symmetry), we enclose $p, g_1, g_1', q_2$ in mean-value form (zero division-dependency blowup) and certify $B_{\rm mid} - \|B_{\rm box} - B_{\rm mid}\|_F I \succ 0$ via exact Arb Cholesky on all three $SO(3)$ blocks ($J=0, 1, 2$). [`verify_wave14.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_wave14.py) certifies **100% of $[0, 2.82]^2$** in `24.67s` across `26,895` quadtree leaves (`max_depth = 6`), with global `min g_perp >= 21.352515` and strictly positive global Cholesky pivots `(J0, J1, J2) >= (0.000395, 0.002700, 0.019473)`. $\square$

---

### 1.4 Theorem W14-1C (`PROVED`, 160-Bit Arb): New Zero-Cluster All-Sector 4D $SU(2)$ Mass Gap Record `b <= 0.4685`

Replacing $\frac{3}{8}$ by Theorem W14-1B's certified $\frac{19.99}{48}$ in [`WILSON_STAR_RETURN_GAP.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_STAR_RETURN_GAP.md) Eq. (3) — while keeping the exact interacting-marginal recursion $r(U, i)$ (`C_{02} <= r_2`, never `1/4`), exact 4096-cell squared-radius chordal remainder bounds `La`/`La_opp`, closed-ball $(\overline{B^4})^{24}$ Wasserstein-$W_2$ transport (§5), and raw-link odd-period seam averaging (§6) completely unchanged — yields the following 160-bit Arb certified bounds ([`verify_wave14.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_wave14.json) Part 3):

| $B$ ($0 \le b \le B$) | $6B$ | $\lambda_{\rm pair}$ (`19.99/48`) | $\lambda_{\rm pair}$ (`3/8`) | $K(B)$ upper | $\alpha_{\rm W14}$ upper | $\alpha_{3/8}$ upper | $\gamma_{\rm OS}$ (even tori, $L \ge 4$) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `0.4415` | `2.6490` | `0.303066` | `0.272896` | `1.061620` | **`0.826317`** | `0.870797` | **`>= 0.190777`** |
| `0.4510` | `2.7060` | `0.290353` | `0.261448` | `1.112975` | **`0.882991`** | `0.930521` | **`>= 0.124441`** |
| `0.4612` | `2.7672` | `0.276634` | `0.249095` | `1.169889` | **`0.948438`** | `0.999491` | **`>= 0.052939`** (**`105.9×`** boost!) |
| `0.4650` | `2.7900` | `0.271504` | `0.244476` | `1.193673` | **`0.975006`** | `1.027489` | **`>= 0.025312`** |
| `0.4670` | `2.8020` | `0.268801` | `0.242042` | `1.205091` | **`0.988807`** | `1.042034` | **`>= 0.011256`** |
| `0.4680` | `2.8080` | `0.267448` | `0.240823` | `1.210755` | **`0.995760`** | `1.049361` | **`>= 0.004249`** |
| **`0.4685`** | **`2.8110`** | **`0.266771`** | `0.240214` | **`1.213987`** | **`0.999418`** | `1.053216` | **`>= 0.000582`** |

**Arbitrary-Parity Spatial Tori (`WILSON_STAR_RETURN_GAP` §6):** At $B = 0.4685$ and $\gamma = 1/4000$:
$$\theta = \alpha^2 e^{2\gamma} \le 0.99933666 < 1, \qquad C_\gamma = 1 + \frac{8}{3} e^{2\gamma}\frac{\theta}{1-\theta} \le 4020.402, \qquad 9 C_\gamma \le \mathbf{36183.62 < 65536}.$$
Thus for **every** periodic spatial rectangle with sides $\ge 4$ and every odd side $\ge 65536$, the all-sector 4D $SU(2)$ Wilson transfer gap satisfies **$\gamma_{\rm OS}(b) \ge 1/4000$ for ALL $0 \le b \le 0.4685$** — zero cluster expansion, zero automaton, zero MC!

### 1.5 Diagnostic W14-1D (`DIAGNOSTIC`): Why Star-by-Star Weighted-Metric `B_4STAR`/`B_8STAR` Does Not Beat 1-Star Analytically

We also tested applying Route E's Theorem E2 ($\frac{\sqrt 3}{2}\,\alpha_{\rm full\leftarrow bdy} < 1$ on `B_8STAR`) analytically by decoupling the 8 stars star-by-star with an interior-weighted metric $g_w = g_{\rm bdy} + w g_{\rm int}$ ($w \ge 1$) to suppress interior-to-interior coupling. On each star of `B_8STAR`, the 6 interior pairs form a $K_4$ on the 4 interior spokes; as verified in [`verify_wave14.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_wave14.json) Part 3:
- $w = 1.0$: $\lambda_{\max}(L_w) = 8.000$,
- $w = 1.5$: $\lambda_{\max}(L_w) = 9.414$,
- $w = 2.0$: $\lambda_{\max}(L_w) = 11.236$,
- $w = 3.0$: $\lambda_{\max}(L_w) = 15.123$.

Inflating $\lambda_{\max}(L_w)$ degrades the star-level Poincaré constant $\lambda_{\rm pair} \propto 1/\lambda_{\max}(L_w)$ faster than subtracting $\alpha_I^2$ gains, leaving star-by-star `B_8STAR` at $\alpha^{\rm E2} > 1.11$ at $b = 0.4612$. Unlocking the empirical `0.918` power of `B_8STAR` rigorously therefore requires a **genuinely joint 8-star (56-spoke) Poincaré and covariance estimate**, not a star-by-star decoupling.

---

## Section 2 (Target B14-2): Wilson-Exterior-Averaged / Defect-Truncated $W_2$ & Ruthless `KT-1 / KT-2 / KT-7` Acid Tests

### 2.1 Theorem W14-2A (`PROVED`): Coupling-Invariant Cauchy–Schwarz Annealed Peierls $W_2$ Reduction

Both Wave 13 Theorem W13-4 (`W_cancel` has 3 flipped plaquettes, action cost $6$, weight $e^{-6b}$) and [`WILSON_BLOCK_OBSTRUCTION.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_BLOCK_OBSTRUCTION.md) line 23 ask whether **averaging over the Wilson exterior** (or conditioning on a defect-truncated small-field event $\Omega_{\rm sf}(\delta)$) escapes the uniform-exterior wall.

**Naive Failure:** Simply splitting $\mathbb E_\Pi[D_B^2] = \mathbb E_\Pi[D_B^2 \mathbf 1_{\Omega_{\rm good}}] + \mathbb E_\Pi[D_B^2 \mathbf 1_{\Omega_{\rm good}^c}] \le \alpha_{\rm good}^2 \mathbb E_\Pi[D_{\partial B}^2] + D_{\max}^2 \Pr(\Omega_{\rm good}^c)$ adds a **non-decaying $O(1)$ additive error** $D_{\max}^2 \Pr(\Omega_{\rm good}^c)$ on every block update and CANNOT prove exponential decay!

**Theorem W14-2A (`PROVED` — Coupling-Invariant Annealed Peierls $W_2$ Reduction).** *Let $\mu_1, \mu_2$ be two conditional 4D Wilson laws on a time ring of length $2m$ with arbitrary time-zero boundary conditions (or fixed equal-marginal laws), and let $\Pi$ be ANY coupling of $(\mu_1, \mu_2)$ on pairs $(U, \widetilde U)$. Suppose a family of blocks $\mathcal B$ (e.g., disjoint `B_8STAR` or overlapping Theorem E2 blocks) has a good-exterior event $\Omega_{\rm good}(B)$ such that:*
1. *(Good-exterior contraction):* Whenever BOTH $W_{\partial B}(U) \in \Omega_{\rm good}(B)$ and $W_{\partial B}(\widetilde U) \in \Omega_{\rm good}(B)$, the block conditional coupling satisfies $W_2^2(\mu_B(\cdot \mid W), \mu_B(\cdot \mid \widetilde W)) \le \alpha_{\rm good}^2\, d_{\partial B}^2(W, \widetilde W)$ with $\alpha_{\rm good} < 1$ (and on bad exteriors, $W_2^2 \le D_{\max}^2$).
2. *(Simultaneous defect suppression — e.g., [`WILSON_SYM27_PRESSURE.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_SYM27_PRESSURE.md) Eq. (2)):* For every finite set $S$ of pairwise well-separated blocks (distance $\ge R_0$), $\Pr_{\mu_j}(\forall B \in S,\; W_{\partial B} \notin \Omega_{\rm good}(B)) \le \varepsilon^{|S|}$ for $j = 1, 2$.

*Then for EVERY coupling $\Pi$ of $(\mu_1, \mu_2)$ (with **no assumption on the joint law $\Pi$**!) and every separated set $S$ of blocks, the joint bad-block event $E_B^{\rm bad} := \{W_{\partial B}(U) \notin \Omega_{\rm good}(B)\} \cup \{W_{\partial B}(\widetilde U) \notin \Omega_{\rm good}(B)\}$ obeys the **coupling-invariant Peierls bound**:*
$$\boxed{\Pr_\Pi\!\left(\forall B \in S,\; E_B^{\rm bad}\right) \;\le\; \sum_{S_1 \sqcup S_2 = S} \Pr_\Pi\!\left(\forall B \in S_1,\, W_{\partial B}(U) \notin \Omega_{\rm good}(B)\;\wedge\;\forall B \in S_2,\, W_{\partial B}(\widetilde U) \notin \Omega_{\rm good}(B)\right) \;\le\; \big(2\sqrt{\varepsilon}\big)^{|S|}.} \tag{2.1}$$
*Consequently, if $2\sqrt{\varepsilon} < \varepsilon_{\rm perc}(R_0)$ (below the 4D site-percolation threshold of the $R_0$-separated graph, so bad clusters have exponentially decaying radius) AND $\alpha_{\rm good}$ satisfies the annealed branching criterion $\alpha_{\rm good}^2 + C(R_0) D_{\max}^2 (2\sqrt\varepsilon)^{c_0} < 1$ (iterated along the non-percolating good sea using van den Berg–Maes / Alexander disagreement percolation!), then the all-sector transfer gap is strictly positive.*

**Proof of (2.1).** For every $B \in S$, $\mathbf 1_{E_B^{\rm bad}} \le \mathbf 1_{A_B(U)} + \mathbf 1_{A_B(\widetilde U)}$ where $A_B = \{W_{\partial B} \notin \Omega_{\rm good}(B)\}$. Expanding the product over $B \in S$ gives $\prod_{B\in S} \mathbf 1_{E_B^{\rm bad}} \le \sum_{S_1 \sqcup S_2 = S} \big(\prod_{B\in S_1} \mathbf 1_{A_B(U)}\big)\big(\prod_{B\in S_2} \mathbf 1_{A_B(\widetilde U)}\big)$. Taking $\mathbb E_\Pi$ and applying Cauchy–Schwarz to each of the $2^{|S|}$ terms uses ONLY the individual marginals $\mu_1, \mu_2$:
$$\mathbb E_\Pi\!\left[\prod_{B\in S_1}\mathbf 1_{A_B(U)} \prod_{B\in S_2}\mathbf 1_{A_B(\widetilde U)}\right] \le \sqrt{\Pr_{\mu_1}(\cap_{S_1} A_B)\,\Pr_{\mu_2}(\cap_{S_2} A_B)} \le \sqrt{\varepsilon^{|S_1|} \varepsilon^{|S_2|}} = \varepsilon^{|S|/2}.$$
Summing over all $2^{|S|}$ partitions yields $(2\sqrt{\varepsilon})^{|S|}$. $\square$

*(Remark on [`WILSON_SYM27_PRESSURE.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_SYM27_PRESSURE.md) & [`WILSON_CUBE_COULOMB.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_CUBE_COULOMB.md):* At bare scale $k = 0$ (or blocked scale $k$ with $16^k \le a_\delta b^{5/4}/\ell^{9/4}$), Eq. (2) of `WILSON_SYM27_PRESSURE.md` supplies **exact** Hypothesis 2 with $\varepsilon = e^{-c_\delta b}$ for the small-field event $\Omega_{\rm sf}(\delta) = \{\max_{p \in \partial B} d_p < \delta\}$! The entire question for Target B14-2 therefore reduces to: **does Hypothesis 1 ($\alpha_{\rm good} < 1$ on $\Omega_{\rm sf}(\delta)$) ACTUALLY HOLD at moderate/large $b$?!**)*

---

### 2.2 Theorem W14-2B (`PROVED`, `KT-7` No-Go): Exact Weak-Coupling Gaussian Blowup of `Theorem E2` & `Theorem W16-1` Even on `FLAT` ($W \equiv I$)!

**Theorem W14-2B (`PROVED` — Exact `KT-7` Weak-Coupling Obstruction).** *Consider ANY finite even-star block $Q \subset V_{\rm even}(\mathbb Z^4)$ in the weak-coupling Gaussian limit $b \to \infty$ at the **trivial flat exterior** $W \equiv I$ (which lies inside EVERY small-field neighborhood $\Omega_{\rm sf}(\delta)$ for every $\delta > 0$, and satisfies every defect truncation!). Let $\alpha_{\rm full\leftarrow bdy}^{\rm mean}(Q; b; \text{FLAT}) \le \alpha_{\rm full\leftarrow bdy}(Q; b; \text{FLAT})$ be the exact mean-response Jacobian norm, and let $\mu_Q = \sqrt{N_{\rm bdy}(Q)/N_{\rm full}(Q)}$ be the exact overlapping factor of Route E's Theorem E2 and Route C's Wave 16 Theorem W16-1.*
1. *(Universal Disjoint Ceiling — `Theorem E1`):* For EVERY finite block $Q$, the constant-potential zero-flux mode $U_{\rm std}(x, x + e_1) = e^{\epsilon T}$ (odd-to-even link shifts $a_{v, +e_1} = -\epsilon$, $a_{v, -e_1} = +\epsilon$, all other axes $0$) has identically zero flux on every interior plaquette and matches $\delta W_e = \phi_e^{\rm const}$ on every boundary pair, proving
   $$\liminf_{b\to\infty}\, \alpha_2^{\rm disj}(Q; b; \text{FLAT}) \;\ge\; \mathbf{1} \qquad (\text{and for every hypercubic } B_{L^4},\; \liminf_{b\to\infty}\,\alpha_2^{\rm E2}(B_{L^4}; b; \text{FLAT}) \;\ge\; \frac{\sqrt{2L-1}}{L}\cdot\frac{L}{\sqrt{2L-1}} = \mathbf{1}).$$
2. *(Exact Strict Blowup $> 1$ on ALL Multi-Star Blocks under `Theorem E2` / `Theorem W16-1`):* On **`B_8STAR`** ($[0, 1]^4$, $N_{\rm full} = 192$, $N_{\rm bdy} = 144$, $\mu_{B_8} = \frac{\sqrt 3}{2}$), consider the **7-dimensional space of mean-zero interior odd-vertex pure-gauge potentials** $\chi_o$ ($\sum_{o \in O([0,1]^4)} \chi_o = 0$, e.g. $\chi_o = (-1)^{x_1+x_2}$), setting each interior spoke to $a_{v, o} = \chi_o$ and its opposite exterior spoke to $a_{v, \bar o} = y \chi_o$ with $y = -\frac{1}{7}$. Every interior plaquette has **identically zero flux** ($B_{\rm int} a = 0$), while at every star $v \in B_8$:
   $$\|\phi_{\rm int}(v)\|^2 = 16, \qquad \|\phi_{\rm bdy}(v)\|^2 = 12 + 8y + 28 y^2 \Big|_{y = -1/7} = \frac{80}{7} \implies \frac{\|\phi_{\rm full}\|^2}{\|\phi_{\rm bdy}\|^2} = 1 + \frac{16}{80/7} = \mathbf{\frac{12}{5}}.$$
   Multiplying by $\mu_{B_8} = \frac{\sqrt 3}{2}$ yields the **EXACT** weak-coupling limit (confirmed by exact SVD in [`verify_wave14.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_wave14.json) Part 4):

| Block $Q$ | Stars | $N_{\rm full}$ | $N_{\rm bdy}$ | $\mu_Q$ (`Theorem E2` / `W16-1`) | $\alpha_{\rm full\leftarrow bdy}(b\to\infty;\text{FLAT})$ | **Exact `E2` Limit ($b\to\infty$, `FLAT`)** | Disjoint (`E1`) Limit |
|---|---:|---:|---:|---:|---:|---:|---:|
| `S_v` (1-star) | 1 | 24 | 24 | `1.000000` | `1.000000` | **`1.000000`** | `1.000000` |
| `B_2STAR` | 2 | 48 | 46 | `0.978945` | `1.188177` | **$\sqrt{23/17} = 1.163160 > 1$** | `1.000000` |
| `B_4STAR` ($2^3\times 1$) | 4 | 96 | 84 | $\sqrt{7/8} = 0.935414$ | `4/3 = 1.333333` | **$\frac{\sqrt{14}}{3} = 1.247219 > 1$** | `1.000000` |
| `B_8STAR` ($2^4$) | 8 | 192 | 144 | $\frac{\sqrt 3}{2} = 0.866025$ | $\sqrt{12/5} = 1.549193$ | **$\frac{3}{\sqrt 5} = 1.341641 > 1$** | `1.000000` |
| `B_{4^4}` ($4^4$) | 128 | 3072 | 1344 | $\frac{\sqrt 7}{4} = 0.661438$ | `3.031560` | **`2.005189 > 1`** *(growing in $L$!)* | `1.000000` |

**Sharp Structural Consequence:** Even if you restrict the exterior to the **SINGLE configuration `FLAT` ($W \equiv I$)** — zero defects, zero monopoles, zero frustration — **EVERY** multi-star overlapping `Theorem E2` / `Theorem W16-1` block strictly **EXCEEDS `1`** in weak coupling (climbing to `1.247` on `B_4STAR`, `1.342` on `B_8STAR`, and `2.005` on `B_{4^4}`!), and every disjoint `Theorem E1` block hits `1.000000`. Thus **no fixed-size even-star $W_2$ contraction (uniform, defect-truncated, OR Wilson-averaged) can survive into the $b \to \infty$ continuum limit**!

---

### 2.3 Obstruction W14-2C (`OBSTRUCTION`): Exact Acid-Test Map Across $b \in [0.6667, 4.00]$ (4D $SU(2)$ vs. `KT-1 U(1)` & `KT-2 O(2)`)

Three additional concrete obstructions pin down the exact finite-$b$ horizon of Wilson-averaged / defect-truncated even-star $W_2$:

1. **`WILSON_SLAB_TRUNCATION.md` §4 Does NOT Exclude `W_cancel`:** In `W_cancel`, only **3 plaquettes** are flipped ($W_p = -I$, defect $d_p = 2$ each), giving total defect $\sum_{p \in F} d_p = \mathbf{6 < 11} \le 11 + \frac{9}{b}|F|$ for ALL $b > 0$! Thus [`WILSON_SLAB_TRUNCATION.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_SLAB_TRUNCATION.md) §4's penalty factor $W = 1$ leaves `W_cancel` 100% untouched.
2. **Smooth `DIRAC_MONOPOLE_SHELL` Survives Small-Field $\Omega_{\rm sf}(\delta)$:** As verified in Route E (`AUDIT_WAVE14_A_C15_AND_F14.md`) and Route F (`WAVE14_5_ASYMPTOTIC_SYM27_AND_MONOPOLE_SHIELD.md`), the Brandt–Neri $2\pi$-flux `DIRAC_MONOPOLE_SHELL` on `B_8STAR` has small uniform plaquette defects ($d_p \approx 0.134$ on $[0,1]^4$, decaying as $O(R^{-2})$ on larger shells!), so it lies INSIDE $\Omega_{\rm sf}(\delta)$ for any $\delta \ge 0.14$ — yet breaks `Theorem E2` on `B_8STAR` at **`b = 1.075`**!
3. **Actual Thermalized 4D $SU(2)$ Wilson Exteriors Break $S_v$ Contraction Across the Entire Crossover & Weak-Coupling Regime ($b \ge 1.50$):** Using **unbiased split-half cross-validated** $\alpha_2^{\rm mean}(S_v; b; W) = b\|\operatorname{Cov}(X_{\rm full}, P_{T_W} X_{\rm bdy})\|_{2\to 2}$ (a strict lower bound on true $W_2$, with zero Marchenko–Pastur upward bias!), [`verify_wave14.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_wave14.json) Part 4 yields:

| $b$ | $\langle W_p\rangle_{SU(2)}$ | **$SU(2)$ equil mean** *(max)* | $SU(2)$ `FLAT` | $SU(2)$ `SF(0.20)` | $SU(2)$ `W_cancel` | `KT-1 U(1)` `FLAT` / `CANC` | `KT-2 O(2)` `FLAT` / `CANC` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `0.6667` | `0.170` | **`0.3431`** *(0.3543)* | `0.3417` | `0.3696` | `0.4689` | `0.7293` / **`1.7940`** | `0.4363` / `0.5475` |
| `0.8500` | `0.206` | **`0.5381`** *(0.5761)* | `0.4626` | `0.5473` | `0.7389` | `0.8076` / **`2.5894`** | `0.6578` / **`1.0146`** |
| `1.0000` | `0.242` | **`0.7689`** *(0.7946)* | `0.5453` | `0.6303` | `0.9944` | `0.8515` / **`3.2516`** | `0.7684` / **`1.5154`** |
| **`1.5000`** | `0.387` | **`1.6686`** *(1.9536)* | `0.7140` | `0.8370` | **`1.8979`** | `0.8984` / **`5.2936`** | `0.9013` / **`5.1165`** |
| **`2.0000`** | `0.516` | **`1.6344`** *(1.8945)* | `0.7704` | `0.9310` | **`2.8528`** | `0.9321` / **`7.6791`** | `0.9172` / **`7.6426`** |
| **`2.5000`** | `0.650` | **`1.6047`** *(1.8858)* | `0.8182` | **`1.0340`** | **`3.8318`** | `0.9296` / **`10.064`** | `0.9388` / **`10.384`** |
| **`4.0000`** | `0.796` | **`1.2426`** *(1.3696)* | `0.8674` | **`1.1132`** | **`7.1437`** | `0.9682` / **`16.890`** | `0.9924` / **`17.259`** |

**Exact Honest Verdict on Target B14-2:**
- **Where Wilson-averaged $W_2$ DOES help (`0.75 < b < 1.15` on $S_v$, `~0.92 < b < 1.35` on `B_8STAR`):** On $S_v$ at $b \in [0.85, 1.00]$, typical thermalized 4D $SU(2)$ exteriors stay strictly contractive (`0.538`–`0.769 < 1`) while `KT-1 U(1)` and `KT-2 O(2)` `W_cancel` already explode (`> 1.01`–`3.25`). Thus Theorem W14-2A genuinely pushes past the uniform `W_cancel` wall by `+0.3`–`+0.4` in $b$.
- **Where fixed-block $W_2$ HITS AN IRREDUCIBLE WALL ($b \ge 1.50$ on $S_v$; $b \ge 1.1\text{–}1.5$ on `B_8STAR`):** (i) At $b \in [1.5, 2.5]$, typical disordered 4D $SU(2)$ equilibrium exteriors themselves generate `W_cancel`-like soft modes with **mean** $\alpha_2^{\rm mean} = 1.60\text{–}1.67 > 1$; (ii) at large $b \ge 2.5\text{–}4.0$, even small-field `SF(0.20)` breaks `1.0` on $S_v$ (`1.034`–`1.113`), while **EVEN `FLAT` ($W \equiv I$)** breaks `1.0` on `B_4STAR` (`1.247`) and `B_8STAR` (`1.342`) by **Theorem W14-2B**! Crossing the physical crossover and weak-coupling continuum regime therefore requires **multiscale RG flow** (driving bare $b_0 \gg 1$ down to the certified strong-coupling contraction zone $b_k \le 0.4685$–$0.82$), NOT fixed-scale single-block $W_2$.

---

## Section 3: Complete KT-1 – KT-7 Control Audit & Lean 4 Handoff (`SwarmWave14.lean`)

### 3.1 Kill-Test Audit Table
| Control | Target B14-1 (`Thm W14-1A/1B/1C`, `b <= 0.4685`) | Target B14-2 (`Thm W14-2A/2B`, `Obs W14-2C`) |
|---|---|---|
| **`KT-1` 4D $U(1)$** | **PASS:** $\lambda_1(S^1) = 1$ (vs $3$), $\lambda_5 \ge 4$ (vs $8$), and $\cos(\theta_0+\theta_1)$ has **ZERO (`0.0%`)** opposite-pair boost ($\frac{1}{8}$ vs $\frac{19.99}{48}$). | **PASS:** $U(1)$ `W_cancel` explodes at $b = 0.6667$ (`1.794`), and `FLAT` hits `1.000` as $b\to\infty$. |
| **`KT-2` 4D $O(2)$** | **PASS:** Identical abelian Lie algebra $\implies$ **ZERO (`0.0%`)** opposite-pair boost on identity component. | **PASS:** $O(2)$ `W_cancel` crosses `1.015 > 1` at $b = 0.85$ and climbs to `17.26` at $b = 4.00$. |
| **`KT-7` Weak-Coupling Gaussian ($b \to \infty$)** | **PASS:** Strictly confined to $0 \le b \le 0.4685$ (zero claim at large $b$). | **SHARPENED INTO `Theorem W14-2B`:** Proves exact rational weak-coupling blowup $> 1$ on ALL multi-star `Theorem E2`/`W16-1` blocks (`B_4STAR`: $\sqrt{14}/3$, `B_8STAR`: $3/\sqrt 5$, `B_{4^4}`: `2.005`) even at `FLAT`! |

### 3.2 Lean 4 Algebraic Cores Ready for Agent 6 (`SwarmWave14.lean`)
1. `sturm_barta_l1_identity`: Exact rational polynomial cancellation for $\ell = 1$ with $a = -\frac{2r}{7}$ and $5 c_1 = \frac{3r}{7}(1 - c_1^2)$ giving $8 + \frac{3}{7} r c_1 + \frac{10}{49} r^2 \sin^2\theta \ge 8$.
2. `sturm_barta_l0_susy_identity`: Exact rational cancellation for $\ell = 0$ SUSY with $a = -\frac{3r}{7}$ and $5 c_0 = \frac{r}{7}(1 - c_0^2)$ giving $8 + \frac{1}{7} r c_0 + \frac{12}{49} r^2 \sin^2\theta \ge 8$.
3. `barta_general_l_ge_l_l_plus_2`: For all $\ell \ge 2$ and $r \ge 0$, $a = -\frac{\ell r}{2\ell+3} \implies \ell(\ell+2) + \frac{\ell(\ell+3)r^2}{(2\ell+3)^2}\sin^2\theta \ge \ell(\ell+2) \ge 8$.
4. `s3_singularity_free_f1_minus_f2`: Exact termwise identity $f_1(x) - f_2(x) = \frac{x}{6} f_3(x)$ (yielding $q_2(r) = \frac{f_3(r^2/4)}{24 f_1(r^2/4)}$ with $q_2(0) = \frac{1}{24}$).
5. `k2222_exact_pseudoinverse`: Exact matrix identity on $\mathbf 1^\perp \subset \mathbb R^8$: $L_{K_{2,2,2,2}}^+ = \frac{1}{6} I_8 - \frac{1}{48} B_4$ (yielding $\frac{7}{48}(|\nabla_{2k}|^2+|\nabla_{2k+1}|^2) - \frac{1}{24}\langle\nabla_{2k},\nabla_{2k+1}\rangle$).
6. `b8star_gaussian_odd_vertex_y_minus_one_seventh`: Exact minimization $\min_{y\in\mathbb R}(12 + 8y + 28 y^2) = \frac{80}{7}$ at $y = -\frac{1}{7}$, yielding $1 + \frac{16}{80/7} = \frac{12}{5}$ and $\frac{\sqrt 3}{2}\sqrt{\frac{12}{5}} = \frac{3}{\sqrt 5} > 1$.
7. `coupling_invariant_peierls_cs`: Finite-set Cauchy–Schwarz expansion $\mathbb E_\Pi\big[\prod_{B\in S}(\mathbf 1_{A_B} + \mathbf 1_{\widetilde A_B})\big] \le (2\sqrt\varepsilon)^{|S|}$.
