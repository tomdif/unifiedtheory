# Pillar 4 Outside-the-Box Attack Charter (Tracks Ω-1 through Ω-4)

**Date:** 24 December 2026 AST  
**Status:** ACTIVE SWARM DIRECTIVE (User-Approved)  
**Strict Constraints:** All writes confined to `mass_gap_swarm_20261221/`. Every proposed mechanism MUST pass **KT-1 (4D $U(1)$)** and **KT-2 (TRUE 4D $O(2) = U(1)\rtimes\mathbb Z_2$)** — failing strictly in the abelian Coulomb phase! Tag every result strictly `PROVED`, `PROVED CONDITIONALLY`, `OBSTRUCTION / NO-GO`, or `OPEN TARGET`.

---

## 0. Why Standard Attacks Stall & What Just Changed

Every standard strong-coupling (`0.822` HK / `0.610` W spin-foam; `0.642` HK zero-cluster) or weak-coupling (`sym27`, `ape2`) attack expands around either $b = 0$ (Haar) or $b = \infty$ (flat Gaussian) on an untwisted flat-product lattice $SU(2)^E$. Meanwhile, OpenAI's newly dropped **Zero-Moving-State Trilogy** (`#48 WILSON_TWO_LENGTH_FOLD`, `#49 WILSON_MOMENTUM_RETURN`, `#50 WILSON_DYADIC_MOMENTUM`, under Route E Wave 43 audit) strips the single-scale Millennium reduction down to **ONE cube with ZERO moving-state gap input**:
$$p_3(1/2, 1, 1) \le e^{-H}, \qquad G^0_{\mathbf 0}(1, 1, 1) \ge e^{-H/20}$$
(plus weak short-length log bound $F(x,x,x,x) \le C x^{-b}$).

To crack Pillar 4, we launch **four genuinely outside-the-box mathematical engines**, while avoiding two traps already caught and neutralized:
- **TRAP A (Lifshitz $z = 2$):** Local trial wavefunctional $f = \alpha \sum_p X_p$ gives an exact frustration-free parent Hamiltonian whose ground state is 3D Euclidean $SU(2)$ YM, *but* $|\nabla f|^2 \sim (D^* F)^2$ yields non-relativistic $\omega \sim k^2$ ($z = 2$), NOT Lorentz-invariant $z = 1$.
- **TRAP B (Disguised 2D $O(3)$ Sigma Model):** Fixing a small transverse width $m_0 = 2$ at weak $b_k \gg 1$ gives a 2D non-abelian tube whose mass gap $e^{-c m_0^2 b_k}$ is too small for $Q \ge Q_*$ AND equivalent in hardness to the open 2D $O(3)$ nonlinear sigma-model mass gap.

---

## 1. Track Ω-1 — Quotient Orbit-Space Lott–O'Neill Curvature + Continuous-Scale Polchinski / Stochastic Localization (Lead: Route B, Wave 20+)

- **Core Engine:** Replace discrete block-spin RG (`ape2` / `sym27`, plagued by rough saddles $V^-$ with $\operatorname{Hess} \le -21 b I$) with **Bauerschmidt–Bodineau–Dagallier (2024–2026)** continuous-scale **Polchinski / Stochastic Localization** ($\partial_t V_t = \frac12\Delta_{\dot C_t} V_t - \frac12|\nabla_{\dot C_t} V_t|^2$) run on the **physical Riemannian quotient orbit space** $\mathcal Q = SU(2)^E / SU(2)^V$ (using the gauge-covariant Yang–Mills / DeTurck heat flow).
- **Non-Abelian Curvature Sources (ALL identically `0` on $U(1)$ and $O(2)$!):**
  1. Ambient $S^3$ Ricci curvature $+\frac12 I$,
  2. **O'Neill Riemannian Submersion curvature** $+3 \sum_i \|A_H E_i\|^2 > 0$ from non-commuting horizontal lifts $[\tilde X, \tilde Y]^{\mathcal V} \neq 0$,
  3. **Orbit-volume / Weyl–Faddeev–Popov curvature** $-\frac12 \operatorname{Hess}_{\mathcal Q}\log\det'(-\Delta_U^{\rm adj})$ minus fiber second fundamental form.
- **Pilot Warning Already Caught (`task-1789`):** On $2^2, 3^2, 2^3, 2^4$ tori at $\sigma \in \{0.15, 0.35, 0.70\}$, the *unprojected* $\operatorname{Hess}_H(-\frac12\log\det'(-\Delta_U^{\rm adj}))$ alone is **negative** (`-0.908, -0.120, -0.032` on $2^4$). **First concrete test:** Compute the **EXACT full Lott–O'Neill horizontal Bakry–Émery Ricci tensor** (including $+3\|A_H\|^2$ and the exact fiber mean-curvature/second-fundamental-form tensor!) on $2^2, 2^3, 2^4$ lattices for $SU(2)$ vs $U(1)$ / $O(2)$, and test whether the *total* quotient curvature is positive and volume-uniform, or feeds a multiscale covariant Polchinski LSI!

---

## 2. Track Ω-2 — 3+1D Hamiltonian Coupled-Cluster $e^f$ (`WILSON_SPIN_GRADIENT`) + Finite-Patch Knabe / Gosset–Mozgunov Spectral Gap Criterion (Leads: Route C & Route D)

- **Core Engine:** OpenAI's newly certified `WILSON_SPIN_GRADIENT.md` (`FULL PASS` in Route E W42, `d_crit = 0.4048`, `4/g^2 <= 1.2712`) revealed an intrinsic **`3×` non-abelian Clebsch–Gordan variance reduction** ($\sum p_\ell t_\ell^2 = C_n C_m / 3$ vs $C_n C_m$ in $U(1)$) and linear weight growth $w_n \sim 2n$ vs quadratic $2n^2$ in $U(1)$.
- **Outside-the-Box Attacks:**
  1. **Local-to-Global Finite-Patch Gap (Knabe 1988 / Gosset–Mozgunov 2016 / Anshu 2020):** Decompose the Witten-conjugated (or bare) 3+1D $SU(2)$ Kogut–Susskind Hamiltonian $H = \sum_c H_c$ into gauge-invariant 3D cube/star patches $H_c$ (respecting Gauss's law at every vertex!). Compute the **exact local patch gap $\gamma_{\rm patch}(d)$** vs the Knabe/Gosset finite-size threshold $\gamma_{\rm crit}$ on $SU(2)$ vs $U(1)$ and $O(2)$ — does local-to-global patch certification leapfrog `d = 0.4048` into the 3+1D scaling window (`d ~ 1.5–4.0`)?
  2. **Higher-Order / Multi-Plaquette Spin-Network Coupled-Cluster (`f = f_1 + f_2 + f_3` + dressed vertex-bundle norm):** Push `WILSON_SPIN_GRADIENT` beyond `d = 0.4048`, AND test whether the spin-network projective norm lifts cleanly to the **discrete-time 4D Heat-Kernel transfer operator** $T = e^{-\frac{1}{2b}H_0} e^{b V} e^{-\frac{1}{2b}H_0}$!

---

## 3. Track Ω-3 — Action-Space Optimization in the Transfer-Positive Cone to Clear Bhanot–Creutz Fisher Zeros Out of the AF Strip (Leads: Route C, Route D, Route F)

- **Core Engine:** The Clay Millennium Problem allows *any* reflection-positive lattice action in the 4D $SU(2)$ Yang–Mills universality class. Pure Wilson ($b_A = 0$) walks straight past the non-universal **Bhanot–Creutz critical endpoint** $(b_F^*, b_A^*) \approx (1.5, +0.9)$, pinching complex Fisher zeros down to $\Im z \approx 0.15\text{--}0.25 \ll h_{\rm AF} = 0.5836$ (`32.1×` flat-strip dipole wall!).
- **Pilot Warning Already Caught (`task-1787`):** Naive negative adjoint $b(X_{1/2} - \lambda X_1)$ shrinks $b_{\rm cont} = (1 - \frac{8}{3}\lambda)b$ (`0.656 -> 0.575`) and turns $a_{3/2} < 0$ by $\lambda = 0.05$. By contrast, **Heat-Kernel $K_b$ ALREADY beats pure Wilson** at the exact same $a_{1/2} = 0.16125$ by **`2.27×` in $a_1$**, **`13.1×` in $a_{3/2}$**, **`+48.4%` in $b_W^{\rm matched}$**, and **`4.04×` smaller Fisher-zero dipole**!
- **Concrete Attacks:**
  1. **1-Plaquette Cone Optimization:** Within the strictly transfer-positive ($a_j \ge 0$), pointwise-positive ($w(U) \ge 0$) single-plaquette cone (character-smoothed HK / Villain / higher-Casimir mixtures), find the extremal action maximizing **physical continuum coupling $b_{\rm cont}$** at fixed spin-foam dominance AND maximizing distance of Bhanot–Creutz complex Fisher zeros from the real axis!
  2. **2-Plaquette Reflection-Positive Symanzik / Iwasaki / DBW2 Escape:** Remember **Iwasaki** ($c_1 = -0.331$) and **DBW2** ($c_1 = -1.4088$) are famous in lattice QCD for **suppressing dislocation / Bhanot–Creutz artifacts** while keeping **exact 2-step reflection positivity** (or positive-definite transfer matrix for $c_1 \le 0$? Check RP carefully!! — Route E MUST verify whether $c_1 < 0$ breaks 1-slice RP or keeps 2-slice RP!) and **pushing complex Fisher zeros far away from the real axis** across $b_{\rm cont} \in [1.5, 3.0]$ — while 4D $U(1)$'s true Coulomb transition MUST still pinch the real axis! Test whether `WILSON_SQUARE_TANGENT`'s `7.00` Fisher-source inequality can ACTUALLY CLOSE across the crossover on an optimized action!

---

## 4. Track Ω-4 — `'t Hooft` Magnetic-Twist / Center-Vortex Disorder Ratio $\Delta F_{\rm twist}$ Bridged to `WILSON_DYADIC_MOMENTUM` / `WILSON_TWO_LENGTH_FOLD` (Leads: Route F C-MC + Route D)

- **Core Engine:** Combine **Tanizaki–Ünsal's** $\mathbb Z_2$ `'t Hooft` flux $m_{uv} = 1$ (exact reflection-positivity identity $Z_{\rm twist}(r,r,s,t) = \operatorname{Tr}(Z_v T_u^r)$, $Z_{\rm untw}(2r,r,s,t) = \operatorname{Tr}((Z_v T_u^r)^2)$) and **Tomboulis–Yaffe's** single-scale vortex free-energy area-law theorem ($\Delta F_{\rm twist} \le C st\, e^{-\alpha r^2}$) with OpenAI's newly stripped single-cube target (`WILSON_DYADIC_MOMENTUM` Eq. 2: $p_3(1/2, 1, 1) \le e^{-H}$ and $G^0_{\mathbf 0}(1,1,1) \ge e^{-H/20}$!).
- **Concrete First Tests:**
  1. Direct 4D C-MC measurement (Route F Wave 32) of the **'t Hooft vortex free energy $\Delta F_{\rm twist}(r, b)$**, **single-cube vacuum pressure $p_3(1/2, 1, 1)$**, and **zero-momentum neutral gap $G^0_{\mathbf 0}(1,1,1)$** across 4D $SU(2)$ (Wilson, HK, and anti-Bhanot–Creutz) vs 4D $U(1)$ and TRUE 4D $O(2)$ across the crossover `b ∈ [1.8, 2.5]`!
  2. Analytic test (Route D): Can `ape2(1/4, max(2.5 b_0, 3.0))` RG blocking control **just the single-cube vacuum pressure $p_3(1/2, 1, 1) \le e^{-H}$** (a scalar partition ratio, NOT a full moving-state spectral gap!) + the tiny $e^{-H/20}$ zero-momentum neutral gap of `WILSON_DYADIC_MOMENTUM`?!
