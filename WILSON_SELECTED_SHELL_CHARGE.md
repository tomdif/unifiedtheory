# A separated charge on the selected Wilson law past the square-root radius

30 December 2026 (New York) · Proposed analytic proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Checks and scope](#7-checks-and-scope)

## 1. Result and inputs

Use ordinary four-dimensional rectangular $SU(2)$ Wilson tori with half-trace coefficient $b=B^2\to\infty$, $V$ sites and the [zero-floor quadratic ball](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion). For a real gauge-invariant $|h|\le1$, put $a_i=Q_i h$, $E=\sum_i\|a_i\|^2>0$ where $Q_i$ subtracts the conditional expectation at link $i$. Assume the following size and response conditions.
$$
 \begin{gathered}
 t_B=B^{1/100000},\quad S=e^{t_B},\quad R\ge S^{200000},\qquad
        \min_\mu L_\mu>4R+8,\quad \min_\mu L_\mu\ge e^{t_B^3},\\
 \log(16V/E)=O(b),\qquad q=R^2\|\sum_i a_i\|^2/E\to0,
                    \qquad 2D/W\le1+o(1).
 \end{gathered}
$$
Here $R$ is the ball radius in ticks, $D$ its summed response and $W$ its summed energy. Let $r_{ik}$ be the Euclidean midpoint distance. Use $\Delta=q/2+2(2D/W-1)$ and the ordered sum $N_R$ of $\min(r_{ik}^2,R^2)\|Q_kQ_i h\|^2$ excluding equal, cofacial and consecutive collinear links. For $0\le\gamma\le3/10$ we obtain
$$
      \boxed{\displaystyle
      \liminf\frac b{\log b}\big(\Delta-\gamma N_R/E\big)
                       \ge\frac{58(1-\gamma)}{75\pi^2}.}             \tag{1}
$$
This uses the [finite chart and entropy argument](WILSON_FINITE_WILSON_CHARTS.md), [critical stress formula](WILSON_CRITICAL_STRESS_TENSOR.md), [weak jump barrier](WILSON_WEAK_JUMP_BARRIER.md) and the resulting [distance estimate](WILSON_SELECTED_CHART_DISTANCE.md). These are research arguments for review. The size assumptions here are stronger than in [the symmetric estimate](WILSON_SYMMETRIC_COLOR_CHARGE.md), which gave $2(1-\gamma)/(3\pi^2)$. The gain is 16% on the common range of hypotheses. The [subsequent exchange argument](WILSON_SELECTED_SHELL_SYMMETRY.md) uses the same inputs to improve this gain to 20%.

In detail, on any subsequence with the scaled expression in (1) bounded above, for $1/2\le a<d\le33/50$ we claim
$$
 \boxed{\displaystyle
     \liminf \frac b{E\log b}\sum_{b^a<r_{ik}<b^d}
              r_{ik}^2\|Q_kQ_i h\|^2\ge \frac{2(d-a)}{3\pi^2}.}     \tag{2}
$$
In particular there is no additional unknown probability multiplying this interval. The [older three-quarter estimate](WILSON_THREE_QUARTER_CHARGE.md#3-effect-on-the-selected-response) reaches farther with a factor equal to the selected probability of its regularity event. The argument here does not estimate that event.

## 2. Smoothing with the outer weights

Fix such a subsequence and $a<v<d$. Put $M$ equal to the largest power of two at most $b^v$, $M_0=2b^a$ and $s$ a dyadic integer comparable to $B^{.33}$. Work in root-centered coordinates with each tail placed at zero in turn. Let $F$ consist of positive links based within maximum radius $2M$, treating the rest as parameters. Normalize [the first conditional color triples](WILSON_CRITICAL_LINK_COLOR.md) by the square root of their total expected squared norm, asymptotically $\sqrt E$. Denote the normalized triples by $c_i$. They are adjoint at their own root and invariant at other sites. We use
$$
 \sum_i\|c_i\|^2=1,\qquad \mathcal A=\sum_{i,k}\|Q_k c_i\|^2=o(1),
 \qquad N_R/E=O((\log b)/b).
$$
The last estimate follows from [the quantitative rows (3)](WILSON_QUANTITATIVE_MOMENT_ROWS.md#1-the-error-that-controls-all-three-rows), since $61/200>3/10$.

For fixed large $m$ let
$$
 \begin{aligned}
 k_*&=\min\{\log b,(\mathcal A+b^{-1})^{-1/2}\},\qquad
 \ell=k_*(\log b)/b,\qquad b_m(r)=\sqrt{m^2+r^2}-(m-1),\\
 \omega_{ik}&=b_m(r)^2\min\{1,\ell e^{r/m},(\log b)^{-1}e^{(r-b^a)_+/m}\},
                                     \qquad r=r_{ik},\\
 P&=\sum_i\sum_{k\in F_i}\omega_{ik}\|Q_k c_i\|^2 .
 \end{aligned}
$$
Here $F_i$ is the translate for root $i$. For $r<2$ use $k_*\mathcal A\to0$. From $2$ through $b^a$ use conditional Bessel on separated links and the factor $1/\log b$. Beyond this range use $b_m(r)^2\le (1+o(1))r^2$, $r\le 4M+2<b^d$. Thus
$$
 P\le \frac{1+o(1)}E\sum_{b^a<r_{ik}<b^d} r_{ik}^2\|Q_k Q_i h\|^2
                         +o_m((\log b)/b)=O_m((\log b)/b).           \tag{3}
$$
The subscript on an error allows dependence on fixed $m$. Cofacial square-root weights satisfy the hypothesis of [variable link smoothing](WILSON_VARIABLE_LINK_SMOOTHING.md) with $\rho=C/m$, by the log slope of $b_m$ bounded by $C/\sqrt m$ and those of the other factors bounded by $1/m$. Apply that estimate with $k_l=6+\sum_{p\ni l}\sqrt{|1-U_p|^2+b^{-2}}$ and $f_i=b(T_i^{\rm free}+b)^{-1}c_i$, where $T_i^{\rm free}$ is the full variable-mobility generator on $F_i$. It gives
$$
  \sum_i\|f_i-c_i\|^2=o(1),\quad G=\sum_i\mathbb E\!\sum_{l\in F_i}
      \frac{\omega_{il}}{k_l}|D_l f_i|^2,\qquad
                      (1-C/m-o(1))G\le bP .                          \tag{4}
$$
The $f_i$ have the same gauge identities at all required interior vertices. Their squared law differs from the selected color law in total variation by $o(1)$, including the change in total mass.

## 3. Localizing the field and the anchor

Drop $i$ in formulas for one root. In the [frame construction](WILSON_SHELL_FRAME_EXTENSION.md) use $n_0$ the first dyadic integer at least $(\log B)^2$, $n=n_0,2n_0,\ldots,M$ and cubes $P_n$ of radius $32n$. Set
$$
       t=B^{-1+1/128},\qquad \eta=B^{-.995},\qquad e_*=B^{-.991}.
$$
Let $d_n$ be product chord distance to the compact good set of that construction with threshold $t$. By [selected approximation (1)](WILSON_SELECTED_CHART_DISTANCE.md), simultaneously $d_n\le 32n B^{-.996}$ with selected probability tending to one. In particular $d_n/(n\eta)\le1/2$ eventually on those events.

At the very center take the ordered coordinate path from zero to $x$ with product $p_x$, on $|x|_\infty\le J_*=\lceil 6m\log b\rceil$. Let
$$
        H_m^2=b\sum_{l=(y,z):\,y,z\in B_{J_*}}
             e^{-r_l/m} b_m(r_l)^{-2}|1-p_y U_l p_z^{-1}|^2 ,
$$
where $B_{J_*}$ is the maximum-radius cube and $r_l=r_{il}$. This random variable is tight under color selection by [the inner path bound (6)](WILSON_HALF_POWER_CHARGE.md#3-the-root-and-the-outer-frame). Explicitly each loop fills with at most $C(1+r_l)^2$ faces within distance $C(1+r_l)$. On the [common submeasure](WILSON_ROOT_SCALE_TIGHTNESS.md#2-tightness-near-the-marked-site) losing any fixed fraction of mass the mean of $b$ times the sum of squared face chords there is at most $C'(1+r_l)^4$. These logarithmic radii fit in that estimate. Sum against the exponential, then remove the tolerated loss. The Lipschitz constant of $H_m$ is at most $C_m B$ by summing squared path length bounds against the same exponential.

Use a Lipschitz cutoff $\chi$ equal to the square of a function of
$$
                  \max\{\max_n d_n/(n\eta),\, H_m/k_*^{1/4}\}
$$
which is one through $1/2$, zero from one and linear between. It follows that
$$
       U_*=\sum_i\mathbb E\chi_i |f_i|^2=1-o(1),\qquad
                        |D\chi|\le C_m B\sqrt\chi .                  \tag{5}
$$
The derivative uses distance to a set, with no derivative of a minimizer. On the support take good $W^n$ within $n\eta$ and align their frames $C_n$ as in [the frame estimate (1)](WILSON_SHELL_FRAME_EXTENSION.md#1-what-will-be-differentiated). Thus on $D_n=\{|x|_\infty\le4n\}$,
$$
       \|A_n-C_n\|_2+\|C_n-C_{n/2}\|_2\le C n^2 e_*                 \tag{6}
$$
with the second term omitted at $n_0$. Here $A_n$ are the globally defined Lipschitz contractions. The loss $n_0\eta+O(\log M)(\eta+t\log(2M))$ is at most $C e_*$.

## 4. A rotation using different frames at different distances

Let $\phi(y)$ be one through Euclidean radius $M_0$, zero from $M$ and linear in log radius between. Use radial hats $\theta_n$ given by linear interpolation between successive dyadic radii, with the first hat one below $n_0$ and the last one through all radii above $M$. The hats sum to one. Put $w_n=\phi\theta_n$, so each $w_n$ has Lipschitz constant $C/n$. For a root color $e$ define the vertex parameter
$$
                        b_y(e)=\sum_n w_n(y) C_n(y)^\top e .
$$
On $B_{J_*}$ replace it by $\operatorname{Ad}_{p_y}^{-1}e$. This ensures $b_0(e)=e$. Write $V_l^e=b_y(e)-\operatorname{Ad}_{U_l} b_z(e)$ for the actual gauge velocity on $l=(y,z)$. In what follows use the velocity norm
$$
                \|X\|_*^2=\sum_{l\in F} k_l|X_l|^2/\omega_{il}.
$$
For matrices acting on $e$ use the operator norm into this space. Let $\nu$ be the first dyadic integer at least $B^{1/2}$. Write $u_l^n$ for the Coulomb log of $W^n$ in the aligned frame. We claim
$$
 \begin{aligned}
    V_l^e&=L_l^e+\sum_{n\ge\nu} w_n(y) C_n(y)^\top [e,u_l^n]
                                +\mathcal E_l^e,\\
    L_l^e&=(\phi(y)-\phi(z))\sum_n\theta_n(y) \operatorname{Ad}_{U_l} C_n(z)^\top e,\qquad
    \|\mathcal E\|_*=o_m((\log b)^{-1/2}),\\
    \|L\|_*^2&\le\frac{12\pi^2+o_m(1)}{(v-a)\log b}.                  \tag{7}
 \end{aligned}
$$
Only active hats need be used when the scalar difference is nonzero. All such endpoints belong to the frame domains.

Here are details of the error bound. We have
$$
  \omega_{il}^{-1}\le b_m(r_l)^{-2}
                         (1+\log b+\ell^{-1}e^{-r_l/m}).
$$
At distances comparable to $n\ge n_0$ the square-root cost is at most $C_m\sqrt{\log b}/n$ for large $b$. In a shell, hold the coefficients at $y$ fixed, then vary them at $z$. The latter gives the scalar difference in (7), with the head frame transported back by $\operatorname{Ad}_{U_l}$, and differences of hats times $\phi(z)$. For the hat differences subtract one common frame since their sum vanishes. By (6) and the slopes the weighted cost is $C_m\sqrt{\log b}\,e_*$ per shell. An edge crossing an interpolation endpoint can be split there. In the former term replace $U_l$ by $W_l^n$ at cost $C_m\sqrt{\log b}\,\eta$ per shell by the chord norm. Since $C_n(y)\operatorname{Ad}_{W_l^n}C_n(z)^\top=\operatorname{Ad}_{\exp u_l^n}$, the resulting velocity is determined by
$$
        e-\operatorname{Ad}_{\exp u_l^n}e=[e,u_l^n]+O(t^2)|e|.
$$
The weighted remainder costs $C_m\sqrt{\log b}\,n t^2$. Below $\nu$ discard the entire term at cost $C_m\sqrt{\log b}\,n t$ per shell.

For the first hat inside $n_0$, outside $B_{J_*}$ the exponential part of the reciprocal weight is negligible even against bounded link errors, by summing the exponential tail starting at $J_*-1$. For the other part use $C_m\sqrt{\log b}$ times the full error $C(n_0\eta+n_0^2 t)$ there. At the interface and inside $B_{J_*}$ the path frame differs from the first rooted frame by at most $C(1+J_*)(t+n_0\eta)$, since each actual link in that frame is within $C(t+n_0\eta)$ of identity. Thus the ordinary part costs only additional logarithmic factors on a power saving. The exponential part inside costs at most $C H_m/\sqrt{b\ell}\le C k_*^{-1/4}/\sqrt{\log b}$ by (5)'s cutoff. These estimates sum to the error in (7).

For the scalar term the unweighted color map multiplying the difference is a contraction. On the varying region $\omega=b_m(r_l)^2$. With the constant 6 in place of $k_l$, [the radial sum](WILSON_PAIRED_GAUGE_CAPACITY.md#5-the-velocity-that-remains) gives the last line of (7), since $\log(M/M_0)=(v-a)\log b+O(1)$. To see the extra price, in a shell at radius comparable to $n$ use $|1-U_p|\le C t+\sum_{l'\in p}|U_{l'}-W_{l'}^n|$. Thus the sum of $k_l-6$ over the shell is at most $C(n^4(t+b^{-1})+n^3\eta)$ by Cauchy–Schwarz. Each scalar difference squared divided by $\omega$ is at most $C_m/(n^4\log^2 b)$ there. Summation over $O(\log b)$ shells gives $o_m(1/\log b)$. This is where local mobility avoids a maximum-chord input.

## 5. A skew tensor evaluated on the original law

Use left unit tangent fields $X_j$, with $j$ indexing both a link and a component when needed. Write $\mathcal S=\sum_p (1-\operatorname{Re} U_p)$ and $\mathcal J=D\mathcal S$ without the coefficient $b$. Let $G_s$ be [the even truncated scalar Green kernel](WILSON_COMPOSITE_CURVATURE_BOUNDS.md#1-compactly-supported-bands) with cutoff supported on the ball of radius $s$. Use equal positive link directions in
$$
 \mathcal M^e_{lk}=\mathbf1_{l\parallel k}G_s(y-x)
      \sum_{n\ge\nu}\frac{w_n(y)+w_n(x)}2
                      A_n(y)^\top\operatorname{ad}_e A_n(x),          \tag{8}
$$
where $y,x$ are the respective tails. Sum only over dyadic lengths through $M$, and use only the matrices required by nonzero coefficients. This is skew under block transposition. Since $s=o(\nu)$, both tails lie at radii comparable to the active $n$ and within $D_n$. All nonzero rows and columns belong to $F$. The matrix makes sense also off the cutoff support.

We claim on the cutoff support that
$$
          \left\|V-L-\mathcal M\mathcal J(U)\right\|_*
                                            =o_m((\log b)^{-1/2}).   \tag{9}
$$
The force in (9) is evaluated at $U$. For each summand one may estimate its value by comparison to $W^n$. Here are all errors, with $\sqrt{\log b}$ and fixed constants suppressed in the per-shell bounds.

* Replacing $\mathcal J(U)$ by $\mathcal J(W^n)$ costs $C s^2\eta$ since the force has a fixed smooth stencil with bounded derivatives, the counting error on the needed links is at most $C n\eta$, the convolution has norm at most $C s^2$ by its absolute sum, and the velocity weight costs $C_m\sqrt{\log b}/n$.
* Replace both $A_n$ by $C_n$ at cost $C s^2 n t e_*$. The force at $W^n$ has sup norm at most $C t$ by the small logarithms in a common frame and gauge covariance. At the input multiply this bound by the counting error in (6) and apply the convolution. At the output use the same error after taking the sup bound on the convolution.
* Taking $w_n(y)$ for both hats costs $C s^3 t$, using the difference $Cs/n$, the kernel absolute sum and at most $C n^4$ output links.
* In the aligned frame the force is $C_n(x)\mathcal J_k(W^n)=(d^*d u^n)_k+O(t^2)$ by the Taylor expansion of each face about the identity. The linearization is the Hessian of $\frac12\sum_p |(du)_p|^2$ in the unscaled variables. Since $D^*u^n=0$ on this interior stencil, $d^*d u^n$ is the componentwise positive lattice Laplacian. Hence
$$
         G_s*(C_n\mathcal J(W^n))=u^n-\psi_s*u^n+O(s^2 t^2),
                    \qquad \psi_s=\delta_0-\Delta_{\rm lat} G_s .
$$
The first differences of $\psi_s$ have absolute sum $O(1/s)$. Move the adjoint curl from $u^n=d^*\Theta^n$ onto this kernel, giving $|\psi_s*u^n|\le C t/s$. All required stencils have a fixed margin in $P_n$. The last error therefore costs $C n(t/s+s^2 t^2)$.

The remaining term is exactly the bracket term of (7). Indeed $\operatorname{ad}_e z=[e,z]$ and $C_n(y)^\top$ returns its output to the raw frame. With $n\le B^{1.32}$ and the coarser bounds $t,\eta\le e_*=B^{-.991}$, the five powers of $B$ in the order just used are at most
$$
                  -.331,\quad -.002,\quad -.001,\quad
                                  -.001,\quad -.002 .
$$
All survive the logarithmic factors and summation. This proves (9). It uses only a deterministic comparison of velocities at a field. The estimates hold for every permitted choice of aligned frames. In particular the subsequent scalar bounds on $f,Df$ and the actual tensor can be applied pointwise with no derivative or selection of a measurable minimizing field.

## 6. Integration and constants

Let $\Omega=\operatorname{diag}(\omega_{il}/k_l)$ on $F$, repeated over color components. For unit $e$, the absolute row and column sums of each summand of (8) are $O(s^2)$ and the support is at radii comparable to $n$. Consequently
$$
  \|\Omega^{-1/2}\mathcal M^e\|_{2\to2}
                \le C_m\sqrt{\log b}\,s^2/\nu,\qquad
  \|\Omega^{-1/2}\mathcal M^e\Omega^{-1/2}\|_{2\to2}
                \le C_m(\log b)s^2/\nu^2 .                          \tag{10}
$$
Sum the geometric series beginning at $\nu$. Each entry of $A_n$ has full configuration Lipschitz constant $O(\log b)$, so differentiating either matrix in (8) in any one unit field costs at most that much times $C|G_s|$. The [skew divergence formula (7)](WILSON_PAIRED_GAUGE_CAPACITY.md#4-the-skew-term-and-its-derivatives) in our notation is
$$
 \begin{aligned}
 Z(N)&=\sum_l\Big((N\mathcal J)_l-b^{-1}\sum_j X_j N_{lj}\Big)X_l
               -\frac1{2b}\sum_{lj}N_{lj}[X_j,X_l],\\
 \mathbb E\,\alpha(Z(N))&=\frac1{2b}\mathbb E\sum_{lj}N_{lj}
                                                    d\alpha(X_j,X_l).
 \end{aligned}
$$
Here the indices are single components. This follows by integrating each $X_j$ against Haar with density $e^{-b\mathcal S}$ and antisymmetrizing. It includes equal-link brackets. Thus each component of $Z(\mathcal M^e)-\mathcal M^e\mathcal J$ is at most $C b^{-1}s^2\log b$ since only boundedly many shells occur per row and the bracket involves only the same link. Its velocity norm costs at most $C_m M b^{-1}s^2(\log b)^{3/2}$, a power saving since $1.32-2+.66=-.02$. Also
$$
        Z(\chi\mathcal M^e)=\chi Z(\mathcal M^e)
                                   -b^{-1}\mathcal M^e D\chi .
$$
By (5) and (10) the last term has velocity norm at most $C_m\sqrt\chi\,B^{-1}\sqrt{\log b}\,s^2/\nu$. This too saves a power.

Use $\alpha^e=\langle[e,f],df\rangle$ for an orthonormal basis of imaginary units. Its exterior derivative on $X_j,X_l$ is $2\langle[e,X_j f],X_l f\rangle$. By (10) the sum of the absolute integrated skew pairings over all roots and colors is at most
$$
               C_m b^{-1}(\log b)s^2\nu^{-2}G=o_m(1).
$$
The coefficient-derivative and cutoff errors just estimated contribute $o_m(1)$ by Cauchy–Schwarz with $U_*$ and $G=O_m(\log b)$. Smooth approximation in free variables gives the same inequalities for the smoothed triples, since the one-form and exterior derivative converge in $L^1$ under first Sobolev convergence. Gauge identities hold in the weak sense, or one can first regularize covariantly at fixed lattice. The coefficients in the skew integration are Lipschitz and the finite product is compact.

By vertex covariance $Df[V^e]=[e,f]$ and $\sum_e|[e,f]|^2=8|f|^2$ pointwise almost everywhere. Apply this to the three one-forms with weight $\chi$. Use (7) and (9) and the estimates just proved. The Hilbert–Schmidt norm of $Df$ after inserting $\Omega^{1/2}$ is paired with the **operator** norm of the residual velocity map from the three root colors after inserting $\Omega^{-1/2}$. Thus
$$
             8U_*\le\sqrt{8U_* G}
                  \sqrt{\frac{12\pi^2+o_m(1)}{(v-a)\log b}}+o_m(1).
$$
Equivalently the pointwise inequality bounds the difference between $8\chi|f|^2$ and the pairing of the actual tensor force with the one-forms. Both quantities are measurable independently of the comparison choices in (7). By (3)–(5), taking the lower limit, then $m\to\infty$ and $v\uparrow d$, gives (2).

For (1) use any subsequence contradicting the claimed lower limit, which satisfies the bounded-above condition. Add (2) for $(1/2,33/50)$ and [the symmetric bound (2)](WILSON_SYMMETRIC_COLOR_CHARGE.md#1-result-on-the-selected-law) for $(a_0,1/2)$ with fixed $a_0>0$. Both intervals lie at diverging distances $o(R)$ so [the overlap comparison](WILSON_SEPARATED_CHARGE_COST.md#4-an-explicit-correction-to-the-critical-response) gives a multiplier $1-\gamma-o(1)$ on these sums and error $O(1/R)$. After sending $a_0\downarrow0$ the coefficient is
$$
 \frac{1-\gamma}{3\pi^2}\big[4(1/2)+2(33/50-1/2)\big]
                            =\frac{58(1-\gamma)}{75\pi^2}.
$$
This contradicts the choice of subsequence.

## 7. Checks and scope

[Finite models](scripts/wilson_selected_shell_checks.py) · [Record](data/wilson_selected_shell_checks.json) · [Lean deductions](UnifiedTheory/Audit/WilsonSelectedShellBounds.lean) · [Axiom queries](scripts/CheckWilsonSelectedShellBounds.lean)

The finite checks address parts of the algebra. The critical stress argument, chart iteration, jump barrier, geometric estimates, limits, and the complete analytic implication require independent review. Even accepting the proposed proofs, (1) is a lower correction of order $(\log b)/b$, which vanishes. A positive physical mass would still require a different scale of control and the other [physical and reconstruction inputs](WILSON_CRITICAL_MODE_EXCLUSION.md#1-the-open-inputs).
