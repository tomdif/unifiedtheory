# A fixed Wilson ring removes the even-trace curvature cost

31 December 2026 · Finite identities and conditional mass test · [One shift](WILSON_ONE_SHIFT.md) · [Continuum bridge](WILSON_CONTINUUM_BRIDGE.md) · [Worker report](wilson_swarm/results/continuum-20261231T165203793447Z.md) · [Checks](scripts/check_wilson_shift_curvature.py) · [Record](data/wilson_shift_curvature.json)

Keep the total circumference fixed while moving one cut. The conditional expectations then have exactly matching successive laws. This gives an alternative to the curvature condition in [the one-shift argument, §9](WILSON_ONE_SHIFT.md#9-only-curvature-of-the-even-trace-is-needed). A positive mean contraction over a uniformly random cut suffices, with **no even-trace bound**. The necessary overlap remains open for Wilson theory. A statement about the last cut alone would need further control.

## 1. The two closing laws

Use an actual retained Wilson cube of side $L=PD$ ticks with $4\mid P$, its actual coefficient $\beta$, Perron-normalized transfer $Q$, and half spatial translation $V$ by $H=(L/2,0,0)$. Let $J=I$ or the neutral center projection. For every positive integer $s$ define real kernels on the slice with probability Haar measure by
$$
 q_s=JQ^s,\qquad g_s=(q_s+Vq_s)/2,\qquad f_s=(q_s-Vq_s)/2.
$$
They are respectively the projected, even and odd kernels. On the gauge-invariant slice the flip seams can be moved by gauge transformations, so $J,V$ commute there. The positive powers of $Q$ already project onto this slice. In particular $g_s,f_s$ are symmetric, $g_s>0$ and $|f_s|\le g_s$. Set $e=L/2$, $K=Q^D$ and
$$
 A=\operatorname{Tr}g_L=\|g_e\|_{\rm HS}^2,\qquad
 \rho=\frac{\|f_e\|_{\rm HS}^2}{A}
      =\frac{1-\chi_J(H)}{1+\chi_J(H)} .
$$
At $0<s<L$ take two probability laws on $(u,y)$ with densities
$$
             q_s(u,y)g_{L-s}(u,y)/A,\qquad
             (Vq_s)(u,y)g_{L-s}(u,y)/A .                              \tag{1}
$$
Composition of the kernels gives their normalization. Let $\mu_s$ be their average and $W_s$ their density difference divided by their density sum. Thus
$$
 \mu_s(u,y)=g_s(u,y)g_{L-s}(u,y)/A,\qquad W_s=f_s/g_s.
$$
Define $\zeta_s=\mathbb E_{\mu_s}|W_s|$ and $\xi_s=\mathbb E_{\mu_s}W_s^2$. The first is the total variation distance of the two laws. In particular
$$
          \zeta_s^2\le\xi_s\le\zeta_s\le1,\qquad \xi_e=\rho.             \tag{2}
$$

For $t=s+D\le e$, the common transition sends $(u,y)$ to $(x,y)$ using
$$
       B_{s,u,y}(x)=\frac{K(x,u)g_{L-t}(x,y)}{g_{L-s}(u,y)} .           \tag{3}
$$
This is a probability kernel by composition. It transports each law in (1) to its counterpart at $t$. Under their average the law on $(u,x,y)$ is
$$
   d\nu_s=A^{-1}g_s(u,y)K(x,u)g_{L-t}(x,y)\,du\,dx\,dy .
$$
Consequently
$$
       \mathbb E_{\nu_s}[W_s(U,Y)\mid X,Y]=W_t(X,Y),\qquad
       \xi_s-\xi_t=\mathbb E_{\nu_s}\operatorname{Var}(W_s\mid X,Y).     \tag{4}
$$
Both $\xi$ and $\zeta$ decrease. All normalization factors in this comparison are on the same ring, including the complementary duration $L-t$.

If desired start at $s=0$ by using the probability kernels $J(du,y)$ and $(VJ)(du,y)$ in (1). They are finite averages of point masses. Their supports for each $y$ are disjoint almost surely, since an equality would constrain two distinct translated link coordinates up to fixed signs. The exceptional set has zero Haar measure and the endpoint weights are bounded at each cutoff. Normalization follows from $Jg_L=Vg_L=g_L$. In (3) each initial atom propagates by $K$, giving (1) at $D$ and proving (4) also for this step. Thus $\xi_0=\zeta_0=1$. This convention uses the raw link space at the initial cut.

## 2. An exact criterion and two sufficient averages

If $\rho=0$ the half-shift deficit is already zero. Otherwise define, on $s=0,D,\ldots,e-D$,
$$
             r_s=\xi_{s+D}/\xi_s,\qquad
             \delta_s=1-\zeta_{s+D}/\zeta_s .
$$
The exponent of the half-shift test is exactly
$$
 \limsup_P\limsup_D\frac{-\log(1-\chi_J(H))}{P}
   =\limsup_P\limsup_D\frac1P\sum_{s=0,D,\ldots,e-D}-\log r_s.            \tag{5}
$$
Indeed the product of the $r_s$ is $\rho$ and $1-\chi_J(H)=2\rho/(1+\rho)$. At a vanishing deficit give the sum value $+\infty$. A second characterization within a factor two follows from
$$
 \sum_s-\log(1-\delta_s)\ \le -\log\rho
                  \ \le 2\sum_s-\log(1-\delta_s).
$$
These are finite equalities or inequalities before either limit.

For a simpler sufficient test consider only
$$
                  \mathcal I=\{L/4,L/4+D,\ldots,e-D\},\quad |\mathcal I|=P/4.
$$
Let a bar denote expectation for one uniformly random $s\in\mathcal I$. By (2) and the arithmetic-geometric mean inequality,
$$
          1-\chi_J(H)\le 2(1-\overline{\delta})^{P/4}.                  \tag{6}
$$
If $\overline{\delta}\ge c>0$ at arbitrarily large retained $P$ and arbitrarily late retained $D$ at each such $P$, this gives mass at least $-\log(1-c)/4$ for $c<1$. The implication uses [the one-shift theorem, §§1–6](WILSON_ONE_SHIFT.md#1-result-and-quantifiers) with its ordinary separated convergence, symmetry, neutral comparison if needed and [selected chamber assumptions](WILSON_CONTINUUM_BRIDGE.md#7-open-spectral-gaps-survive-selection-even-with-several-ground-states). The factor two costs $o(1)$ in the exponent. A single drifting diagonal of meshes and periods need not have these quantifiers. For a test before extraction use the [common-mesh criterion](WILSON_CONTINUUM_BRIDGE.md#5-a-criterion-before-the-extraction-is-chosen).

A squared-norm version recovers the original sign overlap at the last cut. Write $f_s=f_s^+-f_s^-$ for the pointwise sign parts and use the inner product of kernels weighted by
$$
        h_s(x,y)=g_{L-t}(x,y)/g_t(x,y),\qquad t=s+D.
$$
Define
$$
    \omega_s=\frac{\langle Kf_s^+,Kf_s^-\rangle_{h_s}}
                      {\|Kf_s^+\|_{h_s}^2}.
$$
The two norms agree by $V$ symmetry. Since $\xi_t=\|Kf_s\|_{h_s}^2/A$ and conditional Jensen applied to $|W_s|$ gives $\|K|f_s|\|_{h_s}^2/A\le\xi_s$, one gets
$$
 r_s=\frac{1-\omega_s}{1+\omega_s}
        \frac{\|K|f_s|\|_{h_s}^2}{A\xi_s}
      \le\frac{1-\omega_s}{1+\omega_s},
 \qquad
 1-\chi_J(H)\le2\left(\frac{1-\overline{\omega}}{1+\overline{\omega}}\right)^{P/4}.
                                                                         \tag{7}
$$
The last step uses concavity of $\log((1-x)/(1+x))$ for $0\le x<1$. Hence a cofinal $\overline{\omega}\ge c>0$ gives mass at least $\log((1+c)/(1-c))/4$. At $s=e-D$ the weight $h_s=1$ and $\omega_s$ is exactly the original overlap. On any other step the [paired bridge comparison](WILSON_ONE_SHIFT.md#10-a-wilson-bound-for-paired-bridges) remains valid after multiplying the joint density of $(u,v,x,y)$ on each branch by $h_s(x,y)$ before normalization. The endpoint laws then use $\int K(x,u)K(x,v)h_s(x,y)\,dx$ in place of the old two-step kernel. The conditional midpoint laws include the same weight, which cancels in the unnormalized likelihood ratio.


## 3. One endpoint and a passive record

Here is a positive coupling experiment for (6). Given $s\in\mathcal I$, draw $(u,y)$ from the two branch laws
$$
 d\lambda_s^\pm=\frac{2 f_s^\pm(u,y)g_{L-s}(u,y)}{A\zeta_s}\,du\,dy.
$$
The sign flip $u\mapsto Vu$ exchanges the laws at fixed $y$. They are the normalized positive and negative parts of the difference of (1). Feed each through (3). Their output densities on $(x,y)$ are
$$
         p_s^\pm(x,y)=\frac{2 (Kf_s^\pm)(x,y)g_{L-t}(x,y)}{A\zeta_s}.
$$
Subtracting and integrating the absolute value gives the exact formula
$$
       \boxed{\displaystyle
       \delta_s=\int\min(p_s^+,p_s^-)\,dx\,dy.}                         \tag{8}
$$
It is also the maximal probability of producing the same $x$ in a coupling of the two complete experiments keeping $y$ identical. Couple the outputs maximally at fixed $y$, then sample the inputs from their respective conditional laws. Conversely, the common-output sublaw of every coupling is dominated by both outputs. The passive record $y$ must remain part of the compared laws.

For example, a probability on $(x,y)$ dominated by $e^B$ times each output gives $\delta_s\ge e^{-B}$. More generally a sublaw of mass $\alpha$ with those bounds gives $\alpha e^{-B}$. The same comparison can be made once on $(s,x,y)$ with $s$ uniform, yielding a lower bound on $\overline\delta$. The [worker's single-center repair, §2](wilson_swarm/results/continuum-20261231T165203793447Z.md) concerns other marginal laws. Normalization by $\zeta_s$, coverage of a whole cut and the outer-period dependence of the repair cost all matter. A mesh-uniform cost depending arbitrarily on $P$ would not give the stated mass bound.

Alternatively couple only the inputs $\lambda_s^\pm$ at common $y$, then couple their transitions. For any such coupling $\pi$,
$$
 \delta_s\ge\mathbb E_\pi\!\int\min(B_{s,u,y},B_{s,u',y})\,dx
       \ge \mathbb E_\pi \frac{2}{1+\exp(\beta d_1(u,u'))}.              \tag{9}
$$
Here $d_1$ sums the normalized quaternion chord lengths over all spatial links, minimized over a gauge transformation of one input. To see the second bound, lift (3) to the full first $D$ steps with the last cut weighted by $g_{L-t}(\cdot,y)$. Gauge-align the initial slices. The initial spatial half-weight is constant in the integration variables and cancels in the normalization. Only the first temporal plaquettes change. The absolute log change in their weight is bounded by $w=\beta d_1(u,u')$ since each half-trace change is bounded by the chord length. The common remaining factors are positive. An unnormalized likelihood ratio $R$ between $a=e^{-w}$ and $b=e^w$ gives total variation at most
$$
    \frac{\mathbb E|R-\mathbb E R|}{2\mathbb E R}
       \le \frac{(b-\mathbb E R)(\mathbb E R-a)}{(b-a)\mathbb E R}
       \le \frac{\sqrt b-\sqrt a}{\sqrt b+\sqrt a}.
$$
Use the secant bound for the absolute value and optimize over the mean, with zero variation if $a=b$. Marginalizing to $x$ can only improve the overlap. This proves (9) with **one** input distance. There is no established bounded-cost coupling of these laws on the increasing set of links.

If the selected mass is zero, (6)–(8) force $\overline\delta,\overline\omega\to0$ in the retained ordered sense. In particular at a random cut the two output laws become distinguishable with vanishing optimal error even when $\Theta_{P/4}$ is uncontrolled. This is a necessary condition for failure of the gap.

### The conditional score and its ordinary average

There is a quadratic alternative to the last inequality in (9). In the lifted first $D$ steps divide out the initial spatial half-weight $M(u)$. All remaining dependence on $u$ is through the first temporal faces. In real quaternion coordinates the unnormalized density is $\exp(\beta\sum_e u_e\cdot Z_e)$ against a common positive finite measure on the remaining variables, with $|Z_e|=1$. Let $\psi(v)$ be the log integral of this density for arbitrary real four-vectors $v_e$ at the initial links. At unit arguments it agrees with $\log(g_{L-s}(v,y)/M(v))$ up to an additive constant independent of $v$. Put
$$
 J_*=\tfrac12(\psi(u)+\psi(u'))-\psi((u+u')/2)
 =\tfrac12\int_0^1\min(t,1-t)
          \operatorname{Var}_{(1-t)u+tu'}\!\left(\beta\sum_e(u'_e-u_e)\cdot Z_e\right)\,dt .
$$
The equality follows by differentiating twice along the chord and integrating the resulting second derivative. The lifted affinity is exactly $e^{-J_*}$ by taking square roots of the two densities. Cauchy–Schwarz on the difference of squares of the square roots and marginalization therefore give an overlap in (9) of at least $1-\sqrt{1-e^{-2J_*}}$. The midpoint is inside the quaternion ball and must be used in the displayed integral defining $\psi$.

For fixed tangent directions $a_e$ (pure imaginary quaternions) there is an unconditional estimate at **unit** arguments in the ordinary two-cut average $\mu_s$,
$$
 \mathbb E_{\mu_s}\operatorname{Var}_{u}
       \left(\beta\sum_e(a_e u_e)\cdot Z_e\right)
           \le 18\beta\sum_e |a_e|^2 .                                  \tag{9a}
$$
Indeed fix $y$, put $G(u)=g_s(u,y)g_{L-s}(u,y)$ and differentiate along $u_e(t)=\exp(t a_e)u_e$. In either arm put the closing projection at $y$. The log of each arm has second derivative equal to the variance of its first temporal score plus the mean second derivative of the log path weight. The temporal part of the latter is bounded below by $-\beta\sum_e |a_e|^2$. For the spatial half-weight, the absolute second derivative of each half-trace is bounded by the square of the sum of the four speeds. Each spatial link is incident to four spatial faces, giving cost at most $8\beta\sum_e|a_e|^2$ per arm. Sum the two bounds and retain the variance in the $L-s$ arm. Haar invariance gives $\int G(\log G)''=-\int G((\log G)')^2\le0$, proving (9a) even conditionally on $y$. This estimate for fixed directions under the ordinary average does not control adapted displacements on the sign branches or the interior of the interpolation chord.

## 4. What the short-pressure comparison actually gives

Fix the reference coefficient on all rectangles. Let $Z(l)$ denote the ordinary partition on the cube of side $l$, and $F(v)=\log Z(v,L,L,L)$ on the indicated rectangle. The even trace at clock $v$ is between $1/16$ and $1$ times the ordinary trace, since the neutral and half-translation averages retain the identity term with strictly positive kernel traces for every closing. For $J=I$ use $1/2$ in place of $1/16$. The Perron term is affine and cancels. Write $M=16$ or $2$ respectively. Then
$$
\begin{aligned}
 0\le\Theta_{P/4}
 &\le F(L/2)+F(3L/2)-2F(L)+2\log M\\
 &\le F(L/2)-\tfrac12 F(L)+2\log M\\
 &\le \tfrac12\big[16\log Z(L/2)-\log Z(L)\big]+2\log M.                \tag{10}
\end{aligned}
$$
The first line uses log convexity and the projection bounds. For the second use decreasing pressure per site in the clock. For the third shorten the three spatial axes in turn by the same power-norm monotonicity. Thus sublinear ordinary dyadic defect at side $L/2$ suffices for the original curvature method. The [worker report](wilson_swarm/results/continuum-20261231T165203793447Z.md) gives conditional bounds at fixed physical sizes. An upper bound growing with those sizes without a rate cannot be substituted for $o(P)$ here. Likewise a bound at a separately tuned coefficient needs its own comparison.

**Obstruction to deducing curvature just from the reference trace and registered fields.** Adapt the directional two-state example of the worker's §7. Add four independent spin species, one for each axis, with each species interacting only along its own direction. Use the reversible kernel with entries $(1+q\sigma\tau)/2$ on signs and $q=L^{-16/(3L)}$ fixed for every comparison at this cutoff. This is a finite-alphabet, local, axis-symmetric model with positive transfers. A time slice contains $L^3$ independent chains in the temporal species. The other species give a rank-one time factor since different time slices for them are independent. Hence the normalized trace is
$$
               z(v)=(1+q^v)^{L^3},\qquad \log z(L)=O(L^{-7/3}).
$$
The physical half-translation swaps pairs of chains. Each pair has shifted trace $\operatorname{Tr}(T^{2L})$ for the two-state kernel $T$, by the swap identity. Thus the shifted quotient
$$
                 \chi(L)=\frac{(1+q^{2L})^{L^3/2}}{(1+q^L)^{L^3}}
                        \longrightarrow1
$$
already at fixed $P$ as $D\to\infty$. Yet, putting $r=q^{L/2}=L^{-8/3}$, the ordinary curvature is
$$
     L^3\log\frac{(1+r)(1+r^3)}{(1+r^2)^2}\ \sim\ L^{1/3}.
$$
The even curvature differs by at most $2\log 2$. Tensoring with any base transfer with the same geometric translation, and leaving the registered fields in the base, preserves their ordinary expectations exactly. The added shifted quotient tends to one and the unprojected curvatures add. Projecting changes their sum by a bounded amount as in (10) when the base has the same positive closing property. Thus one may preserve the inner-limit shift test and all those field measurements while the curvature diverges. This auxiliary model lacks the pure Wilson action. It demonstrates the limitation of the abstract transfer and extraction data.

**Why a random clock is used.** Generally $r_s$ need not increase with $s$. Take four states split into two pairs exchanged by $V$, $J=I$, $P=8,D=1$. In the even and odd bases take the respective blocks
$$
       S=\begin{pmatrix}7/8&1/8\\1/8&7/8\end{pmatrix},
       \qquad R=\operatorname{diag}(1/2,0).
$$
The transfer in the original basis has diagonal blocks $(S+R)/2$ and off-diagonal blocks $(S-R)/2$, all entries strictly positive. Direct substitution gives $r_2=724/2509>52/181=r_3$. Using the last squared ratio as an upper bound for the earlier ones would be incorrect. This example only tests the finite comparison.

## 5. Checks

~~~sh
python3 -B -W error scripts/check_wilson_shift_curvature.py | diff -u data/wilson_shift_curvature.json -
~~~

The checker uses exact fractions for 120 matching steps on 24 choices of transfer, projection and dimensions, and for 38 directional-chain factors. These examples check the formulas. They supply no estimate for the actual Wilson overlap.
