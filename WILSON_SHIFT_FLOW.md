# A one-link loss bound and an exact integral for the Wilson shift

31 December 2026 (New York) · Mathematical argument for review · [Earlier slice test](WILSON_SHIFT_RELAXATION.md) · [One-shift implication](WILSON_ONE_SHIFT.md) · [Lean deductions](UnifiedTheory/Audit/WilsonShiftFlow.lean) · [Checker](scripts/check_wilson_shift_flow.py) · [Record](data/wilson_shift_flow.json)

## 1. Result and missing estimate

Use the ordinary four-dimensional periodic isotropic $SU(2)$ Wilson cube with coefficient $\beta>0$ multiplying each plaquette half-trace. A side has $L=PD=2n\ge8$ ticks, with $P$ physical units and $D$ ticks per unit. A time slice has $M=3L^3$ spatial links. Use the same parameters on every occurrence of the kernel in a given cube. No electric sector is excluded. Write $Q$ for the gauge-projected transfer, $Z=\operatorname{Tr}Q^L$, and $H$ for the spatial translation by half a period along one axis. With $V_H$ acting by this translation set
$$
      \chi=\frac{\operatorname{Tr}(V_H Q^L)}Z,\qquad
      \delta=1-\chi,\qquad \mathcal I=-\log\delta.
$$

Anchor $Y=X_0$. Compare the forward weight $A$ from $Y$ to an advancing cut with the forward weight $B$ from $HY$ to exactly the same cut. The score used throughout this note is
$$
              R=B/A,\qquad U=(1-R)_+,\qquad m=\mathbb E_0 U^2.       \tag{1}
$$
The subscript $0$ denotes ordinary Wilson expectation. At an integer cut $i\ge1$ the ratio is $Q^i(HY,X_i)/Q^i(Y,X_i)$. At the halfway cut, $m=\delta$ **exactly**.

For $i=1,\ldots,n-1$, advance from $X_i$ to $X_{i+1}$ one spatial link at a time, in any fixed order for that tick. At position $k=0,\ldots,M-1$ take the cut just **before** advancing link $e$. It uses the first $k$ links from the new slice and the others from the old slice in a common frame, as specified in §2. Let $U^*$ be the same score after a conditional Wilson redraw of just the old link $X_{i,e}$ given all other links of the original cube. Then
$$
 \boxed{\displaystyle
  \mathcal I\ \ge\
  \sum_{i=1}^{n-1}\sum_{k=0}^{M-1}
       \frac{\mathbb E_0(U_{i,k}-U^*_{i,k})^2}{2m_{i,k}}.}          \tag{2}
$$
Each term uses the original law. There is no assumption that the changes are independent. The score changes its cut from one term to the next. Repeating the same integer-cut score for every term would invalidate the argument.

**A sufficient probability estimate.** Pick $i,k$ uniformly among these $(n-1)M$ choices. For that choice only, sample the field with density $U_{i,k}^2/m_{i,k}$ relative to the ordinary law. Apply the ordinary conditional redraw above and write
$$
                   T=\sqrt{DM}\,(1-U^*/U)_+ .                      \tag{3}
$$
The tilted law assigns zero probability to $U=0$. The redraw conditional uses the original Wilson weight even though the first field has been tilted. With $\mathbb E_*$ denoting this experiment, (2) implies
$$
 \boxed{\displaystyle
    \frac{\mathcal I}{P}\ge\left(\frac12-\frac1{PD}\right)
                   \mathbb E_* T^2.}                               \tag{4}
$$
Under the ordinary [one-shift extraction and selection hypotheses](WILSON_ONE_SHIFT.md#1-result-and-quantifiers), if $\Pr_*(T\ge a)\ge p$ for two fixed $a,p>0$ on arbitrarily large retained $P$ and there on arbitrarily late retained $D$, then
$$
                  m_{\rm phys}\ \ge\ a^2p/2 .
$$
Thus the fractional change tested at one link is only $a/\sqrt{DM}=a/(\sqrt3\,P^{3/2}D^2)$. Conversely, a zero selected mass would force $\limsup_P\limsup_D\mathbb E_* T^2=0$, uniformly over deterministic orders. The limits are always taken on the same extraction. The probability lower bound has **not** been proved. The size of the fractional change alone gives no lower bound on how often it occurs.

For one bound with no individual normalizations see [the weighted test (W1)](#one-weighted-test-without-individual-normalizations). A [solvable pair of spatial loops](WILSON_SHIFT_LOOPS.md) illustrates the time-spacing limit with continuous group variables.

The [signed response test](WILSON_SHIFT_FORCE.md) instead uses ordinary samples and two predictions for the outgoing temporal plaquette. A [moving threshold](WILSON_SHIFT_DROP_WINDOW.md) identifies where the loss can occur, and the [simultaneous pair estimate](WILSON_SHIFT_PAIR_FORCE.md) uses all links on the same interpolated cut.

Section 5 gives a separate **equality** for $\mathcal I$ using a continuous cut and ordinary expectations, without the tilted sampling in (3). It needs only first derivatives. Section 6 restricts those derivatives to a prescribed window of nearly equal weights.

## 2. Moving the cut on the actual periodic cube

Let $v(x)$ be the exponential of half the spatial action in the Boltzmann weight, so one step has kernel
$$
 Q(x,y)=c\,v(x)v(y)\int\prod_{e}K(x_e,y_e^g)\,dg,
 \qquad K(x,y)=e^{\beta x\cdot y}.
$$
Here $x_e,y_e$ are unit quaternions in $\mathbb R^4$, $y_e^g=g_a y_e g_b^{-1}$ for $e=(a,b)$, and $c>0$ is any fixed scalar normalization. Use probability Haar measure on every link and vertex group. $Q$ is symmetric and commutes with spatial translations, and all its positive powers have strictly positive kernels.

Write $A=Q^n(Y,x)$, $B=Q^n(HY,x)$ at the midpoint. Its ordinary density on $(Y,x)$ is $A^2/Z$. The substitution $Y\mapsto HY$ exchanges $A$ and $B$. Thus
$$
  m_n=Z^{-1}\int(A-B)_+^2
     =(2Z)^{-1}\int(A-B)^2
     =1-Z^{-1}\operatorname{Tr}(V_HQ^L)=\delta .                  \tag{5}
$$
For these finite $SU(2)$ cubes, $0<\delta<1$. The upper strict inequality follows by positivity of the shifted kernel trace. For the lower one, the unprojected kernel $\prod_e K$ is strictly positive definite as an integral operator. Expand the exponential of the full inner product into tensor powers. A zero quadratic form forces every polynomial moment to vanish, hence the function to vanish by polynomial density on the compact product of spheres. The spatial weight is strictly positive and gauge invariant, so $Q$ is injective on the invariant subspace. A plaquette half-trace minus its translate is a nonzero invariant function odd under $H$. It cannot be annihilated by $Q^n$, as would follow from equality of the two kernels in (5).

Fix $1\le i<n$. Put $x=X_i$, $y=X_{i+1}^g$ where $g$ consists of the actual intervening temporal links. The density on $(Y,x,y)$ is
$$
 \frac{c}{Z}\,a(x)\left(\prod_e K(x_e,y_e)\right)d(y),\qquad
 \begin{aligned}
     a(x)&=Q^i(Y,x)v(x),\\
     b(x)&=Q^i(HY,x)v(x),\\
     d(y)&=v(y)Q^{L-i-1}(y,Y).
 \end{aligned}                                                    \tag{6}
$$
The gauge change to $y$ preserves Haar measure, and the future weight is invariant in that argument. In particular the temporal links can be kept fixed when redrawing one old spatial link.

Number the links in the chosen order. Define the intermediate cut and incoming weight by
$$
 \begin{aligned}
 Z_k&=(y_1,\ldots,y_k,x_{k+1},\ldots,x_M),\\
 A_k(Z_k)&=\int a(x)\prod_{j\le k}K(x_j,y_j)\prod_{j\le k}dx_j .
 \end{aligned}
$$
Use the same formula with $b$ for $B_k$. The anchor $Y$ is retained. At $k=M$ the common factors cancel and $R_M=B_M/A_M$ is the next integer-cut ratio by gauge invariance. At any stage let $C$ denote the anchor and all common entries of $Z_k,Z_{k+1}$. With $e=k+1$ and $u=x_e,w=y_e$, the joint density of $(C,u,w)$ factors, up to a common constant, as
$$
                 A_k(C,u)\,K(u,w)\,D_k(C,w).                      \tag{7}
$$
Here $D_k$ integrates $d(y)\prod_{j>e}K(x_j,y_j)$ over $y_{j>e}$. The conditional law of $u$ at given $(C,w)$ is therefore proportional to $A_k(C,u)K(u,w)$. Cancellation shows
$$
       \mathbb E_0[R_k\mid C,w]=R_{k+1},\qquad
       \mathbb E_0[U_k\mid C,w]\ge U_{k+1}.                        \tag{8}
$$
The second inequality is conditional Jensen for the convex positive part. A single step of (8) suffices. No assertion that the unordered sequence of mixed cuts is a Markov chain is needed.

## 3. Paying once for each link

The conditional second-moment decomposition and (8) give
$$
     m_{i,k}-m_{i,k+1}
         \ge\mathbb E_0\operatorname{Var}(U_{i,k}\mid C,w)
         \ge\mathbb E_0\operatorname{Var}(U_{i,k}\mid\mathcal B_e),
                                                                    \tag{9}
$$
where $\mathcal B_e$ is all original links except $X_{i,e}$. The inclusion of the two conditioning fields in the indicated order is essential. In particular $w$ uses the next spatial slice and the temporal links, all of which stay fixed. The last quantity is half the mean squared redraw difference. The ordinary one-link conditional at fixed exterior is just density proportional to $e^{\beta x\cdot S_e}$ with $S_e$ the sum of six oriented staples.

Each $m$ is between $\delta$ and one. Divide (9) by $m_{i,k}$ and use $1-r\le-\log r$. The logarithms telescope from $m_{1,0}\le1$ to $m_n=\delta$. This proves (2). It discards the first time step where updating the anchor itself would change both inputs.

The ordinary pair of original and redrawn fields is exchangeable. Consequently
$$
  \frac{\mathbb E_0 (U-U^*)^2}{2m}
     =\frac{\mathbb E_0 (U-U^*)_+^2}{m}
     =\mathbb E_*\left[(1-U^*/U)_+^2\mid i,k\right].
$$
The positive part matters on $U=0$. Averaging this identity in (2) gives (4). For the physical conclusion, the displacement has $b(H)=1$ in the one-shift theorem at all large periods. A strict rate below any positive ordered upper limit of $\mathcal I/P$ occurs on cofinal indices, and the theorem applies there.

### One weighted test without individual normalizations

There is a way to work only with expectations in the ordinary law, without dividing by any $m_{i,k}$. A uniform average of unnormalized drops cannot suffice in (4). In fact (9) bounds their sum by one, so $DM$ times their uniform average is at most $D/(n-1)$, which vanishes in the ordered limits.

Number the positions by $j=(i-1)M+k$ from $0$ to $N-1$ with $N=(n-1)M$. In this paragraph $m_0=m_{1,0}$ and $m_N=\delta$ are the endpoints of this shorter list. Let
$$
 d_j=\mathbb E_0(U_j-U_j^*)^2/2,\quad
 r=e^{2\lambda/(DM)},\quad
 S_\lambda=\sum_{j<N} r^j m_j,\quad
 C_\lambda=\sum_{j<N} r^j d_j,\qquad \lambda>0.
$$
Then
$$
 \boxed{\displaystyle
 e^{\lambda P-2\lambda/D}\delta
    \ \le\ m_0+(r-1)S_\lambda-r C_\lambda.}                         \tag{W}
$$
For each term use $r m_{j+1}-m_j\le (r-1)m_j-r d_j$, multiply by $r^j$, and telescope. In particular a sufficient ordinary estimate for a selected physical mass of at least $\lambda$ is
$$
       DM\, C_\lambda\ \ge\ 2\lambda S_\lambda-DM\,B_P,\qquad
           B_P\ge0,\quad \log(1+B_P)=o(P)                         \tag{W1}
$$
on cofinal retained cubes. Use $(r-1)/r\le 2\lambda/(DM)$. The right side of (W) is then at most $1+rB_P$. The loss $2\lambda/D$ in the exponent is from leaving the anchor fixed. This argument needs no strict margin at the coefficient $2\lambda$ if the displayed error is controlled. The bound (W1) remains open.

Equivalently one can seek (W1) by a signed test. For any square-integrable real witness $G_j$ with zero conditional mean given the exterior of the old link, $d_j\ge\mathbb E_0[2U_jG_j-G_j^2]$. Subtract the conditional mean of $U_j$ before completing the square. Equality holds for the centered $U_j$ itself. This permits a local witness, such as a multiple of a link score with exterior-measurable coefficients. No exchange between the original and tilted laws is implicit here.

## 4. Two alternatives to a full conditional redraw

### A change at a prescribed angular scale

Choose a unit imaginary quaternion $b$ and an amplitude $0<h\le h_{\max}$. Both may depend on the exterior of the varied link. The bound $h_{\max}$ is deterministic. Consider the two replacements $x\mapsto x\exp(\pm hb/\sqrt\beta)$ of that one old spatial link. Choose the sign for which the directional derivative of the log Wilson weight at the starting point is nonnegative. Denote the resulting score by $\widetilde U$. At ties use either sign measurably. Then
$$
  \boxed{\displaystyle
 \mathcal I\ge
 \frac1{2(1+2e^{3h_{\max}^2})}\sum_{i,k}
       \frac{\mathbb E_0(U_{i,k}-\widetilde U_{i,k})^2}{m_{i,k}}.}   \tag{10}
$$
For the proof, condition on the other links. The log density on the link is $\beta x\cdot S_e$ up to a constant. Along a unit-speed rotation the absolute second derivative is bounded by $6\beta$. The selected sign therefore gives a change of log density at least $-3h^2$. On each sign branch the map is a Haar translation. Adding the two branches shows that the image measure is bounded above by $2e^{3h_{\max}^2}$ times the original measure. Subtract the **same** conditional mean of $U$ from both scores and use $(u-v)^2\le 2(u-z)^2+2(v-z)^2$. Apply (9) and the logarithmic telescope. This test has no volume-dependent or $\beta$-dependent penalty for fixed $h$. The sign was chosen from the Wilson action, without querying the two slab weights. The inequality controls the response to a specified rotation, not its nonvanishing.

### Two draws at a fixed intermediate cut

Condition on $C$ in (7). Draw $(u,w),(u',w')$ independently from the conditional joint law. With $F(u)=U_k(C,u)$, the first variance in (9) is bounded below, after averaging over $C$, by
$$
  \frac12\,\mathbb E\!\left[
   \operatorname{sech}^2\!\left(\frac{\beta}{2}(u-u')\cdot(w-w')\right)
                       (F(u)-F(u'))^2\right].                       \tag{11}
$$
To verify this, set $G(w)=\mathbb E[F(u)\mid C,w]$. The conditional mean square of $(F(u)-G(w))-(F(u')-G(w'))$ at fixed $C$ is twice the conditional prediction error. Reveal ordered $w,w'$ and the unordered pair of old values. The two ways of assigning the old values have odds $\exp(\beta (u-u')\cdot(w-w'))$ since the exterior factors in (7) cancel. With assignment probability $p$, the remaining conditional variance of that difference is $4p(1-p)(F(u)-F(u'))^2$. This equals the integrand before division by two. Coincident old values give zero. Apply conditional variance decomposition.

One can sum (11) divided by $m_{i,k}$ as in (2). For pairs with $\beta|u-u'||w-w'|\le K$ the factor is at least $\operatorname{sech}^2(K/2)$. It would be invalid to discard the factor on the strength of ordinary unweighted plaquette concentration alone.

### A projected force on one old link

Let $D_e$ be the three orthonormal infinitesimal right rotations at the moving input link. In the normalized incoming integrals $A_k,B_k$, let $t_+,t_-$ denote the mean of the sum of $D_e$ applied to the half-traces of the four incident spatial faces and the single inward temporal face. The spatial terms have full weight in $a,b$ in (6). The previous outward kernels in $A_k,B_k$ do not touch $e$. Thus $D_e\log R=\beta(t_--t_+)$ and, almost everywhere,
$$
              D_e U=\beta J,\qquad
              J=\mathbf1_{\{R<1\}}R(t_+-t_-).
$$
For the ordinary heat bath write $s=D_e\log p$ for the three-dimensional link score. Under its conditional law, $s$ has mean zero and covariance $\beta\mathbb E_0[x\cdot S_e\mid\mathcal B_e]I_3\preceq6\beta I_3$. Indeed integrate the second derivative of the density in any fixed unit direction. The second derivative of $x$ in that direction is $-x$. Haar integration by parts gives $\mathbb E_0[U s\mid\mathcal B_e]=-\beta\mathbb E_0[J\mid\mathcal B_e]$, valid also by Lipschitz approximation of the positive part. Use conditional Cauchy–Schwarz against $s$ in the direction of that conditional vector. Equation (9) yields
$$
 \mathcal I\ \ge\
   \frac{\beta}{6}\sum_{i,k}
     \frac{\mathbb E_0 |\mathbb E_0[J_{i,k}\mid\mathcal B_e]|^2}
          {m_{i,k}} .
$$
With $\Gamma$ the ordinary arithmetic average of the displayed fractions over all $(i,k)$, this gives $m_{\rm phys}\ge\limsup_P\limsup_D \beta DM\,\Gamma/12$. The inner average varies just one link. Its use here for every link is justified by the change of cut in (8).

If one first moves a set of links sharing no spatial plaquettes, all the incident spatial terms are fixed as functions of the moving input before integration, and cancel between the two means. These positions need only the single inward temporal face. The [four-color partition](WILSON_LOG_STRIP.md#1-what-can-be-discarded) permits $M/4$ such positions per tick. Using just their average changes the factor $1/12$ to $1/48$. While the face is local, the two laws used to average it still depend on the cut and anchor.

## 5. Exact dissipation on a continuous cut

We give a second representation that requires no inequalities at the one-link replacement. The cut can move simultaneously across the full slice. At any interior tick one can also move each link separately in the order of §2. This uses the [Gaussian insertion for a Wilson step](WILSON_GROWING_BAND_INFORMATION.md#2-continuous-reveal-inside-a-time-step), applied to the likelihood ratio and the ordinary periodic law.

For a simultaneous step $i\to i+1$ in a common frame write $x,y$ for the two arrays. A moving block of $r$ quaternions is embedded in $\mathbb R^{4r}$. Use $r=M$ for all links or $r=1$ in (7). Replace the crossing weight by the Gaussian kernel
$$
        G_s(x,z)=\left(\frac{\beta}{2\pi s}\right)^{2r}
                   e^{-\beta|x-z|^2/(2s)}.
$$
Indeed $G_1(x,y)$ is a constant multiple of $e^{\beta x\cdot y}$ since both squared norms equal $r$. For $0<s<1$ use the two factors $G_s(x,z)G_{1-s}(z,y)$ in place of $G_1$. Integrating $z$ restores the exact original weight. On an ordinary sample one draws
$$
        z=(1-s)x+sy+\sqrt{s(1-s)/\beta}\,N
$$
with $N$ an independent standard real Gaussian vector. All the extra frames below preserve the original marginal.

Write $\mu_+,\mu_-$ for the finite positive incoming measures on the moving coordinates for the two anchors, and $\nu$ for the outgoing measure, keeping the common cut entries and anchor as parameters. In (6) these have densities $a,b,d$ respectively. In (7) use the corresponding incoming and outgoing factors. Put
$$
  A_s(z)=\int G_s(x,z)\,d\mu_+(x),\qquad
  B_s(z)=\int G_s(x,z)\,d\mu_-(x),\qquad
  C_s(z)=\int G_{1-s}(z,y)\,d\nu(y).
$$
All constants converting the kinetic weight to $G_1$ are common. The joint law at the moving cut has density proportional to $A_s C_s$ in the common variables and $z$, with normalization independent of $s$. Use $R_s=B_s/A_s$, $U_s=(1-R_s)_+$ and $m_s=\mathbb E_0 U_s^2$ as in (1), where the expectation includes the insertion.

**The first step.** Between times $0$ and $1$ use the entire slice. Use two temporal frame variables $g_0,g_1$ and crossing kernel $G_1(Y^{g_0},X_1^{g_1})$ with product Haar before weighting. The relative frame $g_0^{-1}g_1$ is the original temporal link array and the extra common frame is Haar. In the incoming measures use the Haar orbit of $Y$ and that of $HY$, respectively, with the common coefficient $v(Y)=v(HY)$. This averaging ensures that at $s=1$ the ratio uses the gauge-projected kernel in both numerator and denominator. Fixing the initial representative without this average would not justify that endpoint.

At $s\downarrow0$ the moving point converges to a point on the ordinary orbit. The two orbits are disjoint almost surely. For instance, equality would equate two disjoint translated plaquette traces, a zero probability event for product Haar and hence also for the positive Wilson density. For each such fixed anchor the disjoint compact orbits have positive separation. The Gaussian weight of the shifted orbit is exponentially smaller in $1/s$ than the contribution of a sufficiently small neighborhood of the incoming point on the ordinary orbit. That neighborhood has positive orbit measure. This gives $R_s\to0$ on the ordinary draw, so $m_{0+}=1$ by bounded convergence.

**Other endpoints.** At later incoming cuts both densities are positive continuous functions on the same compact product of spheres. The ratio at $s\downarrow0$ is an average of their ratio with weights given by $G_s$ times the positive ordinary incoming measure. As $z$ tends to $x$, the weight outside any fixed neighborhood of $x$ is exponentially small compared with the weight in a smaller neighborhood. This proves the initial-cut limit. At $s\uparrow1$ the incoming convolutions converge directly to those with kernel $G_1$, and $z\to y$. These endpoint arguments can be made with the same sampled Gaussian at each $s$. They require no uniformity in the number of coordinates. In the all-link case the next ratio is gauge invariant and hence unchanged by the temporal frame.

**Interior calculation.** Let $\phi(r)=(1-r)_+^2$. For a smooth function of the ratio, the heat equations for $A_s,B_s$ give
$$
 \left(\partial_s-\frac{\Delta}{2\beta}\right)
        (A_s\phi(R_s))
    =-\frac{A_s}{2\beta}\phi''(R_s)|\nabla R_s|^2.                 \tag{12}
$$
Indeed $A_s R_s=B_s$ solves the same forward equation, canceling all the terms multiplying $\phi'$ after expansion. The outgoing factor satisfies the backward equation. Multiply (12) by $C_s$, integrate and use integration by parts in $z$. This yields
$$
 -\frac{d}{ds}m_s=\frac1{\beta}\mathbb E_0
                \mathbf1_{\{R_s<1\}}|\nabla R_s|^2.                 \tag{13}
$$
All derivatives here are Euclidean derivatives of the inserted coordinate. To justify the nonsmooth point, first mollify $\phi$ on the real line. Its derivative is continuous and its weak second derivative is the bounded step function $2\mathbf1_{\{r<1\}}$. At a level set the gradient of a smooth scalar function vanishes almost everywhere on that set, by local coordinates at regular points. Thus the value at the corner is immaterial. At fixed cutoff and $s$ in any compact subinterval of $(0,1)$, the compact incoming and outgoing supports give Gaussian tails. Derivatives of each convolution grow relative to it at most polynomially in $|z|$, and the ratio of incoming convolutions is bounded by an exponential linear in $|z|$ with cutoff-dependent constants. These bounds follow by factoring out the common Gaussian in $z$. They justify integration by parts, dominated convergence and the integrated form of (13) on every such subinterval.

Denote by $b_+(z),b_-(z)$ the mean of the incoming coordinate $x$ in the two incoming integrals given $z$ and the common variables. Differentiating the two Gaussian weights gives
$$
            \nabla R_s=\frac{\beta} s R_s(b_--b_+).
$$
Thus, with $j$ indexing moving blocks consecutively from the anchor to the halfway cut,
$$
 \boxed{\displaystyle
  \mathcal I=\sum_j\int_0^1
   \frac{\beta}{s^2}
   \frac{\mathbb E_0\big[\mathbf1_{\{R_s<1\}}R_s^2|b_--b_+|^2\big]}
        {\mathbb E_0(1-R_s)_+^2}\,ds.}                              \tag{14}
$$
Indeed (13) makes the denominators nonincreasing, bounded below by $\delta>0$. Integrate the logarithmic derivative and use the endpoint limits, with monotone convergence for the nonnegative integral. The logarithm telescopes from $1$ to $\delta$. All ratios in (14) are ratios of expectations. The apparent $s^{-2}$ singularity is handled by the identity, without a pointwise estimate uniform in $s$.

## 6. Restriction to almost equal forward weights

Fix $0<\eta\le1$. Set $c_\eta=2\eta-\eta^2$ and
$$
 \phi_\eta(r)=(1-r)_+^2-(1-\eta-r)_+^2.
$$
For $r\ge0$, $c_\eta\phi(r)\le\phi_\eta(r)\le\phi(r)$ because $(1-\eta-r)_+\le(1-\eta)(1-r)_+$. At the initial endpoint the value is $c_\eta$. At the final endpoint its expectation lies in $[c_\eta\delta,\delta]$. Compute $\mathcal I_\eta$ by replacing the indicator in (14) by $\mathbf1_{\{1-\eta<R_s<1\}}$ and the denominator by $\mathbb E_0\phi_\eta(R_s)$. The same proof gives
$$
              \mathcal I+\log c_\eta\ \le\ \mathcal I_\eta
                             \ \le\ \mathcal I .                    \tag{15}
$$
In particular any fixed window, or a window with $|\log\eta|=o(P)$ uniformly along the successful indices, gives the **same exponential rate**. The normalization changes with the window and cannot be omitted. This identifies a specific remaining problem for the two slab integrals. Prove a strictly positive lower bound on $\mathcal I_\eta/P$ on cofinal indices, with the actual Wilson coefficient. The calculation does not imply such a bound.

## 7. Other translations and the scope of the finite argument

For an arbitrary nonzero shift $h$ one can sample a fair sign and use $H=\pm h$ for the comparison, keeping the sign in all cuts and expectations. Under reversal of the sign and the change $Y\mapsto HY$, the midpoint weights are exchanged. This proves (5) for the average over signs because the two translated real traces agree. The first-step orbit separation also holds for a one-tick shift. A translated elementary plaquette distinct from the first has at least one link absent from the other. Varying that link in Haar measure rules out equality of the two traces almost surely. For strict positivity of the deficit in this case, equality of the kernels would give $Q^n(I-V_h)F=0$ for every invariant $F$ by commutation. Injectivity would make every such $F$ translation invariant, contradicted by a plaquette trace. The finite arguments carry over. For the physical conclusion [the displacement penalty](WILSON_ONE_SHIFT.md#1-result-and-quantifiers) now matters. The exponent is computed from $(\mathcal I+2\log b(h))/P$, where $b(h)=\min(1,\|h\|_{\rm circ,\infty}/D)$. A small physical shift alone can make a deficit small.

The factorization, Jensen and heat arguments also hold for unitary matrix Wilson actions using a faithful finite-dimensional representation with real inner product $\Re\operatorname{Tr}(X^\dagger Y)/\dim$ and normalized squared norm one for every represented group element. In (12)–(14) take the Euclidean space of the corresponding real matrix entries in orthonormal coordinates, adjusting the kernel dimension. The orbit separation condition must hold for the first-step assertion. For a connected nontrivial compact matrix Lie group, the normalized real character is nonconstant and real analytic, so independent variation of a link in a distinct elementary plaquette suffices. No general-group continuum extraction follows from this finite observation. The estimate in (10) used the quaternion link metric.

## 8. Why rare drops must also be considered

The probability test after (4) is sufficient. A fixed threshold need not capture a positive second moment. The following exact control is a two-state chain, with no spatial field construction. Take $M=1$ and the transition $Q(x,y)=(1+rxy)/2$ on signs, with the involution $H x=-x$, $r=\exp(-\lambda/D)$ and $\lambda>0$. For $L=PD=2n$ the two eigenvalues are $1,r$, and
$$
 \delta=\frac{2r^L}{1+r^L},\qquad
  \lim_{P\to\infty}\frac{-\log\delta}P=\lambda .
$$
The score at time $i$ is $U_i=2r^i\mathbf1_{\{X_i=Y\}}/(1+r^i)$. Write
$$
 p_i=\Pr_0(X_i=Y)=\frac{(1+r^i)(1+r^{L-i})}{2(1+r^L)},\qquad
 w=\Pr_0(X_{i-1}\ne X_{i+1})=\frac{(1-r^2)(1-r^{L-2})}{2(1+r^L)} .
$$
These follow by multiplying the two ordinary transition kernels around the ring. Given opposite neighbors the central spin is fair. Given equal neighbors it has variance as an indicator equal to $(1-r^2)^2/[4(1+r^2)^2]$. The score tilt at fixed $i$ conditions on $X_i=Y$. Consequently the chance of a nonzero drop in that experiment is
$$
 a_i=\frac{w+(1-w)((1-r^2)/(1+r^2))^2}{4p_i}.
$$
Indeed the conditional probability of starting at $Y$ and redrawing its opposite is the ordinary conditional variance of the agreement indicator. Divide by $p_i$.

Here $T=\sqrt D$ on a drop and zero otherwise. At fixed $P$, $a_i=O_\lambda(D^{-1})$ uniformly since $p_i\ge1/2$. Also $Dw\to\lambda\tanh(\lambda P/2)$ and the other numerator term times $D$ tends to zero. The time average of $1/p_i$ tends to two in the ordered limits. To see this, use $|1/p_i-2|\le 2(r^i+r^{L-i})$ and sum the geometric series. Thus for every fixed $a>0$,
$$
  \lim_{P\to\infty}\lim_{D\to\infty}\Pr_*(T>a)=0,\qquad
  \lim_{P\to\infty}\lim_{D\to\infty}\mathbb E_* T^2=\lambda/2.
$$
The right side of (4) detects $\lambda/4$ in this example. It would lose that rate if one kept only the probability of a typical-sized change. For the Wilson question one can instead use any moving level $a(P,D)$ provided $a(P,D)^2\Pr_*(T\ge a(P,D))$ has a positive cofinal lower bound, or retain the whole second moment. This example does not determine the tail of the Wilson score.

## 9. Verification and limitations

~~~sh
python3 -B -W error scripts/check_wilson_shift_flow.py | diff -u data/wilson_shift_flow.json -
python3 -B -W error scripts/check_wilson_shift_flow.py --lean
~~~

The [finite code](scripts/check_wilson_shift_flow.py) uses exact rational arithmetic on eight periodic $\mathbb Z/2$ examples, with two or three sites, two strengths and two orders. Take a degenerate spatial torus of size $m\times1$ with $m=2,3$. Its spectator loops are spins. There is one spatial plaquette per site coupling successive spectator spins and one temporal plaquette per spin and tick. The longitudinal sector factors out and is fixed by translation. In the spectator transfer, $t^2=e^\beta$ and each spatial endpoint has half-weight $t^{\sum x_e x_{e+1}}$. The three-site example permits a noninvolutive shift, with the two signs related by spatial reflection. These models test the formulas only.

The replay checks the conditional ratios, two-draw estimate, full conditional redraw and tilted positive drop at 56 advancing cuts, including 14,336 redraw terms and 16,384 assignment pairs. It also checks (W) and its terminal term with exact differences in 24 weighted sums. For independent numerical checks of (13)–(15) in a binary channel it compares Gaussian quadratures on 12 interior intervals for both the raw change and the logarithmic change, with absolute tolerance $10^{-8}$ and spatial integral truncated outside $[-12,12]$. This supplies a numerical diagnostic only. The separate two-state calculation in §8 was checked by direct summation on 48 time positions across nine rings.

The [Lean file](UnifiedTheory/Audit/WilsonShiftFlow.lean) and [queries](scripts/CheckWilsonShiftFlow.lean) check 27 finite deductions. They cover the exchange at the terminal cut, conditional Jensen and the redraw variance identity for finite sums, the logarithm and geometric-weight telescopes, and algebra used in the differential and window arguments. None of the measure-theoretic passages, uniform estimates or field reconstruction is certified by that check.

The [rigid translation obstruction](WILSON_SHIFT_ALIGNMENT.md#5-consequences-for-complete-strips-and-transports) concerns a different change to the field. A single-link redraw changes the shape of a spatial slice. The [spatial diffusion test](WILSON_SHIFT_SPECTRAL.md) and the [thermal momentum test](WILSON_SHIFT_CELLS.md) give separate sufficient conditions. All of these routes still need an infrared estimate for the actual refining cubes. This note gives no unconditional existence or mass theorem.
