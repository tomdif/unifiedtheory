# Where a Wilson likelihood drop can contribute

31 December 2026 · Proof for review · [Advancing cuts](WILSON_SHIFT_FLOW.md) · [Fixed-lag alignment](WILSON_SHIFT_ALIGNMENT.md) · [Checks](scripts/check_wilson_shift_drop_window.py) · [Record](data/wilson_shift_drop_window.json)

## 1. Results for the interacting cube

Use the ordinary isotropic $SU(2)$ Wilson cube of side $L=PD=2n$ and coefficient $\beta$ as in [the advancing-cut argument](WILSON_SHIFT_FLOW.md#1-result-and-missing-estimate). Take a half-period spatial shift $H$, $M=3L^3$ spatial links per cut, and any deterministic orders. Write $R=B/A$ for the shifted-to-ordinary forward likelihood ratio, $U=(1-R)_+$ and $m=\mathbb E_0 U^2$. A star denotes redrawing the one old spatial link in the ordinary law given every other link. The two scores in a redraw are evaluated at the **same** advancing cut. With $j=(i-1)M+k$, $1\le i<n$, $0\le k<M$ and $N=(n-1)M$, put
$$
   d_j(E)=\frac{\mathbb E_0[(U_j-U_j^*)_+^2\mathbf1_E]}{m_j},
   \qquad m_0=m_{1,0},\quad m_N=\delta=1-\chi,\quad
   \mathcal I=-\log\delta.
$$
With no event restriction abbreviate $d_j(E)$ to $d_j$. The tilted experiment of the flow note has $T=\sqrt{DM}(1-U_j^*/U_j)_+$, with
$$
 \mathbb E_*[T^2\mathbf1_E]=\frac{DM}{N}\sum_{j<N}d_j(E).
$$
Use $m^{\rm cut}_a$ for the integer cut at lag $a$ from the anchor. All assertions below concern the actual Wilson law at the indicated parameters.

**A growing initial interval.** Fix $\nu>1$ and put $r=\lceil a^\nu\rceil$. There are positive constants $C,c$ depending on $\nu$ such that, for integer $a$ sufficiently large, $L\ge Cr$ and $\beta\ge C r^{20}$,
$$
 \boxed{\displaystyle
  1-m^{\rm cut}_a+\sum_{j<(a-1)M} d_j
               \le C\exp[-c(L/r)^3].}                              \tag{1}
$$
In particular along $\beta\asymp\log D$ one may take $a=\lfloor\beta^\alpha\rfloor$ for **any** fixed $0<\alpha<1/20$ by choosing $1<\nu<1/(20\alpha)$. The whole exact dissipation integral from the anchor up to that cut in [the flow identity (14)](WILSON_SHIFT_FLOW.md#5-exact-dissipation-on-a-continuous-cut) is also exponentially small. This controls even rare drops weighted by their squared size. The length in physical units still tends to zero.

**A bound on the omitted tails of the drop sum.** At every cutoff, for $0<\theta<1$,
$$
 \boxed{\displaystyle
 \sum_{j<N} d_j\!\left(
      \{U_j\le\theta\sqrt{m_j}\}\ \cup\
      \{R_j^*\le\theta\}\right)
       \le (2\theta+\theta^2)(1+\mathcal I).}                       \tag{2}
$$
The first threshold scales with the root mean square at the individual cut. The second is absolute, even when the score has exponentially small mean square. The factor $DM$ in $T^2$ is already accounted for in the formula just above (1). A small probability under the score tilt alone would give a much weaker estimate.

**Exact localization of the continuous flow.** The [moving-threshold identity below](#an-exact-moving-threshold-for-the-continuous-flow) recovers the full exponential rate using only forces on scores above $P\sqrt m/(1+P)$, with a modified denominator. A second option uses a subinterval of $\sqrt m/(1+P)<U<1/P$. This is an equality up to an additive $O(\log P)$ in $\mathcal I$, hence a test in both directions for its exponential rate.

**An arbitrarily narrow interval at the ordinary mean scale.** A [second identity](#both-thresholds-moving-at-the-ordinary-mean-scale) uses forces only on $z_s<U<(1+d)z_s$ for a scalar $z_s$ between $2\mathbb E_0 U/5$ and $\mathbb E_0U$. It detects the positivity of the same exponential rate within constant factors, **uniformly in $0<d\le1$**, even if $d$ decreases arbitrarily rapidly with the cutoff. This controls the region of score values that needs to be sampled. It does not give a lower bound on the force there.

**The incoming odds at the old link.** For the first quarter of positions in each tick, ordered as one of the independent colors of [the four-color partition](WILSON_LOG_STRIP.md#1-what-can-be-discarded), one may replace the second event in (2) by
$$
                        R_j\le\theta e^{-4\beta}            \tag{3}
$$
when summing over these positions. This includes every angular jump, however atypical. Assume $\limsup_D\beta/\log D<1/2$ at each sufficiently large retained period. Then $\sqrt{DM} e^{-4\beta}\to\infty$ at fixed such $P$. In particular the sum over these positions with $R_j\le K/\sqrt{DM}$ is at most
$$
           \frac{K^2 e^{8\beta}}{DM}(1+\mathcal I)                   \tag{4}
$$
for every fixed $K>0$ once $D$ is sufficiently large. Under the one-shift and selection hypotheses with finite selected mass this contribution to $\mathbb E_*T^2$ vanishes in the ordered limits. The corresponding estimate for **all** positions with a specified angular cutoff is in §3.

These estimates remove some possible sources of the second moment. They leave open a lower bound on the middle and late cuts, including the possibility of rare jumps at scores that pass both thresholds in (2).

## 2. Localizing a sum of losses by moving thresholds

Use [the two successive cuts and their common variables](WILSON_SHIFT_FLOW.md#2-moving-the-cut-on-the-actual-periodic-cube). At each step $R_{j+1}=\mathbb E_0[R_j\mid\mathcal C_j]$ where $\mathcal C_j$ contains the common variables and the new link in the common frame. This sigma field is contained in $\mathcal B_j$, the whole original exterior of the redrawn link. Only the individual inclusions are needed. In particular $1\ge m_j\ge m_{j+1}\ge\delta>0$, and $\sum d_j\le\mathcal I$.

For $0<t\le1$ consider either of the following pairs of functions on nonnegative likelihood ratios $x$.
$$
 \begin{array}{c|c|c}
 & F_t(x)&g_t(x)\\ \hline
 1&(1-x)_+^2-(1-t-x)_+^2& \min(t,(1-x)_+)\\
 2&(t-x)_+^2&(t-x)_+
 \end{array}
$$
In both cases $F_t'=-2g_t$, with $g_t$ nonincreasing and $1$-Lipschitz. Thus
$$
 F_t(x)-F_t(y)-F_t'(y)(x-y)\ge |g_t(x)-g_t(y)|^2.
$$
Indeed integrate the derivative difference on the interval, using the triangle of base and height $|g_t(x)-g_t(y)|$ inside the area for $g_t$. Conditional expectation at $y=R_{j+1}$ gives
$$
 \mathbb E_0 F_t(R_j)-\mathbb E_0 F_t(R_{j+1})
     \ge\mathbb E_0\operatorname{Var}(g_t(R_j)\mid\mathcal B_j)
     =\mathbb E_0(g_t(R_j)-g_t(R_j^*))_+^2.                         \tag{5}
$$
For the last equality use ordinary conditional redraw exchangeability. In row 1 the squared positive drop equals the original one when $U_j\le t$. In row 2 this holds on $R_j^*\le t$.

Put $t_j=\theta\sqrt{m_j}$ in row 1 and $t_j=\theta$ in row 2, and $F_j=\mathbb E_0 F_{t_j}(R_j)$. The thresholds are nonincreasing and both functions increase in $t$, so the left side of (5) at $t_j$ is at most $F_j-F_{j+1}$. Moreover $F_j\le A m_j$ with $A=2\theta$ or $\theta^2$, respectively. For row 1 use $F_{t_j}\le 2t_j U_j$ and Cauchy–Schwarz. For row 2 use $(t_j-R_j)_+\le t_j U_j$ pointwise, since $0<t_j\le1$. Now
$$
  \sum_{j<N}\frac{F_j-F_{j+1}}{m_j}
 \le A\left(1+\sum_{j=1}^{N-1}(1-m_j/m_{j-1})\right)
 \le A(1+\mathcal I).
$$
This proves (2), including the two separate estimates with their own constants.

There is also a version whose cost is bounded independently of $\mathcal I$. Replace $\theta$ throughout the thresholds by $\theta m_j^\gamma$, $\gamma>0$. The respective right sides become $2\theta(1+1/\gamma)$ and $\theta^2(1+1/(2\gamma))$. Indeed
$m_j^\gamma(1-m_j/m_{j-1})\le\int_{m_j}^{m_{j-1}} x^{\gamma-1}dx$, and likewise for $2\gamma$. Thus after conversion to the normalized second moment the omitted terms tend to zero with growing $P$.

### An exact moving threshold for the continuous flow

Use [the Gaussian bridge and the differential identity](WILSON_SHIFT_FLOW.md#5-exact-dissipation-on-a-continuous-cut) at each block. At time $0<s<1$ write $R=R_s$, $U=(1-R)_+$, $m=m_s$ and set
$$
             W_s=\frac{\beta}{s^2} R^2 |b_--b_+|^2 ,
$$
using the two conditional means of the incoming coordinates. Expectations in this paragraph include the inserted Gaussian. Fix $0<\eta\le1$ and $\lambda>0$ throughout the cube. At each cut solve
$$
  a_s=\lambda\sqrt{h_s},\qquad
  h_s=\mathbb E_0\big[(U-a_s)_+^2-(U-\eta)_+^2\big].
$$
There is one solution $0<a_s<\eta$ since the expectation decreases continuously from a strictly positive value to zero on $[0,\eta]$, while $a_s^2/\lambda^2$ strictly increases. The bounds
$$
   \frac{\eta}{1+\lambda}\sqrt m\le\sqrt{h_s}\le\sqrt m,
     \qquad a_s\ge\frac{\lambda}{1+\lambda}\eta\sqrt m             \tag{5a}
$$
follow by taking norms in $U\le a_s+(U-a_s)_+$, then using
$\|(U-a_s)_+\|_2\le\sqrt{h_s}+\|(U-\eta)_+\|_2\le\sqrt{h_s}+(1-\eta)\sqrt m$.

For a fixed cutoff $a\in(0,\eta)$, let $F(s,a)$ denote the expectation defining $h_s$ with this cutoff. The two heat identities give
$$
  \partial_s F(s,a)=-\mathbb E_0[W_s\mathbf1_{\{a<U<\eta\}}],
   \qquad \partial_a F(s,a)=-2\mathbb E_0(U-a)_+.
$$
For the first identity use $(U-a)_+=(1-a-R)_+$. The same Gaussian domination as in the flow proof works locally in $s,a$. At a level set in the inserted coordinate the gradient vanishes almost everywhere on that level set, so the integrals of the displayed derivatives are continuous by dominated convergence. This suffices for implicit differentiation, since $\partial_a(F(s,a)-a^2/\lambda^2)<0$. Using $a_s'=a_s h_s'/(2h_s)$ gives
$$
 \boxed{\displaystyle
 -(\log h_s)'=
      \frac{\mathbb E_0[W_s\mathbf1_{\{a_s<U<\eta\}}]}
           {h_s+a_s\mathbb E_0(U-a_s)_+}.}                        \tag{5b}
$$
The second term of the denominator is the contribution from the moving threshold.

The cutoff and $h_s$ match across block endpoints by the endpoint convergence of $U$ and uniqueness of the root. Indeed extract a convergent subsequence of the cutoffs in $[0,\eta]$ and pass to the limit in their defining equation using bounded convergence. In particular the initial law has $U=1$ and the terminal law has $m=\delta$. Denote by $\mathcal J_{\lambda,\eta}$ the sum of the integrals of the right side of (5b) over all blocks, beginning at the anchor. Monotonicity and the endpoint bounds (5a) yield
$$
       |\mathcal J_{\lambda,\eta}-\mathcal I|
                   \le 2\log((1+\lambda)/\eta).                     \tag{5c}
$$
Thus one can take $\lambda=P$ and either $\eta=1$ or $\eta=1/P$ at large periods. In the second case only $a_s<U<1/P$ contributes, with $a_s\ge \sqrt m/(1+P)$. The indicator in (5b) uses the actual root, even when its lower bound is used to describe the range. The argument does not estimate the size of the force there.

### An exact test at one random link

For $\eta=1$, $U<1$ throughout the interior and the denominator of (5b) is
$$
              B_s=\mathbb E_0[U(U-a_s)_+].
$$
This defines a probability tilt by $U(U-a_s)_+/B_s$ on the ordinary inserted law. Its support has probability at least $(1+\lambda)^{-2}$ under the $U^2/m$ tilt by (5a), and its density relative to that tilt is bounded by $(1+\lambda)^2$.

Draw one of the $N$ advancing positions uniformly, draw $s$ uniformly in $(0,1)$, and then use this modified tilt for the one-link bridge at that position and time. Define on its support
$$
                   Z_\lambda^2=\frac{DM\,W_s}{U(U-a_s)_+}.
$$
Let $\mathbb E_\#$ denote this experiment. The contribution of these $N$ blocks to $\mathcal J_{\lambda,1}/P$ is exactly $(1/2-1/(PD))\mathbb E_\# Z_\lambda^2$. The omitted first block from the anchor to tick one contributes at most $-\log m^{\rm cut}_1$ before dividing by $P$. In fact $h_{0+}=1/(1+\lambda)^2$ there and its final value is at least $m^{\rm cut}_1/(1+\lambda)^2$. Consequently
$$
 \left|\frac{\mathcal I}{P}
    -\left(\frac12-\frac1{PD}\right)\mathbb E_\# Z_\lambda^2\right|
     \le \frac{2\log(1+\lambda)-\log m^{\rm cut}_1}{P}.              \tag{5d}
$$
By (1) and monotonicity, the first-block cost is exponentially small on the indicated refining history. In particular for $\lambda=P$ the exact ordered upper rate of $\mathcal I/P$ is one half the ordered upper limit of this second moment. The result concerns the continuous force, which can still be concentrated on a very small subset of the retained region. The discrete redraw test in (2) is separate.

### Both thresholds moving at the ordinary mean scale

For this version choose $0<d\le1$ independently on each cube, keeping it fixed along the cuts of that cube. Write $\ell_s=\mathbb E_0U$. Define $z=z_s$ by
$$
     z=\frac1d\int_1^{1+d}\mathbb E_0(U-vz)_+\,dv .
$$
The right side is continuous nonincreasing from $\ell_s>0$ to zero, so there is a unique positive solution. Since $U\le1$ one has $z\le1-z$ and $(1+d)z\le1$. Dropping the positive part in the integral gives the other useful bound
$$
          \frac{\ell_s}{2+d/2}\le z\le \ell_s .
$$
Integrate in $v$ and write $A=(U-z)_+$, $B=(U-(1+d)z)_+$. Then $2d z^2=\mathbb E_0(A^2-B^2)$. The identity analogous to (5b) is
$$
 \boxed{\displaystyle
     -(\log z_s^2)'=
       \frac{\mathbb E_0[W_s\mathbf1_{\{z_s<U<(1+d)z_s\}}]}
            {\mathbb E_0[U(A-B)]}.}                               \tag{5e}
$$
Indeed at fixed $z$ the derivative of the expectation in $s$ is minus the numerator, and its derivative in $z$ is $-2\mathbb E_0[A-(1+d)B]$. The factor after implicit differentiation is
$$
    2d z^2+z\mathbb E_0[A-(1+d)B]=\mathbb E_0[U(A-B)].
$$
It lies between $d z^2$ and $d z\ell_s$, since $A+B\le2U$ and $0\le A-B\le dz$. In particular the implicit derivative is well defined. The continuity and endpoint arguments for (5b) apply again.

Let $\mathcal K_d$ be the sum of the integrals in (5e) from the anchor to the halfway cut. At the initial point $z_0=1/(2+d/2)$, by substituting $U=1$. At the terminal point $\delta\le\ell_{\rm end}\le\sqrt\delta$. Hence
$$
             \boxed{\displaystyle
       \mathcal I-2\log(2+d/2)\le\mathcal K_d\le2\mathcal I.}        \tag{5f}
$$
In particular the bounds hold if $d=e^{-D}$, without any limiting interchange in the likelihood densities. The defining equation uses the positive part of the score above each trial threshold. No regularity of its probability density is assumed. The force on a narrow interval is divided by a factor of order $d$.

One can use an ordinary experiment. Choose an advancing position uniformly among the $N$ positions and an independent uniform bridge time $s\in(0,1)$. Use the ordinary law and the unweighted one-link Gaussian insertion, denoting this combined expectation by $\mathbb E_\circ$. Compute $z_s$ and $\ell_s$ **at the chosen cut and bridge time** before averaging. Put
$$
    H_d=DM\,\mathbb E_\circ\!\left[
       \frac{W_s}{d z_s\ell_s}\mathbf1_{\{z_s<U<(1+d)z_s\}}\right].
$$
The omitted initial block costs at most $-2\log m^{\rm cut}_1$ by the same endpoint bounds. Thus
$$
 \left(\frac12-\frac1{PD}\right)H_d
   \le\frac{\mathcal K_d}{P}
   \le(2+d/2)\left(\frac12-\frac1{PD}\right)H_d
                                  -\frac{2\log m^{\rm cut}_1}{P}.
$$
On the refining history in (1), with $\mathcal L=\limsup_P\limsup_D$ on the retained indices, this proves
$$
       \frac14\mathcal L H_d
          \le \mathcal L(\mathcal I/P)
          \le\frac54\mathcal L H_d .                               \tag{5g}
$$
The inequalities compare the half-shift rate, which under the one-shift assumptions is a lower bound on the selected mass. They do not give an upper bound on that mass. For this test neither the original tilt by $U^2$ nor the modified tilt in (5d) is needed. The normalized response on the indicated score interval is still an interacting Wilson quantity.

**An obstruction to using typical samples with this localization.** For every prescribed sequence $p_{P,D}>0$ one may choose $d=d(P,D)>0$ so that the integrand in $H_d$ is nonzero with ordinary probability at most $p_{P,D}$ while (5g) continues to hold. Indeed fix the cube first. As $d\downarrow0$, $z_s$ converges to the unique positive solution of $z=\mathbb E_0(U-z)_+$ by compactness and the defining equations. At fixed $s$ the set where $U$ equals that limiting level and $W_s>0$ has probability zero. Conditional on the common variables the Gaussian insertion has a density, and $W_s=|\nabla R_s|^2/\beta$. Where the gradient is nonzero the specified level of the smooth ratio is locally a hypersurface. Thus the indicator of the active interval times $\mathbf1_{\{W_s>0\}}$ tends to zero almost surely. Bounded convergence over the ordinary experiment, including $s$, proves the assertion.

For example take $p_{P,D}=\exp(-L^4)$. A positive half-shift rate would then preclude uniform integrability of the corresponding nonnegative variables defining $H_d$ along the successful cuts. This illustrates how rate information can reside entirely on rare events in an exact continuous test. The width was chosen for this purpose. This conclusion does not assert that the original single-link redraw $T$ itself has such tails.

## 3. Locality and the size of an angular jump

For any order let $s_j$ count the spatial plaquettes at the old link $e$ that also contain a previously advanced link in that tick. There are at most four. Fix all links except $e$, and write $u,u'$ for two choices there. In the unnormalized incoming integrals the $4-s_j$ spatial faces with no earlier advanced link factor out and cancel between the two likelihoods. Each remaining spatial face has full coefficient $\beta$, and the single inward temporal face has coefficient $\beta$. The outward kinetic factor at $e$ has yet to be included. Gauge integration does not affect the following pointwise comparison. Varying $u$ in one real plaquette half-trace changes it by at most $|u-u'|$ in the quaternion chord. Positivity of both integrals therefore gives
$$
       |\log R_j(u)-\log R_j(u')|
             \le 2\beta(1+s_j)|u-u'|.                              \tag{6}
$$
In particular the second term of (2) applies on the entire event
$$
      R_j\exp\{2\beta(1+s_j)|u-u^*|\}\le\theta.
$$
The first color has $s_j=0$. Using the diameter two proves (3), and row 2 of (5) at $\theta=K e^{4\beta}/\sqrt{DM}$ gives (4). Under the one-shift hypotheses $\limsup_P\limsup_D\mathcal I/P\le m_{\rm phys}$, so a finite selected mass bounds $\mathcal I/P$ eventually in the ordered limits. The decay in (4) then follows since $DM=3P^3D^4$.

For all positions the analogous bound on the event
$$
               R_j\le K/\sqrt{DM},\qquad |u-u^*|\le h
$$
is $K^2e^{20\beta h}(1+\mathcal I)/(DM)$, provided $Ke^{10\beta h}/\sqrt{DM}\le1$. This is negligible at fixed $h>0$ with $5h\limsup_D\beta/\log D<1$, under the same ordered assumptions. The angular condition is typical if $\beta\to\infty$. In fact for any one incident face in the same exterior, the distance between its two plaquette words equals $|u-u^*|$. By the triangle inequality one word then differs from identity by more than $h/2$ if the link jump exceeds $h$. Both full fields have the ordinary marginal before tilting. The [single-face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) and the tilt density at most $1/m_j$ give
$$
 \Pr_*(|u-u^*|>h\mid j)
     \le \frac{2^{5/2}}{m_j}\exp(-\beta h^2/16).                    \tag{7}
$$
Use the face exponential moment at coefficient $1/2$ for that single orientation and $1-\Re U_p=|1-U_p|^2/2$. At fixed sufficiently large $P$ in the finite-mass setting, $1/m_j\le e^{O(P)}$ uniformly in late meshes, proving typicality. Bound (7) alone does **not** dispose of the large-angle contribution to the scaled second moment outside the first color.

## 4. A test at growing lattice lag

We prove (1) directly. At temporal separation $a$ we test an average of the flux over a spatial region of the same scale. We will compare its behavior on disjoint four-cubes to that of a lattice Gaussian curl as in [the fixed-lag argument](WILSON_SHIFT_ALIGNMENT.md#3-conditional-estimates-in-boxes-of-fixed-lattice-size). The estimates below quantify the growth of the cube and the stencil.

Choose an integer $q$ with
$$
                    q+2<\nu(q-1/2).                                \tag{8}
$$
Fix a smooth nonnegative nonzero function $f$ compactly supported in $(-1,1)^3$. Let $w_a(x)=a^{-1} f(x/a)$ on $\mathbb Z^3$ and let $\varphi_a$ be its $q$-fold forward difference with step $a e_3$. Thus $\|\varphi_a\|_1\le C_q a^2$ and its support has radius $O_q(a)$. For a spatial slice $X$ at root $z$ transport each $12$ plaquette at $z+x$ back to $z$ along a prescribed shortest coordinate path. Write $P^z_{12}(z+x)$ for the conjugated plaquette. Use the bounded feature
$$
        \psi_X(z)=\exp\left(-\frac12\left|
           \sqrt\beta\sum_x \varphi_a(x)\Im P^z_{12}(z+x)
                                      \right|^2\right),             \tag{9}
$$
with the three imaginary quaternion coordinates. Its norm is gauge invariant, and translations carry the stencil along. All paths lie in the corresponding $O_q(a)$ neighborhood. Since $a/r\to0$, they will be well inside the selected four-cubes.

### The limiting signal

In one color let the centered Gaussian flux covariance on the infinite lattice be orthogonal projection onto the closed span of curls of compactly supported real edge arrays. In Fourier variables its $12,12$ entry is
$$
       \frac{|z_1|^2+|z_2|^2}{|z_0|^2+u},\qquad
       z_j=e^{ip_j}-1,\qquad u=\sum_{j=1}^3 |z_j|^2,
$$
by projection onto the image of exterior multiplication by $z$. Use normalized torus integrals. The variance $V_a$ and lag-$a$ covariance $C_a$ of the stencil on the $12$ flux have the formulas
$$
 \begin{aligned}
 V_a &= \int |\widehat\varphi_a(p)|^2
          \frac{|z_1|^2+|z_2|^2}{\sqrt{u(u+4)}}\,dp,\\
 C_a &= \int |\widehat\varphi_a(p)|^2
          \frac{|z_1|^2+|z_2|^2}{\sqrt{u(u+4)}}\,\rho(u)^a\,dp,
     \qquad \rho(u)=\frac{2}{2+u+\sqrt{u(u+4)}} .
 \end{aligned}                                                     \tag{10}
$$
Here $p$ is spatial, after summing the geometric Fourier series in $p_0$. The single origin is immaterial. Uniformly on the principal spatial torus for each fixed $b>0$,
$$
           |\widehat\varphi_a(p)|\le C_{q,b}a^2(1+a|p|)^{-b}.
$$
Indeed use the trivial sum for small $a|p|$ and discrete summation by parts in the largest coordinate for the rest. A unit-step derivative of order $l$ of $w_a$ has $\ell^1$ norm at most $C_l a^{2-l}$, and the multiplier of the step-$a$ difference is bounded by $2^q$.

At $p=k/a$, $a^{-2}\widehat\varphi_a(p)$ converges up to phase convention to $(e^{ik_3}-1)^q\widehat f(k)$, by Riemann summation. Also $\rho(u)^a\to e^{-|k|}$. Changing variables in (10) and using the decay just proved gives limits $V,C$ equal to the integrals on $\mathbb R^3$ of
$$
   |e^{ik_3}-1|^{2q}|\widehat f(k)|^2
       \frac{k_1^2+k_2^2}{2|k|}\,\frac{d^3 k}{(2\pi)^3}
$$
and the same expression times $e^{-|k|}$, respectively. The Fourier transform here uses $e^{ik\cdot x}$ with Lebesgue measure. In particular $0<C<V<\infty$, since $\widehat f(0)>0$. With three independent colors, the difference of the mean product in (9) for a centered aligned Gaussian pair and that for independent copies tends to
$$
                 g=\big[(1+V)^2-C^2\big]^{-3/2}-(1+V)^{-3}>0        \tag{11}
$$
by the two-dimensional Gaussian determinant formula in each color.

## 5. Control of a growing four-cube with fixed boundary

Use a four-cube of vertices of radius $r$ centered at the time of the anchor. Fix every tangential boundary link and leave the links having at least one interior endpoint free. All plaquettes touching a free link are in the cube. Write
$$
                    E=\sum_{p\ {\rm in\ cube}}\beta(1-\Re U_p).
$$
For fixed $K$ call a boundary admissible if it admits a filling with $E\le K r^4$. We will work with the actual conditional law on such a boundary restricted to $E\le K' r^4$, where $K'$ is sufficiently large in terms of $K$ and a prescribed small tolerance. Section 6 handles discarded events under the full Wilson law.

### Uniform comparison with the relative Gaussian

Use the lower corner as root and the cube coordinates in $[0,2r]^4$. There is a tree with monotone root paths and a connected boundary subtree. At a nonroot boundary point choose a parent by decrementing one coordinate while staying on the boundary. When no coordinate is zero, keep a maximal coordinate equal to $2r$ and decrement a different coordinate. At an interior site decrement coordinate zero. The sum of coordinates decreases at each parent step. First change boundary frames to set boundary tree links to identity, then fix the remaining tree by interior gauge transformations. The other free links have product Haar reference by invariance and successive tree change of variables. The feature (9) is unaffected.

A nontree link in this gauge is the difference in parallel transport on two monotone paths to its upper endpoint. Sort each path into coordinate order by adjacent interchanges of steps. There are $O(r^2)$ interchanges. A given plaquette occurs at most once per sorting if one only swaps inversions. Indeed the orientation and the two corresponding base coordinates specify the two numbered steps interchanged, and a given pair swaps at most once. Telescoping in quaternion chord and Cauchy–Schwarz give
$$
             |1-U_l|\le C r\left(\sum_p |1-U_p|^2\right)^{1/2}.
$$
For the shortest scaled logarithms $u_l=\sqrt\beta\log U_l$ this yields $\max_l|u_l|\le C r\sqrt E$. The same path argument for real edge arrays in the tree section gives $\max_l|u_l|\le Cr\|\mathrm du\|_2$, where $\mathrm d$ is the lattice coboundary. These bounds include the fixed boundary links.

Set $E_{\rm lin}=\|\mathrm du\|_2^2/2$, using the scaled logarithms of the fixed boundary links for the linear boundary. On **either** of $E\le K'r^4$ or $E_{\rm lin}\le K'r^4$ all logarithms have norm at most $C_{K'}r^3$. In the linear case they are inside the shortest-logarithm chart for large $r$ and $\sqrt\beta\ge r^{10}$. Expanding the product of four unit quaternions on each face gives
$$
 \left|\sqrt\beta (U_p-1)-(\mathrm du)_p\right|
             \le C_{K'}r^6/\sqrt\beta,
 \qquad |E-E_{\rm lin}|
             \le C_{K'}(r^{10}/\sqrt\beta+r^{16}/\beta).             \tag{12}
$$
The first estimate identifies imaginary vectors with pure quaternions. For the second take the $\ell^2$ norm of the errors over $O(r^4)$ faces and use the energy bound for one of the two vectors. The logarithm of the Haar Jacobian, after removing the constant scale on every free nontree link, has absolute value $O_{K'}(r^{10}/\beta)$ by the factors $(\sin t/t)^2$. The word (9) differs from the corresponding Gaussian feature of $\sum_x\varphi_a(x)(\mathrm du)_{12}(z+x)$ by at most
$$
                          C_{K',q}r^9/\sqrt\beta .                  \tag{13}
$$
Indeed each transport has chord to identity at most $O_{K',q}(r^4/\sqrt\beta)$, each linearized flux has norm $O_{K'}(r^3)$, and $\|\varphi_a\|_1\le C_q a^2$. Use the first bound of (12) and the bounded derivative of $v\mapsto\exp(-|v|^2/2)$.

The Gaussian measure with weight $\exp(-E_{\rm lin})$ on the free nontree real coordinates has a definite quadratic part by the linear tree estimate. Its flux is $h+\mathfrak f$, with $h$ the minimizing curl and each of the three independent colors of $\mathfrak f$ having covariance the projection onto the relative curl space. This space consists of curls of arrays vanishing on boundary edges. The tree gauge has the same curl image since interior vertex potentials can fix the remaining tree. The filling witness and (12) imply $\|h\|^2\le 2Kr^4+O_K(1)$. Also the expected linear energy is at most $(K+C)r^4$ by the rank bound. Choose $K'$ sufficiently large that the Gaussian mass outside $E_{\rm lin}\le K'r^4/2$ is below the given tolerance by Markov's inequality. This ball lies inside the actual truncation by (12). On the actual truncation the two unnormalized densities, after removal of constant factors, have ratio between $e^{-\epsilon}$ and $e^\epsilon$ for any prescribed $\epsilon>0$ if $\beta\ge C_{\epsilon,K'}r^{20}$. Normalization and the Gaussian tail comparison therefore bound the error in expectations of bounded features by an arbitrarily small fixed tolerance. The replacement of each feature by its linear version uses (13). This is a truncated conditional comparison uniform over all admissible boundaries.

### Uniform control of means and covariances in the interior

Use roots on the spatial cube of radius $\lfloor r/4\rfloor$ around the center at times $0$ and $a$. All supports and paths lie well inside for sufficiently large $a$. Each component of $h$ is harmonic away from the wall because $\mathrm d h=0$ and $\mathrm d^*h=0$ there, the latter by stationarity. In the interior the form Laplacian is the scalar nearest-neighbor Laplacian in each component. Repeating the discrete interior energy estimate gives
$$
           \sum_{\text{inner half}}|\nabla_3^q h_{12}|^2
                     \le C_q r^{-2q}\|h\|^2 .
$$
Here $\nabla_3$ is the one-step difference. For one step use a cutoff $\eta$ supported away from the wall and equal to one on the smaller cube with an extra layer. Test harmonicity against $\eta^2 h$ and use
$(u-v)(\eta_u^2u-\eta_v^2v)=(\eta_u u-\eta_v v)^2-uv(\eta_u-\eta_v)^2$
on each edge. Bound the last terms by the squared norm times $C_q/r^2$ since $|\nabla\eta|\le C_q/r$. Apply at $q$ nested margins of width comparable to $r/q$, using that differences are harmonic in the smaller interiors.

Move the $q$ differences of step $a$ from the weights to the mean field. Each is a sum of $a$ one-step differences up to translation and sign. Taking the average absolute value over the roots at **either one prescribed time**, the mean contribution inside (9) is at most
$$
   C_{q,K} a^2 a^q r^{-3/2} r^{-q} r^2
               = C_{q,K} a^{q+2} r^{1/2-q}=o(1) .                  \tag{14}
$$
Here we used the $\ell^1$ norm of $w_a$ and the four-dimensional squared norm bound for each translated spatial sum. Equation (8) ensures decay. The Lipschitz feature allows this mean to be dropped in the average of products too, since its modulus is at most one.

For the centered covariance, extend the relative curl space by zero to the infinite lattice. Its projection $P_r$ is subordinate to $P_\infty$, projection onto the closed span of compactly supported curls. For a translated stencil $\Phi$ of (9), supported on $12$ faces at a single time, we claim
$$
                     \|(P_\infty-P_r)\Phi\|\le C_q a/r .             \tag{15}
$$
To see this, take $v=\mathrm d^*\Delta^{-1}\Phi$ on the infinite lattice, where $\Delta$ is the nonnegative lattice form Laplacian and the combined operator is given by its Fourier multiplier off zero. Then $\mathrm dv=P_\infty\Phi$ and
$$
 \|v\|^2\le \int\frac{|\widehat\varphi_a(p)|^2}{\sqrt{u(u+4)}}\,dp
                    \le C_q a^2
$$
by the decay used in (10) and integration in the time momentum. Each component of $v$ is harmonic off the support of $\mathrm d^*\Phi$. Let $\eta$ be one on a neighborhood of this support and vanish near the boundary, with differences $O(1/r)$. Using the same cutoff identity with $1-\eta$ gives
$\|\nabla((1-\eta)v)\|^2\le C\|v\|^2/r^2$ because $(1-\eta)^2v$ pairs to zero with the source. The identity is valid on the infinite lattice by $\ell^2$ summability and bounded difference operators. The curl of $\eta v$ belongs to the relative space, so best approximation gives (15). In particular the variances and aligned cross covariances converge to those in (10) up to $o(1)$, uniformly over the roots, since $\|P_\infty\Phi\|^2=V_a$ is bounded.

Combining (12)–(15), the expectation of the spatially averaged feature product at separation $a$ can be made arbitrarily close to the first term in (11) on each admissible truncated box. For two separate such boxes, the corresponding cross product is close to the second term when they are conditionally independent. The choices are in order of a small fixed tolerance, $K$, sufficiently large $K'$, a sufficiently large constant in $\beta\ge C r^{20}$ and then sufficiently large $a$. The estimates require no interchange between a thermodynamic limit and weak coupling.

## 6. Recognition and the score

Pack $J\ge c(L/r)^3$ disjoint pairs of four-cubes of radius $r$ about spatial centers $x$ and $x+H$, all at time zero. Use a grid of spacing at least $3r$ in the first half of the torus with a margin at its edges, and its translated copy. Increase the constant in $L\ge Cr$ if needed. For each pair average
$$
    (\psi_Y(z)-\psi_Y(z+H))(\psi_{X_a}(z)-\psi_{X_a}(z+H))
$$
over its inner roots $z$ in the first cube. Let $D_a$ be the mean of these pair averages. It lies in $[-1,1]$ and changes sign under $Y\mapsto HY$.

Call a pair bad if either boundary is inadmissible or either actual energy exceeds $K'r^4$. If at least $\eta J$ pairs are bad, the actual total energy of all their cubes, hence of all packed cubes, is at least $\eta J K r^4$. The [simultaneous Wilson face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) applied at coefficient $1/4$ to this deterministic list gives probability at most
$$
                  \exp(-\eta J K r^4/4+C_0 Jr^4).
$$
Fix $\eta>0$ small compared with $g$ in (11), then take $K$ large enough. Condition on the exterior of all free links and on the individual indicators of the actual energy truncations. The disjoint interiors remain independent because the additional indicators are separate box events. The set of bad pairs is now known. On every good pair the conditional mean of the pair average is at least $g$ by §5, taking sufficiently small tolerances compared with the limiting value $2g$. Every bad pair contributes at worst $-1$. Outside the rare bad-count event the conditional mean of $D_a$ is therefore at least $g/2$. The bounded independent-variable inequality gives
$$
                        \Pr_0(D_a\le0)\le C e^{-cJ}.                \tag{16}
$$

At the integer cut $R=Q^a(HY,X_a)/Q^a(Y,X_a)$. In $\mathbb E_0[R\mathbf1_{\{D_a>0\}}]$ change variables to $HY$ at the anchor. This gives the ordinary incoming $a$-step kernel marked by $D_a<0$, with a translated closing. Denote the marked kernel by $J_-$ and the translation by $V_H$. The raw trace divided by $Z=\operatorname{Tr}Q^L$ satisfies
$$
 \frac{|\operatorname{Tr}(J_-Q^{n-a}Q^n V_H)|}{Z}
 \le\frac{\|J_-Q^{n-a}\|_{\rm HS}}{\sqrt Z}
 \le\sqrt{\Pr_0(D_a<0)}.
$$
Indeed the marked kernel composed with $Q^{n-a}$ is pointwise between zero and $Q^n$. Its squared norm is at most its inner product with $Q^n$, the ordinary marked integral. Hence
$$
 1-m^{\rm cut}_a
 \le\Pr_0(D_a\le0)+2\mathbb E_0[R\mathbf1_{\{D_a>0\}}]
 \le C e^{-cJ}.
$$
Finally $\sum_{j<(a-1)M} d_j\le-\log m^{\rm cut}_a$ by the advancing-cut inequality. Increase the constant in $L\ge Cr$ to make $1-m^{\rm cut}_a\le1/2$, so $-\log m^{\rm cut}_a\le 2(1-m^{\rm cut}_a)$. This proves (1) and the exact-integral assertion. In particular every mixed cut up to this time has $\mathbb E_0(1-U_j)^2\le 1-m^{\rm cut}_a$. No monotonicity in a physical coupling parameter has been used.

## 7. Scope and checks

~~~sh
python3 -B -W error scripts/check_wilson_shift_drop_window.py | diff -u data/wilson_shift_drop_window.json -
~~~

The finite checks test the clipping inequalities, angular localization constants, monotone tree interchanges and Fourier scaling. They also compare (5b) and (5e) with finite differences for a binary Gaussian bridge at 36 and 16 parameter choices respectively, with quadrature truncated to the contributing part of $[0,12]$ and tolerance $5\cdot10^{-7}(1+|\mathrm{RHS}|)$. These are numerical diagnostics. The positive physical lower bound still requires a loss estimate after the initial interval. Even for the first color (2)–(4) do not imply that the remaining drops occur with nonvanishing probability.
