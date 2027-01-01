# Which parts of a Wilson sign layer can carry information?

Research draft · [Likelihood and sign test](WILSON_THERMAL_EXTENSION.md) · [Companion cut test](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md)

**Partial result.** On the ordinary isotropic Wilson cube, use two sparse layers of private signs as in D254, with both signs randomized. Permit the observer to read all raw links in the opposite *spatial* half of the cube during a polylogarithmic time interval. If the two layers use disjoint spatial sites, their conditional mutual information is smaller than every inverse power of the physical side. This holds for the two **whole vectors**, even in the presence of paired observations at other sites. If there are $k$ sites in common, the surviving information equals the entropy deficit of the $k$ agreement signs, up to the same error.

The proof assumes the companion one-reference pressure bound and its analytic translation estimates. It uses a spatial reflection to handle a joint decoder of arbitrarily many raw links. No mixing or mass gap is assumed. On the matching sites a separate transfer estimate bounds the expected negative part of every conditional agreement bias by an inverse power. This bounds the entire conditional entropy deficit in terms of just the mean agreement and a power error. A polynomial factorization also bounds positive prediction by the maximum response of the time filter up to a power error. The spectral application still requires a stronger estimate on the mean agreement.

## 1. Measurements and result

Use the original periodic four-dimensional $SU(2)$ Wilson law of physical side $P$ with $D$ fine ticks per unit and $s=PD\in4\mathbb N$. Take upper limits as $D\to\infty$ at fixed $P$, then $P\to\infty$. Write $P^{-\infty}$ for an upper bound $O_A(P^{-A})$ for every fixed $A>0$ in this order. All observations and conditional laws are taken at finite mesh.

Fix $0<\eta<1$ and put $d=\lceil P^\eta\rceil$. Reflect in the spatial coordinate $x$ at $0,P/2$. Call $0\le x\le P/2$ the front half. In its interior take the following physical grid.
$$
 x=2d+4dj,\quad j=0,\ldots,\lfloor P/(8d)\rfloor-1,
 \qquad y,z=4dj',\quad j'=0,\ldots,\lfloor P/(4d)\rfloor-1
$$
The two transverse indices are independent. There are $M\asymp P^{3-3\eta}$ sites. To include the reflected sites let $m_x=\lfloor P/(8d)\rfloor$ and lift the reflected coordinates as negative numbers. The combined list in $x$ is exactly $2d+4dj$ for $-m_x\le j<m_x$. Its final cyclic gap is $P-4d(2m_x-1)\ge4d$. Thus after translating the first point to zero it uses the first $2m_x\le\lfloor P/(4d)\rfloor$ positions of the grid in D240. The unused gap need not be a multiple of $4d$. Only separation for padded rows in D241 is needed. The sign patches and their reflected copies fit strictly inside the respective halves.

Take a real $|F|\le1$ in a fixed positive-time patch. It can vary with the mesh and side. At each grid site $i$ take the spatial translate $F_i$. Put
$$
 n=\lfloor\log P/\log\log P\rfloor,\quad
 q=\lceil a\log P\rceil,\quad
 B_i=2^{-n}(\tau_{2\sigma}-1)^n F_i
$$
for fixed $a>0$ and $\sigma$ one physical unit rounded to even ticks. Use independent private randomizations given the field to draw signs
$$
 \mathbb E[U_i\mid\text{field}]=\theta B_i,\qquad
 \mathbb E[V_i\mid\text{field}]=\tau_q B_i,\qquad R_i=U_i V_i ,
$$
where $\theta$ is time reflection at zero. The $R_i$ are the agreement signs.

Let $Y$ be all raw Wilson links supported in the **back** spatial half during $[-w,w]$, or any private channel of those data. Here $w=\lceil(\log P)^c\rceil$ for fixed $c>1$. In particular $Y$ can include the back parts of all three time cuts of D249. Data on the spatial reflection walls are allowed. All channels use private randomness independent of the sign draws.

Let $\mathbb P$ denote the actual law of $(U,V,Y)$. Define $\mathbb Q$ by keeping the exact marginal of $(R,Y)$, drawing a vector $U$ of independent fair signs independently of $(R,Y)$, and setting $V_i=R_iU_i$. Then, in total variation,
$$
 \boxed{\|\mathbb P-\mathbb Q\|_{\rm TV}\le P^{-\infty}.}             \tag{1}
$$
In particular, for arbitrary subsets $I,J$ of the grid and $K=I\cap J$,
$$
 \boxed{
 I_{\mathbb P}(U_I;V_J\mid Y)
   = |K|\log2-H_{\mathbb P}(R_K\mid Y)+O(P^{-\infty}).
 }                                                               \tag{2}
$$
All entropies use natural logarithms. The error is uniform in the choices of subsets. For instance both layers can retain half the grid in complementary patterns and have total conditional information $P^{-\infty}$. With $|K|\le P^{3-\delta}$ the bound is at most $P^{3-\delta}\log2+P^{-\infty}$. Only the projected observations are involved. Removing a spatial partner differs from the link omissions in [the three-cut bound](WILSON_THERMAL_BOUND.md), which keep observations throughout space.

## 2. Translating one site against an arbitrary decoder

We use [D240](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/many.md) for products of local marks and the [axial estimate GBR857](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/entropy_plane.md#6-one-sided-complex-translation-bound) for two separated, spatially unrestricted readings. Their single-reference pressure hypothesis is imposed at the coefficients of the actual cubes. The [central-strip argument D40–42](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/static.md#2-translating-a-single-mark-relative-to-a-joint-observation) motivates the use of two different bounds below.

Fix $i$. For every real measurable $|G|\le1$ of $Y$ and all $(U_j,V_j)$ with $j\ne i$, we claim
$$
 \left|\mathbb E U_i G\right|+\left|\mathbb E V_i G\right|
            \le P^{-\infty}.                                      \tag{3}
$$
In particular this estimate permits $G$ to use the entire remaining sign pattern, including the matched correlations at other sites. It is important that it does not use the other sign at $i$.

### Reflection removes the raw observation

Average the private channels. The resulting field function for $G$ is
$$
 \sum_{\omega\in\{-1,1\}^{2(M-1)}} G_\omega(Y_{\rm raw})
                         \prod_{j\ne i} p_{j,\omega_j},
$$
where $G_\omega$ has modulus at most one, and $p_{j,\omega_j}$ is the conditional probability of the specified pair of signs at $j$. Each $p$ is a bounded local reading in the front of temporal radius $O(q+n+1)$. The entire sum has modulus at most one. There is **no** finite-alphabet assumption on the raw data.

For either $F^*=\theta F_i$ or $F^*=\tau_q F_i$ consider translations $\tau_z F^*$ in time. Write $h=P^{3\eta/4}$. We first obtain an interpolating function on $|z|\le h/2$ with log modulus at most $C(1+M)$. For a fixed pattern let $A_\omega=\prod_{j\ne i}p_{j,\omega_j}$. Take a linear combination $B=\sum_k b_k \tau_{t_k}F^*$ at real displacements $|t_k|<h/2$, rounded to the even grid. With the conjugating spatial reflection $\vartheta$,
$$
 |\mathbb E B A_\omega G_\omega|^2
   \le \mathbb E[(B A_\omega)\vartheta(B A_\omega)]
         \,\mathbb E[G_\omega\vartheta G_\omega]
   \le \mathbb E[(B A_\omega)\vartheta(B A_\omega)].             \tag{4}
$$
Indeed condition on all links tangent to both reflection walls. The two spatial halves are independent with reflected laws, since the Wilson action splits there. Conditional Cauchy–Schwarz gives the first bound and the back factor is at most one.

Expand the last expression. The reflected site and the original site are different spatial grid points. Apply D240 to their two translations **independently**, leaving all other marks fixed. The other marks include both signs of a site as one reading. Their support radii, including the displacement $q$, are below $P^{\eta/2}$. Along a further mesh subsequence the limiting two-variable function is holomorphic, bounded by two on the product of radius-$h$ disks. Spatial reflection commutes with real time translation. Thus its Taylor coefficients of bidegree $(r,t)$ are bounded by $2h^{-r-t}$. At each fixed $P$ extract for all the finitely many patterns and for countably many real displacements, including the intended finite differences. It follows from (4) that
$$
 \left|\sum_k b_k f_\omega(t_k)\right|
 \le \sqrt2\left\|\sum_k b_k e(t_k)\right\|_1,\qquad
 e(t)=((t/h)^r)_{r\ge0},
 \quad f_\omega(t)=\lim\mathbb E[(\tau_t F^*)A_\omega G_\omega].
$$
The limiting values on the left exist after a further extraction by boundedness. They define a bounded linear functional on the span of the $e(t)$, extending to $\ell^1$ by Hahn–Banach. Evaluation on $e(z)$ gives the extension with modulus at most $2\sqrt2$ for $|z|\le h/2$. This argument uses (4) on **linear combinations**. A bound only for a single real displacement would not give the extension. Summing over the patterns gives the required first bound for the pairing $f(z)$ with the whole decoder.

### Removing the pattern count

At real displacements with $4w<|\Re z|<h/2$ the moving mark and the whole decoder occupy disjoint time intervals. Use GBR857 with the whole decoder as one bounded reading. The resulting holomorphic extension has modulus at most one throughout each of those two parts of the disk. Agreement follows on a dense list of real displacements, then by the identity theorem. To check the varying widths in this application, pad the decoder interval of length $2w+O(1)$ to a length between $2w+1$ and $2w+O(1)$ with enough fixed slack, choosing the tick length $\lfloor s/j\rfloor$ for an even Schatten exponent $j$ of order $P/w$. Consecutive physical lengths $P/j$ in this range differ by $O(w^2/P)=o(1)$. The moving reading admits the same padding with fixed width for a single patch, or with width $O(q+n+1)$ for the pair used below. In the latter case one again has $O((q+n+1)^2/P)=o(1)$ between possible widths. The smallest real clearance at the stated boundary is of order $w$, since the original offset $q=o(w)$. All rounding losses vanish with the mesh at fixed $P$, as in GBR857.

Set $b_0=5w$, $H=h/4$. On the rectangle $|\Re z|\le b_0$, $|\Im z|\le H$, the function
$$
 \sqrt2 C(1+M)\cos\!\left(\frac{\pi\Re z}{4b_0}\right)
       \frac{\cosh(\pi\Im z/(4b_0))}{\cosh(\pi H/(4b_0))}
$$
majorizes $\log|f|$ by the maximum principle. It is nonnegative at the vertical sides and at least $C(1+M)$ on the horizontal ones. On the middle half in height it is $O((1+M)e^{-c' h/w})=o(1)$. Together with the outer bound this gives $|f|\le2$ throughout $|z|\le h/8$.

Along the intended difference steps of total length at most $2n\sigma$ there is Cauchy radius $h/32$ for large $P$. Integrating the derivative of order $n$ along the steps, with the normalization $2^{-n}$, bounds each pairing by
$$
       2(64n/h)^n
       =\exp\!\left[-(3\eta/4+o(1))
                       \frac{(\log P)^2}{\log\log P}\right].
$$
The estimate applies to the negative shifts on the left and the positive shifts on the right. Since the decoder can vary with $D,P$ and the argument works on further subsequences of any proposed violations, it proves (3) uniformly. The polynomial number of sites costs no power here.

## 3. Recovering the joint law

Write $g_i$ for flipping both signs at $i$. Against any bounded real test of modulus at most one, its odd part under $g_i$ is $a U_i+b V_i$ with coefficients measurable in the other pairs and $Y$, each of modulus at most one. This follows by expanding its four values on the sign square. Equation (3) therefore gives $\|\mathbb P-g_i\mathbb P\|_{\rm TV}\le P^{-\infty}$, with total variation equal to the supremum over events. For a product of flips the triangle inequality costs at most $M$ times this bound. Averaging over every subset preserves $(R,Y)$ and makes $U$ independent uniform. This proves (1).

Under $\mathbb Q$, $U_I,V_J$ have fair independent marginals within each layer given $Y$. Their joint conditional entropy is
$$
       (|I|+|J|-|K|)\log2+H(R_K\mid Y).
$$
Indeed at a site with only one sign present the independent uniform factor conceals the agreement, and at a matched site the two signs recover it. To return to the actual law, for two laws of a finite alphabet of size $m$ and the same $Y$ marginal at total variation $\epsilon$, conditional entropy changes by at most $h_2(\epsilon)+\epsilon\log m$ for small $\epsilon$. Couple maximally at each $Y$ and reveal the disagreement flag. Here $\log m\le 2M\log2$ and $h_2$ is binary entropy. This proves (2).

In fact for disjoint $I,J$ we can also condition on **all** pairs off $I\cup J$ and the entire agreement vector, in addition to $Y$. Those conditioning variables have the same marginal up to (1). Under $\mathbb Q$ the two observed lists are still independent fair vectors given those data. Apply the same entropy estimate to each joint sign list with the extra conditioning signs appended, always conditioning first on $Y$ and then taking differences. This proves the claimed conditional bound. It applies to any partial disclosure of the extra signs as well.

## 4. A one-sided bound at the matching sites

The actual Wilson ring gives more than (1). Define
$$
 S_i=(\theta B_i)\tau_q B_i,\qquad
 c_B(q)=\mathbb E R_i=\mathbb E S_i,\qquad
 \rho_P=(\log P/h)^{2/5}=P^{-3\eta/10+o(1)} .
$$
The common mean follows by spatial translation invariance. For every subrecord $\mathcal D_i$ of $Y$ and all pairs at sites other than $i$, we have
$$
 \boxed{\displaystyle
   \mathbb E\big[(\mathbb E[R_i\mid\mathcal D_i])_-\big]\le C\rho_P
 }                                                               \tag{5}
$$
in the upper mesh limit, uniformly in those records. This permits the entire joint pattern of the other pairs. We use $x_-=\max(0,-x)$. In particular, predicting disagreement from all those records has at most a power advantage over always predicting agreement. The estimate is averaged over the records.

### An odd number of strips

Write $K$ for the ordinary one-tick positive symmetric transfer, in Perron units. Take $b$ ticks to cover the support of $B_i$ on the positive side of zero with slack, with $b/D=O(n+1)$. A strip of $L=2b+qD$ ticks contains $S_i$, with its two ends equally padded. Let $J_B$ be the transfer through the $b$ ticks with the insertion $B_i$, ordered from the inner cut to the outer cut. Reversing the strip gives its adjoint, so the insertion for the pair is
$$
        J_S=J_B^* K^{qD} J_B\succeq 0.
$$
This is ordinary gluing over the spatial cut links, using the two halves of the boundary potential as in $K$. All temporal links inside each strip are integrated. The kernel of $J_B$ is bounded in modulus by $K^b$ and is Hilbert–Schmidt at finite mesh. The reflected real insertion gives the adjoint even for a reading involving links inside the strip. We also have $c_B(q)=\operatorname{Tr}(J_S K^{s-L})/\operatorname{Tr}K^s\ge0$.

Let $N=2m+1$ be odd, with $2NL<s-1$. Space consecutive copies by $2L$ ticks. The extra $L$ unmarked ticks allow even shifts regardless of the parity of $qD$. For $0\le\alpha\le1/2$ form
$$
 A=K^{L/2}(K^L-\alpha J_S)K^{L/2}\preceq K^{2L},\qquad
 C_0=K^{s-2NL}\succeq0 .
$$
For odd $L$ the half powers are spectral, and neighboring ones only occur glued to a full integer power inside the trace. Writing $\ell=2L/D$ in physical units, the exact tilted expectation satisfies
$$
 \mathbb E\prod_{j=-m}^m(1-\alpha\tau_{j\ell} S_i)
     =\frac{\operatorname{Tr}(A^N C_0)}{\operatorname{Tr} K^s}
     \le 1.                                                      \tag{6}
$$
To verify the inequality, write $\lambda_k$ for the decreasing eigenvalues of $K$ and $a_k$ for the positive eigenvalues of $A$ in decreasing order, padded by zeros. The min–max bound gives $a_k\le\lambda_k^{2L}$. Since $N$ is odd, $A^N\preceq A_+^N$. Apply the positive trace rearrangement inequality to $A_+^N,C_0$ to get
$$
 \operatorname{Tr}(A^N C_0)\le \sum_k a_k^N\lambda_k^{s-2NL}
                       \le \sum_k \lambda_k^s .
$$
Indeed each sum of the first $j$ diagonal entries of $C_0$ in an eigenbasis of $A_+$ is at most the sum of its first $j$ eigenvalues. Sum by parts against the decreasing weights $a_k^N$, then pass to the limit. The residual powers are trace class. No commutation of $A$ with $C_0$ is needed. The initial order bound on $A$ would in general be insufficient for taking even powers.

For $\bar S_i=N^{-1}\sum_{j=-m}^m\tau_{j\ell} S_i$, use $\log(1-\alpha x)\ge-\alpha x-\alpha^2$ for $|x|\le1$ and $\alpha=u/2$. Equation (6) gives
$$
 \mathbb P(\bar S_i\le-u)\le e^{-Nu^2/4}\quad(0\le u\le1),
 \qquad \mathbb E(\bar S_i)_-\le\sqrt{\pi/N}.                    \tag{7}
$$
The finite-mesh bound (7) uses only the positive transfer. No side variables appear in its proof.

### Returning to the original site

Take any $0\le G\le1$ of the record $\mathcal D_i$. The private channels give $\mathbb E[R_i G]=\mathbb E[S_i G]$. Use §2 with the **single** bounded mark $F^*=S_i$, translating both members of the pair together. The entire decoder, including $G$, is held fixed as a function of the original, unmoved data. Its expansion over the other sites is unchanged. The same proof gives modulus at most two for the holomorphic extension of $f(t)=\lim\mathbb E[(\tau_t S_i)G]$ on $|t|\le h/8$ along further mesh subsequences. Choose $b$ by rounding a prescribed physical width with slack, so $\ell$ has a mesh limit of order $\log P$. Include the proposed finite list of $N$ displacements in the extraction.

For $N\ell\le h/16$, Cauchy's estimate bounds $|f''|\le C/h^2$ along these displacements. Averaging the Taylor formula at opposite shifts cancels the first derivative. Hence in the upper mesh limit
$$
 \big|\mathbb E[R_i G]-\mathbb E[\bar S_i G]\big|
             \le C(N\ell/h)^2.
$$
The second expectation is at least $-\sqrt{\pi/N}$ by (7), even though $G$ can depend on the field. Choose an odd $N\asymp(h/\log P)^{4/5}$. Both errors are $O(\rho_P)$ and $2NL<s-1$ for large $P,D$. Taking $G$ to indicate the event that the conditional mean of $R_i$ is negative proves (5). This choice of decoder can vary with the mesh. Importantly, (7) alone would not control prediction of the original pair.

## 5. Entropy and the count statistic

Take $k=|K|$ matched sites as in (2), using $K$ again for a set of indices. The bounds in this section hold up to errors vanishing with the mesh at fixed $P$, with the displayed power rates in the subsequent physical limit. We obtain
$$
 \boxed{\displaystyle
 \frac{k}{2}c_B(q)^2\le k\log2-H(R_K\mid Y)
     \le k\log2\,[c_B(q)+O(\rho_P)] .
 }                                                               \tag{8}
$$
Indeed let $m_i$ be the conditional mean of $R_i$ given $Y$ and the preceding agreement signs in any ordering of $K$. The chain rule gives a sum of expected binary entropy deficits $d(m_i)=\log 2-h_2((1+m_i)/2)$. For $|x|\le1$,
$$
             x^2/2\le d(x)\le (\log2)x^2\le (\log 2)|x|.
$$
The first two bounds follow by the series $d(x)=\sum_{j\ge1}x^{2j}/[2j(2j-1)]$. Jensen and (5) now give (8) since $\mathbb E|m_i|=c_B(q)+2\mathbb E(m_i)_-$. Combining (8) with (2) controls the full information even in the presence of the raw spatial half.

For all $M$ sites take $T=\#\{i:R_i=1\}$ and $Z=2T/M-1$. The martingale differences $R_i-m_i$ are orthogonal with second moments at most one, so
$$
 \mathbb E Z_-\le O(\rho_P)+M^{-1/2},\qquad
 \mathbb E|Z|=c_B(q)+O(\rho_P+M^{-1/2}).                           \tag{9}
$$
Thus the scalar [bounded count test](WILSON_THERMAL_EXTENSION.md#31-a-test-without-conditioning-on-cut-data) admits a two-sided comparison. Use $L_*=P^3$, $p_k=\mathbb P(T=k)$, $b_k=2^{-M}\binom Mk$, and
$$
 R_{\rm count}=\mathbb E\min\{1,\sqrt{(\log(p_T/b_T))_+/L_*}\}.
$$
Then
$$
 \boxed{\displaystyle
 \frac{c_B(q)}{\sqrt{2}}-e_M
 \le \sqrt{L_*/M}\,R_{\rm count}
 \le \sqrt{\log2}\,c_B(q)+O(\rho_P+e_M),
 \qquad e_M=\sqrt{\frac{\log(M+1)}M}.
 }                                                               \tag{10}
$$
The cap is inactive because $-\log b_k\le M\log2<L_*$. At $x=2k/M-1$ the binomial bound
$$
       M d(x)\le -\log b_k\le M d(x)+\log(M+1)
$$
follows since $k$ is a mode under success probability $k/M$, hence has probability in $[1/(M+1),1]$ under that law. For the lower bound in (10) take square roots after subtracting $-\log p_k$ using $\sqrt{(x-y)_+}\ge\sqrt x-\sqrt y$ for nonnegative $x,y$. The average cost of this subtraction is at most $\sqrt{H(T)/M}\le e_M$. For the upper bound drop $\log p_k$, use the upper bound on $d$ and apply (9).

In particular the normalized count score and $c_B(q)$ differ, up to fixed multiplicative constants, by at most a power error for each fixed $0<\eta<1$. There is no need for a separate upper bound on large negative deviations of the agreement count. The positive side remains open. A power upper bound $c_B(q)\le P^{-\gamma+o(1)}$ uniform on the approximating fields would suffice for the exclusion $(0,\gamma/a)$ by [D256–257](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md#3-from-varying-differences-to-a-fixed-spectral-interval). This would already be a dynamical estimate and is not proved by (8)–(10).

For clarity about the obstruction, a channel with constant $Y$, fair independent $U$ and independent agreement signs of mean $1/\log P$ obeys (1) exactly and has zero negative conditional bias in (5). Its information is $M/(2\log^2 P)(1+o(1))$. This example is a probability law only and has no Wilson transfer construction. In the transfer proof the opposite tilt would **add** a positive operator, removing the eigenvalue upper bound needed for (6). In §2 the two signs at a common spatial point have only a common translation available under D240. The argument therefore leaves the required power saving for the matched mean and the physical mass gap open.

### 5.1 Conditional upper bound from a polynomial on the half-line

One can bound positive prediction as well up to the maximum response of the filter. Here allow any integer order
$$
       \lfloor\log P/\log\log P\rfloor\le n\le C_0\log P
$$
with $C_0$ fixed. All preceding arguments for the sign layers continue to hold in this range. Write
$$
 r=\lfloor(q-1)/2\rfloor,\quad p(y)=2^{-n}(y-1)^n,\quad
 \Phi=\max_{0\le y\le1} y^r p(y)^2
     =4^{-n}\left(\frac r{r+2n}\right)^r
                \left(\frac{2n}{r+2n}\right)^{2n}.
$$
With $m_i=\mathbb E[R_i\mid\mathcal D_i]$ for any record in (5), we claim
$$
 \boxed{\displaystyle
 \mathbb E(m_i-\Phi)_+\le P^{-3\eta/10+o(1)},\qquad
 k\log2-H(R_K\mid Y)\le
 k\log2\left[\Phi c_B(q)+P^{-3\eta/10+o(1)}\right].
 }                                                               \tag{11}
$$
Unlike an unconditional transfer estimate on $c_B(q)$, the first assertion permits the decoder to choose its own event of high conditional prediction.

**Polynomial factorization with a coefficient bound.** Suppose a real polynomial $H$ of degree $m\ge1$ is nonnegative on $[0,\infty)$ and $\|H\|_1\le 3$, where the norm sums absolute coefficients. Then
$$
 H(y)=|A(y)|^2+y|B(y)|^2\quad(y\ge0),\qquad
 \|A\|_1+\|B\|_1\le
             \exp\big[O(\sqrt m\,\log^{3/2}(2m))\big].               \tag{12}
$$
To see this, factor $H(t^2)=Q(t)\overline{Q(\bar t)}$. Take the positive square root of the leading coefficient, half of each real root's even multiplicity and, independently for each conjugate pair counted with multiplicity, one of its two roots with equal probabilities. Choose $R\in[1+1/m,1+2/m]$ at distance at least $1/(8m^2)$ from every root modulus. The forbidden intervals have total length at most $1/(2m)$. At each $|z|=R$,
$$
 \mathbb E\log |Q(z)|=\tfrac12\log|H(z^2)|\le\tfrac12\log(3R^{2m})=O(1).
$$
Each random summand has range $O(\log(2m))$, since the ratio of the larger to the smaller of $|z-\alpha|,|\bar z-\alpha|$ is at most $1+16 Rm^2$. Hoeffding's inequality and a union bound over $m+1$ equispaced points on the circle give a choice with $\log|Q|\le O(\sqrt m\log^{3/2}(2m))$ at all these points. Fourier inversion on this grid bounds every coefficient by the maximum modulus sampled there, since $R>1$ and $\deg Q=m$. Write $Q(t)=A(t^2)+tB(t^2)$ and average the squared moduli at $t,-t$ to obtain (12).

**A majorant for both signs of energy.** Put $m=\lceil(\log P)^{3/2}\rceil$ and $\epsilon=(n/(m-r))^{2n}$. Then
$$
             H(y)=\Phi+\epsilon y^m-y^r p(y)^2
$$
satisfies the hypotheses of (12) for large $P$. For $0\le y\le1$ use the definition of $\Phi$. For $y\ge1$ set $x=1/y$. The expression $y^{r-m}p(y)^2$ equals $4^{-n}x^{m-r-2n}(1-x)^{2n}$, whose maximum is at $x=1-2n/(m-r)$ and is at most $\epsilon$. In the stated range of $n$, $\epsilon\le P^{-1+o(1)}$ and the bound in (12) is $P^{o(1)}$.

**Apply the bound to a fixed decoder.** For $0\le G\le1$ as in §4 define a real linear functional at finite mesh by
$$
 \mathcal L_G(y^j)=\mathbb E[G(\theta F_i)\tau_{e+2j\sigma}F_i],
 \qquad e=q-2r\sigma .
$$
The base lag $e$ is positive at sufficiently fine mesh. The steps $2\sigma$ are even in ticks. For any real polynomial $A_0$ of degree at most $m$, put $F'=A_0(\tau_{2\sigma})F_i$. Then for $b=0,1$,
$$
 \left|\mathcal L_G(y^b A_0^2)-
     \mathbb E[G(\theta F')\tau_{e+2b\sigma}F']\right|
   \le O(\|A_0\|_1^2 m/h)
$$
in the upper mesh limit. Indeed each product indexed by $j,k$ in the square is shifted together by $2j\sigma$ to put the left patch at zero relative displacement. This puts the right patch at lag $e+2(b+j+k)\sigma$. Apply the first derivative estimate of §2 to the fused product with the decoder held fixed. The proof there works with the enlarged auxiliary width $w'=\lceil(\log P)^{\max(c,2)}\rceil$ in place of $w$, since all moving marks still have radii $o(w')$. The actual back data are unchanged.

The expectation on the last display is bounded below by $-\|A_0\|_1^2 P^{-3\eta/10+o(1)}$ by the odd-strip argument of §4 applied to $F'/\|A_0\|_1$, omitting zero polynomials. Pad each half to length of order $m$ and choose $N\asymp(h/m)^{4/5}$ odd. The base lag can be any nonnegative number of ticks in this argument. Applying this to the real and imaginary parts of $A,B$ in (12) proves $\mathcal L_G(H)\ge-P^{-3\eta/10+o(1)}$. Applying the shift comparison to $p$ at base lag $q$ instead of $e$ gives
$$
           \mathcal L_G(y^r p^2)=\mathbb E[G R_i]+O(m/h).
$$
Since $\mathcal L_G(1),\mathcal L_G(y^m)\le\mathbb E G$, the definition of $H$ bounds $\mathbb E[G(R_i-\Phi)]$ from above by $P^{-3\eta/10+o(1)}$. Use $G=\mathbf 1_{\{m_i>\Phi\}}$ for the first part of (11). For the second part use $d(x)\le (\log2)x^2$ and
$$
            x^2\le \Phi x+(x-\Phi)_+ +(1+\Phi)x_-,
            \qquad -1\le x\le1 ,
$$
then apply (5) and the chain rule as in (8).

One can also bound the positive tail of the whole count. Subtract the martingale differences as in (9). Conditionally each has mean zero and range length two, so the exponential moment bound is $e^{t^2/2}$ at parameter $t$. Combining this with Markov's inequality on $M^{-1}\sum_i(m_i-\Phi)_+$ gives, for $0<u<1$,
$$
              \mathbb P(Z>\Phi+u)\le e^{-Mu^2/8}
                                  +u^{-1} P^{-3\eta/10+o(1)}.
$$

For example, take $n=\lceil\beta\log P\rceil$ with $\beta>0$. Then $\Phi\le P^{-\beta\log4}$ and (11) with the trivial record gives $c_B(q)\le\Phi+P^{-3\eta/10+o(1)}$. The actual matched information per site is therefore
$$
       O\big(P^{-\min(2\beta\log4,\,3\eta/10)+o(1)}\big)
$$
by (2) and (11). This is a power bound for **filtered sign information**. At this order the squared spectral multiplier itself is at most $4^{-n}$ on the entire positive axis. The observed saving consequently cannot exclude a low band. At the smaller order of §1 the target multiplier costs only $P^{o(1)}$ on a fixed positive band, but $\Phi=P^{-o(1)}$ there. A uniform upper estimate beyond this filter response remains necessary.

## 6. Finite checks

Run `python3 scripts/wilson_thermal_closure.py` for the [deterministic record](data/wilson_thermal_closure.json), adding `--write` to regenerate it. The [script](scripts/wilson_thermal_closure.py) uses integer arithmetic on 5,513 grids and three unequal-weight sign laws, checking the flip bounds and every subset marginal in §3. The atom identities check the entropy reduction without rounding logarithms.

The transfer checks cover 1,920 odd products with two-state positive transfers and one-step sign marks, including 1,320 cases with an indefinite tilted operator that does not commute with the free transfer. They also give an example where the analogous **unpadded** even-product inequality fails. Take $K=\left(\begin{smallmatrix}3&1\\1&3\end{smallmatrix}\right)$, $J_B=K\operatorname{diag}(1,-1)$, lag eight ticks and $L=10$. Then
$$
 \operatorname{Tr}\big[(K^{10}-J_B^* K^8 J_B/2)^2 K^2\big]>\operatorname{Tr} K^{22}.
$$
Here there is no intervening free strip between the two copies. The script also checks 3,283 rational majorant evaluations and all 2,046 conjugate-root choices for $(1+t^2)^m$ with $1\le m\le10$, including the even and odd decomposition in (12). These checks test the finite identities independently of the analytic estimates. They provide no estimate on the Wilson mass gap.
