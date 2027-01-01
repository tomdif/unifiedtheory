# Adjacent Wilson slices identify their relative spatial translation

31 December 2026 · Proof for review · [Shift relaxation, §§7–8](WILSON_SHIFT_RELAXATION.md#7-a-parameter-free-alternative-on-the-ordinary-measure) · [Local transport](WILSON_SHIFT_TRANSPORT.md) · [Finite checks](scripts/check_wilson_shift_alignment.py) · [Record](data/wilson_shift_alignment.json)

## 1. An obstruction for the physical strip

Use the ordinary isotropic four-dimensional periodic $SU(2)$ Wilson cube with probability Haar and all sectors. Choose one positive orientation for each plaquette $p$, put $W_p=\Re U_p$ for its real half-trace, and use density proportional to $\exp(\beta\sum_p W_p)$. Write $L=PD$, $S=L^3$, and $X_t$ for a spatial slice. The estimates below hold for sufficiently large $L$ and $\beta$, with no relation needed between them. For the application let $\beta\to\infty$ at fixed physical period $P$ as $D\to\infty$. No pressure or spectral hypothesis is used in the finite estimates.

There is a gauge-invariant rule using just two spatial slices which recovers their relative translation. On a set $\mathcal G$ of probability at least $1-C e^{-cS}$, **simultaneously for every pair of consecutive slices and every choice of independent spatial translations and vertex gauges on the slices**, the rule returns the correct relative translation. The error statement includes the last step back to the first slice. The result remains true for any fixed positive time separation in ticks with constants allowed to depend on the separation. Section 5 gives a version with additional errors in the links.

Here are two consequences for [the score $W_i=w_i(X_i,Y)$ and the redraw loss](WILSON_SHIFT_RELAXATION.md#7-a-parameter-free-alternative-on-the-ordinary-measure). In this notation $W_i$ is a score, distinct from a face half-trace. It is real, bounded by one, gauge invariant on both cuts and odd under the spatial half-period shift $H$ on either cut. Keep $Y=X_0$ fixed. In any open strip $(i-d,i+d)$ used there, including $d=D$, let $\mathcal A_i$ be the exterior including both boundary cuts. Let $\mathcal O_i$ give the interior spatial slices separately modulo **all spatial translations and all vertex gauges**. No interior time links need be given. Then
$$
 \boxed{\displaystyle
  \mathbb E_0\operatorname{Var}_0(W_i\mid\mathcal A_i,\mathcal O_i)
       \le C e^{-cS}.}                                             \tag{1}
$$
Thus with $v_i=\mathbb E_0 W_i^2>0$,
$$
 0\le q_i-
 \frac{\mathbb E_0\operatorname{Var}_0(
         \mathbb E_0[W_i\mid\mathcal A_i,\mathcal O_i]\mid\mathcal A_i)}
      {v_i}
 \le C e^{-cS}/v_i.                                                \tag{2}
$$
In particular the orbit variance in [the proposed lower bound (17)](WILSON_SHIFT_RELAXATION.md#8-a-finite-lower-bound-from-the-wilson-plaquettes) is exponentially small before division by $v_i$. This remains true after integrating out temporal links, allowing all gauge changes and permitting a different translation at every interior time. The **full** redraw also changes the interior spatial configurations modulo these symmetries. The first term subtracted in (2) is the contribution still to control.

On a putative zero-mass extraction satisfying the one-shift hypotheses, $\rho=(1-\chi)/(1+\chi)\ge \tfrac12 e^{-\epsilon P}$ eventually for every fixed $\epsilon>0$, by [the necessary deficit (3)](WILSON_ONE_SHIFT.md#1-result-and-quantifiers). By (6) of the relaxation note, $v_i\ge7\rho/16$ throughout $1\le i\le L/2$. Hence the error in (2) tends to zero uniformly over $i$, even after multiplication by $D$. To establish the requested positive lower bound by a change of variables on these cubes one needs to account for changes of the spatial configurations modulo the indicated symmetries. This result supplies no upper bound on $q_i$ itself for a physical strip.

## 2. A bounded statistic on the observed slices

Write $U_j(z)$ for the positive spatial links and $P_{12}(z)$ for the oriented $12$ plaquette word based at $z$. For a spatial slice $X$ define
$$
 \begin{aligned}
  B_X(z)&=P_{12}(z)\,U_3(z)\,P_{12}(z+e_3)^{-1}\,U_3(z)^{-1},\\
  \psi_X(z)&=\exp\{-\beta(1-\Re B_X(z))\},\\
  A(X,X';h)&=\frac1S\sum_z \psi_X(z)\psi_{X'}(z+h).
 \end{aligned}                                                     \tag{3}
$$
All functions of one point in (3) descend to the spatial gauge orbit. The difference of the two nearby plaquette fluxes in this word suppresses the effect of arbitrary distant boundary data. For any fixed integer $a\ge1$, there are $c_a,K_a^*,\delta_a>0$ such that
$$
 \Pr_0\!\left\{\min_{h\ne0}
      [A(X_t,X_{t+a};0)-A(X_t,X_{t+a};h)]\le\delta_a\right\}
                \le K_a^* e^{-c_a S}.                               \tag{4}
$$
The minimum runs over the entire finite spatial torus. Polynomial factors including the number of times can be absorbed into the constants. We prove (4) by conditioning on disjoint boxes. An estimate on the covariance of just one pair of words would not suffice for the exponentially small error.

### The reference numbers

Use normalized Fourier integration on $[-\pi,\pi]^4$ and set
$$
  z_j=e^{ip_j}-1,\quad
  u=|z_1|^2+|z_2|^2+|z_3|^2,\qquad
  B(p)=\frac{|z_3|^2(|z_1|^2+|z_2|^2)}{u+|z_0|^2}.
$$
Assign zero at the origin. Define $V=\int B(p)\,dp$ and
$$
  C_a(h)=\int e^{i(ap_0+h\cdot p_{\rm sp})} B(p)\,dp,\qquad
  b_a(h)=\big[(1+V)^2-C_a(h)^2\big]^{-3/2}.                       \tag{5}
$$
In this formula $h\in\mathbb Z^3$. Use $b_a(\infty)=(1+V)^{-3}$. The covariance $C_a(h)$ is real. For $u>0$ the $p_0$ coefficient of $1/(u+2-2\cos p_0)$ at $a$ equals
$$
       \frac{r(u)^a}{\sqrt{u(u+4)}},\qquad
       r(u)=\frac{u+2-\sqrt{u(u+4)}}2\in(0,1).
$$
This follows by summing the geometric Fourier series with ratio $r$. Thus the spatial Fourier density defining $C_a$ is integrable and strictly positive almost everywhere. For every nonzero $h$, $|C_a(h)|<C_a(0)$ by strictness in the integral triangle inequality. The coefficients tend to zero as $|h|\to\infty$, so
$$
   g_a=b_a(0)-\sup_{h\in(\mathbb Z^3\setminus\{0\})\cup\{\infty\}}
                           b_a(h)>0 .                             \tag{6}
$$

## 3. Conditional estimates in boxes of fixed lattice size

Let $\mathcal B$ be the lattice vertices of a four-cube of integer radius $r$. Use the edges in this cube, with tangential boundary links fixed. The free edges are those with at least one endpoint off the boundary. Every face incident to such an edge lies in the cube. Call the boundary good if **some** filling satisfies
$$
             \sum_{p\subset\mathcal B}\beta(1-W_p)\le K r^4 .      \tag{7}
$$
Here $K$ is fixed. The property is measurable in the fixed boundary data by compactness. Conditional on the exterior of the free edges, the density is precisely the Wilson density of the cube with those fixed boundary values.

### Gaussian limit with a possibly nonzero mean

For fixed $r,K$ consider any sequence of good boundaries with $\beta\to\infty$. Along a subsequence and in common frames within each box, the scaled plaquette fluxes converge in law to
$$
                         h+\mathfrak f ,
$$
where $h$ is a real three-component lattice two-form, and the three colors of $\mathfrak f$ are independent centered Gaussian vectors with covariance the orthogonal projection onto the curls of real edge fields zero on tangential boundary links. We give the finite-dimensional argument including the boundary dependence.

Choose a spanning tree beginning with a tree of the connected boundary graph. First change the boundary frames to fix the boundary tree links at identity. Fix the other tree links by the free interior vertex gauges. The remaining free links have product Haar reference, by changing variables successively along the tree and using gauge invariance. In this section every nontree link is a bounded-length loop, with bound depending on $r$. Each such loop can be reduced inside the cube using a bounded number of elementary face interchanges. For example contract each coordinate in turn onto its lower face by the straight projection, filling each edge's displacement by its swept strip. Telescoping in the quaternion chord metric and $|1-U_p|^2=2(1-W_p)$ bound the squared chord of each nontree link by $C_r\sum_{p\subset\mathcal B}(1-W_p)$.

Use shortest logarithms $u_l=\sqrt\beta\log U_l$. Their norms are at most $\pi/2$ times the corresponding scaled chords. Existence of the filling (7) bounds all fixed boundary coordinates, so they have a converging subsequence. The same loop inequality on **any** filling gives
$$
             \beta\sum_{p\subset\mathcal B}(1-W_p)
                      \ge c_r\sum_{l\ {\rm free,\ nontree}}|u_l|^2 .
$$
After common powers of $\beta$ are removed, the Haar factors are bounded and converge to constants in these variables. The action in the exponent tends on compact sets to $\tfrac12\|\mathrm du\|^2$, with $\mathrm d$ the lattice coboundary. Gaussian domination proves convergence of the normalized integrals. The limiting quadratic form is definite on zero-boundary variations in the tree section, by the same inequality or by exactness of a curl-free field on the cube. Its curl image is the full relative curl space because zero-boundary vertex potentials can fix the interior tree without changing a curl.

The vector $h$ is the curl at the minimizing extension of the limiting boundary data. Taking subsequences of the witnessing fillings as well gives $\|h\|^2\le 2Kr^4$. It is closed and has zero codifferential on free edges by stationarity. Consequently every component is discrete harmonic in the interior at distance at least three from the boundary. Indeed $\mathrm d^*\mathrm d+\mathrm d\mathrm d^*$ there is the coordinate nearest-neighbor Laplacian, by cancellation of the mixed differences. The word (3) now gives in the limit
$$
            \psi_X(z)\ \longrightarrow\
            \exp\!\left[-\tfrac12
              |\nabla_3(h+\mathfrak f)_{12}(z)|^2\right],         \tag{8}
$$
where $\nabla_3$ is a forward lattice difference. The first-order contribution of the connecting link cancels in the word. These are statements about fixed boxes followed by a choice of a large fixed radius, with the eventual large-$\beta$ threshold allowed to depend on that radius.

### Removing boundary dependence in spatial averages

For the harmonic part, on the inner portion at distance at least $r/10$ from the wall,
$$
                   \sum|\nabla_3 h_{12}|^2\le C K r^2.              \tag{9}
$$
Indeed multiply the discrete harmonic equation by $\eta^2 h_{12}$ with a cutoff equal to one on this portion and an extra neighboring layer, supported well inside, with first differences $O(1/r)$. Sum by parts. For each real component use
$(u-v)(\eta_u^2 u-\eta_v^2 v)=(\eta_u u-\eta_v v)^2-uv(\eta_u-\eta_v)^2$
on neighboring sites, and $2|uv|\le u^2+v^2$. Sum and use the bound on $\|h\|^2$. In particular at a **single prescribed time** the mean absolute gradient over any inner spatial subcube of volume comparable to $r^3$ is at most $C\sqrt{K/r}$ by Cauchy–Schwarz. This is why the spatial derivative in (3) is useful. The exponential in (8) is globally Lipschitz in its vector argument, and its modulus is at most one.

For the centered part, extend the relative curl subspace by zero into the full lattice. It lies in the closed span of curls of finitely supported edge arrays on $\mathbb Z^4$. At any interior point of the above portion it contains all such curls based in a box of radius $r/20$ there, for $r$ large. For the fixed finite stencil $\varphi$ of the forward difference of the $12$ face, the projection $P_{\mathcal B}$ therefore satisfies
$$
       \|(P_\infty-P_{\mathcal B})\varphi\|^2
       \le \|(P_\infty-P_{\rm small})\varphi\|^2=o(1)
$$
uniformly over these points, as $r\to\infty$. Here $P_\infty$ is projection onto the closed span and the centered small-box projections increase to it. This is just nested orthogonal projection and translation of a fixed stencil. It gives uniform convergence of both variances and cross covariances, even when the distance between the two tested points varies with $r$.

In Fourier coordinates the curl is exterior multiplication by $z$. The projection onto its range is $(z\wedge)(z\wedge)^*/|z|^2$ off the origin by the exterior algebra identity. Thus the $12,12$ entry is $(|z_1|^2+|z_2|^2)/|z|^2$, and differencing adds the factor $|z_3|^2$ in (5). For two centered differences with variance $V$ and covariance $C_a(h)$ in each independent color, integrating (8) at both points gives $b_a(h)$ by the Gaussian determinant formula. Independent boxes give $b_a(\infty)$ instead. The determinant formula is continuous on the bounded positive semidefinite range of covariance matrices, including degenerate ones.

Combining (8)–(9) with this projection comparison, for any fixed tolerance and $K$ we may take the radius sufficiently large and then $\beta$ sufficiently large so that the conditional expectation of an average of the products in (3), over an inner spatial subcube as above, is within that tolerance of (5). For this assertion both collections of stencils must be in the indicated interior, and their spatial displacements must be the same throughout the average. Use $b_a(\infty)$ if the two collections lie in separate independent good boxes. Uniformity over boundary data follows by the convergent subsequence argument for each fixed box. No growing-box Taylor expansion is used.

## 4. Exponential probability of correct alignment

Fix $a$ and take $0<\varepsilon<g_a/16$. Choose a large constant $K$ depending on $\varepsilon$ as below, then an integer $R$ much larger than $a$, then a sufficiently large $\beta$. For a displacement $h$ choose shortest circular representatives. For each spatial root $x$ let $B_x$ average the product in (3) for $z\in x+[-R,R]^3$ at times $t,t+a$, with the second argument based at $z+h$. Averaging $B_x$ over all $x$ gives exactly $A(X_t,X_{t+a};h)$.

* If $|h|_\infty\le6R$, use one four-cube of radius $10R$ about $(t,x)$. The target for its conditional expectation is $b_a(h)$.
* Otherwise use two disjoint four-cubes of radius $2R$ about $(t,x)$ and $(t,x+h)$. The target is $b_a(\infty)$.

For sufficiently large $L$, all individual cubes embed in the torus. The stencils lie in the inner portions used in §3. Every group has the same target, denoted by $b_*$. Color the groups so that cubes belonging to different groups in a color are disjoint, with no shared face meeting both free interiors. There are at most $M_R$ colors, independent of $h,L$. Indeed given a group, the other root must lie within $O(R)$ of one of a bounded list of translates by $0,h,-h$ for an intersection or adjacency. Greedy coloring suffices.

In one color with $m$ groups, call a group bad if one of its boundaries fails (7). The event is measurable in the common exterior. The probability of at least $\varepsilon m$ bad groups is bounded by
$$
 \exp\{-\varepsilon m K R^4/4 + C m R^4\}.
$$
In fact some cube in each bad group then costs at least $K R^4$ in the **actual** field. There are at most $C m R^4$ distinct faces in the groups. Apply [the simultaneous Wilson face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) to the sum on this deterministic list, at coefficient $1/4$ in the scaled face prices. This proves the displayed estimate, so take $K$ large enough to make the exponent at most $-mR^4$.

Conditional on the common exterior, the group variables are independent in $[0,1]$. On good groups their conditional means differ by at most $\varepsilon$ from $b_*$ by §3, once $R$ and then $\beta$ have been chosen. If fewer than $\varepsilon m$ groups are bad, the color average has conditional mean within $2\varepsilon$ of $b_*$. The probability that it deviates from that mean by more than $\varepsilon$ is at most $2e^{-2m\varepsilon^2}$ by the bounded-variable inequality. Colors of size below $\varepsilon S/M_R$ have combined weight at most $\varepsilon$. Union over the others and recombine to get
$$
           \Pr_0\{|A(X_t,X_{t+a};h)-b_*|>4\varepsilon\}
                        \le C' e^{-c'S}.                            \tag{10}
$$
Using (6), a union bound over $h$ now proves (4), with for example $\delta_a=g_a/2$. The constants may deteriorate with $a$. In particular this calculation does not justify substituting $a=D$ in (4).

## 5. Consequences for complete strips and transports

Use (4) at $a=1$ at every time and let $\mathcal G$ be the event that every correct alignment wins with margin greater than $\delta_1$. Denote spatial translation by $h$ by $\tau_h$, with the convention $\psi_{\tau_h X}(z)=\psi_X(z+h)$. The exact transformation law is
$$
 A(\tau_b X,\tau_c X';h)=A(X,X';h+c-b).
$$
Consequently the maximizing translation between arbitrarily moved consecutive slices recovers $b-c$ on $\mathcal G$. Gauge changes have no effect. Starting with the given left boundary slice of a strip, place its first interior slice at the maximizing translation, then use that placement as the reference for the next slice. On $\mathcal G$ every placement is correct up to a gauge, without accumulation of a tolerance. At a tie return the score zero. The predictor is measurable on the stated orbit data, since the maximizations are over a finite group and the resulting score is independent of the chosen gauges and translated representatives. It recovers $W_i$ on $\mathcal G$. Its squared error is at most $4$ elsewhere. This proves (1) and conditional variance decomposition gives (2).

More generally under **any** coupling of two ordinary fields with the same anchor, if every interior time is changed only by a gauge and spatial translation and the boundary slices agree, their $W_i$ values agree on the common good event. The two fields need not be conditionally independent. The probability of failure is at most $2C e^{-cS}$. This includes orbit resampling preserving the ordinary law. For the specific two-point orbit in §8 of the relaxation note, conditioning on the outside and that unordered orbit gives at least the information used for the placement predictor. Thus
$$
  \mathbb E_0\!\left[W_i^2\operatorname{sech}^2(\Delta_i/2)\right]
       \le C e^{-cS},
  \quad
  \mathbb E_0[W_i^2\mathbf1_{\{|\Delta_i|\le B\}}]
       \le C\cosh^2(B/2)e^{-cS}.                                   \tag{11}
$$
The same conclusion for the orbit variance holds with the exact marginal likelihoods when time links are integrated out. It uses only spatial data. The unweighted law also admits a direct bound on meeting the translated field. If a deterministic motion $T$ changes the relative translation at any adjacent seam, then $\mathcal G$ and $T^{-1}\mathcal G$ are disjoint. Thus the overlap $\int\min(d\mu,d(T_\#\mu))$ is at most $2Ce^{-cS}$ for the ordinary law $\mu$. In particular finite-cutoff strict positivity of the two likelihoods can be very misleading at large volume.

### An estimate for (17) uniform in the score normalization

For the **raw** half-period permutation at one time, without adjusting the temporal links, the following bound holds at sufficiently large $\beta$ whenever $v_i>0$.
$$
 \boxed{\displaystyle
 \frac{\mathbb E_0[W_i^2\operatorname{sech}^2(\Delta_i/2)]}{v_i}
     \le 6e^{-\beta S/8}+e^{-S/73728}.}                            \tag{11a}
$$
In particular even the normalized small-action probability $u_i(B)$ in §8 of the relaxation note is exponentially small, uniformly at fixed $B$. This rules out that sufficient condition for positive mass.

Work with the law tilted by $W_i^2/v_i$. The proof applies to any nonnegative normalized tilt depending only on spatial slices and invariant under vertex gauges. Given all spatial slices, the temporal links $g_x$ at a single time step have density proportional to $\exp(\beta J)$ relative to product Haar, where
$$
     J=\sum_{e=(x,y)}\Re(U_e g_y V_e^{-1}g_x^{-1})
$$
and $U_e,V_e$ are the lower and upper spatial links. A perfect matching in direction one has $S/2$ edges. Under the density tilted by only the matching terms the pairs are independent, each individual $g_x$ has Haar marginal, and every unmatched edge has endpoints in distinct pairs for $L\ge4$. Its expectation is zero. Jensen's inequality gives
$$
  \int e^{\beta J}\prod_x dg_x
       \ge\left(\int e^{\beta\Re g}dg\right)^{S/2}
       \ge e^{\beta S/4}
$$
for large $\beta$, the last inequality by restriction to the fixed cap $\Re g\ge3/4$. Thus $\Pr(J<S/8\mid\text{spatial slices})\le e^{-\beta S/8}$. The two adjacent steps have sum at least $S/4$ outside an event of probability at most $2e^{-\beta S/8}$.

Now apply independent Haar vertex gauges $h_x$ at time $i$ to the entire configuration. This preserves the tilted law and both true face sums. Compute the **new** sum on the two seams after the raw permutation of the spatial links of this gauged field. For a spatial edge $(x,y)$, each affected face then contains the gauges at $x,y,Hx,Hy$ exactly once each up to inversion. These are four distinct sites, so its conditional mean over the fresh gauges is zero. A change of one gauge affects at most the edges incident to its site or the translated site on both seams. This is at most $24$ terms, each changing by at most two. The bounded differences inequality bounds the probability that the new sum exceeds $S/8$ by
$$
        \exp\{-2(S/8)^2/(48^2 S)\}=e^{-S/73728}.
$$
The spatial action is unchanged in total. Consequently $\Delta_i\le-\beta S/8$ except for the two stated errors. Use $\operatorname{sech}^2(\Delta_i/2)\le4e^{-|\Delta_i|}$ on that event to obtain (11a). The argument with fresh gauges is specific to the raw intervention. The placement proof of (1)–(2) covers the much larger set of orbit interventions.

### Stability in a gauge-invariant distance

For two arrays let $d_2(X,X')$ be the infimum over vertex gauges on one array of the Euclidean norm of all link chord differences. The function $\exp(-\beta |z-1|^2/2)$ is $\sqrt\beta$-Lipschitz in the Euclidean variable $z$ by direct differentiation. Telescoping the ten link factors in (3), applying Cauchy–Schwarz over the $S$ translates in each slot, and minimizing over gauges give
$$
 |A(X,X';h)-A(Z,Z';h)|
        \le 10\sqrt{\beta/S}\,[d_2(X,Z)+d_2(X',Z')].               \tag{12}
$$
Let $\epsilon_0=\delta_1/100$. For two fields in $\mathcal G$, if every layer in a connected time interval satisfies
$$
          d_2(X'_t,\tau_{b_t}X_t)\le \epsilon_0\sqrt{S/\beta},
$$
then **all $b_t$ are the same**. Indeed the translated input pair has maximizer $b_t-b_{t+1}$ with margin $\delta_1$. By (12) each value changes by at most $\delta_1/5$, so the maximizer on the output pair must also be $b_t-b_{t+1}$, which is zero. If the interval touches a fixed endpoint, use $b_t=0$ there. This rules out changing the relative translation while staying this close to translated copies on the whole interval. It does not exclude moving through intermediate layers far from every such copy.

For any law $\nu$ absolutely continuous with respect to the ordinary law, binary data processing gives
$$
            \nu(\mathcal G^c)\le
     \frac{D_{\rm KL}(\nu\Vert\mu)+\log2}{c S-\log C}               \tag{13}
$$
when the denominator is positive. Thus the obstruction persists in probability under arbitrary couplings whose two marginal entropy costs are $o(S)$. In particular for the tilted law $\nu_i=W_i^2\mu/v_i$ the cost is at most $\log(1/v_i)$. A further change of measure of relative entropy $a$ from $\nu_i$ costs at most $a+\log(1/v_i)$ against $\mu$, by the density bound. This applies uniformly throughout a physical strip on the putative zero-mass sequence in §1. It gives a lower cost of order $S$ for a transport implementing a relative displacement on a fixed positive fraction of such paths while staying inside the indicated distances.

## 6. Checking the random closing and the averaged loss estimate

There is a short-time consequence for the **actual** martingale scores of [the relaxation argument](WILSON_SHIFT_RELAXATION.md#2-an-auxiliary-random-closing). With its $\xi_i,\rho$ and $v_i$,
$$
   1-\xi_a+\mathbb E_0|1-W_a|^2
         \le C'_a e^{-c'_a S}\qquad(a\ge1\text{ fixed in ticks}).   \tag{14}
$$
To see this, classify the initial sign $\sigma$ of that auxiliary law by aligning the observed cut at $a$ with the two proposed initial cuts $Y$ and $HY$, using (3). At the true initial cut $Y_\sigma$ an error implies failure of the ordinary margin test. On changing variables to $Y_\sigma$ the two possible closings are ordinary and half-translated. For any event $E$ on this initial segment, its unnormalized integral with the translated closing, divided by $\operatorname{Tr}Q^L$, is at most $\sqrt{\Pr_0(E)}$. Indeed let $J_E$ be the marked $a$-step kernel, $V$ the closing translation, and $n=L/2$. Hilbert–Schmidt Cauchy–Schwarz gives
$$
  |\operatorname{Tr}(J_E Q^{n-a} Q^n V)|
       \le \|J_E Q^{n-a}\|_{\rm HS}\sqrt{\operatorname{Tr}Q^L}.
$$
The kernel $J_E Q^{n-a}$ is pointwise between zero and $Q^n$, so its squared norm is at most its inner product with $Q^n$, equal to $\operatorname{Tr}(J_E Q^{L-a})$. This is the ordinary integral of the event. The auxiliary normalization is at least half the ordinary partition. Equation (4) therefore gives exponentially small sign error. The conditional mean of $\sigma$ given $(Y,X_a)$ is $W_a$, so $1-\xi_a=\mathbb E|\sigma-W_a|^2$ is at most four times that error. Conditioning on the agreeing signs, of probability $(1+\rho)/2$, and translating the anchor on the double-negative branch gives the ordinary assertion. As a result $v_a\to1$ while the redraw loss of this score tends to zero exponentially for any admissible conditioning. This last statement concerns only a fixed initial tick.

### Verification of the constants in (14)–(16) of the relaxation note

Let $\xi_0=1\ge\xi_i\ge\rho>0$ for $i\le n$ there and $p=1+\rho$. The squared error of the best constant convex combination of $W_{i-d},W_{i+d}$ in the auxiliary law is $\xi_i t_i$ with
$$
 t_i=\frac{(1-u)(1-v)}{1-uv},
 \qquad u=\xi_i/\xi_{i-d},\qquad v=\xi_{i+d}/\xi_i,
$$
set to zero when either increment vanishes. The factor in returning to the ordinary law is at most two since one conditions on the agreeing signs. With $p v_i\ge7\xi_i/8$ this gives $7q_i/16\le t_i$. By $u+v\ge2\sqrt{uv}$,
$\operatorname{artanh}(t_i)\le\frac14\log(\xi_{i-d}/\xi_{i+d})$.
Each decrement occurs at most $2d$ times. This verifies the finite product (14), including the endpoint $W_0=\sigma$ on the auxiliary ring.

For the improved constant, the disagreement terms of the two comparisons satisfy
$$
 q_i(1-\epsilon)-t_i(1+\epsilon)
       \le \frac{1}{4\epsilon}
              \left(q_i\frac{\rho}{\xi_i}
                 +\frac{\omega_{i-d}-\omega_{i+d}}{\rho}\right),
 \qquad \omega_j=\mathbb E[W_n^2 W_j^2].
$$
Here the denominator correction is bounded using
$|\mathbb E W_i^3 W_n|\le\epsilon\xi_i+\rho/(4\epsilon)$, and the residual numerator uses the same inequality with $R_i$ and $W_nR_i$. Orthogonality still holds under $W_n^2$, measurable on each later tail through $n$. The sums of the two terms in parentheses are at most $16d/7$ and $2d$ respectively. For the first use $7q_i/16\le t_i\le1-v$ and $(\rho/\xi_i)(1-v)\le\rho/\xi_{i+d}-\rho/\xi_i$. The second follows by telescoping the nonincreasing $\omega_j$. This gives the precise $15d/[14\epsilon(1+\epsilon)N]$ loss in (16) for $N=n-2d+1$. At $\epsilon=P^{-1/2}$ it is $O(P^{-1/2})$ after the $D$ multiplication at $d=1$, and as written at $d=D$. This confirms both limiting coefficients in (15) with the stated ordered limits. If $\rho=0$ the product bound is immediate and the shift deficit is zero. None of these upper estimates on loss gives the open positive **lower** bound.

## 7. Verification and scope

~~~sh
python3 -B -W error scripts/check_wilson_shift_alignment.py | diff -u data/wilson_shift_alignment.json -
~~~

The checks test the Fourier response, finite relative curl projection, quaternion gauge invariance, translation identification and probability inequalities. These finite diagnostics do not measure the score on refining Wilson cubes. The estimates concern the ordinary action and the explicitly normalized auxiliary law. The proof of a positive average loss on a macroscopic interval remains open.
