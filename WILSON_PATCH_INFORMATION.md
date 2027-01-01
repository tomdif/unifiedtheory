# Vanishing information from a growing Wilson patch at large bare coupling

22 December 2026 · [Full cut question](WILSON_CUT_INFORMATION.md) · [Local coordinates](WILSON_CUT_LOCALITY.md) · [Refined chart](WILSON_REFINED_CHART.md) · [Short-time comparison](WILSON_WALL_INFORMATION.md)

## 1. What can be excluded along refinement

This analytic argument uses the periodic Wilson pressure and local chart estimates cited below. It needs no bound on the pressure at a fixed **physical** clock, no measured correlator and no prior gap.

Use the ordinary four-dimensional isotropic $SU(2)$ Wilson law with action $b\sum_f(1-\operatorname{Re}U_f)$ and probability Haar. Use a spatial cube of even side $n$ and time period $2s$, both periods at least $2b$. Write $X,Y$ for the opposite full spatial cuts. At time zero read **all** links of a spatial cube of side $a$ in ticks. Call the record $S$. For $b\to\infty$ and $1\le a=o(b^{1/10})$ we obtain, uniformly in the location and the periods,
$$
 \boxed{\displaystyle
   I(S;Y)\le C\left(\frac{(a+1)^{10}}b\right)^{2/7}.}               \tag{1}
$$
The same bound holds with the entire exterior of the larger box specified below in place of $Y$. It controls joint arbitrary observations of the raw links, including their gauge-invariant functions. It is a mean information estimate. It does not give a variance-relative bound for every event of vanishing probability.

More precisely, take an embedded box of side $L$ divisible by 16, centered on the patch up to integer rounding. Assume $a+1\le L/64$, $b\le L^{20}$ and $\lambda=L^5/\sqrt b$ sufficiently small. Let $E$ be the record of exactly the links outside the box interior, including all boundary links. Then
$$
    I(S;E)\le C\left(\frac{(a+1)^4}{L^4}+\frac{L^{10}}b\right).       \tag{2}
$$
Use $L$ rounded up from $((a+1)^4 b)^{1/14}$ to obtain (1). These conditions on $L$ then hold eventually. The leading fourth power comes from the expected energy of a harmonic field in the interior. The [regular boundary estimate](WILSON_REFINED_CHART.md#3-relative-chart-error-and-the-boundary-energy-tail) alone allows that field to have squared norm of order $L^3$ in the box. We will bound its expected squared norm in the central half by a constant.

For one such patch it also bounds $I(S_1;Y\mid S_2,D)$ for any observations $S_1,S_2$ made from $S$ and $D$ made from the remote exterior. Indeed this is at most $I(S_1,S_2;Y,D)\le I(S;E)$. Thus arbitrary earlier measurements inside the patch and outside the larger box are allowed. The intervening region matters.

[Later estimates](WILSON_PATCH_REFINEMENT.md) sharpen (1) using a shifted Gaussian. [Color averaging](WILSON_COLOR_CANCELLATION.md) gives a variance-relative estimate under the additional local collar and periodic chart inputs.

The estimate bounds the **initial** part of the entropy sum when this patch is disclosed first. It does not justify multiplying a small one-patch bound by a fixed constant to control all the subsequent patches. Their near neighbors may have been disclosed already.

## 2. Mean energy in the actual torus

Let $\mathcal V=2sn^3$, $Z_{\rm raw}(t)$ be the unnormalized Wilson partition at coefficient $t$ with the prices above, and $f(t)=\mathcal V^{-1}\log Z_{\rm raw}(t)$. The required precision on the pressure is
$$
        f(t)=C_*-\tfrac92\log t+\widetilde O(1/b)
                \qquad(b/2\le t\le 2b).                             \tag{3}
$$
A tilde allows fixed log powers. To specify the inputs, divide out $z_t^{3\mathcal V}$ where $z_t$ is the one-link kinetic integral. The [small even torus comparison](WILSON_WALL_INFORMATION.md#3-a-short-clock-estimate-without-the-simultaneous-rectangle-input) bounds this normalized pressure above by $-3I+\widetilde O(1/t)$, using the torus of side $2\lceil t^{1/4}/2\rceil$ and monotonicity in all periods. Here $I$ is the scalar four-dimensional log Laplacian integral. For the lower bound the normalized log partition per site is at least the vacuum log eigenvalue per spatial site by positivity. The [vacuum lower calculation](WILSON_LARGE_VOLUME_THERMAL.md#6-squeezing-the-vacuum-and-thermal-trace), using its lower integral (6), gives $-3I-\widetilde O(1/t)$ uniformly for these spatial sides. The two bounds are used at each common coefficient. The elementary one-link integral has $\log z_t=C-\tfrac32\log t+O(1/t)$ by the Haar density proportional to $\sqrt{1-x^2}$ on $[-1,1]$ and substitution $u=t(1-x)$. This proves (3) under the stated analytic inputs.

Apply convex secants at $b(1\pm b^{-1/2})$ to the **raw** pressure. Differentiating the finite integral gives
$$
  \frac1{\mathcal V}\mathbb E\sum_f b(1-\operatorname{Re}U_f)
                =-bf'(b)=\tfrac92+\widetilde O(b^{-1/2}).           \tag{4}
$$
Let $M$ denote the projection onto those faces whose lower vertex belongs to $[L/4,3L/4)^4$, keeping all six orientations and all quaternion coordinates. Set $N=(L/2)^4$. Translation invariance and $|U-1|^2=2(1-\operatorname{Re}U)$ give
$$
    \mathbb E\|M\sqrt b(U_f-1)_f\|^2=9N+O(1).                       \tag{5}
$$
Indeed $L^4\widetilde O(b^{-1/2})=o(1)$ in the allowed range. No exchange symmetry between a temporal and a spatial direction was used.

## 3. The Dirichlet curl supplies all but bounded interior energy

Let $\mathcal D$ be the three-color additive curl range of zero-boundary edge fields on this box. Let $\Pi$ project orthogonally onto it, identifying imaginary quaternions with the colors and projecting the real coordinate to zero. With counting norms,
$$
                 9N-C\le\operatorname{Tr}(M\Pi)\le9N.              \tag{6}
$$
To see this first work with one color. Extend zero-boundary primitives by zero. Their curls vanish outside the box and form a subspace of the infinite-volume closed curl range. At nonzero Fourier momentum the infinite projection $P$ onto that range has rank three among the six orientations, by exterior multiplication by the forward difference vector. Its diagonal is $1/2$ by lattice symmetry.

For a central unit face $e$, a primitive of $Pe$ is $u=\Delta^{-1}d^*e$ on the infinite lattice, with $\Delta$ the positive scalar Laplacian on each component. At distance $r$ from its support, $|u|\le C(1+r)^{-3}$ and $|du|\le C(1+r)^{-4}$. For example split the multipliers into smooth dyadic shells of radii $\rho$ around zero. Derivatives of order $j$ are bounded by $C_j\rho^{-1-j}$ and $C_j\rho^{-j}$ respectively. Integration by parts in a largest displacement coordinate bounds the shell kernels by $C_k\rho^3(1+\rho r)^{-k}$ and $C_k\rho^4(1+\rho r)^{-k}$. Sum with $k>4$, treating the smooth part away from zero by periodic integration by parts.

Cut off $u$ within distance $L/8$ of the face, unchanged up to $L/16$, with differences $O(1/L)$. The squared norm of the omitted curl is $O(L^{-4})$ by the two decay bounds, including the product-rule term in the annulus. The resulting curl is in the Dirichlet range. Thus $\langle e,(P-\Pi)e\rangle=\|(P-\Pi)e\|^2\le CL^{-4}$ per color. Summing over $6N$ faces and three colors proves (6).

## 4. A normalized chart estimate without the maximum over links

Use the [forest and conditional chart of the cut estimate, §§2–3](WILSON_CUT_LOCALITY.md). Choose the actual smaller central patch for the spatial tree, descending at one corner. The forest estimates there use upper bounds on the patch side and on the count of rows. Shrinking the patch preserves them. In particular all tree paths remain monotone. One may place the lower corner of the patch at the center of the box instead, with the box translated accordingly. Translation invariance removes the location choice.

Recall the following inputs on regular boundary data $W$, whose complement has probability at most $e^{-cL^2}$. Conditional on $W$ the chart ball omits probability at most $e^{-cL^4}$. The retained law on the ball $\|z\|\le K L^2$ has density $p_W$ against standard Gaussian $\gamma$ on $\mathcal D$. Its tree coordinates satisfy
$$
 x=x_*+Y_0 z,\qquad dx=r+z,\qquad
 r\perp\mathcal D,\quad \|r\|\le CL^{3/2},\quad \|x_*\|_\infty\le CL^{3/2}.
$$
Here $Y_0$ is the tree-zero primitive map, distinct from the opposite cut $Y$. Its row norms are at most $C\sqrt L$ and its operator norm is at most $CL^2$. The output is obtained from $\exp(x_e/\sqrt b)$ by restoring independent Haar frames at interior vertices. With $R(x)=\sqrt b(U_f(x)-1)_f-dx$ and the log Haar term $J(x)$, the log tilt before normalization on the ball is
$$
        G(z)=-\langle z+r,R(x)\rangle-\tfrac12\|R(x)\|^2+J(x).
$$
The following estimate uses the fourth-power sum of link sizes in place of a bound on the maximum:
$$
            \|p_W-1\|_{L^2(\gamma)}\le C\lambda,\qquad
            D(p_W\gamma\Vert\gamma)\le C\lambda^2 .               \tag{7}
$$
For any deterministic linear contraction $T$ on $\mathcal D$ write
$$
             U_T=L^{-3/2}\|Y_0Tz\|_{\ell^4},\qquad U=U_{\rm Id}.
$$
Uniformly in $T$, $\|U_T\|_{L^p(\gamma)}\le C\sqrt p$ for $p\ge4$. Indeed sum the fourth powers of the Gaussian row moment bounds by Minkowski, with $O(L^4)$ rows. In particular $\mathbb E_\gamma e^{cU_T^2}\le C$ by the power series for small fixed $c$. Also $U\le CK L^2$ on the chart ball by the row bound.

Put $R_*=R(x_*)$, $A=D_zR(x_*+Y_0z)|_{z=0}$ and $N_2=R-R_*-Az$. The facewise second derivative bound $C/\sqrt b$ and bounded face incidence give
$$
\begin{aligned}
 \|R_*\|&\le C\lambda,\quad
 \|A\|_{\rm HS}\le C\lambda/L,\quad \|A\|_{\rm op}\le C\lambda/L^{3/2},\\
 \|Az\|&\le C\lambda U/L,\qquad
 \|N_2\|\le C\lambda U^2/L^2,\quad
 \|D_{Tz}N_2\|\le C\lambda U U_T/L^2 .
\end{aligned}                                                      \tag{8}
$$
For instance $\|Y_0z\|_2\le CL\|Y_0z\|_4$ and $\|N_2\|\le C\|Y_0z\|_4^2/\sqrt b$. The derivative uses Hölder on the product of the two variations. On the ball the local scaled logs divided by $\sqrt b$ are small, so the estimates for the exponential and Haar density are uniform. In particular $|J(x)|\le C(L^7+L^5 U^2)/b$.

Let $H$ be the symmetric part of $\Pi A$ acting on $\mathcal D$ and let $v_*=-\Pi R_*-A^*r$, of norm at most $C\lambda$. By (8), on the ball
$$
 \left|G(z)-G(0)-\langle v_*,z\rangle+\langle z,Hz\rangle\right|
                     \le C_K(\lambda^2+\lambda U^2).
$$
For the squared remainder use $U^4/L^4\le C_K U^2$. The centered quadratic has fourth norm $O(\lambda/L)$ and a bounded exponential moment at every fixed small multiple of $L/\lambda$ by diagonalization. Thus for $g=G-G(0)+\operatorname{Tr}H$ the fourth norm on the ball is $O(\lambda)$, and the integral there of $e^{4|g|}$ against $\gamma$ is bounded by a constant for small enough $\lambda$. Use $|e^g-1|\le|g|(1+e^g)$, the Gaussian ball tail and normalization to get (7). Here $K$ is fixed sufficiently large as in the chart and $e^{-cL^4}=o(\lambda^2)$ since $b\le L^{20}$.

## 5. Recovering the interior Gaussian energy to bounded error

The $L^2$ estimate (7) by itself could lose order $\lambda L^2$ in the expectation of a quadratic energy. Here we show, uniformly on regular $W$,
$$
 \mathbb E_{p_W\gamma}\|M(z+r+R)\|^2
       \ \ge\ \operatorname{Tr}(M\Pi)+\tfrac12\|Mr\|^2-C .          \tag{9}
$$
The key is to estimate the response to the particular quadratic being integrated. In this section the inner product is real and projections on face positions keep all colors.

### A trace cancellation

Let $T$ be a color-independent contraction on $\mathcal D$, meaning a real operator on the scalar curl space tensored with the color identity. We need $T=I$ and $T=\Pi M|_{\mathcal D}$. For either choice and for $M'$ equal to $M$ or the identity,
$$
          \|\langle Tz,M' A z\rangle\|_{L^2(\gamma)}
                         \le C(\lambda/L+L^{15/2}/b).               \tag{10}
$$
The same estimate holds with $T$ on the second argument instead. For the centered quadratic this follows from the Gaussian variance formula and the Hilbert–Schmidt bound in (8). For its trace expand each plaquette through second order as a product of four quaternion exponentials with signed link arguments. The linear part in the scaled field is $dx$. For the quadratic part the real component is perpendicular to every imaginary test. The imaginary component is a sum of cross products of pairs of signed link logs divided by $\sqrt b$. Differentiating at $x_*$ gives a sum of cross-product matrices acting on the color index of a single varying link, times scalar incidence coefficients. Every such matrix has zero trace. All the other maps in either contraction, including the tree primitive, act identically on each color. Consequently every one of these quadratic contributions to the expectation is zero.

For the rest of the derivative the per-link coefficient is bounded by $C\|x_*\|_\infty^2/b\le CL^3/b$ by Taylor's theorem at each face. After the primitive map this costs $CL^{11/2}/b$ in Hilbert–Schmidt norm by the row estimate. Pairing against a contraction on a space of dimension $O(L^4)$ costs at most $CL^2$ more, proving (10). This argument uses the actual quaternion multiplication law.

### Gaussian integration by parts

Set $T=\Pi M|_{\mathcal D}$, $h=Tz$. We claim
$$
     \left|\mathbb E_{p_W\gamma}\|Mz\|^2-\operatorname{Tr}(M\Pi)\right|
                      \le C .                                     \tag{11}
$$
On inserting a smooth radial cutoff equal to one on $\|z\|\le KL^2/2$ and vanishing before $KL^2$, Gaussian integration by parts replaces the centered expression by $\langle h,\nabla G\rangle$ times the cutoff, plus its derivative along $h$. The derivative has bounded magnitude on the annulus using a cutoff of slope $O(L^{-2})$. On the left the omitted integral is exponentially small by (7) and the Gaussian tail. Thus no assumption on derivatives of a sharp ball indicator is needed.

In the retained integral the derivative is
$$
      -\langle h,R\rangle
      -\langle z+r+R,A h+D_h N_2\rangle +D_hJ .
$$
Each term has bounded first absolute moment. Here are the estimates to keep track of the powers of $L$.

* The linear forms $\langle h,R_*\rangle$ and $\langle r,Ah\rangle$ have Gaussian second norms at most $C\lambda$ by (8) and $\|r\|\le CL^{3/2}$. The two quadratics $\langle h,Az\rangle$ and $\langle z,Ah\rangle$ satisfy (10). Multiply these bounds by the bounded density norm in (7).
* On the ball, the factors $h$ and $z+r$ have norms at most $CL^2$. By (8) this pays for $N_2$ and $D_hN_2$ at costs $C\lambda U^2$ and $C\lambda U U_T$. Products involving $R$ against $Ah$ or $D_hN_2$ are bounded in mean by the same estimates and the uniform fixed moments of $U,U_T$. In particular $\|Ah\|\le C\lambda U_T/L$.
* The Haar derivative is bounded by $C b^{-1}\|x\|_2\|Y_0h\|_2$ since the log density is smooth and even near the origin. This is at most $C b^{-1}(L^{7/2}+L^{5/2}U)L^{5/2}U_T$.

These estimates prove (11). In addition $|\mathbb E_{p_W\gamma}\langle Mz,R\rangle|\le C$ by exactly the linear, quadratic and remainder estimates just given with $T=I$ and $M'=M$ in (10). Finally $|\mathbb E\langle Mr,z+R\rangle|\le C\|Mr\|$ by (7), (8) and the Gaussian linear form bound. Expand the square, drop $\|MR\|^2$ and absorb this last cross term into half of $\|Mr\|^2$ and a constant. This proves (9).

### Consequence for the boundary field

On the chart the left side of (9) is the conditional expectation of the actual central energy in (5). Outside the retained chart the energy is nonnegative. The central Gaussian trace lost by restricting to regular data and to the ball is at most $CL^4(e^{-cL^2}+e^{-cL^4})$. Averaging (9) and comparing (5) with (6) therefore gives
$$
                  \mathbb E[\mathbf1_{\rm regular}\|Mr\|^2]\le C.  \tag{12}
$$
In this last step the conditional mass of the ball is at least $1/2$ for every regular boundary. We neither bound $\|r\|$ by a constant near the boundary nor require the bound to hold for every fixed exterior.

## 6. A reference distribution independent of the boundary

The [interior harmonic estimate](WILSON_HARMONIC_TAIL.md#6-harmonicity-and-a-localized-gaussian-translation) applies on the central half. The additive field $r$ is closed and perpendicular to the Dirichlet curls, so each component is harmonic away from the walls. In a cube of radius $2a+4$ around the measured patch it satisfies
$$
                    \|r\|_\infty\le C L^{-2}\|Mr\| .
$$
There exists $v\in\mathcal D$ with
$$
       (Y_0v)|_S=x_*|_S,\qquad
       \|v\|^2\le C (a+1)^4 L^{-4}\|Mr\|^2 .                     \tag{13}
$$
Indeed take a primitive of $r$ there in coordinate tree gauge. Each of its edges is a sum of at most $C(a+1)$ face values, by interchanging the target step with subsequent steps of the ordered path. Multiply by a cutoff on the tail vertices equal to one on the patch with a one-tick margin, zero outside the larger cube and slopes at most $C/(a+1)$. Take the curl after extending by zero. The product rule bounds the resulting $v$ by $C\|r\|_\infty$ on $O((a+1)^4)$ faces. On the patch it has the prescribed curl. The two primitives agree there since their difference has zero curl on a solid spatial box and vanishes on its spanning tree. This is a use of the smaller spatial tree rather than a global bound on $x_*$.

Use as reference output the law of the measured links obtained from $Y_0 z/\sqrt b$ with $z\sim\gamma$, by exponentiation and the same independent Haar vertex gauges. This law uses no boundary values. The normalized retained output on a regular boundary is the image of $z+v$ under that kernel with $z\sim p_W\gamma$. Its divergence to the reference is bounded by
$$
       D(p_W\gamma\Vert\gamma)+\langle v,\mathbb E_{p_W\gamma}z\rangle
                          +\tfrac12\|v\|^2
                     \le C(\lambda^2+\|v\|^2)
$$
by data processing, (7) and the Gaussian linear form bound.

Mix the reference with probability $e^{-L}$ of independent Haar links. The regular retained cost increases by at most $-\log(1-e^{-L})$. At **every** exterior, the actual conditional density of the patch against Haar is at most $\exp(Cb(a+1)^3)$ by the faces meeting it. For a discarded component of conditional probability $q$ its weighted divergence costs at most $q(Cb(a+1)^3+L)+q\log(1/q)$. This includes irregular exteriors by taking $q=1$ there. The exponential tail bounds and $b\le L^{20}$ make the averaged extra cost negligible. By (12), (13) and the entropy chain rule this proves (2), with the full exterior allowed.

## 7. Consequences for the missing estimate

For disjoint larger boxes with disjoint interiors containing patches $S_j$, take a receiver $Y$ outside all interiors. Assume every other patch is exterior to the box being used. Then
$$
 I((S_j)_j;Y)
   =\sum_j I(S_j;Y\mid S_{<j})
   \le\sum_j I(S_j;Y,S_{<j})
   \le C\sum_j\left((a_j+1)^4/L_j^4+L_j^{10}/b\right).
$$
There is no independence assumption. In particular any $o(b^{2/7})$ bounded patches with disjoint boxes of side comparable to $b^{1/14}$ have vanishing joint information. Subsets or arbitrary channels of these records also obey the bound.

Let $B$ denote the bound just obtained for the collected record. Use the [one-link fit](WILSON_LINK_REVEAL.md#12-conditional-moments-inside-geminis-restricted-slabs) in an order that discloses that record first. The partial sum $F_{\rm initial}$ for its links in a restricted ring satisfies
$$
   F_{\rm initial}\le \zeta+d_\epsilon+
           \frac{B+2\epsilon\sqrt{2B}}{(1-\epsilon)^2}.
$$
Indeed project the likelihood ratio $r^2/p$ of [the cut comparison](WILSON_CUT_INFORMATION.md#2-a-quadratic-penalty-on-the-actual-cut-distribution) to the smaller pair by replacing $r$ by $\sqrt{\mathbb E_P[r^2\mid (S_j)_j,Y]}$. This still lies in $[0,1]$ and its mean squared distance to one is no larger, by conditional Cauchy–Schwarz. Apply (2)–(3) of that comparison on the smaller record. The original degree with the full link count only improves the approximation error. In particular this part of the fitted sum tends to zero if $B,\epsilon,\zeta$ do.

The [small finite checks](scripts/wilson_cut_information.py) construct the four-dimensional Dirichlet curl on a box of side three, check its rank and central projection diagonals, and test 96 color contractions in (10). These are consistency checks. The pressure comparisons, uniform chart estimates and limiting assertions have analytic proofs for review.

[A conditional extension](WILSON_CONDITIONAL_LINK.md) now handles single neighboring increments in two geometries. [A different comparison](WILSON_SAME_CUT.md) treats many scattered last links assuming a thermal trace estimate. What remains is an upper bound on the total information in the rest of the cut **conditional on the initial patches**. The estimate above does not control the cost of disclosing near neighbors after one another. Nor does it rule out a collective signal that is invisible on every one of the allowed small patches.
