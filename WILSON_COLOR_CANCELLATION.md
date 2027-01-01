# Canceling the common cubic in the conditional Wilson law

22 December 2026 · [Conditional densities and signed energies](WILSON_SIGNAL_LOCALIZATION.md) · [Gauge differentiation](WILSON_PATCH_REFINEMENT.md) · [What remains](WILSON_MASS_GAP_PROGRESS.md)

## 1. A variance bound for rare readings

Use the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson law with probability Haar and action $b\sum_f(1-\operatorname{Re}U_f)$ in unit quaternions. This is an analytic argument using the pressure, tree, periodic chart and all-value collar estimates specified in [the localization argument](WILSON_SIGNAL_LOCALIZATION.md). Take a four-dimensional core of **all** links in $[-a,a]^4$ in ticks, $a\ge1$, centered in an embedded closed cell of side $L$ divisible by 16. Denote its record by $X$, the record of exactly the links outside the cell interior by $\mathcal E$, and its marginal by $\mu$. Let
$$
     \tau=b^{-1/2},\quad \lambda=\tau L^5,\quad
     \delta=(a+1)^4/L^4,\quad d_0=\tau L^3 .
$$
Assume $L$ large, $b\le L^{20}$, and $\lambda,\delta$ sufficiently small. The single-cell statement holds for **every rectangle of even periods at least $2b$**, with no tiling or physical pressure assumption. Then
$$
   \boxed{\displaystyle
     \mathbb E\chi^2(\mathcal L(X\mid\mathcal E)\Vert\mu)
          \le C(\delta+d_0^2)^2\le C'\delta^2 .}                \tag{1}
$$
Here $d_0^2=L^6/b=\lambda^2/L^4$. In particular $L$ may be a sufficiently small fixed multiple of $b^{1/10}$ rounded down to a multiple of 16. Thus the bound becomes $C(a+1)^8 b^{-4/5}$ for $a=o(b^{1/10})$. It controls the fraction of the variance of **any** square-integrable reading predictable from the exterior, even for a normalized indicator of an arbitrarily rare event. It also bounds $I(X;\mathcal E)$ by the relative entropy comparison. In particular this applies with the actual period $2s$ and spatial side $4s$ of the cut test for $s\ge b$.

For a cube of even period $n\ge2b$, let $X$ instead contain any number of cores with radii $a_i$ and centers separated by at least $6L$ in periodic sup distance. Use the joint exterior of the enclosing cells. For this **simultaneous** estimate assume $n/(4L)$ is an even integer or the comparable-rectangle pressure bound of [the joint localization argument](WILSON_SIGNAL_LOCALIZATION.md#7-arbitrary-joint-readings-on-many-separated-cores). With $\delta_i=(a_i+1)^4/L^4$ uniformly small we obtain
$$
    \mathbb E\chi^2(\mathcal L(X\mid\mathcal E)\Vert\mu)
             \le \exp(C\textstyle\sum_i\delta_i^2)-1.             \tag{2}
$$
At the indicated $L$ this permits $o(b^{4/5})$ separated bounded cores with arbitrary joint postprocessing. By [the reflected comparison](WILSON_SIGNAL_LOCALIZATION.md#6-removing-all-cutoffs-and-passing-to-the-signed-band), if a centered reading uses a time slab of width $w$ on a ring of period $T$, $T-2w\ge16L$, its touching reflected **signed** spectral weight on $E\le\theta$, $\theta\ge0$, divided by its variance, is bounded by $e^{8L\theta}$ times the right side of (1) or (2), as applicable. This uses the same hypotheses for the reflected copy. For (2) take $T=n$. In the single-cell case (1) also allows arbitrary separated boxes of a common scale with $\sum\delta_i^2$ small for the **information** bound alone by the chain rule, provided each other core and the receiver are exterior to the cell being used.

Two steps matter. A reflection argument removes the divisibility assumption for a single mark. Then the first-order cubic in the log density survives color averaging, but it is identical for every conditional boundary. Its contribution cancels in a comparison of two densities. The remaining cost is quadratic in $d_0$ before squaring for divergence.

## 2. The extra boundary moment and arbitrary periods

Use the notation of [localization, §§2–5](WILSON_SIGNAL_LOCALIZATION.md). In the boundary tree and interior forest chart the scaled additive logs have
$$
     x=x_*+Yz,\qquad dx=r+z,\qquad r\perp\mathcal D,
$$
where $d$ is curl, $\mathcal D$ is its range on zero-boundary links, $\Pi$ is the orthogonal projection on $\mathcal D$, and $Y$ the tree primitive there. Write $M$ for central faces in the middle half, $U(x)=L^{-3/2}\|x\|_{\ell^4}$. Enlarge the old mark to
$$
        A=\|Mr\|^2+U(x_*)^2+L^{-3}\|r\|^2 .
$$
As before $D$ is the event that the minimum scaled price with the fixed boundary is at most $K_0 L^4$. We need
$$
   \mathbb E[\mathbf1_D e^{cA}]\le C,\qquad
   \mathbb E\prod_{i\in S}\mathbf1_{D_i} e^{cA_i}\le C^{|S|}       \tag{3}
$$
in the respective geometries of (1) and (2).

For the extra term, in [the repeated Gaussian integral, (6)](WILSON_SIGNAL_LOCALIZATION.md#4-bounding-the-repeated-integral) add $L^{-3}\|(1-\Pi)Z_Q\|^2$ per marked box. Here $Z_Q$ is the restricted Gaussian periodic curl. Its covariance has norm at most one. Among exact curls on the box, the orthogonal complement of $\mathcal D$ has dimension at most the number of scalar boundary edges times three, $O(L^3)$. This follows by splitting any primitive into its boundary and zero-boundary parts. Thus the new term has mean $O(1)$ and its square root has bounded Lipschitz constant. The joint Gaussian concentration proof applies unchanged. The nonlinear error estimate for $\|dx-Z_Q\|$ in that proof controls the new projected error as well, since $L^{-3/2}(1-\Pi)$ is a contraction. On the restricted support $\|dx\|\le C L^2$, so $A\le C L^4$ still holds. These observations prove the extension of the small repeated integral bound and the second part of (3), using the original joint reflection hypotheses.

### One mark without a divisibility restriction

Denote by $\mathcal Z$ a partition with kinetic and bulk factors removed as in the localization proof. Write $\mathcal V$ for the volume of the initial rectangle. On any of its even rectangles obtained by retaining between half and all of every length,
$$
               0\le\log\mathcal Z\le C\mathcal V\,\log^C(2+b)/b. \tag{4}
$$
The lower bound is monotonicity of the log partition per site. For the upper bound use the small even torus upper comparison and the matching bulk lower bound from [the patch pressure calculation](WILSON_PATCH_INFORMATION.md#2-mean-energy-in-the-actual-torus). Only the value at $b$ is needed. The shortest length is at least $b$. The rectangular version of the marked-face bound follows also from [the repeated-layer proof](WILSON_SAME_CUT.md#3-a-fill-in-rule-using-only-spatial-data), where the cost per site after dropping faces is bounded when all periods are at least $2b$.

Let $B$ be the cell mark $\mathbf1_{\{bH_Q\le K_1 L^4\}}e^{cA}$ of the localization proof with this larger $A$, where $H_Q$ is the price on all faces in the cell. In direction $i$ of period $n_i$ take $m_i$ the largest power of two with $m_i L\le n_i$. Reflect a whole occupied interval into an adjacent empty interval of equal length as long as it fits in a half-circle. This uses reflection in the hyperplane at one end of the interval and its opposite plane. Under the original probability law, reflection positivity and Cauchy–Schwarz bound the expectation of the current product by the square root of that of the doubled product. Indeed the second factor being paired is the constant one, including when the first factor uses the boundary links. All planes are through sites because $n_i$ is even. Iterate in each coordinate, keeping the earlier copies together. No rounding of the **reflection planes** is needed.

Set $m_*=\prod_i m_i$. This bounds $(\mathbb E B)^{m_*}$ by the expectation of the full alternating array on a contiguous rectangle of lengths $m_i L$, still on the original torus. Drop its unmarked denominator, at least one in bulk units. Now close just the occupied lengths, one direction at a time. The marked segment is $(JJ^*)^{m_i/2}$ in the row transfer notation and the unused segment is $T_0^{n_i-m_i L}$ with $T_0$ the positive unmarked transfer in bulk units. Therefore
$$
   \operatorname{Tr}[(JJ^*)^{m_i/2} T_0^{n_i-m_iL}]
     \le \operatorname{Tr}[(JJ^*)^{m_i/2}]
             \big(\operatorname{Tr} T_0^{n_i}\big)^{(n_i-m_iL)/n_i}.
$$
The extra log cost at each closing is bounded by (4). The other lengths are still between half and all of the originals, and the reflection pattern in the other directions is preserved. After division by $m_*\ge\mathcal V/(16L^4)$, this contributes at most $C L^4\log^C(2+b)/b=o(1)$.

Only now shorten each occupied axis to $k$ cells by monotonicity of the power-sum norm, $k$ the smallest even integer at least $(\log b)^{1/4}$. The resulting partition on the $kL$ cube has log at most $Ck^4$ by the extended repeated integral argument above. It enters the bound for $\mathbb E B$ to power $1/k^4$. This proves $\mathbb E B\le C$. On $D$ the conditional probability of the indicator defining $B$ is at least $1/2$ by the Dirichlet integral estimate in the localization proof, giving (3). The order of operations avoids a cost proportional to an uncovered transverse volume in a single unreplicated row.

## 3. The size of the first-order polynomial

All estimates below are on an admissible boundary $D$. Let $\gamma$ be standard Gaussian on the three-color Dirichlet curl space. Write $\mathcal C(y)$ for the quadratic imaginary part of the face product, the sum of ordered cross products of signed logs around the face. Its derivative is denoted by $D\mathcal C$. Use the log tilt of [localization, §5](WILSON_SIGNAL_LOCALIZATION.md#5-comparing-all-conditional-outputs-on-a-common-ball),
$$
 G_W(z)=-\langle r+z,R(x)\rangle-\tfrac12\|R(x)\|^2+J(x),\qquad
 R(x)=\tau^{-1}(U_f(x)-1)_f-dx ,
$$
with $J$ the log Haar factor. Write $y=Yz$. Subtracting the constant $g_*=-\tau\langle r,\mathcal C(x_*)\rangle$, the first-order polynomial is
$$
 \begin{aligned}
 B_W(z)=-\tau\big[&
 \langle z,\mathcal C(y)\rangle+
 \langle z,D\mathcal C(x_*)y\rangle+\langle z,\mathcal C(x_*)\rangle\\
 &+\langle r,\mathcal C(y)\rangle+\langle r,D\mathcal C(x_*)y\rangle\big].
 \end{aligned}                                                     \tag{5}
$$
For every fixed $p\ge2$ we have, with $C_p$ independent of the volume,
$$
 \begin{aligned}
   \|B_W(z)\|_{L^p(\gamma)}&\le C_p d_0(1+A)^2,\\
   \|\mathbf1_{\mathcal B}(G_W(z)-g_*-B_W(z))\|_{L^p(\gamma)}
                &\le C_p d_0^2(1+A)^2 .                           \tag{6}
 \end{aligned}
$$
Here $\mathcal B$ can be any centered ball of radius a fixed sufficiently large multiple of $L^2$ covering the translated common ball below. The estimates use only the $C\sqrt L$ row bound for $Y$ and the zero-boundary Hodge calculation. They require no operator bound of order $L^2$ for the particular interior forest.

For detail, $\|x_*\|_4\le L^{3/2}\sqrt A$, $\|r\|_2\le L^{3/2}\sqrt A$ and the $L^p(\gamma)$ norm of $\|y\|_4$ is at most $C_p L^{3/2}$ by summing row fourth moments with Minkowski. The following are the estimates before multiplication by $\tau$.

* In the first term condition on the two colors in each cross product and use the independent Gaussian in the remaining test color. This costs $C_p L^3$. The second term is a Gaussian quadratic of trace zero by skewness on the colors. Its Hilbert–Schmidt norm is bounded by $C\sqrt L\|x_*\|_2\le C L^3\sqrt A$ by bounded incidence and the row estimate. A centered Gaussian quadratic has fixed-order norms bounded by $C_p$ times this norm by diagonalization. The third is a linear form of norm at most $C\|x_*\|_4^2$.
* The [change of primitive identity (7)](WILSON_PATCH_REFINEMENT.md#3-a-change-of-primitive-in-the-quadratic-term) bounds the fourth term by $C_p L\|r\|_2$. In that proof only the length $O(L)$ of the tree paths and the row and operator estimates for the minimum norm primitive are used. It works for every fixed moment by conditioning on one Gaussian color.
* For the last term use $dx_*=r$ and $r\perp\mathcal D$. The same gauge differentiation identity gives $\langle r,D\mathcal C(x_*)Yz\rangle=\langle r,D\mathcal C(x_*)Y_\perp z\rangle$ for the minimum norm zero-boundary primitive $Y_\perp$. Its norm as a linear functional of $z$ is at most
$$
          C\|r\|_2\|x_*\|_4\|Y_\perp\|_{2\to4}\le C L^3 A.
$$

Here is an explicit justification of $\|Y_\perp\|_{2\to4}\le C$. The component Hodge identity in [the same calculation](WILSON_PATCH_REFINEMENT.md#3-a-change-of-primitive-in-the-quadratic-term) bounds the sum of squared first differences of $Y_\perp z$ by $\|z\|_2^2$, using internal differences longitudinally and zero extension transversely. Extend each component by reflection at the longitudinal endpoints and taper to zero over length $L$. Reflection costs a constant and the taper costs at most $C L^{-2}\|Y_\perp z\|_2^2\le C\|z\|_2^2$. On the full lattice a finitely supported scalar $f$ satisfies $\|f\|_4\le C\|\nabla f\|_2$. Indeed bound $|f|^3$ along each coordinate by the line sum of $|D_j|f|^3|$. Multiply the four bounds to power $1/3$, sum and apply discrete Loomis–Whitney (successive Hölder on functions each missing one coordinate). This gives
$$
  \|f\|_4^4\le\prod_{j=1}^4\|D_j(|f|^3)\|_1^{1/3}
               \le C\|f\|_4^{8/3}\|\nabla f\|_2^{4/3}
$$
by the difference of cubes and Cauchy–Schwarz. This proves the needed estimate in dimension four.

For the second line of (6) the imaginary Taylor remainder per face is bounded by $C\tau^2$ times the sum of the cubes of the four log lengths. The real part is perpendicular to the imaginary test $r+z$. Against $r$ the cost is at most $C\tau^2\|r\|_2\|x\|_4^3$ by $\|x\|_6\le\|x\|_4$. Against $z$ use $C\tau^2\|z\|_\infty L\|x\|_4^3$, since the number of links is $O(L^4)$. The $L^{2p}$ norm of $\|z\|_\infty$ is at most $C_p\sqrt{\log(2L)}$ by the union bound, so both terms cost at most $C_p\tau^2 L^6(1+A)^2$ in $L^p$. Moreover $\|R(x)\|^2\le C\tau^2\|x\|_4^4$ and $|J(x)|\le C\tau^2 L^2\|x\|_4^2$. The logs divided by $\sqrt b$ are uniformly small on $\mathcal B$ by the tree bound and admissibility. This proves (6).

## 4. Comparing two normalized laws

Translate by $h=z+v$ with $Yv$ matching $x_*$ on the core and $\|v\|^2\le C\delta A$ as in [the common-ball construction (8)](WILSON_SIGNAL_LOCALIZATION.md#5-comparing-all-conditional-outputs-on-a-common-ball). On the common ball $\mathcal K=\{\|h\|\le K L^2\}$ the unnormalized density against $\gamma(dh)$, after a constant rescaling, is $\exp(D_W(h))$ where
$$
         D_W(h)=\langle h,v\rangle+G_W(h-v)-g_* .
$$
Off this ball set the density to zero. The output kernel using $Yh$ on the core and the independent Haar site rotations is common to all boundaries. The mass omitted from the original conditional law is at most $e^{-c L^4}$.

Write $\omega=\lambda+\delta$ and $\xi=\delta+d_0^2$. The two parameters have different purposes. The exponent multiplying $A$ in the density estimates may use $\omega$, while the error multiplying the exponential will use the much smaller $\xi$. From [the absolute log estimate (9)](WILSON_SIGNAL_LOCALIZATION.md#5-comparing-all-conditional-outputs-on-a-common-ball) and $|g_*|\le C\lambda A$ (use the admissible bound $\|r\|\le C L^2$), for a sufficiently large fixed list of moment orders,
$$
   \|\mathbf1_{\mathcal K} e^{\pm D_W}\|_p\le C_p e^{C_p\omega A}.
$$
Also $\|\mathbf1_{\mathcal K}D_W\|_p\le C_p e^{C_p\delta A}(\sqrt\delta+d_0)(1+A)^2$ by (6). Indeed, changing the mean of the Gaussian by $-v$ costs at most $e^{C_p\|v\|^2}$ on passing from a $2p$ norm to a $p$ norm by Cauchy–Schwarz. The ball used in (6) contains $\mathcal K-v$ since $A\le C L^4$ on admissible boundaries.

For the polynomial in (5) we need the shift to first order. For a polynomial $B$ of degree at most three,
$$
   \|B(h-v)-B(h)\|_p
       \le C_p\|v\|\, e^{C_p\|v\|^2}\|B\|_{2p} .
$$
If $v\ne0$ apply the fundamental theorem of calculus in the unit direction of $v$, using the same change of Gaussian mean. The derivative in this unit direction has $2p$ norm at most $C_p\|B\|_{2p}$ by conditioning on its orthogonal complement and norm equivalence for univariate polynomials of degree at most three. Thus the shift of $B_W$ costs $C_p e^{C_p\delta A}d_0\sqrt\delta(1+A)^3$. Using $d_0\sqrt\delta\le\xi/2$, (6) and $|e^x-1-x|\le C x^2(1+e^x)$ gives
$$
 \|\mathbf1_{\mathcal K}(e^{D_W(h)}-1-\langle h,v\rangle-B_W(h))\|_4
                 \le C e^{C\omega A}(1+A)^5\xi .                 \tag{7}
$$

Average the left-hand expression over conjugation of $h$ by $1,\mathbf i,\mathbf j,\mathbf k$. The induced rotations on imaginary colors sum to zero. They commute with $Y$ and preserve cross products, the Gaussian and the ball. They leave the restored output law unchanged. The linear form vanishes on averaging. In (5) the terms with exactly one occurrence of $h$ vanish too. In $\langle h,D\mathcal C(x_*)Yh\rangle$ move the inverse rotation onto $x_*$, and in $\langle r,\mathcal C(Yh)\rangle$ move it onto $r$. Each average is zero. Exactly the same polynomial
$$
                 B_{\rm com}(h)=-\tau\langle h,\mathcal C(Yh)\rangle
$$
remains for every boundary. In particular it need not be small compared to $\xi$. Its integral on $\mathcal K$ is zero by oddness. Its fourth norm is $O(d_0)$.

Let $\bar\rho_W$ be the normalized averaged density. The normalization differs from one by at most the right side of (7) plus $e^{-cL^4}$ by the preceding cancellation. Its reciprocal is bounded by $Ce^{C\omega A}$ by Cauchy–Schwarz and the negative exponential bound. Normalizing in (7), and using convexity of the reciprocal for the averaged density, now gives
$$
 \begin{aligned}
   \|\bar\rho_W-\mathbf1_{\mathcal K}(1+B_{\rm com})\|_4
       &\le C e^{C\omega A}(1+A)^5\xi,\\
   \|1/\bar\rho_W\|_{L^2(\mathcal K,\gamma)}
       &\le C e^{C\omega A}.
 \end{aligned}                                                     \tag{8}
$$
Here $e^{-cL^4}$ is absorbed since $\delta\ge L^{-4}$. The signed expression in the first line is used only for subtraction. It need not be a probability density.

For two admissible boundaries subtract the estimates in (8) **before** taking the squared density difference divided by the second density. Hölder and data processing through the common output kernel give, for the two normalized retained core laws,
$$
        \chi^2(P_W^{\rm ret}\Vert P_{W'}^{\rm ret})
              \le C \xi^2 e^{C\omega(A+A')}(1+A+A')^{10}.         \tag{9}
$$
By choosing $\lambda,\delta$ small this prefactor, including the polynomial, is at most $C e^{c(A+A')/4}$ with $c$ from (3). Thus (9) has the form needed in [the discarded-component estimate (15)](WILSON_SIGNAL_LOCALIZATION.md#7-arbitrary-joint-readings-on-many-separated-cores), with $\xi_i=\delta_i+d_0^2$ instead of $\lambda+\delta_i$. The balls, the omitted mass bounds and the all-value density comparison are unchanged. In particular the simultaneous discarded cost for a subset $S$ remains at most $e^{-c' L^4|S|}$ in second moment by the collar and marked-face estimates there. For a single box on a rectangle the same calculation uses the rectangular marked bound explained after (4). The other inputs to that estimate are local. The product expansion in the cited proof yields $\prod_i(1+C\xi_i^2+e^{-c'L^4})-1$. This proves (1) and (2).

## 5. Overlapping face readings and separated sums

A consequence needing only (1) is available even on the nondivisible sizes. On even four-cubes of side $n\ge 2b$, take an arbitrary sum of readings of $k$ distinct plaquettes, allowing all overlaps, or of readings on unicyclic graphs obtained by attaching trees to those faces. Merge summands on identical faces after gauge averaging. Take a common slab and $n-2w\ge16L$. With $L$ as in §1,
$$
 \frac{\nu_{F-\mathbb EF}(E\le\theta)}{\operatorname{Var}F}
           \le \min(1,C e^{8L\theta} k b^{-4/5}).                 \tag{10}
$$
Indeed apply (1) with $a=1$ to each projected single-face reading. The reflected covariance at gap $8L$ is at most $C b^{-4/5}$ times its variance by conditional independence of the separated copies. Use [the variance lower bound and summation, (1) and (12)](WILSON_OVERLAPPING_FACES.md#6-all-locations-and-the-signed-band). Vertex averaging preserves the reflected pairing since the two copies are disjoint. As there, $k$ can be replaced by $(\sum_f\sqrt{w_f})^2/\sum_f w_f$ with $w_f$ the projected variances when the denominator is positive. With all zero the reflected pairing vanishes.

For sums of arbitrary separate box readings with centers at least $6L$ apart, (1) and [the total variance argument (9)–(10)](WILSON_DENSE_BOXES.md#7-sums-over-many-boxes) give $e^{8L\theta}\sum_i C\delta_i^2/(1-C\delta_i^2)$ as an upper bound on the fraction. Unlike (2) this holds on the even rectangles of (1) with no extra assumptions about the periods. It applies when $C\delta_i^2<1$ uniformly. These two applications concern sums. The joint function in (2) need not decompose into a sum.

## 6. Remaining scale

Even at the optimal cell size here, a cover of a fixed physical region requires many more than $b^{4/5}$ cores when $b$ grows like the log of the tick count. The estimate permits the entire low-energy signal to be encoded collectively by a sufficiently dense record. It supplies no mass gap for that signal.

The [Lean checks](UnifiedTheory/Audit/WilsonConditionalLink.lean) prove the monomial and weighted cubic identities for the four rotations, a normalization identity and the squared error budget. The [finite checks](scripts/wilson_conditional_link.py) verify the quadratic gauge identity, the cancellation in (5) against exact integer color data, and the change in the power of $L$. The analytic bounds on the actual Wilson densities and the limiting statements require mathematical review.
