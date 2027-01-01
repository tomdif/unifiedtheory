# A power bound for arbitrary joint readings of Wilson boxes

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Boundary energy and harmonic estimates](WILSON_HARMONIC_TAIL.md) · [All-value density bounds](WILSON_DENSE_BOXES.md) · [Signed transfer](WILSON_SLAB_PERIODS.md)

## 1. Main estimate

Use the ordinary isotropic periodic four-dimensional $SU(2)$ Wilson cube of period $n\ge b$, probability Haar links and action $b\sum_f(1-\operatorname{Re} U_f)$ in unit quaternions. Distances use minimum periodic vertex sup distance. Fix a sufficiently large **even** integer $L$ with
$$
                             2(4L)^{12}\le b .
$$
Read all the positive links of translated cubes $Q_{s_i}=[-s_i,s_i]^4$ with integer radii $s_i\ge1$. Call the record $X$, with marginal law $\mu$. Assume
$$
    D=\sum_i(s_i+1)^4\le L,\qquad
    \operatorname{dist}(Q_{s_i},Q_{s_j})\ge4L\quad(i\ne j).
$$
For any information $\mathcal E$ from links at distance at least $L$ from the cores,
$$
 \boxed{\displaystyle
   \mathbb E\,\chi^2(\mathcal L(X\mid\mathcal E)\,\|\,\mu)
                               \le C D/L .}                       \tag{1}
$$
Here $\chi^2(P\|Q)=\int(dP/dQ-1)^2\,dQ$. In particular the fraction of variance predictable from the entire distant exterior is at most $C D/L$ for **any joint reading**, with no restriction on interactions among the observed boxes.

Let $F=F(X)$ be a real reading of positive finite ordinary variance, using links in a slab of width $w$ ticks with $n-2w\ge16L$. With $\nu$ the [touching reflected measure](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling) and $E$ the signed energy difference in ticks, we obtain
$$
 \boxed{\displaystyle
 \frac{\nu_{F-\mathbb E F}(E\le\theta)}{\operatorname{Var} F}
                   \le\min\{1,\ C e^{8L\theta}D/L\},
                                \qquad \theta\ge0 .}               \tag{2}
$$
Take $L$ maximal and $L\theta=O(1)$, for instance $n\theta=O(1)$. The upper bound is then $O(D b^{-1/12})$. It tends to zero for a single cube of side $o(b^{1/48})$ in ticks, or for $o(b^{1/12})$ separated boxes of bounded side. It applies even to indicators whose probabilities vanish arbitrarily fast.

The earlier [volume estimate](WILSON_DENSE_BOXES.md) costs $\exp(CD)$ in a density comparison. We use it only on an exceptional part of probability $\exp(-cL^2)$. On the remaining part we compare conditional laws for different boundaries directly, preserving every measured link after gauge averaging. This analytic argument uses no assumption about a continuum thermal trace.

## 2. Conditional coordinates and Gaussian estimates

Use [the Dirichlet chart](WILSON_HARMONIC_TAIL.md) on a cube of side $T=L$ or $4L$. We summarize the inputs, writing $T$ in place of the side variable there. Freeze all exterior and boundary links. Choose a boundary tree and a Dirichlet forest as in that argument, including a tree of the central measured cube when $T=L$. In this frame tree links are identity. The scaled principal link logarithms $x$ and the additive curl $d$ satisfy
$$
 x=x_*+Yz,\qquad dx=r+z,\qquad r\perp\mathcal D,\quad z\in\mathcal D .
$$
The space $\mathcal D$ is the range of the curl on zero-boundary fields. $Y$ is its inverse in the chosen forest gauge with zero boundary. Each scalar row of $Y$ has norm at most $C\sqrt T$. The boundary $W$ determines $x_*$ and $r$. Denote standard Gaussian probability on $\mathcal D$ by $\gamma$. Its dimension is $3(3T+1)(T-1)^3$. Changing $W$ leaves $\mathcal D,Y,\gamma$ unchanged.

Except on a set of boundary probability at most $e^{-cT^3}$ we have
$$
                 bB(W)\le C T^3,\qquad \|r\|\le C T^{3/2},
            \qquad \max_{\text{central faces}}|r_f|\le C T^{-1/2},       \tag{3}
$$
where $B$ is the least unscaled action with this boundary. For the last estimate take faces in the middle half of the cube. These bounds follow from the [surface exponential moment and interior harmonic estimate](WILSON_HARMONIC_TAIL.md). For such boundaries and any sufficiently large fixed $K$, the ball $\|z\|\le K T^2$ is inside the chart and its complement costs at most $e^{-cT^4}$ in conditional probability and Gaussian probability. The conditional law on the ball has density proportional to $e^{G(z)}$ relative to $\gamma$, with
$$
 \begin{aligned}
 P_f(x)&=\sqrt b\,(U_f(x)-1)=(dx)_f+R_f(x),\\
 G(z)&=-\langle r+z,R(x)\rangle-\tfrac12\|R(x)\|^2+J(x),\\
 J(x)&=2\sum_{e\ {\rm free}}\log\!\left(
                     \frac{\sin(|x_e|/\sqrt b)}{|x_e|/\sqrt b}\right).
 \end{aligned}                                                     \tag{4}
$$
Use the continuous value at zero. This formula follows by expanding the square of $P$ and absorbing constants independent of $z$. Free edges exclude the forest and the fixed boundary. Embed $r+z$ isometrically in the imaginary coordinates of the quaternion face array. No approximation has yet been made to the density inside the ball.

For a globally $A$-Lipschitz function $g$ of a standard Gaussian $Z$, real $t$ and fixed $p\ge1$ we use
$$
 \mathbb E e^{t(g-\mathbb Eg)}\le e^{\pi^2 t^2 A^2/8},\qquad
      \|g-\mathbb Eg\|_p\le C_p\|\,|\nabla g|\,\|_p .              \tag{5}
$$
For smooth $g$ take independent $Z,Z'$, put $Z_u=Z\cos u+Z'\sin u$ and integrate the derivative of $g(Z_u)$ over $0\le u\le\pi/2$. At each $u$ the derivative is conditionally centered Gaussian given $Z_u$, with variance $|\nabla g(Z_u)|^2$, because $dZ_u/du$ is independent of $Z_u$. Apply Jensen first to centering by the independent endpoint and then to the normalized integral over the arc. The Gaussian exponential and absolute moments give (5). Smooth convolution preserves the Lipschitz constant and converges pointwise. In the second estimate below we only need the smooth gradient on the interior of a closed convex set, using the global Lipschitz bound elsewhere. Convolution gives this version by dominated convergence on the interior and the uniform gradient bound on its complement. We extend an $A$-Lipschitz function on such a set by $\inf_y(g(y)+A|z-y|)$ over points $y$ in the set.

## 3. Controlling the tree frame on a smaller box

The uniform error in the log density from the first chart comparison can grow like $T^3$ at the size in §1. We first need a Lipschitz estimate. On $\|z\|\le KT^2$ the tree inequality gives $M=\|x\|_\infty\le C T^{5/2}$. Throughout these charts each scaled face product has second derivatives of size at most $C/\sqrt b$, and its differential at zero is $d$ on that face. With $D_z$ the derivative on $\mathcal D$,
$$
 \begin{aligned}
 \|R(x)\|&\le C T^2 M^2/\sqrt b,\\
 \|D_z R(x)\|_{\rm HS}&\le C T^{5/2} M/\sqrt b,\\
 \|D_z J(x)\|&\le C T^{9/2} M/b .                                \tag{6}
 \end{aligned}
$$
Each component of a face uses four links, with gradient difference from the origin bounded by $C M/\sqrt b$. Compose with rows of $Y$ of norm $O(\sqrt T)$, then sum squares over $O(T^4)$ faces for the second bound. The last follows by adding the $O(T^4)$ individual derivative bounds, using $|(\log(\sin t/t))'|\le C|t|$ near zero.

Since $\sqrt b\ge cT^6$, (4) and (6) give $\|\nabla G\|\le CT$ on this ball. Extend with that constant. The normalized tilt $e^G/\mathbb E_\gamma e^G$ has second moment at most $e^{CT^2}$ by (5) and Jensen. Its probability outside the ball is at most $e^{-cT^4}$ by Cauchy–Schwarz. On the ball the conditional law and the normalized tilt therefore differ only by a constant factor $1+O(e^{-cT^4})$, by their respective masses there. For any $O(T^4)$ fixed linear functionals of $z$ of norms at most $C_1\sqrt T$, their maximum absolute value is at most $C_2 T^{3/2}$ except with conditional probability at most $e^{-cT^2}$. A Gaussian tail at that threshold has exponent $-c C_2^2 T^2/C_1^2$. Choose $C_2$ large enough to pay for the second moment and the union bound.

**Nested cubes.** Fix a cube of side $L$ and the concentric one of side $4L$. Work first in the larger cube on (3). For every edge in the smaller cube, close its oriented word by paths on the **smaller** combined tree. These loops have length $O(L)$ and the monotone path property of [the tree estimate (2)](WILSON_HARMONIC_TAIL.md#2-a-tree-estimate-with-a-square-root-loss). For the additive field $Yz$ of the larger cube, circulation around any such loop has scalar row norms at most $C\sqrt L$. Indeed restrict the field to the smaller cube, subtract its tree gradient and apply the tree estimate there, using curl norm at most $\|z\|$. The circulation of the larger $x_*$ has norm at most $C L^2 L^{-1/2}$ by (3), since sorting the steps by coordinate uses at most $CL^2$ swaps in the smaller cube. The preceding Gaussian estimate bounds all the $Yz$ circulations by $C L^{3/2}$ simultaneously except with probability $e^{-c L^2}$.

Passing back to the exact group loop costs at most $CL$ in scaled chord distance from the additive circulation. The sum of unscaled log lengths is $O(L^{7/2}/\sqrt b)=o(1)$, so the ordered exponential product differs from one plus its linear term by at most a constant times the square of this sum. Multiplication by $\sqrt b$ gives $C L^7/\sqrt b\le CL$. The principal angle is at most $\pi/2$ times the chord. Chord distance from identity is conjugation invariant. Thus in the **smaller** combined tree frame, for the original Wilson field, the maximum scaled log norm is at most $C L^{3/2}$ except with probability $e^{-c L^2}$, including the probability that (3) failed in the larger cube.

Apply the Gaussian estimate again to the rows of $Y$ in the smaller box. Whenever (3) holds there, $\|Yz\|_\infty\le C L^{3/2}$ on the chart with conditional probability at least $1-e^{-cL^2}$. If $\|x_*\|_\infty$ there exceeds the sum of the two bounds, the preceding conclusion about the original field must fail on this event. Integrating in the boundary law proves
$$
 \boxed{\displaystyle
  \mathbb P\{W\text{ fails (3) or }\|x_*(W)\|_\infty>C L^{3/2}\}
                                       \le e^{-cL^2}.}             \tag{7}
$$
Call all other boundaries regular. This step used only the marginal law of each box. The larger concentric boxes of different readings need no mutual independence.

## 4. The normalized tilt on regular boundaries

Now fix a regular $W$ at side $L$. Use the closed convex set
$$
         \mathcal C=\{z:\|z\|\le K L^2,\ \|Yz\|_\infty\le K' L^{3/2}\}.
$$
Choose $K,K'$ so large that even the set $\mathcal C/2$ has complement of probability at most $e^{-cL^2}$ in both the true conditional law and the standard Gaussian, by §3. In the conditional law this complement includes the part outside the chart. On $\mathcal C$, $M\le CL^{3/2}$. By (6),
$$
 \|R(x)\|\le C L^{-1},\quad
 \|D_z R(x)\|_{\rm HS}\le C L^{-2},\quad
 \|D_z J(x)\|\le C L^{-6}.
$$
Thus $\|\nabla G\|\le C$ uniformly by (4), including the factor $\|z\|\le K L^2$. Use a fresh globally $C$-Lipschitz extension from this smaller set and define $\rho_W=e^G/\mathbb E_\gamma e^G$.

We claim that for every fixed $1\le p<\infty$,
$$
       \|\rho_W-1\|_{L^p(\gamma)}\le C_p L^{-1/2},\qquad
       \|\rho_W\|_{L^p(\gamma)}+\|1/\rho_W\|_{L^p(\gamma)}\le C_p .   \tag{8}
$$
For the first estimate we need a better **average** gradient. The only term of $\nabla G$ not yet bounded pointwise on $\mathcal C$ by $C L^{-1/2}$ is $(D_zR(x))^* z$ since $\|r\|\le C L^{3/2}$. Write $A_0=D_zR(x_*)$ for the differential at $z=0$. The Gaussian $L^p$ norm of $|A_0^* Z|$ is at most $C_p\|A_0\|_{\rm HS}\le C_p L^{-2}$ by summing the second powers of scalar Gaussian $L^p$ norms for $p\ge2$. For the difference, the facewise second derivative estimate gives
$$
  \|D_z R(x)-A_0\|_{\rm HS}
       \le C L^{1/2} b^{-1/2}
          \left(\sum_e |(Yz)_e|^2\right)^{1/2} \qquad(z\in\mathcal C).
$$
Indeed each changed link enters at most six faces, each with four rows of link variables of norm $O(\sqrt L)$ per color. The last square root has Gaussian $L^p$ norm at most $C_p L^{5/2}$ by those same row bounds. Multiplication by $\|z\|\le K L^2$ costs at most $C_p L^5/\sqrt b\le C_p/L$ overall. This proves the $C_p L^{-1/2}$ gradient estimate in $L^p$ on $\mathcal C$, also for $p<2$ by monotonicity. Outside use the uniform Lipschitz constant and the exponentially small Gaussian probability. The boundary of this convex set has Gaussian measure zero since the set has nonempty interior.

By (5) the centered log $g=G-\mathbb E_\gamma G$ has $L^p$ norm $O_p(L^{-1/2})$ and uniformly bounded exponential moments at every fixed real order. Apply $|e^g-1|\le |g|(1+e^g)$ and Hölder, then $1\le\mathbb E e^g\le C$, to obtain (8). In particular the normalized tilt assigns probability at most $e^{-cL^2}$ to the complement of $\mathcal C/2$. By comparing masses, on $\mathcal C$ the true conditional law of $z$ is
$$
              c_W \rho_W\,d\gamma,\qquad |c_W-1|\le e^{-cL^2}.     \tag{9}
$$
This deals with the normalization even when the uncentered $G$ has a large constant term.

## 5. Comparing two regular boundaries on the same core

Fix one core of radius $s$. Since $(s+1)^4\le L$, the concentric $Q_{2s+2}$ lies in the middle half of the side-$L$ cube for large $L$. Use the forest containing the core tree. For two regular boundaries $W,W'$ choose the vectors $v_W,v_{W'}$ from [the exact translation (16)](WILSON_HARMONIC_TAIL.md). Set $v=v_W-v_{W'}$. Then
$$
       \|v\|^2\le C(s+1)^4/L,\qquad
       (x_{*,W}+Yz)|_{Q_s}=(x_{*,W'}+Y(z+v))|_{Q_s}.              \tag{10}
$$
The equality is on the links themselves in this frame. The bound $\|Yv\|_\infty\le C\sqrt L\|v\|$ and $\|v\|=O(1)$ ensure that $\mathcal C/2+v\subset\mathcal C$. Thus (9) applies on both sides after the shift. Linkwise exponentiation followed by independent Haar vertex gauges on the core is the same probability kernel for both arrays. It recovers the original law there since the core vertices are strictly interior and the forest variables integrate independently. This remains true after truncation in the gauge-fixed $z$ coordinates.

Write $p_W=\rho_W$ and $q(z)=\rho_{W'}(z+v)\exp(-\langle z,v\rangle-\|v\|^2/2)$. Both have integral one against $\gamma$. For $\|v\|\le C$ the displayed exponential $a(z)$ and its inverse have bounded moments at every fixed order and $\|a-1\|_p\le C_p\|v\|$ by the Gaussian exponential formula. Translating the argument of any function has cost $\|f(\cdot+v)\|_p\le C_p\|f\|_{2p}$ by that formula and Hölder. Apply this to (8). Then $\|q-1\|_4\le C(L^{-1/2}+\|v\|)$ and $\|1/q\|_2\le C$. Hence
$$
 \int\frac{p_W^2}{q}\,d\gamma
    =1+\int\frac{(p_W-q)^2}{q}\,d\gamma
    \le1+C(L^{-1}+\|v\|^2).
$$
Let $P_W^0$ be the core **subprobability** with $z\in\mathcal C/2$, and $P_{W'}$ the whole conditional law at $W'$. Use (9) for the numerator and the part of the denominator on $\mathcal C/2+v$, then (10). Passing through a common probability kernel can only decrease the second moment of a likelihood, by conditional Jensen. Enlarging the denominator also decreases it. We obtain
$$
     \int (dP_W^0/dP_{W'})^2\,dP_{W'}\le 1+C(s+1)^4/L .           \tag{11}
$$
It was important here to subtract one **before** estimating the error for the two normalized Gaussian tilts.

## 6. Joint likelihoods and the exceptional part

Freeze every link except the interiors of the side-$L$ cubes, obtaining information $\mathcal B$ containing $\mathcal E$. The original law of each core conditioned on $\mathcal B$ only uses its boundary. The conditional laws are independent since no plaquette meets two interiors. Write $P_\omega$ for their joint conditional law. Use $P_\omega^0$ for the product subprobability of §5 if all boundaries are regular, and zero otherwise. Put $P_\omega^1=P_\omega-P_\omega^0$. There are at most $L$ boxes. The union bound, (7) and §4 give
$$
            \mathbb E\,P_\omega^1(1)\le e^{-cL^2}.                 \tag{12}
$$
Here $P(1)$ denotes the total mass. For regular $\omega,\omega'$ multiply (11). Averaging the denominator over the regular part of $\omega'$ costs at most the reciprocal of its probability, by Jensen for the reciprocal. The remaining denominator only helps. With $\mu=\mathbb E P_\omega$ and $f_j=dP_\omega^j/d\mu$ this proves
$$
    \mathbb E\int f_0^2\,d\mu
       \le \frac{\exp(C D/L)}{1-e^{-cL^2}}\le 1+C' D/L .          \tag{13}
$$
All full-record likelihoods can be taken relative to product Haar on the core links, since the Wilson density is positive at fixed mesh.

The small mass in (12) alone would be insufficient for a variance bound. For $f=f_0+f_1$, use the all-value estimate
$$
                         \mathbb E\int f^3\,d\mu\le e^{CD}.        \tag{14}
$$
To check this explicitly, take fixed $\tau=1/20$ in [the conditional density bounds (6)](WILSON_DENSE_BOXES.md#4-conditional-densities). The geometric enlargement there has radius at most $K_\tau(s_i+8)=o(L)$ uniformly. Its interior is strictly inside the current side-$L$ cube. Thus conditioning on $\mathcal B$ is allowed in the proof of those density bounds. Even with that note's original scale restriction we may use distance parameter $\lfloor L^{1/3}\rfloor$, since this exceeds every required enlargement eventually, is below $(b/2)^{1/29}$, and the conditioned links are farther away. The density cost there uses $\sum_i(s_i+8)^4\le C D$.

In its notation the tree factors cancel and the integrand relative to the scaled Haar reference is $p_{\mathcal B}^3/p^2$. This is at most
$$
                   e^{CD}Y_{\mathcal B}^3 e^{-(1-5\tau)\mathcal A}
$$
where $Y_{\mathcal B}$ is the boundary factor in that note, distinct from the linear map $Y$ here. Its third moment is at most $e^{CD}$ since $3\tau<1$. The [open-core integral (5)](WILSON_DENSE_BOXES.md#3-an-open-box-integral-with-one-factor-per-chord) bounds the remaining integral by $e^{CD}$, proving (14). This step uses the [arbitrary-curvature extension](WILSON_VARIABLE_COLLAR.md).

By Cauchy–Schwarz and $0\le f_1\le f$,
$$
 \mathbb E\int f_1^2\,d\mu
  \le \left(\mathbb E\int f_1\,d\mu\right)^{1/2}
       \left(\mathbb E\int f^3\,d\mu\right)^{1/2}
  \le e^{-cL^2+CD}\le e^{-c'L^2}.
$$
Combine with (13) by the $L^2$ triangle inequality and subtract the mass contribution one. Averaging down from $\mathcal B$ to $\mathcal E$ contracts this second moment by Jensen. This proves (1).

## 7. Signed energy and scope

For every centered $F(X)$, (1) and Cauchy–Schwarz against its conditional likelihood minus one give
$$
       \mathbb E\big|\mathbb E[F\mid\mathcal E]\big|^2
                             \le (CD/L)\operatorname{Var} F .
$$
Discard unused cores and reflect the reading across $8L$ empty ticks, leaving at least $8L$ on the other side. Since every used core has a vertex in the slab, the two full records are at least $8L-4\max_i s_i\ge4L$ apart. Take as common exterior all links outside the two neighborhoods consisting of links with an endpoint within $L$ of either record. Conditional independence and Cauchy–Schwarz give the same $CD/L$ bound on absolute reflected covariance divided by ordinary variance. The [transfer identity](WILSON_DENSE_BOXES.md#6-separated-copies-and-the-signed-band) identifies the covariance with $\int e^{-8LE}\,d\nu_F$, with any null-row contact term killed. The integrand is at least $e^{-8L\theta}$ on the claimed band. The touching mass is at most the ordinary variance. This proves (2) and extends by $L^2$ truncation.

For a fixed core, nonvanishing absolute mass at bounded $L\theta$ would require ordinary standard deviation at least a constant times $b^{1/24}$ at the maximal scale. The bound does not preclude such a renormalization. The required spacing is large in lattice units and the permitted volume grows much more slowly than the number of links in a fixed physical region on a refining lattice. There is no uniform conclusion here for the entire neutral transfer spectrum.

## 8. Removing the linear response by conjugation

For the Wilson group we can use additional cancellation in (11). Write
$$
       d_i=(s_i+1)^4,\qquad D=\sum_i d_i,\qquad D_2=\sum_i d_i^2 .
$$
Keep the spacing, slab and scale of §1. **Replace** $D\le L$ by $D_2\le c_0 L^2$ for a sufficiently small absolute $0<c_0\le1$. Then the improved bounds are
$$
 \boxed{\begin{aligned}
   \mathbb E\,\chi^2(\mathcal L(X\mid\mathcal E)\,\|\,\mu)
                &\le C D_2/L^2,\\
   \nu_{F-\mathbb E F}(E\le\theta)/\operatorname{Var}F
                &\le \min\{1,\ C e^{8L\theta}D_2/L^2\}.
 \end{aligned}}                                                   \tag{15}
$$
The second inequality is also true outside the size restriction with $C\ge1/c_0$, as the right side then equals one. At maximal $L$ and bounded $L\theta$ this gives **$O(D_2 b^{-1/6})$**, allowing arbitrary joint readings of $o(b^{1/6})$ separated boxes of bounded size. For a single growing box the sufficient size remains $s=o(b^{1/48})$.

**Isolating a linear term.** On a regular boundary put $\ell_W=-A_0^*r\in\mathcal D$, so $\|\ell_W\|\le C L^{-1/2}$. In §4 the possible order $L^{-1/2}$ in the gradient is entirely this vector. Indeed subtract $\ell_W$ in the gradient of (4). The term involving $r$ then has $L^p$ norm at most
$$
   \|r\|\,\big\|\mathbf1_{\mathcal C}\|D_zR(x)-A_0\|_{\rm HS}\big\|_p
          \le C_p L^{3/2} L^3/\sqrt b\le C_p L^{-3/2}.
$$
The term involving $z$ is $O_p(1/L)$ by §4. The term from differentiating $r+z$ costs $\|R\|\le C/L$, and the remaining terms are smaller. Off $\mathcal C$ the Lipschitz bound and Gaussian tail apply. Thus (5) gives $\|g-\langle\ell_W,Z\rangle\|_p\le C_p/L$ for the centered log of §4. Using $|e^g-1-g|\le g^2(1+e^g)$ and (5) proves, in Gaussian $L^p$ for every fixed finite $p\ge1$,
$$
             \rho_W(z)=1+\langle\ell_W,z\rangle+O_p(1/L).         \tag{16}
$$
The normalization factor for $e^g$ differs from one by $O(1/L)$ because the linear term integrates to zero.

**A common output variable.** Work on one core with $d_i\le L$. Instead of shifting from one boundary to another, use $h=z+v_W$ so the measured array is exactly $Yh$ on the core, by (10) and the construction there. Let
$$
       q_W(h)=\rho_W(h-v_W)
                   \exp(\langle h,v_W\rangle-\|v_W\|^2/2).
$$
This is a probability density against $\gamma$ for the extended tilt, with all fixed positive and inverse moments bounded as in §5. Since $\|v_W\|^2\le C d_i/L\le C$, the exponential equals $1+\langle h,v_W\rangle+O_p(\|v_W\|^2)$ by the Gaussian moment formula and the same Taylor bound. Translation of (16) costs a fixed factor on its $L^{2p}$ error. The scalar term $|\langle\ell_W,v_W\rangle|$ is at most $C\sqrt{d_i}/L$. Multiplying the expansions and applying Hölder yields
$$
      q_W(h)=1+\langle h,v_W+\ell_W\rangle+O_p(d_i/L).            \tag{17}
$$

For $a\in\{1,\mathbf i,\mathbf j,\mathbf k\}$ let $T_a$ conjugate all imaginary entries by the unit quaternion $a$. The four actions have sum zero, since on three colors they are the identity and the three sign changes flipping two coordinates. They preserve $\mathcal D,\gamma,\mathcal C$ and commute with $Y$, which acts identically in each color. The output kernel $K(h,\cdot)$ exponentiates the core links of $Yh$ and applies independent Haar vertex gauges. It satisfies $K(T_a h,\cdot)=K(h,\cdot)$ by absorbing the common conjugation into the vertex gauges. This holds for the **raw links**, including gauge-dependent tests. Therefore averaging a density over the four actions leaves its output unchanged. Write $\bar q_W$ for the average of $q_W(T_a h)$. By (17) and convexity of inverse powers,
$$
      \|\bar q_W-1\|_p\le C_p d_i/L,\qquad
      \|1/\bar q_W\|_p\le C_p .
$$
Consequently $\int\bar q_W^2/\bar q_{W'}\,d\gamma\le1+C d_i^2/L^2$, by the same centered difference identity as in §5.

For the actual comparison, $v_W,v_{W'}\in\mathcal C/4$ by the row bound for $Y$ and their bounded norms. The numerator restricted to $\mathcal C/2$ in $z$ has $h$ in $3\mathcal C/4$, still true after any of the four rotations. Its averaged density is at most $c_W\bar q_W$ there. Every point of $3\mathcal C/4$ stays inside the denominator's chart after any rotation and subtraction of $v_{W'}$. The averaged denominator on this region is at least $c_{W'}\bar q_{W'}$. Apply the common kernel and use (9) as before. This proves (11) with $C d_i^2/L^2$ in place of $C d_i/L$.

**Combining the boxes.** There are at most $L^2$ boxes and every radius still satisfies $s_i+1\le L^{1/4}$. The probability in (12) is at most $e^{-cL^2}$ with a possibly smaller absolute $c$. Multiplication in (13) now costs $\exp(C D_2/L^2)$. The third moment (14) still costs $\exp(CD)$. Since $D\le D_2\le c_0 L^2$, we can fix $c_0$ sufficiently small for the exceptional second moment to be at most $e^{-c'L^2}$. This fixes $c_0$ after all other constants, which were uniform for $d_i\le L$ and at most $L^2$ boxes. Sections 6 and 7 now give (15).

For example, at maximal $L$ a reading of a single fixed core with a nonvanishing absolute low-band mass would require ordinary standard deviation at least a constant times $b^{1/12}$. This improves the necessary growth in §7. It places no upper bound on the variance of a proposed continuum field.
