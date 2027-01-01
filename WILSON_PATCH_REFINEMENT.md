# A sharper information bound for Wilson patches

[First patch estimate](WILSON_PATCH_INFORMATION.md) · [Cut forest](WILSON_CUT_LOCALITY.md) · [Harmonic extension](WILSON_HARMONIC_TAIL.md) · [Full cut question](WILSON_CUT_INFORMATION.md)

This is an analytic refinement of the patch argument under its same pressure and chart inputs, using also a concentric box four times as large. The proof first controls the mean fourth powers of the boundary-dependent link logs. It then compares the conditional law with a Gaussian having a **shifted mean**. Only the part of this mean seen on the patch enters the information cost. For conditioning on nearby, previously disclosed links see the [separate one-link calculation](WILSON_CONDITIONAL_LINK.md). The [color cancellation estimate](WILSON_COLOR_CANCELLATION.md) uses the gauge identities below to control rare observations.

## 1. Bound and assumptions

Use the ordinary four-dimensional isotropic periodic $SU(2)$ Wilson action at bare coefficient $b$, with probability Haar, all sectors, even spatial side $n$ and time period $2s$, both periods at least $2b$. Use [the hypotheses and conventions of the patch calculation](WILSON_PATCH_INFORMATION.md#1-what-can-be-excluded-along-refinement), including its rectangular pressure and chart estimates. Take a spatial cube of side $a\ge1$ ticks at time zero and read all its links, denoting the record by $S$. Inside an embedded four-box $Q$ of side $L$ put this patch at the center up to integer rounding. Let $E$ be the links outside the interior of $Q$, including its boundary. A box-interior link has at least one strictly interior endpoint.

Assume $L$ sufficiently large, divisible by 16, $a+1\le L/64$, $b\le L^{20}$ and $L^5/\sqrt b$ below a sufficiently small absolute constant. Choose the latter so the cited estimates apply at **both** $L$ and $4L$, with room for the outer boxes used to prove regularity. Then
$$
 \boxed{\displaystyle
 I(S;E)\le C(a+1)^4\left(L^{-4}+L^6/b\right).}                       \tag{1}
$$
In particular take $L$ a sufficiently small fixed multiple of $b^{1/10}$ rounded down to a multiple of 16. For every $a=o(b^{1/10})$ the information with the opposite cut $Y$ satisfies
$$
                  I(S;Y)\le C(a+1)^4 b^{-2/5}.                      \tag{2}
$$
There is no volume factor in this one-patch estimate. It is a bound on mean information, with no variance normalization for very rare events. It does not require an estimate of the physical mass gap.

Here is the notation from [the patch proof, §§3–5](WILSON_PATCH_INFORMATION.md#3-the-dirichlet-curl-supplies-all-but-bounded-interior-energy). All lattice norms are counting norms. In the combined tree gauge the link logs scaled by $\sqrt b$ have the decomposition
$$
 x=x_*+Y_0 z,\qquad dx=r+z,\qquad z\in\mathcal D,\quad r\perp\mathcal D .
$$
The forest contains a spatial spanning tree of the measured patch. The additive curl range $\mathcal D$ uses zero-boundary edge fields, $\Pi$ is its orthogonal projection, and $Y_0$ takes the tree-zero, zero-boundary primitive. Its row norms are at most $C\sqrt L$ and its operator norm is at most $CL^2$ by [the cut forest estimate (3)](WILSON_CUT_LOCALITY.md#2-tree-for-a-large-cut-patch). These maps are the same on each color. We embed the colors as the imaginary quaternion coordinates. Write $\gamma$ for the standard Gaussian on $\mathcal D$.

Write $\mathbb E_{\rm reg}$ for integration over the original boundary distribution with the regular-boundary indicator, without renormalizing. We use the following inputs of the first patch estimate.
* Irregular boundaries have probability at most $e^{-cL^2}$. On regular boundaries $W$, $\|r\|_2+\|x_*\|_\infty\le CL^{3/2}$. The conditional mass omitted by the chart ball $\mathcal B=\{\|z\|\le K L^2\}$ is at most $e^{-cL^4}$. On the ball the normalized conditional density $p_W$ against $\gamma$ has bounded second norm.
* For $M$ retaining the faces based in $[L/4,3L/4)^4$, [the interior energy bound (12)](WILSON_PATCH_INFORMATION.md#consequence-for-the-boundary-field) gives $\mathbb E_{\rm reg}\|Mr\|_2^2\le C$. This uses the first estimate before any refinement here.
* The normalized exponential estimate in [§4 of that proof](WILSON_PATCH_INFORMATION.md#4-a-normalized-chart-estimate-without-the-maximum-over-links) will be used in §5 below.

All three statements at side $4L$ can use the same central patch with its own full-box forest. The boxes are compared in the same torus and at the same coefficient. No joint conditional regularity at the two boundaries is assumed.

## 2. Mean sizes of the smaller tree coordinates

We claim, uniformly in the link $e$ of $Q$,
$$
 \mathbb E_{\rm reg}|x_{*,e}|^2\le CL,\qquad
 \mathbb E_{\rm reg}|x_{*,e}|^4\le CL^3.
 \quad\text{Hence}\quad
 \mathbb E_{\rm reg}\|x_*\|_2^2\le CL^5,\quad
 \mathbb E_{\rm reg}\|x_*\|_4^4\le CL^7.                            \tag{3}
$$
Use primes for the concentric box of side $4L$. First work on the intersection where both boundaries are regular and the actual configurations lie in their chart balls. The norm of the smaller gauge-fixed link chord equals the chord of a loop of length $O(L)$ in the primed frame. Close the edge by the two smaller tree paths. The primed scaled additive circulation splits into the contributions of $x_*'$ and $Y_0' z'$.

For the first term sort the loop by at most $CL^2$ swaps inside $Q$. The additive curl $r'$ is harmonic there. The [interior estimate](WILSON_HARMONIC_TAIL.md#6-harmonicity-and-a-localized-gaussian-translation) on the region of $M'$ gives $\sup_Q|r'|\le CL^{-2}\|M'r'\|_2$. Thus the deterministic circulation is bounded by $C\|M'r'\|_2$. Its second moment on the intersection is bounded by the primed interior energy estimate. Its fourth moment is at most $CL^3$ since $\|r'\|_2\le CL^{3/2}$ on the regular event.

The other circulation is a linear form in $z'$ with row norm at most $C\sqrt L$. Indeed on restricting the larger primitive to $Q$ and subtracting the gradient of the smaller tree path sums, the [tree estimate (2)](WILSON_HARMONIC_TAIL.md#2-a-tree-estimate-with-a-square-root-loss) applies to the restricted curl. The second and fourth moments are at most $CL$ and $CL^2$, respectively, by the bounded second norm of $p_{W'}$ and Gaussian moments.

For any signed list of scaled logs $u_j$ in order, the difference of the scaled product chord vector $\sqrt b(\prod_j\exp(u_j/\sqrt b)-1)$ from $\sum_j u_j$ has norm at most $(\sum_j|u_j|)^2/(2\sqrt b)$. Differentiate the product twice in a common scalar and use unitarity of every factor. Each larger log has eighth norm on the intersection at most $CL^{3/2}$ by regularity and its Gaussian row estimate. Minkowski therefore bounds the fourth norm of the product error by $CL^5/\sqrt b\le C$. The principal angle is at most $\pi/2$ times the chord. These estimates give the two asserted moments for the **actual** smaller logs on the intersection.

Subtract $Y_0 z$, with second and fourth moments per row at most $CL$ and $CL^2$. On the rest of the smaller regular event use $|x_{*,e}|\le CL^{3/2}$ and the total discarded probability $O(e^{-cL^2})$ by the two marginal chart bounds. Since $x_*$ is determined by the smaller boundary, this proves (3).

## 3. A change of primitive in the quadratic term

Put $\tau=b^{-1/2}$. For an additive edge array $y$ the imaginary part of the plaquette of $\exp(\tau y)$ has expansion
$$
          \operatorname{Im} U_f=\tau(dy)_f+\tau^2 \mathcal C_f(y)+O_y(\tau^3),
$$
where $\mathcal C_f$ is the sum of the ordered cross products of the four signed arguments. For a site field $\phi$ zero on boundary vertices, transform a link $e=ij$ by
$\exp(-\tau\phi_i)\exp(\tau y_e)\exp(\tau\phi_j)$.
Its logarithm has coefficients $y+d\phi$ and an edge field $B$ at orders one and two, with $B$ zero on boundary edges. The plaquette is conjugated at its base vertex. Comparing the coefficients of $\tau^2$ gives the exact identity
$$
 \mathcal C(y+d\phi)+dB=\mathcal C(y)-2\phi_{\rm base}\times dy .                    \tag{4}
$$
Pair with $r$. The $dB$ term drops out. At $y=x_*$, differentiating in $\phi$ at zero gives $\langle r,D\mathcal C(x_*)[d\phi]\rangle=0$ because $dx_*=r$.

Let $Y_\perp$ be the minimum Euclidean norm zero-boundary primitive of $z$. Then
$$
      \|Y_\perp\|_{\rm op}\le CL,\qquad
      \sup_e\|\operatorname{row}_eY_\perp\|_2\le C.                  \tag{5}
$$
For details use $D_i$ for the one-dimensional difference from $L-1$ interior values extended by zero at both ends to $L$ edges. For a zero-boundary one-form $y$ the Hodge identity is
$$
 \|dy\|_2^2+\|d^*y\|_2^2
    =\sum_i\left(\|D_i^*y_i\|_2^2+
                        \sum_{j\ne i}\|D_j y_i\|_2^2\right).
$$
The divergence is on strictly interior vertices. Mixed terms cancel by commuting maps on different tensor factors. The minimum norm primitive has zero divergence by varying gradients. The four-dimensional matrix on component $i$ uses $D_iD_i^*$ in its own direction and $D_j^*D_j$ in the other three. The cosine and sine bases have spectra $4\sin^2(\pi k/(2L))$, with $0\le k<L$ for the former and $1\le k<L$ for the latter, and squared tensor basis entries at most $CL^{-4}$. The minimum eigenvalue is at least $c/L^2$. Every inverse diagonal is at most $CL^{-4}\sum_{0<|k|\le2L}L^2/|k|^2\le C$. Apply Cauchy–Schwarz in the energy norm to obtain (5).

For a central unit imaginary face $e$ separated from the box boundary by at least $L/5$ we also have
$$
        \|\Pi e\|_1\le C\log L,\qquad \|Y_\perp\Pi e\|_2\le C .     \tag{6}
$$
Indeed use the cutoff primitive $u$ in [the projection proof](WILSON_PATCH_INFORMATION.md#3-the-dirichlet-curl-supplies-all-but-bounded-interior-energy). Before cutting it off, $u$ and its curl decay as $(1+\text{distance})^{-3}$ and $(1+\text{distance})^{-4}$. After the cutoff $\|u\|_2\le C$, $\|du\|_1\le C\log L$ and $\|\Pi e-du\|_2\le CL^{-2}$ by projection of the infinite-volume error. Counting faces bounds the residual first norm by a constant. Applying (5) to the residual and minimum norm to the primitive of $du$ proves (6).

In (4) take $y=Y_\perp z$ and choose $d\phi=Y_0z-Y_\perp z$. This is possible since the difference is closed on a solid box and zero on its connected boundary. Choose $\phi=0$ there. Each row of the map $z\mapsto\phi$ has norm at most $CL$ by summing $Y_\perp z$ on the forest path of length $O(L)$ to the boundary, using (5) and $Y_0z=0$ on that path. All these linear maps preserve the separation of the three colors. Consequently
$$
 \langle r,\mathcal C(Y_0z)\rangle=
       \langle r,\mathcal C(Y_\perp z)\rangle
               -2\langle r,\phi_{\rm base}\times z\rangle .        \tag{7}
$$
For $z\sim\gamma$ this has eighth norm at most $CL\|r\|_2$. Indeed the bilinear matrix of the first term between any two distinct Gaussian colors has Hilbert–Schmidt norm at most $CL\|r\|_2$. Before composing with the first primitive, the map from the second color into edge rows has squared Hilbert–Schmidt norm at most $C\|r\|_2^2$ by bounded incidence and the row bound (5). The first primitive costs $CL$ in operator norm. For the second term use the row bound $CL$ on $\phi$ and the contraction inserting the other color directly into the faces. A bilinear form in two independent standard Gaussian vectors has eighth norm at most an absolute constant times its Hilbert–Schmidt norm by conditioning on one vector and using the Gaussian moments of the remaining linear map. No diagonal color terms occur.

## 4. The log tilt after extracting its linear part

Use the notation of [the original normalized chart estimate](WILSON_PATCH_INFORMATION.md#4-a-normalized-chart-estimate-without-the-maximum-over-links). At regular $W$ put
$$
 \begin{aligned}
 R(x)&=\sqrt b(U_f(x)-1)_f-dx,\qquad R_*=R(x_*),\\
 A&=D_z R(x_*+Y_0z)|_{z=0},\qquad N_2=R-R_*-Az,\\
 G(z)&=-\langle z+r,R\rangle-\|R\|_2^2/2+J(x),\\
 v_*&=-\Pi R_*-A^*r,\qquad H=\tfrac12(\Pi A+(\Pi A)^*)\ \text{on }\mathcal D,\\
 g(z)&=G(z)-G(0)+\operatorname{Tr}H,\qquad
 l(z)=g(z)-\langle v_*,z\rangle .
 \end{aligned}
$$
Here $J$ is the log Haar factor. With $\lambda=\tau L^5$ sufficiently small we have $\|v_*\|_2\le C\lambda$ and $\int_{\mathcal B}e^{4|g|}d\gamma\le C$ from the previous chart. We prove
$$
                \mathbb E_{\rm reg}
             \|\mathbf1_{\mathcal B} l\|_{L^8(\gamma)}^2
                        \le C\tau^2 L^6.                           \tag{8}
$$
We do not require the same estimate for the linear form. In full,
$$
 l(z)=-\big(\langle z,Az\rangle-\operatorname{Tr}H\big)
       -\langle z+r,N_2\rangle
       -\tfrac12\big(\|R\|_2^2-\|R_*\|_2^2\big)
       +J(x)-J(x_*).
$$

**Linearized remainder and centered quadratic.** Taylor's theorem and bounded incidence give
$$
 \|R_*\|_2\le C\tau\|x_*\|_4^2\le C\lambda,\qquad
 \|A\|_{\rm HS}^2\le C\tau^2 L\|x_*\|_2^2\le C\tau^2 L^8 .
$$
Indeed the derivative rows before composition are bounded on each face by $C\tau$ times the sum of its four scaled log lengths. The primitive rows cost $C\sqrt L$. Thus by (3)
$$
 \mathbb E_{\rm reg}\|R_*\|_2^2\le C\tau^2 L^7,\qquad
 \mathbb E_{\rm reg}\|A\|_{\rm HS}^2\le C\tau^2 L^6.               \tag{9}
$$
The quadratic $\langle z,Az\rangle-\operatorname{Tr}H$ has eighth norm at most $C\|A\|_{\rm HS}$ by diagonalizing the symmetric part and using the centered Gaussian square moments. For example in the eighth power each surviving index occurs at least twice, so the expectation is bounded by a constant times the fourth power of the squared eigenvalue sum.

**Nonlinear term paired with $z+r$.** Write $y=Y_0 z$. For every fixed $q\ge4$, the $L^q(\gamma)$ norm of $\|y\|_4$ is at most $C_q L^{3/2}$ by the row bound and Minkowski. The scaled face Hessian is bounded by $C\tau$, with third derivatives bounded by $C\tau^2$. Hence on the chart ball
$$
 \|N_2\|_2\le C\tau\|y\|_4^2,\qquad
 \|\operatorname{Im} N_2-\tau \mathcal C(y)\|_2
      \le C\tau^2(\|x_*\|_\infty+\|y\|_\infty)\|y\|_4^2 .
$$
For the second estimate integrate the second derivative along the segment from $x_*$ to $x_*+y$ and subtract its value at the all-zero link array, using the definition of $\mathcal C$ in §3. The real part does not pair with $z+r$. On the ball $\|y\|_\infty\le CL^{5/2}$ and $\|z+r\|_2\le CL^2$, so the second error paired with $z+r$ has eighth norm at most $C\tau^2 L^{15/2}\le C\tau L^3$.

The eighth norm of $\langle z,\mathcal C(Y_0 z)\rangle$ is at most $CL^3$. For each test color condition on the other two colors. The test vector is an independent standard Gaussian on the scalar curl space, and its coefficient has norm at most $C\|Y_0z\|_4^2$ using just those other two colors. Integrate the conditional Gaussian moment and sum over the three choices. Equation (7) bounds the eighth norm of $\langle r,\mathcal C(Y_0 z)\rangle$ by $CL^{5/2}$. This proves the required $C\tau L^3$ bound for the whole pairing with $N_2$.

**Square and Haar terms.** The $L^{16}(\gamma)$ norm of $\mathbf1_{\mathcal B}\|R-R_*\|_2$ is at most $C(\|A\|_{\rm HS}+\tau L^3)$ by the Gaussian linear map bound and the first estimate on $N_2$. This is bounded uniformly since $\tau L^5\le1$. Together with the uniform bound on $\|R_*\|_2$ this bounds the eighth norm of the difference of squared norms by $C(\|A\|_{\rm HS}+\tau L^3)$. Finally $|J(x)|+|J(x_*)|\le C\tau^2(\|x_*\|_2^2+\|y\|_2^2)$ on the ball, with eighth norm at most $C\tau^2 L^7\le C\tau L^3$ by regularity and $\|y\|_2\le CL\|y\|_4$. Expanding $l$, the linear forms from the first pairing were subtracted exactly. The estimates just proved and (9) give (8).

## 5. Gaussian comparison and the visible mean

Let $\gamma_v$ denote the Gaussian on $\mathcal D$ of mean $v$ and identity covariance. For the retained conditional input law $\nu_W=p_W\gamma$ we have
$$
          \mathbb E_{\rm reg} D(\nu_W\Vert\gamma_{v_*})
                                \le C L^6/b.                      \tag{10}
$$
Indeed the density against $\gamma_{v_*}$ is proportional to $\mathbf1_{\mathcal B}e^l$. Its normalization is $e^{-\|v_*\|^2/2}\int_{\mathcal B}e^g d\gamma$, bounded below by a constant by Cauchy–Schwarz and the exponential estimate. Bound the divergence by chi-squared, using the variance of the unnormalized density about one. On the ball, $|e^l-1|\le |l|(1+e^l)$ gives an upper bound for the squared error integral of
$$
 C\int_{\mathcal B}|l|^2
       (e^{\langle v_*,z\rangle}+e^{2g-\langle v_*,z\rangle})\,d\gamma
       \le C \|\mathbf1_{\mathcal B} l\|_{L^8(\gamma)}^2 .
$$
Use Hölder with exponents $4,4,2$ for $|l|^2$, the linear exponential and $e^{2g}$, respectively. Off the ball the shifted Gaussian tail is $e^{-cL^4}$ by boundedness of $v_*$ and sufficiently large $K$. This is negligible under $b\le L^{20}$. Now use (8).

It remains to account for $v_*$ on the measured links. We claim there is a boundary-dependent $w\in\mathcal D$ with
$$
  (Y_0w)|_S=(Y_0v_*)|_S,\qquad
        \mathbb E_{\rm reg}\|w\|_2^2\le C(a+1)^4 L^6/b.             \tag{11}
$$
Write $v_* = v_1+v_2$ where $v_1=-\Pi R_*$ and $v_2=-A^*r$.

For any central imaginary unit face $e$ as in (6), differentiating the imaginary expansion gives
$$
  |\langle e,v_2\rangle|
  \le \tau\,|\langle r,D\mathcal C(x_*)[Y_\perp\Pi e]\rangle|
       +C\tau^2\|r\|_2\|x_*\|_\infty^2\,\|Y_0\Pi e\|_2
  \le C(\tau L^3+\tau^2 L^{13/2})\le C\tau L^3 .                 \tag{12}
$$
Only in the leading term did we change primitives, by (4) at $x_*$. The second term uses the derivative remainder of the scaled exponential product, bounded locally by $C\tau^2\|x_*\|_\infty^2$, and the original forest operator bound. The leading term uses (6) and regularity.

For $v_1$ use the fourth moments in (3) to get $\mathbb E_{\rm reg}|R_{*,f}|^2\le C\tau^2 L^3$ at every face. Thus (6) and Minkowski give
$$
                  \mathbb E_{\rm reg}|\langle e,v_1\rangle|^2
                             \le C\tau^2 L^3\log^2 L.             \tag{13}
$$

For any $v\in\mathcal D$, on a cube of radius $2a+4$ about the patch let $m_v$ be the maximum absolute face value. This cube lies in the central region of (6) for large $L$. There is a replacement $\widehat v$ agreeing in forest primitive on $S$ with
$$
                \|\widehat v\|_2^2\le C(a+1)^4 m_v^2 .
$$
Use the [localized construction of (13) in the patch proof](WILSON_PATCH_INFORMATION.md#6-a-reference-distribution-independent-of-the-boundary). It only needs an additive primitive and a local sup bound. Specifically regauge $Y_0v$ by coordinate tree paths in this cube so its size is at most $C(a+1)m_v$ by path sorting. Cut it off on the tail vertices with slopes $C/(a+1)$, equal to one on the patch and its one-tick margin, zero before the edge of the larger cube. Its curl is in $\mathcal D$, of size at most $C m_v$ on $O((a+1)^4)$ faces by the product rule. The patch curls agree, so the two forest primitives agree there by the included spanning tree. Harmonicity of $v$ is unnecessary.

Always replace $v_2$ this way, using (12). If $(a+1)^4\le L$, also replace $v_1$, since summing (13) over the larger cube gives $\mathbb E_{\rm reg}m_{v_1}^2\le C\tau^2 L^4\log^2 L\le C\tau^2 L^6$. If $(a+1)^4>L$, retain $v_1$ itself and use (9), which gives $\mathbb E_{\rm reg}\|v_1\|_2^2\le C\tau^2 L^7\le C\tau^2(a+1)^4 L^6$. Adding the chosen two vectors proves (11).

## 6. Output law and consequences

Use [the original harmonic translation (13)](WILSON_PATCH_INFORMATION.md#6-a-reference-distribution-independent-of-the-boundary) to obtain $u\in\mathcal D$ with $(Y_0u)|_S=x_*|_S$ and $\mathbb E_{\rm reg}\|u\|^2\le C(a+1)^4/L^4$. In the output map using $x_*+Y_0 z$, the input $\gamma_{v_*-u-w}$ gives exactly the boundary-independent output of $Y_0 z$ with $z\sim\gamma$, including the same independent Haar vertex frames. This identity concerns the additive logs before exponentiation, so it requires no commutation of the exponentials.

By the Gaussian change of mean,
$$
 D(\nu_W\Vert\gamma_{v_*-u-w})
   = D(\nu_W\Vert\gamma_{v_*})+
       \langle u+w,\mathbb E_{\nu_W} z-v_*\rangle+\tfrac12\|u+w\|^2
   \le 2D(\nu_W\Vert\gamma_{v_*})+\|u+w\|^2 .
$$
The bound follows by testing the relative entropy against linear Gaussian exponentials. Data processing, (10), (11) and the estimate on $u$ give (1) for the averaged cost of retained outputs. For the full law mix the common reference with weight $e^{-L}$ of product Haar as in the original patch proof. On every exterior the actual raw patch density against Haar is at most $\exp(Cb(a+1)^3)$. A discarded component of conditional mass $q$ therefore costs at most $q(Cb(a+1)^3+L)+q\log(1/q)$ in weighted divergence. Use $q=1$ on irregular boundaries, Jensen and the chart tails to see that the average extra cost is exponentially small. The exterior influences the conditional distribution only through the boundary links. The chain rule for divergence to the common reference proves (1).

For separated boxes, with the opposite cut and each other measured patch outside the interior of each box, the same chain rule as in [the patch consequences](WILSON_PATCH_INFORMATION.md#7-consequences-for-the-missing-estimate) now yields
$$
              I((S_j)_j;Y)\le C b^{-2/5}\sum_j(a_j+1)^4
$$
when the common side is the chosen multiple of $b^{1/10}$. In particular any $o(b^{2/5})$ bounded patches in this geometry have vanishing joint information with the opposite cut. This upper bound can replace $B$ in the fitted prefix estimate there. It still permits a collective signal on a dense cut. No estimate of the remaining conditional information or of the continuum mass gap follows from it alone.
