# Gauge coordinates for two Wilson posterior samples

30 December 2026 (New York) · Proposed proof for review · [Previous endpoint](WILSON_PAIRED_PROBE_DECAY.md) · [Transport estimate](WILSON_TIME_TRANSPORTED_CURVATURE.md) · [Stopped comparison](WILSON_PROBE_PATHS.md) · [Finite checks](scripts/check_wilson_gauge_probe_decay.py) · [Record](data/wilson_gauge_probe_decay.json) · [Lean deductions](UnifiedTheory/Audit/WilsonGaugeProbeDecay.lean)

**Scope of the application.** Both the original power saving and the fixed margin later proposed for the same cost are [incompatible with nontriviality](WILSON_GAUGE_PROBE_COST.md) under the rough trace, common-coefficient and reconstruction hypotheses. This qualification concerns the intermediate observations. The [two-slab test](WILSON_PAIRED_SLAB_INFORMATION.md) uses its own terminal argument.

## 1. A terminal estimate below square-root order

Take the ordinary periodic four-dimensional $SU(2)$ Wilson cube of side $r$, probability Haar on positive links, weight $\exp(b\sum_f\operatorname{Re}U_f)$ with one orientation per plaquette, and $b\asymp\log r$ with fixed comparison constants. Identify $SU(2)$ with unit quaternions. At each of $j$ trials choose a real link coordinate uniformly and independently among $d=16r^4$, then report an independent sign of conditional mean half that coordinate given the field $Y$ and indices. Write $\mathcal D$ for the indices and answers, $t=j/d$. For fixed link lists $A,C$ use the periodic maximum distance between starting sites. The estimate proposed here, for sufficiently large $r$, is
$$
 \begin{gathered}
   b^{999/2000}\le t\le b,\qquad {\rm dist}(A,C)\ge b^{11},
   \\[2pt]
   \mathbb E\,{\rm TV}\big(\mathcal L(Y_A,Y_C\mid\mathcal D),
      \mathcal L(Y_A\mid\mathcal D)\otimes\mathcal L(Y_C\mid\mathcal D)\big)
             \le r^{-600}.                                            \tag{1}
 \end{gathered}
$$
The exponent gain over [the direct midpoint estimate](WILSON_PAIRED_PROBE_DECAY.md#1-a-bound-at-square-root-order-up-to-a-logarithm) is small. The added cost in separation is polynomial in $\log r$. Constants below may depend on the comparison constants. All powers are asymptotic, with no assertion about numerically accessible lattice sizes.

Two difficulties near $t=\sqrt b$ are the typical size $t^{-1/2}$ of a link error and the typical size $b^{-1/2}$ of a face error. In the midpoint Hessian these can cost $b/t$ and $\sqrt b$ respectively. A data-dependent change of variables along gauge orbits smooths the first error. For the second we keep the sign of the curvature and average it along short transverse lines. The same change of variables adds coercivity in the directions needed to pay for moving along these lines.

Use the following scales throughout, rounding lengths up.
$$
 \begin{gathered}
 h=b^{1/2000},\quad \alpha=h^{12},\quad \sigma=\alpha^{-3},
 \quad q=(\log b)t^{-1/2},\quad \delta=(\log b)b^{-1/2},\\
 \eta=h^{-354.5}\log b,\quad a=h^{-502},\quad L=\lceil h^4\rceil,
 \quad \tau=h^{-1001.5},\qquad B_0=\lceil h^{50}\rceil .
 \end{gathered}                                                       \tag{2}
$$
In particular $\eta=o(\sigma)$, $a=o(\eta)$, $a^2=o(\delta)$ and $ba^2=o(t)$. We use $c,C$ for positive constants whose values can change.

## 2. A global change of variables and its volume factor

For each link let $z_e$ have entries twice the empirical sign means, zero at missing coordinates. Put $Z_e=z_e/|z_e|$ with an arbitrary unit fallback at zero. For fixed data choose a smooth even convex function $\psi$ with $\psi(s)=s^2/2$ on $[-1,1]$, $\psi''=0$ outside $[-2,2]$ and $0\le\psi''\le 1$. Integrate a smooth cutoff twice. Put
$$
 E(X)=\sum_e\sigma^2\psi(|X_e-Z_e|/\sigma),\quad
 (D_X\omega)_{xy}=\omega_xX_{xy}-X_{xy}\omega_y,\quad
 \langle p(X),\omega\rangle=E'(X)D_X\omega .
$$
Site vectors are imaginary quaternions with Euclidean inner products. Use product Euclidean norms and the induced round metrics on the spheres. The ambient link potentials are convex with first derivative bounded by $C\sigma$ and derivatives of orders $k\ge2$ bounded by $C_k\sigma^{2-k}$. Define
$$
  g_x=\exp(\alpha p_x(X)),\qquad Y_{xy}=T(X)_{xy}=g_x X_{xy}g_y^{-1}.
$$
The Wilson weight is exactly unchanged. The $Y$ variables throughout (1) are the original links, recovered locally by this formula.

Write $P=dp(X)$ and let $B$ be the block diagonal differential of the exponential at $\alpha p$ translated back by left multiplication by $g^{-1}$. Factoring the output rotations off $dT$ leaves $I+D_X\alpha BP$ on the link tangent spaces. Thus its Haar volume factor is the absolute determinant of the site matrix
$$
                       M=I+\alpha B P D_X .                         \tag{3}
$$
This rectangular determinant identity does not require a free gauge action. All three operators $P,D_X,B$ have bounded norm by bounded incidence and $\|B-I\|\le C\alpha\sigma$. For a fixed $\omega$, take the second derivative of $E$ along the action of $\exp(s\omega)$. It equals $\langle\omega,P D_X\omega\rangle$. The ambient Hessian contribution is nonnegative and the acceleration on each link has norm at most $C(|\omega_x|^2+|\omega_y|^2)$. Consequently
$$
 {\rm sym}\,M\succeq(1-C\alpha\sigma-C\alpha^2\sigma)I
                  \succeq I/2,\qquad \|M\|\le C_0\alpha .
$$
This holds with $\alpha$ in the map replaced by any $s\alpha$, $0\le s\le1$, keeping $\sigma$ fixed. All determinants stay positive. The maps are local diffeomorphisms on a compact manifold. For any fixed target their finite preimage count is locally constant in $s$ by the inverse function theorem and compactness, including at the endpoints. At $s=0$ it is one. This proves global smooth invertibility.

We use two quantitative consequences. First put $Q=I-M^\top M/(C_0\alpha)^2$. It has fixed finite range and $0\preceq Q\preceq(1-c/\alpha^2)I$. The series for $M^{-1}=\sum_{m\ge0}Q^m M^\top/(C_0\alpha)^2$ gives a block bound $C\exp(-c\,{\rm dist}/\alpha^2)$, by starting the sum at a constant times the distance minus a constant and using $\|M^{-1}\|\le2$ on the remainder $Q^m M^{-1}$. The inverse link derivative after undoing the rotations is $I-D_X M^{-1}\alpha BP$. Its block row sums are at most $C\alpha^{11}$, by summing the exponential with at most $C(1+n)^4$ links at distance $n$. Terms beyond distance $h^{30}$ have row sum smaller than every inverse power of $b$. Since $T(Z)=Z$, interpolate the output from $Z$ to $Y$ by simultaneous shortest arcs. If $|Y-Z|\le Cq$ linkwise on a ball, the speeds there are at most $C'q$ and all others at most $\pi$. On shrinking the ball by $2h^{30}$ we obtain
$$
                  |X_e-Z_e|\le C\alpha^{11}q+O(b^{-10})=o(\eta).
                                                                    \tag{4}
$$

Second, apart from the constant $3r^4\log(C_0\alpha)$, use the finite log Jacobian
$$
       J_N(X)=-\tfrac12\sum_{m=1}^N {\rm Tr}(Q^m)/m,\qquad
                     N=\lceil b^2\rceil .                           \tag{5}
$$
The discarded tail is bounded uniformly by $Cr^4\alpha^2 e^{-cN/\alpha^2}<r^{-1200}$. In particular replacing the two exact posterior densities by the normalized truncated ones changes their joint density by a factor between $\exp(-4r^{-1200})$ and $\exp(4r^{-1200})$ for each data set. Keep the original data marginal. This comparison also applies to arbitrarily rare events.

In link sphere charts with first two derivatives bounded by absolute constants the sum of absolute Hessian block row bounds for (5), even summing separately over anchors and powers, is at most $C\alpha^{26}$. Indeed the first and second derivatives of $Q$ along unit link directions have operator norms at most $C\sigma^{-1},C\sigma^{-2}$ by the local formula for $M$ and $\alpha\sigma\le1$. Anchor each trace at one site, taking the trace of its diagonal block. Its summand including $1/m$ has second derivatives bounded by $C m\sigma^{-2}e^{-cm/\alpha^2}$ from placing the derivatives in the product. It depends only on links within $Cm$ of the anchor. For one row there are at most $C m^4$ possible anchors and at most $C m^4$ columns per anchor. Sum $C\sigma^{-2}\sum_{m\ge1}m^9 e^{-cm/\alpha^2}\le C\sigma^{-2}\alpha^{20}$. The constant is independent of $N$ and the volume.

## 3. The event to condition on

Draw two independent posterior copies $Y^+,Y^-$ given $\mathcal D$ and use $X^\pm=T^{-1}(Y^\pm)$. First use the exact law. As in [the midpoint calculation](WILSON_PAIRED_PROBE_DECAY.md#2-midpoints-and-the-exceptional-set) take
$$
 u_e=(X_e^++X_e^-)/|X_e^++X_e^-|,\qquad
 X_e^\pm=(\sqrt{1-|x_e|^2}\ \pm x_e)u_e,\qquad x_e\in{\rm Im}\,\mathbb H.
$$
Here $x_e$ is in the left Lie algebra coordinates, with pair Haar density proportional to $\sqrt{1-|x_e|^2}\,d^3x_e\,d\sigma(u_e)$. The exceptional antipodal pairs are null. For a field $U$ write $P_{\mu\nu}(s;U)$ for the plaquette based at $s$ with directions $\mu,\nu,-\mu,-\nu$, and $F_{\mu\nu}=\operatorname{Im}P_{\mu\nu}$. For each $\mu<\nu$ choose one fixed transverse direction $\rho$. Define
$$
 \mathcal A_{\mu\nu}(s;U)=
       L^{-1}\sum_{k=0}^{L-1}{\rm Ad}_{D_k(s;U)}F_{\mu\nu}(s+k\rho;U),
     \qquad D_k(s;U)=\prod_{i=0}^{k-1} U_{\rho}(s+i\rho).
$$
We use site shifts by the indicated unit vectors. Mark a link bad if one of the following holds at the link or at its starting site $s$.

* Some count is outside $[t/2,2t]$, or $|u_e-z_e|>\eta$.
* $|x_e|>a$.
* For any of the six faces based at $s$, $|1-P_{\mu\nu}(s;u)|>2\delta$ or $|\mathcal A_{\mu\nu}(s;u)|>\tau$.

All links starting at $s$ use the same third test. Once the midpoints and data are fixed, these marks constrain $x$ only by separate radial conditions. For any $m$ prescribed links at mutual distances greater than $4B_0$ we claim
$$
             \Pr(\text{all bad})\le \exp(-c m\log^2 b).              \tag{6}
$$
The proof uses stronger events solely to estimate this probability. Conditioning on those stronger events in the integration argument could destroy the sign symmetry.

### Signed curvature in a single original field

For $m$ prescribed disjoint lines of the same type in the separated boxes, the event that **each** $|\mathcal A_{\mu\nu}(s;Y)|>2\delta/\sqrt L$ costs at most $\exp(-c m\log^2 b)$ in the original Wilson law. Here and below the boxes leave room for the adjacent links and faces. To prove this, first consider the analogous event with threshold $\delta/\sqrt L$ for auxiliary transports. Use $\mu$ as time. Omit a time crossing with the fewest specified lines, retaining at least half, say $m'$ lines over $r-1$ successive crossings. In temporal gauge the curvatures are the imaginary parts of the later $\nu$ link times the inverse earlier link. Use the normalized Gaussian midpoints of the untested $\rho$ links for the transports, as in [the transport inequality (1)](WILSON_TIME_TRANSPORTED_CURVATURE.md#1-result). Each line starts at its own spatial root. For any choice of a signed unit coordinate vector at each root occurrence, the sum of the corresponding projections of the $m'$ auxiliary averages has moment generating function at most
$$
              [100e^6(1+b)^3]^{m'}\exp(\lambda^2 m'/(2bL)).
$$
Indeed transport each chosen vector back to the relevant tested slot with coefficient $\lambda/L$. No tested slot is repeated within a crossing. The covariance requirement of that inequality holds off the union of at most $m'$ roots even when several lines use different root vectors on one step. If all auxiliary averages are large there is one of $6^{m'}$ choices with sum at least $m'\delta/\sqrt{3L}$. Optimization gives the stated exponential cost, since $b\delta^2=\log^2 b$.

For clarity, to pass to original transports, first choose the omitted crossing deterministically from the prescribed positions. On each remaining line, when the $L$ tested face chords, the neighboring temporal $\rho$ face chords and the auxiliary Gaussian displacements are at most $\delta$, normalization gives link error $C\delta$ from the earlier $\rho$ link. The average changes by at most $CL\delta^2=o(\delta/\sqrt L)$. If all original averages are large, at least half the retained lines have a chord or noise failure, or at least half have large auxiliary averages. In the latter case use the previous test on that subset, with the same omitted crossing. In the former use the [simultaneous face moment](WILSON_FACE_LAPLACE_ORDER.md#1-bound) at $u_f=1/4$ for a specified set of chord failures, or independent Gaussian tails for the noises. Use a majority type and sum over subsets and at most $CL$ witnesses per failed line. These choices cost $\exp(O(m\log b))$. The norm of the original transported vector is gauge invariant, so fixing temporal gauge imposes no requirement on its original frame.

### Smoothing the paired error

We next specify sufficient tests in a ball of radius $B_0$ about one link. Require regular counts and, for each copy, $|Y_e-z_e|\le q$ and all plaquette chords at most $\delta$ there. Only links and faces contained in the box are required. Require also the original curvature averages at its center to satisfy the preceding bound $2\delta/\sqrt L$ in both copies. One further family of tests on weighted sign errors is described below.

On a smaller concentric box, say radius $B_0/2$, (4) holds in each copy. Every $X$ plaquette chord is its original $Y$ chord by gauge invariance. Near each start needed for the center link and the lines and faces in the center tests, use a box of radius $2\lceil h^{20}\rceil$. Gauge it to a common frame using paths in $Y^+$ from that start in coordinate order, with the identity at the root. Apply the same frame to the other field, both $X$ fields and the data vectors $z,Z$. Each $Y^+$ link in this frame differs from 1 by at most $Ch^{40}\delta$. Indeed the two paths to adjacent vertices, completed by the intervening edge, differ by at most $Ch^{40}$ adjacent swaps and cancellations. Each swap costs at most $\delta$ by the plaquette bound and bi-invariance. Since $|Y^+-Y^-|\le 2q$ and (4) holds, all $X^\pm,Y^\pm,Z$ links are within $C\eta$ of 1 there. Equivariance of the map $T$ under simultaneous changes of frame of $X,Z$ follows from the invariant ambient norm and adjoint transformation of $p$. No change of sign experiment is being made.

Use the flat lattice gradient $(d_0\omega)_\mu(s)=\omega(s)-\omega(s+\mu)$, the ordinary oriented curl $d_1$ and the scalar positive nearest-neighbor Laplacian $\Delta_0$. Write $v=\operatorname{Im}(X^+-X^-)/2$ and $w=\operatorname{Im}(Y^+-Y^-)/2$ in this frame. Locally,
$$
 (I+\alpha d_0d_0^*)v=w+O(\alpha^2\eta^2),\qquad
                    d_1v=O(\delta+\eta^2).
$$
Indeed in the quadratic region $p=D_X^*(X-Z)$. At the constant identity field the linear term is $d_0^*\operatorname{Im}(X-Z)$ and the error is $O(\eta^2)$. Expand the two exponentials in $T$ to first order and subtract the copies. For the second relation expand the four plaquette factors about 1, using $|\operatorname{Im}P|\le\delta$. The errors are pointwise since the stencils are fixed. Commuting translations gives $d_0d_0^*+d_1^*d_1=\Delta_0$ on links. Therefore
$$
        (I+\alpha\Delta_0)v=w+O(\alpha^2\eta^2+\alpha\delta).
                                                                    \tag{7}
$$

For the infinite flat lattice let $G$ be the scalar kernel of $(I+\alpha\Delta_0)^{-1}$. Expanding in the nearest-neighbor random walk with geometric continuation probability $8\alpha/(1+8\alpha)$ gives $G\ge0$, $\sum G=1$ and tail mass at distance $H=\lceil h^{20}\rceil$ at most $Ce^{-cH/\alpha}$. Also
$$
 \sum G^2\le G(0)=
  \int_{[-\pi,\pi]^4}\frac{d^4k}{(2\pi)^4(1+4\alpha\sum_i\sin^2(k_i/2))}
           \le C/\alpha ,
$$
using the multiplier bound by one and integrability of $|k|^{-2}$ in four dimensions. Extend $v$ by zero outside the box. In convolving (7) at the root, unknown terms outside radius $H$ cost at most $C(1+\alpha)e^{-cH/\alpha}$ since all field components are bounded.

The last tests are as follows. For each such root, direction and copy, form the weighted sum of $Y^\pm-z$ on the parallel links within distance $H$, with coefficients $G$ centered at the root, expressed in the path frame formed from **that copy**. Require norm at most $q/\sqrt\alpha$. Given that original field and indices with local counts in range, the sum has tail at most $C\exp(-c\log^2 b)$ by the bounded independent signs and the square sum above. The path matrices are fixed orthogonal matrices under this conditioning. The joint bound multiplies on disjoint boxes in one copy. To use the two sums in the common plus frame, the minus frame matrices differ from it by at most $CHq$ because the original links differ by at most $2q$. This change acts on the error $Y^--z$, of norm at most $q$. The common $z$ terms then cancel. We obtain, at each required link,
$$
 \tfrac12|X^+-X^-|
 \le C(q/\sqrt\alpha+Hq^2+\alpha^2\eta^2+\alpha\delta)
                  +O(b^{-10})=o(a).
$$
Here the real part difference in the local frame costs $O(\eta^2)$ by the unit lengths. The largest allowed $q/\sqrt\alpha$ is $h^{-505.5}\log b$.

### Returning to the marks

The center passes the first two tests by (4) and this last estimate. In the original coordinates $u$ differs from $(X^++X^-)/2$ by $O(a^2)$ on the required links. By multilinearity the average of the two ordered face products is $P(u)+O(a^2)$, including the conjugated factors. Thus $|1-P(u)|\le\delta+Ca^2\le2\delta$. For the signed test, replace each midpoint curvature by this average and then each transport by the corresponding $X$ transport. The error is at most $C(a^2+La\delta)$. The norms of the two transported averages for $X$ equal those for $Y$ at the same root. Hence
$$
             |\mathcal A(s;u)|\le
              2\delta/\sqrt L+C(a^2+La\delta)=o(\tau).
$$

Finally in disjoint prescribed boxes choose one failed sufficient test per bad center. There are only polynomially many choices in $b$ per box. Keep a fixed positive fraction of one type, separating copies, count tails and line directions. Specified count lows or highs have the joint binomial tail on their total count. Sign errors with regular counts have the joint conditional bound above, also for a single raw coordinate using the unweighted sign estimate. Face failures use the simultaneous moment and line failures use the signed estimate. Each pair $(Y^\pm,\mathcal D)$ separately has the original joint law. We never need independence between the two copies after averaging over the data. Summing the choices gives (6). By (5) the same bound with a smaller $c$ holds in the truncated law.

## 4. Lower bound on the interior Hessian

Use the truncated pair law. Enlarge each target list by all links needed to evaluate $T$ there, including the targets themselves. Let $W$ be these enlarged lists and every link within $R_0=\lceil b^3\rceil$ of a bad link. Keep $W$ and integrate $I=W^c$. Treat each anchored summand of (5), each face, each individual output link likelihood and each radial density as a separate paired factor. Their diameters are at most $C N<R_0/4$ for large $b$. Write $V\subset W$ for the links in factors touching $I$. Every link in such factors is good, and the line and face tests hold throughout the extra $O(L)$ neighborhood of $I$.

Fix $\mathcal D,u$ and the marks. Write $\Phi(x_I;z_V)$ for the negative log of the factors touching $I$, with boundary values $x_V=z_V$ (unrelated to the raw sign estimates). Both the interior and boundary arguments range in products of radius-$a$ balls. The conditional interior integration domain is exactly that product. Uniformly on this domain we claim
$$
 \nabla_I^2\Phi\succeq ct I_{\rm op},\qquad
      \max_{i\in I\cup V}\sum_{j\in I\cup V}
          \|(\nabla^2\Phi)_{ij}\|\le C(b+t\alpha^2+\alpha^{26})
                                    \le b^2 .                       \tag{8}
$$
Here $I_{\rm op}$ denotes the identity. For the lower bound extend an interior vector $v$ by zero to all links. We first work at zero in **all** the factors' variables.

### Likelihood and divergence

Define orthogonal shifts on site vectors by $S_\mu f(s)={\rm Ad}_{u_\mu(s)} f(s+\mu)$, and put
$$
 D_\mu=S_\mu-I_{\rm op},\quad (d_u\omega)_\mu=-D_\mu\omega,\quad
 B_{\mu\nu}(v)=D_\mu v_\nu-D_\nu v_\mu,\quad
 \|\nabla_u v\|^2=\sum_{\mu,\nu}\|D_\mu v_\nu\|^2.
$$
Thus $D_u\omega$ in the notation of §2 is $(d_u\omega)_e u_e$. Use $\|B(v)\|^2=\sum_{\mu<\nu}\|B_{\mu\nu}(v)\|^2$.

On the active likelihood stencils, $|u-Z|\le2\eta$ since $|u-z|\le\eta$ and $u$ is unit. The quadratic formula for $p$ gives, in these coordinates, $P[v u]=d_u^*v+O(\eta)$ in the sense of an operator error of norm $C\eta$ acting on $v$. Indeed the derivative falling on $D_X^*$ multiplies $u-Z$. Also $|p|\le C\eta$ there. Removing the output rotations, the derivative of the plus field at zero is therefore
$$
                    (I_{\rm op}+\alpha d_ud_u^*)v
                      +O_{\ell^2}(\alpha^2\eta\|v\|).
$$
Its leading term has squared norm $\|v\|^2+2\alpha\|d_u^*v\|^2+\alpha^2\|d_ud_u^*v\|^2$. Every affected output is included, since $v$ vanishes off $I$.

The negative log likelihood of one output is $F(y)=-\sum\log(1+\epsilon y_k/2)$ over its visits with signs $\epsilon$. Its ambient Hessian is at least $t/18$ on good links, and the score components are $n_k(y_k-z_k)/(4-y_k^2)$. At $T(u)$ the score is $O(t\alpha\eta)$ on each affected output. The second derivative of $T$ in the midpoint chart costs $C\alpha^2$ per stencil, since the ambient potential there is quadratic. Thus the pair likelihood Hessian at zero is bounded below by
$$
              c t(\|v\|^2+\alpha\|d_u^*v\|^2).                     \tag{9}
$$
Indeed $\alpha^2\eta,\alpha^3\eta=o(1)$, and one can use $|A+B|^2\ge|A|^2/2-|B|^2$. Throughout the radius-$Ca$ stencils for any fixed $C$ the potential stays quadratic. Derivatives of orders one through four of the output cost $C_k\alpha^k$, so the even paired likelihood has Hessian variation at most $Ct\alpha^4 a^2=o(t)$ in block row sums. The negative log radial term $-\tfrac12\log(1-|x|^2)$ is convex.

### Wilson part with signed curvature

At a face write $P=P_{\mu\nu}(s;u)$ and $F=\operatorname{Im}P$. Its paired second variation is
$$
             2b|P'|^2+2b\langle P-1,P''\rangle .                    \tag{10}
$$
To second order the positive variation on a link is $\exp(\xi v_e)u_e$ in a scalar parameter $\xi$. Move each exponential to the left through the preceding factors. The four generators of the face, in order, are
$$
   A_1=v_\mu(s),\quad A_2=S_\mu v_\nu(s),\quad
   A_3=-{\rm Ad}_{P}S_\nu v_\mu(s),\quad
   A_4=-{\rm Ad}_{P}v_\nu(s).
$$
Put $A_\Sigma=\sum_i A_i$. Quaternion multiplication gives
$$
 P'\bar P=A_\Sigma,\qquad
 P''\bar P=-|A_\Sigma|^2+2\sum_{i<j} A_i\times A_j,\quad
                  (P-1)\bar P=1-\bar P .
$$
The sum $A_\Sigma$ equals $B_{\mu\nu}(v)(s)$ up to $C\delta$ times the sum of the local vector lengths. The scalar part of $1-\bar P$ is $O(\delta^2)$. In the cross products replace the four vectors by $v_\mu,v_\nu,-v_\mu,-v_\nu$ at $s$. Their cross sum is $2v_\mu\times v_\nu$. The replacement errors in the vectors cost at most a constant times the local first differences plus $\delta$ times local vector lengths. By Cauchy–Schwarz, (10) summed over faces is at least
$$
 b\|B(v)\|^2+8b\sum_{\mu<\nu,s}
      F_{\mu\nu}(s;u)\cdot(v_\mu(s)\times v_\nu(s))
 -Cb\big(\delta^2\|v\|^2+\delta\|\nabla_u v\|\|v\|\big).
$$
All sums can include the full torus since every face off the support has zero variation.

For one orientation denote the cross product by $W(s)$. Replace $F$ in its pairing with $W$ by $\mathcal A(s;u)$. The new sum has absolute value at most $\tau\|v\|^2$. To see the cost, shift the summation index on the term with offset $k$. At the resulting site the cross product now uses the two fields transported from $k$ sites back. The $\ell^2$ distance of each from its original field is bounded by $k\|D_\rho v_\mu\|$ or $k\|D_\rho v_\nu\|$ by telescoping powers of the unitary $S_\rho^{-1}$. The adjoint action preserves the cross product. The $\ell^1$ cost for $W$ is at most $Ck\|\nabla_u v\|\|v\|$ by the difference of two products. All curvatures involved where either product is nonzero are bounded by $2\delta$ by the retained neighborhood. Thus the total lower bound from the Wilson terms at zero is
$$
    b\|B(v)\|^2-Cb\big((\tau+\delta^2)\|v\|^2+
                       L\delta\|\nabla_u v\|\|v\|\big).             \tag{11}
$$

For absorption, expanding squares gives the exact identity
$$
 \|B(v)\|^2+\|d_u^*v\|^2-\|\nabla_u v\|^2
   =\sum_{\mu,\nu}\langle v_\mu,[D_\mu,D_\nu^*]v_\nu\rangle .
$$
Commuting the two transports compares paths around one plaquette, giving absolute value at most $C\delta\|v\|^2$ for the sum. The diagonal commutators vanish. Hence a fixed fraction of (9) and the positive part of (11) supplies $c M_0\|\nabla_u v\|^2-C M_0\delta\|v\|^2$ where $M_0=\min(b,t\alpha)$. The needed ratios satisfy
$$
  b(\tau+\delta^2)/t=o(1),\qquad M_0\delta/t\le\alpha\delta=o(1),
  \qquad \frac{b L\delta}{\sqrt{tM_0}}
                \le C h^{-1}\log b=o(1).                            \tag{12}
$$
For the last bound the denominator is smallest at $t=h^{999}$, when $M_0=h^{1011}$. Young's inequality now absorbs the mixed term. The Wilson Hessian variation from zero costs $Cba^2=o(t)$ by evenness and bounded fourth derivatives of the face products on a fixed small ball. The paired negative log determinant costs at most $C\alpha^{26}=o(t)$ by §2. Together with the bounded stencil sizes this proves (8).

## 5. Integration and exchange

Write $H(z_V)=\log\int e^{-\Phi(x_I;z_V)}\,dx_I$ over the product balls. It is even under simultaneous negation. We give the extension details needed for [the weighted covariance argument](WILSON_PAIRED_PROBE_DECAY.md#4-interaction-after-integrating-the-interior). For the face, likelihood and radial terms use their even quadratic Taylor polynomials plus the remainder times a smooth even Euclidean cutoff on the whole fixed stencil. Choose the inner radius $\sqrt m\,a$ and outer radius $2\sqrt m\,a$ for $m$ links. This leaves their values unchanged on the required product and globally perturbs their Hessians from the zero values by at most $C(b+t\alpha^4+1)a^2$ in row sums, by the fourth derivative bound and evenness. For the paired determinant summands instead send each individual vector through a smooth odd map equal to identity on radius $a$ and bounded by $2a$, with derivatives bounded by $C,C/a$ at orders one and two. For instance multiply by a smooth radial cutoff vanishing beyond $2a$. Each paired summand has zero gradient at the all-zero point. Inside the product of radius-$2a$ balls its gradient in a block is thus bounded by $2a$ times its absolute Hessian row bound. The chain rule therefore costs only $C\alpha^{26}$ in total Hessian row sums, including when a second derivative falls on a cutoff. This avoids any dependence on the number of variables in a determinant stencil beyond the count in §2.

The extension retains the lower bound $ct$ on $I$, range at most $R_0$ and row bound $b^2$ for large $b$. Freeze $z_V$ after extending. As in the linked proof, impose the interior balls by smooth nonnegative convex single-link penalties tending to infinity outside the balls. They add only diagonal positive blocks. Under exponential weighting by $e^{\lambda\,{\rm dist}(i,E)}$ from a source set $E$, the symmetric part of the conjugated Hessian differs by at most $Cb^2(\lambda R_0)^2$ for $\lambda R_0\le1$, from the factor $\cosh(\lambda(d_i-d_j))-1$ in each off-diagonal block. Use $\lambda=b^{-5}$. This costs $o(t)$ uniformly in the penalties. Integrating the weighted gradient flow bound in time gives the covariance estimate $C t^{-1}e^{-\lambda{\rm dist}(E,F)}$ times the two gradient bounds, as derived in §4 of the linked proof. The smooth extensions have bounded Hessian for each finite penalty, at most linear growth of the boundary scores and quadratic confinement in the interior, so the penalty limit follows by dominated convergence at fixed volume.

In particular, with $R=\lceil b^8\rceil$, for boundary links $i,j$ at distance greater than $R$ the direct mixed derivative vanishes and the remaining covariance of boundary scores satisfies
$$
   \|\partial_i\partial_j H\|
       \le C b^4 t^{-1}\exp[-b^{-5}(R-2R_0)]
       \le e^{-b^3/2}.                                               \tag{13}
$$
Their interior gradients are supported within $R_0$ and bounded by $b^2$ by (8). For empty $I$ take $H$ constant.

Join retained links whenever their distance is at most $R$. If no component connects the enlarged targets, flip the signs of every $x$ in components meeting the first enlarged list. Otherwise do nothing. This involution acts after integrating $I$. It preserves all individual restrictions, the volume element and every factor entirely in $W$, as each such factor is even on its full support in one component. To control $H$, partition $V$ into flipped and remaining blocks with values $p,q'$. By evenness, twice $H(p,q')-H(-p,q')$ equals the rectangle difference at $(\pm p,\pm q')$. Integrating the mixed derivatives along the two segments and using (13) bounds its magnitude by $C r^8 e^{-b^3/2}$. Thus the involution changes the truncated retained marginal by TV at most $r^{-1000}$, uniformly in the conditioning, for large $r$.

On a connection take a shortest path from one enlarged list to the other, with $n$ edges. The enlargement is by bounded distance. Hence $n\ge b^3/2$ eventually. Every internal vertex is within $R_0$ of a bad center and nonconsecutive vertices are more than $R$ apart. Choose witnesses for the odd internal vertices. They are at mutual distances greater than $R-2R_0>4B_0$. The union bound using (6) is at most
$$
     4r^4\sum_{n\ge b^3/2}(C R^4)^n
        \big(C R_0^4 e^{-c\log^2 b}\big)^{\lfloor n/2\rfloor}
                  \le r^{-1000}
$$
eventually. This is an unconditional estimate including the original data distribution.

On success the transformation exchanges the two original $Y_A$ lists and leaves $Y_C^+$ fixed, by the local formula for $T$. In the exact law $(Y_A^-,Y_C^+)$ has the product conditional distribution. Compare the joint laws including the data, passing to the truncated law and back by (5). The two truncation errors, the change of marginal under the involution and the failure probability give (1), since the two compared laws have the same data marginal.

## 6. Consequence for the mass test

Take
$$
   w=\lceil4b^{11}\rceil,\qquad k=8\lfloor r/(8w)\rfloor,\qquad
   n_g=\lceil d b^{999/2000}\rceil,\quad
   n_*=\lceil Kd\sqrt{b\log b}\rceil .
$$
Use the cuts at $\lfloor ir/k\rfloor$, their two parity lists and the distant predictor from [the variance inequality](WILSON_REMOTE_PROBES.md#1-a-variance-inequality). For coordinate $e$, $H_e$ is the orbit of its more distant parity list. Put
$$
 \lambda_j^{\rm far}=
   \left\|\operatorname{Cov}\!\left(
    (\mathbb E[Y_e\mid\mathcal D_j,H_e])_e\mid\mathcal D_j\right)\right\|_{\rm op},
 \qquad
 S[i,n)=\sum_{i\le j<n}\log(1+\lambda_j^{\rm far}/(3d)).
$$
The two lists are separated by at least $w$, and every link is at least $w/2-1$ from its assigned list. Taking gauge orbits only decreases TV. Hence (1) gives terminal mean dependence at most $r^{-600}$ and, for $n_g\le j<n_*$, $\mathbb E\lambda_j^{\rm far}\le4d r^{-600}$ by bounding the conditional covariance by its trace in operator norm. Indeed the expected absolute mean shift of each coordinate is at most twice the mean TV and the shift is bounded by two. Since $n_*\le bd$ eventually, Markov's inequality gives
$$
                 \Pr\{S[n_g,n_*)>r^{-100}\}\le r^{-490}.             \tag{14}
$$
The comparison here is on the **new** cuts throughout. The ratio of the two terminal trial counts tends to zero. The old endpoint remains useful when smaller spacing is required.

For fixed $0<\zeta<6$, $J=\lfloor c_\zeta r^3 b^{3/4}\rfloor$ with sufficiently small fixed $c_\zeta>0$, and $G$ the full design space or [the high probability design event](WILSON_PROBE_PATHS.md#5-a-high-probability-design-event-that-deletes-the-exhibited-patches), the old sufficient estimate would read as follows. The objection below applies under the physical hypotheses.
$$
 \boxed{\displaystyle
   \Pr\{G,\ S[J,n_g)>(2-\zeta/3)\log r\}\le r^{-2}.}                \tag{15}
$$
Indeed [the early estimate](WILSON_RARE_PROBES.md#1-results-for-the-beginning-of-the-sum) and $\lambda_j^{\rm far}\le 2\lambda_j^{\rm inv}$ give $S[0,J)\le(\zeta/6)\log r$ except on a set of probability at most $r^{-3}$, as in [the preceding reduction](WILSON_PAIRED_PROBE_DECAY.md#the-remaining-interval-with-a-fixed-amount-of-slack). The [stopped comparison](WILSON_PROBE_PATHS.md#1-result) would then give coefficient $\Pr(G)^2r^{-2+\zeta/6}/8$ and error $r^{-2}+r^{-3}+12r^{-600}$. At fixed physical size this coefficient dominates every fixed multiple of $k^{-2}$ and the error divided by the coefficient vanishes. This is the scale needed in [heat propagation](WILSON_GUARD_PROPAGATION.md#1-a-variance-test-with-an-absolute-allowance). Replacing the distant predictor by the full gauge orbit still fails by [the typical orbit calculation](WILSON_TYPICAL_ORBIT.md#6-from-observation-times-to-a-full-ordinary-history) on $[(\log b)^{12},b^{999/2000}/2]$.

Even (15) would only supply the indicated bare lattice input. The [physical comparison](WILSON_NOISY_BANDS.md#5-two-routes-back-to-the-physical-test), [common coupling and refinement requirements](WILSON_ONE_CUBE_SEED.md) and [continuum reconstruction hypotheses](WILSON_LOCAL_TO_SELECTED.md) remain separate obligations. This argument neither constructs an interacting continuum Yang–Mills field nor proves its mass gap.

### Why the power saving in (15) is too strong

There is an important constraint on this application. At one fixed physical side (15) would force vanishing covariance of opposite cuts for **every** fixed heat parameter as the mesh shrinks. Under the uniform rough trace, common coupling and reconstruction assumptions this would leave a one-dimensional selected Hilbert space. The [finite comparison](WILSON_PROBE_SCALE.md) gives the argument and retains the terminal estimate (1). In a nontrivial theory the proposed power saving in (15) therefore cannot hold with those quantifiers.

## 7. Checks

The [finite replay](scripts/check_wilson_gauge_probe_decay.py) uses direct product differentiation for 192 noncommuting rational faces and checks the commutator identity on five nonflat small tori. Eight numerical Jacobian tests compare a link differential and a site determinant with log tolerance $10^{-7}$. Sixty rational scale comparisons include the endpoints and the change of formula for $M_0$. The smallest strict power margin in $h$ is $1/2$. The [Lean file](UnifiedTheory/Audit/WilsonGaugeProbeDecay.lean) and [axiom list](scripts/CheckWilsonGaugeProbeDecay.lean) check 17 deductions, including a component of the cross product formula, the transport absorption and the rectangle identity. These checks cover portions of the algebra. The global change of variables, probabilistic estimates, functional inequalities and lattice limits in the proposed proof have not been formally verified.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_gauge_probe_decay.py | diff -u data/wilson_gauge_probe_decay.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_gauge_probe_decay.py --lean
~~~
