# An invertible local derivative matrix for Wilson plaquette prices

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Exact rank check](scripts/wilson_local_jacobian.py) · [Certificate](data/wilson_local_jacobian.json) · [Application to growing measurements](WILSON_GROWING_RANK.md)

On a four-dimensional periodic $SU(2)$ lattice, a fixed rectangular patch of **297 edges** is enough to vary independently all **864 plaquette prices** incident on it, at generic configurations. This includes the faces extending outside the patch. One can bound the probability of an ill-conditioned patch by an explicit positive power. The estimate is local and uses no analyticity of a renormalization trajectory.

Use probability Haar, weight $\exp(-\sum_f X_f)$, $X_f=b(1-W_f)$ with $W_f$ the fundamental half trace, $b\ge1$, $n\ge 16$ and $\log b\le n$. Write $D$ for the vector of left variations of the positive links by $\exp(t\xi/\sqrt b)$, with $\xi$ in the three standard imaginary quaternion directions. For any $k$ real orthonormal rows $w^a$ on all faces put $Y_a=\sum_f w^a_f (X_f-\mathbb E X_f)$ and $M_{ac}=\langle D Y_a,D Y_c\rangle$. With numerical constants, for $0<\tau\le1$,
$$
   \boxed{\displaystyle
    \Pr(\lambda_{\min}(M)\le\tau)
           \le C k \tau^{1/16}.}                                  \tag{1}
$$
Constants from the finite patch are large. Section 2 first gives the single-direction argument, which would yield exponent $1/1730$ with an exponential remainder. Varying individual links in succession and taking a global inverse moment gives (1). The Gaussian comparison below has the same bound.

## 1. A finite rank calculation

Take all edges $E$ of the box with vertices $\prod_{j=1}^4\{0,\ldots,s_j\}$ for $s=(2,2,2,3)$. Let $F$ be **all** elementary faces containing an edge of $E$, including any extending one step beyond the boundary. Use each face once with positive orientation. For a real three-component link field $A$ on the edges of these faces, write $d$ for the forward curl and $\epsilon_{fe}$ for oriented incidence. Form the real $891$ by $864$ matrix
$$
                T(A)_{(e,c),f}=\epsilon_{fe}\,(dA)_f^c,
                      \qquad e\in E,\quad c=1,2,3 .               \tag{2}
$$
The following entirely integer witness has rank $s_*=864$. Sort the 1125 links of the faces by lower vertex in lexicographic order and then by direction. Fill their three coordinates in order from the recurrence $a_0=1$, $a_{j+1}=48271 a_j\bmod 2147483647$, using $a_1$ first and reducing each entry modulo $1009$ to a nonnegative integer.

The [script](scripts/wilson_local_jacobian.py) constructs the list of faces in two ways and checks the rank over the prime field of order $1009$. Use rows in order of direction, vertex, color. Order columns by the number of incident patch edges and then by lower vertex and the two ordered direction indices. Eliminate columns from left to right, choosing the least remaining nonzero row after reduction by earlier pivots. For the resulting square minor, in pivot row order, the product of the pivots is
$$
                              301\bmod 1009 .
$$
A second check computes this determinant by row elimination starting at the opposite corner. All intermediate array products are exact signed integers within the machine range. The [record](data/wilson_local_jacobian.json) includes the omitted row indices starting at zero. Thus the integer determinant is nonzero over $\mathbb R$. Fix these same rows below.

## 2. A uniform small-value estimate

Let $J$ be the derivatives of $X_f$ in rows $E$, with the same dimensions and labels as (2). In a fixed local gauge each column consists of the appropriately signed imaginary components of the face products starting at the edge tails, multiplied by $\sqrt b$. See [the edge identity](WILSON_GRADIENT_GRAM.md#2-edge-variables-and-their-limits). Changing gauge rotates three-component rows at individual edges, preserving the singular values of the **full** rectangular matrix. In computing $J$ we freeze the gauge transformation at the configuration under consideration and include all physical edge variations in $E$, even those at tree edges. The flows below move only the off-tree links when sampling the value of this matrix.

### A single direction

Take a fixed larger box containing every edge in the witness. Gauge a spanning tree to identity, using a fixed root. Extend $A$ to this box and subtract an additive vertex gradient so $A$ vanishes on its tree. Neither its curls nor (2) change. Keeping the tree fixed, let $\Phi_t$ multiply each remaining link on the left in this frame by $\exp(t A_e/\sqrt b)$. This is a group of transformations preserving product Haar. Indeed the gauge is determined by the tree links alone, so given those links all multiplications are fixed. In the original coordinates the same transformations leave all other links unchanged.

Let $D_*(U)$ be the chosen square minor of $J$ computed in that gauge. Write $D_*(U)=b^{s_*/2}D_0(U)$, where $D_0$ is a real analytic polynomial in the quaternion components in the gauge. At the identity the first-order term of each unscaled matrix entry along the unscaled flow is precisely (2). Hence the derivative of order $s_*$ of the unscaled minor along this flow at the identity is $s_*!$ times the nonzero determinant from §1. In
$$
                  \frac{d^{s_*}}{dt^{s_*}}D_*(\Phi_t U)
$$
the scaling of the derivative cancels $b^{s_*/2}$ exactly. Consequently its absolute value is bounded below by a fixed positive number when the gauged links at time $t$ are in a fixed neighborhood of identity. Choose a smaller neighborhood $\mathcal A$ so that a path meeting it stays within the larger neighborhood for times at distance at most two, for all sufficiently large $b$.

We claim $\Pr(\mathcal A^c)\le C e^{-c b}$. Each gauged edge is a fixed tree loop. Its distance to identity is bounded by a finite sum of face chords by the square moves in [the box argument](WILSON_DIRICHLET_VARIANCE.md#2-boxes-and-the-boundary-condition). Every such face satisfies $\mathbb E e^{X_f/8}\le C$ by [the rectangular bound](WILSON_MARKED_RECTANGLES.md#2-moment-on-a-rectangular-torus). Apply a union bound over this fixed box.

To control sublevel probability inside $\mathcal A$, let $\rho$ be the full Wilson density. On the flow the second derivative of $\log\rho$ is bounded by a constant independent of $b,n,U$, since only a fixed number of faces change and each derivative supplies $b^{-1/2}$. Choose at each $U$ one of the intervals $[0,1]$, $[-1,0]$ on which the initial slope is favorable. Throughout that interval $\rho(U)\le C\rho(\Phi_t U)$. Integrating and changing variables by Haar invariance gives
$$
 \Pr\{U\in\mathcal A,\ |D_*(U)|\le u\}
 \le C\int \rho(V)\int_{-1}^1
           \mathbf1_{\mathcal A}(\Phi_{-t}V)
           \mathbf1_{\{|D_*(\Phi_{-t} V)|\le u\}}\,dt\,dV .
$$
Whenever the inner set is nonempty the order-$s_*$ derivative has the indicated lower bound throughout the interval. The inner length is at most $C u^{1/s_*}$. Indeed a set of positive length $m$ contains $s_*+1$ points separated by at least $m/(4s_*)$, by successively deleting neighborhoods. At such points the order-$s_*$ divided difference is bounded by $C u/m^{s_*}$ and is an order-$s_*$ derivative divided by $s_*!$ at an intermediate point. This proves
$$
                     \Pr(|D_*|\le u)\le C u^{1/s_*}+ C e^{-c b}. \tag{3}
$$
Enlarging the constant handles bounded $b$. The same nonzero derivative at identity also gives generic rank at each fixed $b$ by real analyticity of the sum of squared maximal minors.

For the smallest singular value $\sigma(J)$, $|D_*|\le\sigma(J)\|J\|^{s_*-1}$. This follows by restricting output rows and comparing singular values. The moment $\mathbb E\|J\|^{s_*-1}$ is bounded by the same face exponential estimate, since each entry is bounded by $\sqrt{2X_f}$. Split according as $\|J\|^{s_*-1}$ exceeds $u^{-1/(s_*+1)}$. Markov and (3) give
$$
       \Pr\{\sigma(J)\le u\}\le C u^{1/(s_*+1)}+C e^{-c b},
                       \qquad 0<u\le1.                            \tag{4}
$$

### Varying one link at a time

For each off-tree link $e$ and each coordinate imaginary unit $\xi$, let $L_{e,\xi}$ be the unscaled infinitesimal left rotation in the gauged coordinates. These are derivatives of functions of the off-tree configuration, with the tree held fixed. The unscaled simultaneous generator above is a fixed linear combination of these derivatives. By expanding its $s_*$-th power, there is an ordered list of $s_*$ single-link derivatives $L_1,\ldots,L_{s_*}$ such that
$$
                      (L_{s_*}\cdots L_1 D_0)(I)\ne0.
$$
The expansion uses ordered products, so it requires no commutation at a link. Put $f_0=D_*$ and $f_j=b^{-1/2}L_j f_{j-1}$. Then $f_{s_*}=L_{s_*}\cdots L_1D_0$ is independent of $b$ and bounded away from zero in some fixed neighborhood of the gauged identity.

For any link $e$ write $d_e\le6$ for the number of faces of $F$ containing it. Each determinant term uses one entry per face. For each face containing $e$, that entry is linear in the four real quaternion components of $U_e$, since inversion on the sphere is conjugation and the edge occurs just once. Thus $D_*$ has a polynomial representative homogeneous of degree $d_e$ in that link. This holds for every off-tree link separately. Left rotations act linearly in these coordinates, hence every $f_j$ has the same property, allowing the zero polynomial. Along a single scaled rotation the restriction $g(t)$ of $f_j$ therefore has the form
$$
             g(t)=e^{-i d_e t/\sqrt b}\,
                         Q(e^{2it/\sqrt b}),\qquad \deg Q\le d_e .
$$
Indeed each rotated component is a linear combination of $\cos(t/\sqrt b)$ and $\sin(t/\sqrt b)$. The common parity of the frequencies is important here.

We use the following uniform one-variable estimate, also valid for ordinary polynomials of degree at most six,
$$
              \int_{-1}^1 |g(t)|^{-1/7}\,dt
                          \le C |g'(0)|^{-1/7}.                    \tag{5}
$$
The right side can be infinite. To prove it when $g'(0)\ne0$, let $\{|g|\le u\}$ in this interval have positive length $m$ and choose $d_e+1$ points $t_j$ separated by $m/(4d_e)$ as above. Here $d_e\ge1$. Put $z(t)=e^{2it/\sqrt b}$. For $|t|,|s|\le1$ and $b\ge1$,
$$
 c|t-s|/\sqrt b\le|z(t)-z(s)|\le 2|t-s|/\sqrt b ,
$$
by the lower bound on $\sin x/x$ for $|x|\le2$. Interpolate $Q$ at $z(t_j)$ by Lagrange's formula. In each basis product the $d_e$ denominator factors have modulus at least $cm/\sqrt b$. At zero every numerator factor $z(t)-z(t_j)$ and its first derivative have modulus at most $2/\sqrt b$. Including the exponential prefactor and differentiating once gives $|g'(0)|\le C u m^{-d_e}$. For ordinary polynomials use $z(t)=t$, the actual degree and no exponential. Thus in both cases
$$
       m\le C\min\{1,(u/|g'(0)|)^{1/6}\}.
$$
Summing over dyadic sublevels below $|g'(0)|$ proves (5), since $1/7<1/6$.

Use the maximum angular distance over the off-tree links of the fixed box. Choose $\mathcal A_j$ to be the ball about the gauged identity of radius $\delta+j\ell/\sqrt b$. Choose $\delta>0$ and then $0<\ell\le1$ small enough so $|f_{s_*}|$ is bounded below on $\mathcal A_{s_*}$ for all $b\ge1$. The face estimate above gives $\Pr(\mathcal A_0^c)\le C e^{-cb}$. For the $j$-th flow $\Phi^{(j)}_t$ generated by $b^{-1/2}L_j$, an initial point in $\mathcal A_{j-1}$ lies in $\mathcal A_j$ after any $|t|\le\ell$. As in the single-direction proof, the second derivative of $\log\rho$ on this flow is uniformly bounded, and either $[0,\ell]$ or $[-\ell,0]$ gives the favorable density comparison at each initial point. Apply that comparison with the nonnegative weight $|f_{j-1}|^{-1/7}$, average over the chosen interval and change variables. This gives
$$
 \begin{aligned}
 \mathbb E[1_{\mathcal A_{j-1}}|f_{j-1}|^{-1/7}]
 &\le \frac C\ell\int_{\mathcal A_j}\rho(V)
       \int_{-1}^1 |f_{j-1}(\Phi^{(j)}_{-t}V)|^{-1/7}\,dt\,dV\\
 &\le C'\mathbb E[1_{\mathcal A_j}|f_j|^{-1/7}].
 \end{aligned}
$$
After restricting $V$ to $\mathcal A_j$ we enlarged the inner interval to $[-1,1]$. The derivative at zero in that integral is $-f_j(V)$, so the last line follows from (5). The constants can depend on $\ell$. All integrals can first be taken as nonnegative extended integrals. Iterating to the nonvanishing final derivative gives $\mathbb E[1_{\mathcal A_0}|D_*|^{-1/7}]\le C$.

### A global inverse moment

The remaining configurations also admit ordered products of derivatives with nonzero values, with possibly different orders. Indeed $D_0$ is a nonzero real analytic function on a fixed connected compact product of three-spheres, the gauged off-tree variables. If its value and every ordered invariant derivative vanished at a point, all ordinary derivatives in local coordinates would vanish there. This follows by writing the coordinate fields in the invariant frame and iterating the product rule. The analytic germ would be zero, contradicting nonvanishing somewhere on this connected space.

Cover the complement of $\mathcal A_0$ by finitely many balls $B$ such that on a slightly enlarged ball $B^+$ the distance from identity is at least $\delta/2$ and some fixed ordered product of $m$ unscaled single-link derivatives of $D_0$ has absolute value at least $c_B>0$. Order zero is allowed. For this ball start the previous iteration at $B$ with the chosen list of $m$ derivatives. Take $\ell_B>0$ sufficiently small that enlarging the radius by $m\ell_B/\sqrt b$ keeps the final ball within $B^+$ for every $b\ge1$. The final derivative of the scaled determinant has absolute value at least $c_B b^{(s_*-m)/2}$. Thus
$$
 \mathbb E[1_B |D_*|^{-1/7}]
      \le C_B b^{(m-s_*)/14}\Pr(B^+)
      \le C'_B b^{(m-s_*)/14} e^{-c b}\le C''_B .
$$
The second inequality uses the same tree-loop and face tail estimate as before. All balls and orders are fixed independently of the lattice size and coupling. Summation gives
$$
                          \mathbb E |D_*|^{-1/7}\le C.             \tag{6}
$$
In particular the minor is nonzero almost surely. Use $|D_*|\le\sigma(J)\|J\|^{863}$ and Hölder with exponents $8/7$ and $8$. Then
$$
 \mathbb E\,\sigma(J)^{-1/8}
 \le \big(\mathbb E |D_*|^{-1/7}\big)^{7/8}
                \big(\mathbb E\|J\|^{863}\big)^{1/8}\le C .
$$
The same moment used in (4) suffices. Markov's inequality yields
$$
            \Pr\{\sigma(J)\le u\}\le C u^{1/8},
                              \qquad 0<u\le1.                     \tag{7}
$$

## 3. From local matrices to a growing set of measurements

Translate the patch by every site. A patch is bad if $\sigma(J)\le u$. Every face belongs to at least one translated face list and each positive edge belongs to at most 297 patch edge lists. For any real unit vector $c$ put $w=\sum c_a w^a$, of norm one. On good patches, the gradient on the patch is exactly $J w|_F$. Since every incident face is included, no coefficient outside the list enters. Hence
$$
   297\, c^{\mathsf T} M c\ge
      u^2\left(1-\sum_{\text{bad patches }B}\sum_{a=1}^k
                           \sum_{f\in F_B}|w^a_f|^2\right).
$$
The expected subtracted term is at most $C k u^{1/8}$ by bounded overlap and (7). This estimate needs no independence and charges bad patches only by the squared coefficient mass on them. Apply Markov at $1/2$, then take $u=\sqrt{1188\tau}$ for sufficiently small $\tau$. Outside the exceptional set every unit $c$ has $c^{\mathsf T} M c\ge u^2/594=2\tau$. This proves (1), enlarging $C$ for the other values. Using only (4) in the same proof would give exponent $1/1730$ with an additional $Ck e^{-cb}$ term.

In fact the inverse moment gives a trace estimate at the same exponent,
$$
                            \mathbb E\operatorname{Tr} M^{-1/16}
                                      \le C k .                   \tag{8}
$$
Assign each face $f$ to one patch $B(f)$ containing it and write $\sigma_f$ for that patch's smallest singular value. Keeping all patches and using the same edge count gives $297\,c^{\mathsf T} M c\ge\sum_f \sigma_f^2 |w_f|^2$. For each unit eigenvector $c$ of $M$ with eigenvalue $\lambda$, convexity of $x^{-1/16}$ gives $\lambda^{-1/16}\le297^{1/16}\sum_f |w_f|^2 \sigma_f^{-1/8}$. Sum over an orthonormal eigenbasis before taking expectation. The coefficient of $\sigma_f^{-1/8}$ apart from the numerical factor is then $\sum_a |w^a_f|^2$, deterministic even though the eigenvectors can be random. The inverse moment preceding (7) proves (8).

## 4. Gaussian version

For three independent standard real Gaussian face vectors $\xi_c$ put $G^c=P_n\xi_c$ where $P_n$ projects onto discrete curls. Use the quadratic statistics of [the nonlinear comparison](WILSON_PLAQUETTE_NONLINEAR.md#1-two-forms-of-decoupling). Their ordinary Gaussian derivative Gram dominates $1/16$ times the Gram of the edge map $\sum_f\epsilon_{fe} w_f G_f$ by [the curl estimate (9)](WILSON_GRADIENT_GRAM.md#6-gaussian-comparison). For the latter map the local matrix is (2) with $(dA)_f$ replaced by $G_f$.

Extend the witness edge field by zero on the periodic lattice. Its curl, over the three colors, has fixed finite nonzero norm and lies in the image of $P_n$. Split off the standard normal coordinate along this unit curl from the three Gaussian vectors. Conditionally on the remaining coordinates the selected minor is a polynomial in that normal with a fixed nonzero leading coefficient, by §1. The divided difference bound and bounded one-dimensional normal density imply (3) with no exponential remainder. The Gaussian moments give (4).

For the sharper estimate write $\xi$ for all three standard Gaussian vectors and $D_G(\xi)$ for the selected minor. Translate $\xi$ by $t\,d1_{e,c}$, the curl of a single unit link in one color. Since $P_n d1_{e,c}=d1_{e,c}$ in that color, this changes only the six incident face coordinates. The determinant restricts to a polynomial of degree at most six in $t$. The same holds after any sequence of these directional derivatives, because translating all the arguments first leaves the degree bound intact and polynomial differentiation in the other translation parameters preserves it.

Translation by $t\,dA$ has order-$s_*$ derivative of the determinant equal everywhere to $s_*!$ times the nonzero witness minor. Expand this derivative in the single-link translations. Some ordered product of $s_*$ such derivatives gives a nonzero constant, independent of $n$ since the patch, incidence and witness are fixed. The logarithm of the standard Gaussian density along each single-link translation has second derivative $-\|d1_{e,c}\|^2=-6$. Lebesgue measure is translation invariant. Thus the favorable half-interval comparison and the polynomial case of (5) give (6) on the entire Gaussian space for $D_G$, with every $\mathcal A_j$ replaced by the whole space. The entries have bounded moments of all fixed orders because $P_n$ is an orthogonal projection. Hölder therefore gives the same singular value inverse moment and (7). Apply §3 to the edge map and use the factor $1/16$ from (9) of the gradient estimate, absorbing this fixed rescaling into the constants in (1) and (8).
