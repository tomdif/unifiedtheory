# A finite obstruction to the side-four uniform transport test

23 December 2026 · Research proof for review · [Definition in Route C §1.1](mass_gap_swarm_20261221/route_c_crossover/WAVE17_BL4_SCALING_AND_R0_MODES.md) · [Wave 15](mass_gap_swarm_20261221/route_f_formal_comp/WAVE15_B44_W2_CHASM_LAB.md) · [Separate sampling study](WILSON_CORNER_RESPONSE.md)

For the ordinary $SU(2)$ Wilson conditional in the side-four box and the full pair metric in the cited definition, the calculation below gives

$$
 \boxed{\displaystyle \theta(B_{4^4};6/5)>1.030.}                 \tag{1}
$$

This includes the multiplier $\sqrt7/4$, works with the interior odd gauge quotient, and uses realizable exterior products. It excludes uniform contraction through $1.20$ by that test. The proof averages over exteriors with one specified corner. It gives an existence statement about the exterior, leaving the value at the particular CHAMP5_EXT field to the separate study. It implies no absence of an energy gap. The analytic steps and the interval programs are open for checking. This is independent of the count of Lean declarations in Wave 15.

The main point is to retain the full coupling of a corner star to the box. After the exterior average, its four inward spokes communicate with the rest through a spin integral on the boundary. A connected expansion bounds that integral uniformly in the interior links. The only integration requiring high accuracy is on the eight spokes of one star.

## 1. A linear inequality at fixed exterior

Use unit quaternions and $\tau=\operatorname{Tr}/2$. The conditional density on all spokes of even stars in $\{0,1,2,3\}^4$ is proportional to $\exp(b\sum_p\tau(U_p))$ over affected plaquettes. At $v=(3,0,0,3)$ let $U_a$ point from the odd tip to the even center, ordered by $+0,-0,+1,-1,+2,-2,+3,-3$. Denote by $X_{ab}=U_a U_b^\dagger$ the directed product, by $G_{ab}=\tau(X_{ab})$ its scalar part, and by $Y_{ab}=T\cdot\operatorname{Im}X_{ab}$ its component along a fixed unit imaginary $T$. The inward indices are $I=(1,2,4,7)$, the outward ones $O=(0,3,5,6)$.

Use the following cut pairs at $v$, in order.

~~~
ab    02  03  04  05  06  07  13  15  16  25  26  34  35  36  37  46  56  57
z     -1  -5  -2  -4  -2  -4   1  -4   4   3   2   3  -5   4  -4   1   5   1
~~~

On them take $W_{ab}=\sigma_{ab}1$ with minus signs on $02,05,07,26,56$ only. Set $z=0$ on other pairs. On **all other stars** let each exterior product lie in the same circle $\exp(\mathbb R E)$ for a unit imaginary $E\perp T$. At each exterior even site the prescribed products are edges of a star on the spokes there, with a common inward spoke, or a single edge. This follows by distinguishing one and two out-of-box coordinates. They can thus be assigned independently by ordinary exterior links, also under the deformation below. Use a torus large enough to avoid identifications, for instance even sides at least ten.

Define
$$
 Z_*=\sum_{a<b} z_{ab}Y_{ab},\qquad F=\frac1{100}\sum_{a<b} f_{ab}Y_{ab}
$$
with $f$ in lexicographic order on **all** 28 pairs, including opposite pairs.

~~~
01   02   03   04   05   06   07
-17  -10  -54  -22  -47  -18  -41
12   13   14   15   16   17
-22   10   14  -45   41  -16
23   24   25   26   27
 18   13   28   23   15
34   35   36   37
 28  -62   46  -44
45   46   47
-18   10  -22
56   57   67
 54   10  -17
~~~

Both functions have mean zero at **each** such exterior by simultaneous conjugation by $E$. Perturb only the 18 specified products, using $W_{ab}(s)=\sigma_{ab}\exp(s\sigma_{ab}z_{ab}T/\sqrt{205})$. The input speed is one and the log weight derivative is $b Z_*/\sqrt{205}$. The sign convention is $\tau(XW^\dagger)$ on a cut face.

Write $g_a$ for the derivative of $F$ in the coordinates $U_a\exp(\xi_a)$, and put $K_{ac}=7\delta_{ac}-\delta_{a,c\mathbin{\mathrm{xor}}1}$ and $D=\sum K_{ac}g_a\cdot g_c/48$. The squared tangent metric of the 24 distinct-axis pair products is $\sum|\xi_a-\xi_c|^2$ over those pairs. Its Laplacian on the orthogonal complement of constants has inverse $K/48$, by the eigenvalues 6 on opposite differences and 8 on axis-constant zero-sum vectors. The gradients sum to zero. All odd tips of this star lie outside the strictly interior gauge group. The star modulo common right rotation embeds smoothly by its 24 products, which also determine its opposite products by concatenation. Thus $D$ is the squared dual norm needed for this observable, even on the quotient.

By [the first variation argument](WILSON_CORNER_RESPONSE.md#1-an-explicit-test-requiring-only-two-expectations), with $\lambda=b\sqrt7/(4\sqrt{205})=\sqrt{63/20500}$,
$$
 \theta^2\,\mathbb E_W D \ \ge\ \lambda^2(\mathbb E_W F Z_*)^2.
$$
Here $\mathbb E_W$ denotes the normalized block expectation. Indeed, couple the perturbed and original laws, Taylor expand $F$ in the compact embedded star, and use Cauchy–Schwarz on its linear differential. The remainder is at most a constant times the squared pair distance. If the response is finite, its contribution divided by $s$ vanishes. This works for intrinsic or chordal product distances.

With $h=14/100$, define
$$
 Q_\pm=\frac{\lambda}{2h}(F\pm hZ_*)^2,\qquad
 P=Q_+-Q_--D-1=2\lambda F Z_*-D-1 .
$$
Completing the square gives $\theta^2\ge 1+\mathbb E_W P$. Consequently it suffices to lower bound the expectation of $P$ under **any** positive mixture of these conditionals. We take independent uniform circle products outside the corner and weight the mixture by the conditional partition function before normalizing. This uses the zero means at fixed exterior, avoiding a covariance error from mixing.

## 2. Reduction to a spin integral with four prescribed spins

Let $\mathbb E_0$ denote expectation on the eight independent Haar spokes tilted by $\exp(b\sum_{\rm cut}\sigma_{ab}G_{ab})$, normalized on this star alone. Put $\mu=\mathbb E_0P$, $C_*=P-\mu$. For $i\in I$ let $m_i=\operatorname{Ad}_{U_i^{-1}}E$. A uniform circle integral for any other cut product $X$ equals
$$
 \int \exp(b\tau(Xe^{-sE}))\,\frac{ds}{2\pi}
   = I_0\left(b\sqrt{(1+E\cdot\operatorname{Ad}_X E)/2}\right).
$$
This follows by writing the exponent as a linear combination of $\cos s,\sin s$ and using the quaternion rotation identity. Drop the positive constant $I_0(\sqrt{18/25})$ per edge and write
$$
 K_b(u)= I_0\big(\sqrt{(18/25)(1+u)}\big)/I_0(\sqrt{18/25}).
$$

At the four inward tips substitute each **other** incident updated spoke as $U_i$ times a new spoke. The change has Haar Jacobian one. It cancels $U_i,U_j$ from each of the six interior faces through $v$. Every other interior face also cancels the new left factors at repeated tips. The outward tips of this corner belong to no other updated star. At every unmarked tip of a remaining cut pair, insert an independent uniform Haar left factor on all updated spokes there by the same change of variables. This leaves the interior action unchanged. Its inverse adjoint applied to $E$ is an independent uniform unit vector in $\mathbb R^3$.

Therefore, conditional on the other new spokes, the only remaining multiplier of the isolated-star law is
$$
 Z(m)=\int\prod_{e=xy} K_b(n_x\cdot R_e n_y)
                          \prod_{x\notin I}d\omega(n_x),\quad n_i=m_i\quad(i\in I).
                                                               \tag{2}
$$
Here $d\omega$ is uniform probability on $S^2$. Each rotation $R_e$ comes from a new product and is independent of the central spokes. The residual interior weight is positive and independent of those spokes. The graph consists of all cut pairs except the 18 selected ones, with odd tips as vertices. The four prescribed vertices are called marks. There are 372 vertices, 1326 edges, maximum degree 12, degree nine at every mark and no edge between marks. The [graph script](scripts/wilson_corner_certificate.py) enumerates the vertices and verifies the independent exterior assignment. All bounds below hold for every choice of rotations.

Let $Z_0$ be the partition function on the graph obtained by deleting the marks and incident edges. It depends on the other new spokes only. A uniform lower bound on $\mathbb E_0[P Z(m)/Z_0]/\mathbb E_0[Z(m)/Z_0]$ thus survives integration against the common positive weight including $Z_0$.


## 3. Walk bounds with arbitrary rotations

Use
$$
 t=69/1250,\quad \gamma=3/1000,\quad s_0=1/10,\quad R=573/500.
$$
Then
$$
 K_b(u)=1+\sum_{k\ge1}a_k u^k,\quad 0\le a_k\le (3t)^k/k!,
 \qquad \tfrac12\int_{-1}^1\log K_b(u)\,du\ge-\gamma.             \tag{3}
$$
Indeed $a_1=r I_1(r)/(2 I_0(r))<0.165531$ with $r=\sqrt{18/25}$. For $k\ge2$, expanding $I_0$ gives $a_k\le(18/100)^k/(k!)^2$ by $(j+k)!\ge j!k!$. Check $k=2$ and successive ratios. The left Riemann sum on 1024 equal intervals is greater than $-0.002325$ by Arb, using monotonicity of $I_0$.

Two positivity comparisons will be used. When isolated uniform vertices are added back to a graph, conditional on all old spins, the integral of the new factors is at least $e^{-\gamma d}$ where $d$ counts the added edges touching a new vertex. This is Jensen and (3), since any pair with at least one independent uniform endpoint has uniform scalar product on $[-1,1]$. In particular deleting unmarked vertices $S$ from the unmarked graph costs at most $e^{12\gamma |S|}$ in the ratio of reduced to original partition functions. For the prescribed marks, instead use the simultaneous rotational symmetry **of a single uniform endpoint**, as follows. Each integrand in $Z_0$ is invariant under global spin reversal, though generally not under global rotations. Thus a spin in $Z_0$ need not be uniform at fixed rotations.

We handle this last point by averaging over a single common right rotation of the central spokes. This preserves the isolated law, $P$ and $C_*$, and rotates all $m_i$ together uniformly. Conditional on an arbitrary unmarked configuration, each marked endpoint now has uniform marginal. Applying Jensen to the 36 incident factors and averaging gives precisely the needed inequality
$$
                    \mathbb E_0 [Z(m)/Z_0]\ge e^{-36\gamma}.          \tag{4}
$$
No pointwise bound for a prescribed $m$ is needed.

### 3.1. Expanding just the components touching a mark

Select the positive powers of the Taylor series (3) in every connected component of the occupied edges that touches at least one mark. If the set of unmarked vertices so reached is $S$, the omitted components sum back to the partition function on the unmarked graph minus $S$. Equivalently expand an edge only when first encountered from a mark or an already reached vertex. All edges leaving the explored set use their constant term. The untouched partition function is independent of $m$. Absolute convergence for this regrouping follows from the finite graph and absolute exponential majorant.

At each $x\in S$ integrate the uniform spin. Odd degrees vanish, and at degree $2j$ the tensor of its moments is the sum over pairings of Kronecker products divided by $3\cdot5\cdots(2j+1)$. This is obtained from a standard three-dimensional Gaussian in polar coordinates. Bound the denominator below by $3^j$. The copies of edges at internal vertices are now paired. At a marked vertex terminate each copy, without pairing it. A strand is either an open walk between two marks, possibly the same mark, or a closed walk of unmarked vertices. The first gives a factor $m_i\cdot A m_j$ with $A$ a product of rotations and inverse rotations. A closed strand contributes $\operatorname{Tr} A$, of absolute value at most 3. Every closed strand is linked by shared vertices, possibly via other closed strands, to an open one. This follows from the definition of $S$.

Here are the counting factors, with walks allowed to repeat vertices and edges. Use labeled copies for every edge of multiplicity $k$, retaining $1/k!$ in its exponential bound. Each open walk of length $\ell$ uses $\ell-1$ internal pairings, so before accounting for orientation its bound is $3t^\ell$. Each closed one uses $\ell$ pairings and has the same bound including its trace. Sum over oriented walks with factors
$$
         \frac{3t^\ell}{2}\quad\text{(open)},\qquad
         \frac{3t^\ell}{2\ell}\quad\text{(rooted closed)}.             \tag{5}
$$
Use the exponential series factorial for the number of walks of each type. To check the count, order the open strands and order the closed ones, record a direction for each, and record a starting edge for every closed strand. With distinct copy labels the choices give exactly the factorials and the divisors in (5), including a two-edge backtrack. Conversely the resulting lists specify the pairings and endpoints. For any unlabelled lists, assigning the $k$ labels to the occurrences of each edge gives $\prod k!$ choices. This cancels the edge factorials and proves the bound also for periodic walks.

### 3.2. Summing closed strands by contact

Charge $e^{12\gamma}$ to each visit at an unmarked vertex, covering the removed partition function ratio because every reached vertex is visited. Let $B$ be adjacency on the unmarked graph and $C$ the $4$ by $368$ incidence from marks to unmarked vertices. Put
$$
 H=(1-Rt B)^{-1},\qquad
 e^{12\gamma+s_0}<R,\quad 12Rt<1,\qquad
 \max_x \tfrac32(H-1)_{xx}<0.092523<s_0 .                            \tag{6}
$$
The last inequality is checked by exact integer powers through 90 with the tail from the degree bound.

For clarity, each family of closed walks linked to the open ones admits a rooted forest with open walks as roots. Join child to parent at a shared unmarked vertex, choosing one occurrence on each walk. Summing over all such choices only increases the absolute bound. The sum for one closed child rooted at a specified parent visit, with descendants to depth $d$, is at most $s_0$ by induction. Indeed, each visit of the child can carry an unordered list of descendants costing at most $\exp(s_0)$, and the chosen child occurrence cancels the $\ell$ in (5). Summing over walks starting and returning there gives the diagonal expression in (6). At depth zero the same calculation has no descendant cost. These unordered lists use the exponential factorial by distributing the labels of the closed walks among the subtrees. Equivalently one may truncate the number of walks first and use the multinomial theorem. All majorants are positive, so the finite-depth bounds pass to the limit. Each internal visit of an open walk now costs at most $R$.

Thus the absolute open-walk weights for directed endpoints $i,j$ sum to at most
$$
                \tfrac32 t^2 R (CHC^{\mathsf T})_{ij}.
$$
Let $W$ denote the total majorant of length-two self returns, $J_{ij}$ that for both directions of a distinct pair $i<j$, and $T_0$ that for all walks except length-two self returns. These are intensities before the exponential series.
$$
 \begin{split}
 W&=\tfrac32t^2 R\cdot36<0.188564,\\
 J_{ij}&=3t^2R(CHC^{\mathsf T})_{ij}<0.023689,\\
 T_0&=\sum_{i<j}J_{ij}+
    \tfrac32t^2R\sum_i((CHC^{\mathsf T})_{ii}-9)<0.168802 .
 \end{split}                                                        \tag{7}
$$
There is only one edge from a mark to any one of its neighbors, so an immediate self return has factor $m_i\cdot m_i=1$. In particular $Z(m)/Z_0\le e^{W+T_0}$.


## 4. Centering removes the contribution with only immediate returns

All walk factors independent of the central spokes multiply $\mathbb E_0 C_*=0$. With exactly one further open walk, average its factor by the simultaneous right rotation used in (4). It becomes
$$
                  \tfrac13\operatorname{Tr}(A)\ m_i\cdot m_j .
$$
For a self return the result is constant, hence still drops out. For a distinct pair take $M_{ij}\ge|\mathbb E_0 C_* m_i\cdot m_j|$. With at least two further walks just use $\mathbb E_0|C_*|\le 2\mathbb E_0 Q_+$ since $1+\mu>0$. Formula (7) and the exponential series now give
$$
 |\mathbb E_0[C_* Z(m)/Z_0]|
 \le e^W\sum_{i<j}J_{ij} M_{ij}
       + e^W(e^{T_0}-1-T_0)\,2\mathbb E_0Q_+
       =:B_1+B_2.                                                    \tag{8}
$$
The exact scalar and rotation of an individual strand term do not depend on the central spokes. We take the absolute bounds **after** centering that term. Overcounting by the walk majorant is valid separately in the zero, one and multiple classes because it preserves the open walks.

To evaluate $M_{ij}$ use
$$
 m_i\cdot m_j=2G_{ij}^2-1+2(E\cdot\operatorname{Im}X_{ij})^2 .
$$
For $Q$ one of $Q_+,Q_-,D$, it is a sum of squares of linear forms in $T$ with the corresponding vectors rotating under conjugation. For $D$ this follows by differentiating in a rotated orthonormal basis and factoring the positive matrix $K$. Write $q=\mathbb E_0Q$, $q_{ij}=\mathbb E_0QG_{ij}^2$. Then
$$
 \tfrac85 q_{ij}-\tfrac35 q\ \le\ \mathbb E_0Q m_i\cdot m_j\
              \le\ \tfrac65 q_{ij}-\tfrac15 q.                        \tag{9}
$$
Indeed for a uniformly rotated orthogonal pair $T,E$, the average of $(a\cdot T)^2(d\cdot E)^2$ is $(2|a|^2|d|^2-(a\cdot d)^2)/15$, by conditioning on $T$ and using the second and fourth sphere moments. Apply this to $d=\operatorname{Im}X_{ij}$ and use $|d|^2=1-G_{ij}^2$. For the constant use the exact expectation $(4\mathbb E_0G_{ij}^2-1)/3$. Combine the lower and upper ends of (9) with signs as in $C_*=Q_+-Q_--D-(1+\mu)$ and take the larger endpoint magnitude.

## 5. The finite integration

The [Python program](scripts/wilson_corner_cubature.py) constructs the 28 quantities in §4 and handles their analytic error. Its [integer kernel](scripts/wilson_corner_cubature.cpp) encloses the angular sums. Here are the formulas and error bounds to reproduce the calculation.

### 5.1. Reducing to Gram monomials

All weights of the isolated star and the factors $G_{ij}^2$ are invariant under simultaneous orthogonal transformations in four real dimensions. Averaging over output colors and including quaternion conjugation to cancel oriented volumes gives
$$
 Y_{ab}Y_{cd}\ \longmapsto\ (G_{ac}G_{bd}-G_{ad}G_{bc})/3 .
$$
For example $\operatorname{Im}(U_a U_b^\dagger)$ is the sum of a vector made from the scalar and vector parts and a cross product. Reflection in the vector parts cancels their mixed products, leaving the exterior-square inner product. For the gradient form the corresponding contribution before the $f$ weights is
$$
 \frac{K_{ac}-K_{ad}-K_{bc}+K_{bd}}{144}
 (2G_{ac}G_{bd}+2G_{ad}G_{bc}-G_{ab}G_{cd}).
$$
To verify it, set $L_{ab}(x)=U_a x U_b^\dagger$ on quaternions. Its matrix inner product with $L_{cd}$ is $4G_{ac}G_{bd}$. The derivative uses the imaginary-to-imaginary block. Remove the real input column and the real output row, adding back the real-real intersection. The two removed inner products add to $2(G_{ac}G_{bd}+G_{ab}G_{cd}-G_{ad}G_{bc})$ by the scalar part of four quaternion factors. Divide by three for the output direction and use $(e_a-e_b)^T K(e_c-e_d)/48$ for the inverse metric. This proves the formula. Multiplication by $G_{ij}^2$ at two inward indices leaves every outer spin of degree at most two.

### 5.2. Integrating the four inward spins

Given the outward spins, an inward spin $u=U_i$ has unnormalized tilt $e^{h_i\cdot u}$ with $h_i=b\sum_{a\in O,\,\lfloor a/2\rfloor\ne\lfloor i/2\rfloor}\sigma_{ia} U_a$. There are three terms. For $x=|h_i|^2$, put
$$
 D_r(x)=\sum_{\ell\ge0}\frac{x^\ell}{2^{r+2\ell}\ell!(r+\ell+1)!}.
$$
Then $D_0(x)$ is the Haar integral of this tilt by the sphere moments, and $2D'_r=D_{r+1}$. To integrate a product $\prod_{p=1}^k(u\cdot a_p)$, differentiate $D_0(|h_i|^2)$ in the listed directions. Sum over all partial pairings, with $D_{k-j}$ for $j$ pairs, an inner product for every pair, and $h_i\cdot a_p$ for every singleton. This also works for repeated labels and for another inward spin in $a_p$. Apply successively to the four inward spins, simplifying $G_{ii}=1$. There are at most eight singleton factors of $b$ since there are at most four Gram factors initially, each with two slots, and removing one inward spin creates no new inward slots. The integer coefficients use a common $5^8$ denominator. The remaining integrals contain an outer Gram monomial, a product of four $D_r$ values, and the exponential of the six signed outer interactions.

### 5.3. Angular quadrature and its uniform error

Fix the first outward spin by orthogonal invariance. Use spherical coordinates for each successive spin relative to an orthonormal frame adapted to its predecessors. In such a frame a full uniform spin has coordinates
$$
  (x,\ s_x y,\ s_x s_y z,\ \pm s_x s_y s_z),\qquad s_x=\sqrt{1-x^2},
$$
with independent factors of densities $(2/\pi)\sqrt{1-x^2}$, $1/2$, $1/(\pi\sqrt{1-x^2})$ on $[-1,1]$, and a fair sign. The three Gaussian rules are Chebyshev of the second kind, Legendre, and Chebyshev of the first kind. With $n$ nodes each the full rule is exact for polynomials of total degree through $2n-1$. To see this on monomials, integrate the sign first. Odd powers in the subsequent variables cancel by symmetry and even powers leave polynomials of the required degrees. Use the full rule conceptually for each spin. Once its projections on the previous span are fixed, the unused direction can be rotated into the next axis by invariance of the following integrals or adaptive rules. Thus the three spins use one, two and three scalar nodes respectively, giving $n^6$ angular points. The six Gram entries used by the integer kernel are just the dot products in this triangular frame.

For the quadrature error, return to the integrand **before** integrating inward spins. Replace one whole spin at a time, in order, holding its predecessors fixed and leaving successors continuous. The other factors give a polynomial of degree at most two in this spin times $e^{H\cdot U}$ with $|H|\le 6b=7.2$. For $j=2n-2$ truncate the Chebyshev expansion of this exponential just before degree $j$. The product now integrates exactly. From the Fourier series $e^{h\cos\theta}=I_0(h)+2\sum_{k\ge1} I_k(h)\cos(k\theta)$, the error of the difference of the two rules per unit polynomial supremum is at most $4\sum_{k\ge j} I_k(h)$ with $h=|H|$. For $u=h/2$ the series gives
$$
 I_{k+1}(h)\le u I_k(h)/(k+1),\qquad
 I_j(h)\le u^j e^{u^2/(j+1)}/j!.
$$
Divide by the true one-spin normalization $D_0(h^2)\ge\sum_{k=0}^6 u^{2k}/(k!(k+1)!)$. The resulting upper bound is increasing up to $u=18/5$ since $j\ge12$. Call its endpoint
$$
 \epsilon=\frac{4u^j e^{u^2/(j+1)}}{
 j!(1-u/(j+1))\sum_{k=0}^6 u^{2k}/(k!(k+1)!)}.
$$
In each replacement the error is at most the current normalization times $\epsilon$ times the polynomial bound. Earlier rules have positive weights. Summing the three errors gives $a=(1+\epsilon)^3-1$ relative to the initial normalization per unit bound. Dividing by the computed normalization and accounting for its own error costs at most $2a/(1-a)$ per unit. This is below $1.818\cdot10^{-6}$ at $n=10$ and $5.682\cdot10^{-8}$ at $n=11$.

The bounds for $Q_+,Q_-,D,1$ are $50,3,20,1$. In fact $\sum|f|\le765$, $\sum|f\pm14 z|$ is at most $1535,349$ respectively, and for $D$ the differential of one pair has norm at most $\sqrt2$ in the Euclidean spoke metric while the inverse metric is at most $1/6$. The same bounds survive averaging and multiplication by $G_{ij}^2$.


### 5.4. Directed integer enclosures

Arb encloses the trigonometric and Legendre nodes, sines and weights. Multiply by $S=2^{50}$ and take outward integer endpoints, intersecting with known coordinate ranges. The kernel keeps intervals in these units, rounding multiplication and division outwards. It bounds the outer exponential for $|x|\le7.2$ by evaluating $\exp((x+8)/16)/\exp(1/2)$ then squaring four times. For $0\le u\le1$ the degree-20 exponential Taylor error is at most $e/21!<1/S$. For $D_r$ on $[0,14]$ the tail after degree 16 is at most
$$
       \frac{3.5^{17}}{17!18!}\frac1{1-3.5/(18\cdot19)}<1/S.
$$
The program adds one unit to the corresponding upper ends.

For each outer monomial $v$ and each positive weight $p$ (including angular weights, exponential and radial factors), the kernel accumulates $\sum v_{\rm lo}p_{\rm lo}$ at scale $S^2$. An absolute error bound in those units is
$$
       \max(v_{\rm hi}-v_{\rm lo})\sum p_{\rm hi}
       +\max|v_{\rm lo}|\sum(p_{\rm hi}-p_{\rm lo}).
$$
The first term follows by subtracting with $p$ held fixed and the second by using $v_{\rm lo}$. The signed products use 128-bit arithmetic. The 64-bit conversions are checked, $|v_{\rm lo}|\le S$, and the checked bound on $\sum p_{\rm hi}$ puts every partial sum below $2^{113}$ in magnitude. Python integer dot products apply the signed symbolic coefficients to the resulting intervals. Arb then encloses the normalizations and the error of §5.3.

## 6. Results and reproduction

In the powers used for (6) and (7) the program computes $\sum_{k=0}^{90}(Rt)^k B^k$ using integer walk counts. It packs columns into disjoint binary fields wider than the largest possible entry $12^{90}$. It adds $(12Rt)^{91}/(1-12Rt)$ to the diagonal upper bound and nine times this much to each entry compressed by $C$ and $C^{\mathsf T}$. The latter uses the nine unit entries per row of $C$ and the row-sum norm.

Using (4) and (8) directly in the ratio gives
$$
 \theta^2\ge
 1+\inf_{\{R_e\}} \frac{\mathbb E_0[P Z(m)/Z_0]}{\mathbb E_0[Z(m)/Z_0]}
 \ge 1+\mu-e^{36\gamma}(B_1+B_2).
$$

| Nodes per scalar | Lower $\mu$ | Upper $B_1$ | Upper $B_2$ | Lower $\theta$ |
|---:|---:|---:|---:|---:|
| 10 | 0.2929151 | 0.1127887 | 0.0951154 | 1.0301942 |
| 11 | 0.2930435 | 0.1127450 | 0.0951122 | 1.0302819 |

The last column uses the unrounded intervals. Both rows imply (1). The two grids use the same analytic argument. Agreement helps detect implementation errors but cannot replace its review.

From the repository root with Python, python-flint and a C++17 compiler supporting signed 128-bit integers, run

~~~sh
python3 -B scripts/wilson_corner_cubature.py --size 10 > /tmp/corner10.json
python3 -B scripts/wilson_corner_cubature.py --size 11 --bits 256 --sanitize > /tmp/corner11.json
python3 -B scripts/wilson_corner_certificate.py --files /tmp/corner10.json /tmp/corner11.json
python3 -B scripts/wilson_corner_certificate.py --bits 256 --files /tmp/corner10.json /tmp/corner11.json
~~~

Leave assertions enabled. The two saved cubatures are [order 10](data/wilson_corner_cubature.json) and [order 11](data/wilson_corner_cubature11.json). The [last calculation](data/wilson_corner_certificate.json) used the saved file names, giving identical printed results at 192 and 256 bits. Its program checks the parameters, angular input digests and pairwise overlap of all 28 normalized intervals. Running just this last calculation treats the saved moment enclosures as inputs. Recompute both cubatures for the full check.

