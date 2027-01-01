# Slower neutral modes from averaged color transports

25 December 2026 AST · Proof for review · [Earlier rectangle construction](WILSON_SPREAD_RECTANGLES.md) · [One-slice estimates](WILSON_SLICE_CURVATURE.md)

## 1. Ordinary Wilson theory

Use the same isotropic four-dimensional $SU(2)$ law, all plaquettes at coefficient $b$, probability Haar and unit quaternions. Let $B=\sqrt b$, and for sufficiently large $B$ take $R$ the largest power of two at most $B/\log B$. Thus $R\asymp\sqrt b/\log b$. On any periodic spatial rectangle of volume $V$ normalize the time transfer by its Perron eigenvalue. Write $\gamma$ for its first excited energy, and $z_0(n)$ for the trace of the $n$-th power on the sector invariant under all three spatial center flips, including the Perron state.

The following proposed bounds hold with absolute constants,
$$
 \boxed{\begin{aligned}
    &\gamma\le C/R &&\text{for every spatial rectangle},\\
    &\log z_0(n)\ge c (V/R^3)\exp(-C n/R)
                   &&(\min N_i\ge 40R,\quad n\ge1).
 \end{aligned}}                                                       \tag{1}
$$
In the second range at least $c V/R^3$ excited neutral eigenvalues have energy at most $C/R$. There is a bounded local neutral observable of diameter $O(R)$ with centered vacuum autocorrelation at least $c\exp(-Cn/R)$ at every time $n\ge0$. It may be taken on a single spatial slice.

These statements improve the scale $b^{1/3}$ in [the earlier proof](WILSON_SPREAD_RECTANGLES.md#1-statement). The cost in the count of states is the corresponding larger patch volume. In the large boxes one has
$$
      -\log\frac{Z(2n)}{Z(n)^2}
              \ge c (V/R^3)\exp(-C n/R),                              \tag{2}
$$
where the two traces use the same spatial box. These are **upper** estimates on a physical transfer energy in lattice units and **lower** estimates on thermal corrections. They constrain scales that a proof of a lower bound must allow. They do not imply a mass gap.

There are three changes in the argument.

* Average the color of a local displacement over dyadic partitions **before** estimating its action cost. For neighbors the probability of not yet sharing a cell at scale $r$ is $O(1/r)$. The corresponding color errors cost $O(r/B)$.
* Replace a single base point for the observable by a vector of averages at every base point. Powers of a symmetric transport operator keep the part aligned across the patch.
* Pass a positive weight through the Gaussian kernel inequality. It controls the change of a regularized norm by the derivative of its square, including when that square is very small.

## 2. Choice of paths

For now assume all spatial periods at least $40R$ and a finite time period at least $40R$. All constructions live in embedded patches. On the slice at time zero use roots
$$
                 \mathcal A=[R,2R)^3\cap\mathbb Z^3
$$
in spatial coordinates $x,y,z$. Denote the coordinate path from the origin to $v$ by $B_v$, in order $x,y,z,t$ with either sign. Products go from the initial to the final point and conjugate a color at the final point into the frame at the start. Write $\operatorname{Ad}_D a=D a D^{-1}$.

The [one-tick strip and reflected rectangle bounds](WILSON_SPREAD_RECTANGLES.md#3-two-estimates-on-thin-and-wide-strips) give
$$
               \||1-U_{r,s}|\|_2\le C\sqrt{rs}/B                    \tag{3}
$$
for each rectangle used here. For an odd first side split off a single strip and use the even rectangle and the triangle inequality, with a zero side costing zero. A rectangular exchange of two consecutive axial segments therefore has this $L^2$ cost. Cardinalities below are deterministic and path draws are independent of the field.

For $v,w\in\mathcal A$ choose a random path from $v$ to $w$ as follows. At each endpoint $v$ independently use a chain starting at $v$ with successive points
$$
         v+\xi_d,\qquad d=1,2,4,\ldots,R/4,
                \qquad \xi_d\ {\rm uniform\ on}\ [d,2d)^3
$$
on the integer grid, independent across scales. Join consecutive points in coordinate order. Use an independent chain at the other endpoint, also when $v=w$. Connect the final two points by a coordinate path, using with probability one half the reverse of the coordinate path in the opposite direction instead. Return by the reversed second chain. Denote its product by $D_{vw}$. This prescription has reversal symmetry. The path stays in $[R,5R/2)^3$, has length at most $C R$ and uses each unoriented link at most three times by coordinate monotonicity of the two chains and the connector. It has the following two properties.

**Color error.** Uniformly in both endpoints,
$$
                  \||1-B_v D_{vw} B_w^{-1}|\|_2\le C R/B.            \tag{4}
$$
Indeed a coordinate segment of length $O(d)$ in the chain, compared to the standard root paths to its ends, requires at most two exchanges with later axes of length $O(R)$. The cost is $C\sqrt{d R}/B$ by (3). One may commute entire segments even when returns then cancel on an axis. The connector uses $d=R$. Sum over the bounded number of segments per dyadic scale. This bound holds also for each fixed choice of path.

**Link loads.** For $w$ uniform in $\mathcal A$ let $p_i(v)$ be the expected multiplicity of unoriented link $i$ in $D_{vw}$. Then
$$
   \sum_i p_i(v)\le C R,\quad
   \sum_i p_i(v)^2\le C,\quad
   \mathop{\rm av}_v p_i(v)\le C/R^2.                                \tag{5}
$$
For a chain at fixed $v$, a specified link in a segment at scale $d$ requires two fixed transverse coordinates of the consecutive anchor points. Each coordinate has atom size at most $2/d$ for $d\ge2$, and the coordinates are independent. For $d=1$ use the trivial bound. The distance to $v$ is at most $C d$, giving a summed bound $C/(1+\operatorname{dist}(i,v))^2$ by the geometric series. This is square summable uniformly in dimension three. Its average over $v$ is $O(R^{-2})$ by counting shells. Use that average on the chain at $w$. Even for fixed $v,w$ the central connector has bound $C/R^2$ from the random terminal offsets. These estimates give (5).

## 3. The observable

Let $\mathcal H$ be real three-vectors on $\mathcal A$ with inner product normalized by the number of vertices. For a spatial field on a slice define
$$
 (Kf)_v=\mathop{\rm av}_{w}\mathbb E_{\rm paths}
                    \operatorname{Ad}_{D_{vw}} f_w,\qquad
 (Ja)_v=\operatorname{Ad}_{B_v^{-1}}a,\qquad P=JJ^* .
$$
Here $K$ is a self-adjoint contraction by reversal symmetry and Jensen. $J$ is an isometry of three colors into $\mathcal H$ and $P$ is an orthogonal projection of rank three. From (4) and the normalized matrix Hilbert–Schmidt bound,
$$
            \mathbb E\|K-P\|_{\rm op}^2\le
            \mathbb E\|K-P\|_{\rm HS}^2\le C R^2/B^2.                \tag{6}
$$
Indeed each $3\times3$ entry in orthonormal coordinates carries a factor $1/|\mathcal A|$. Use the chord bound on the difference of adjoint rotations. $J$ serves only in the analysis.

Let $L_v$ be the square based at $v$ of side $6R$ in the $x,y$ plane with first side in the positive $x$ direction, followed by positive $y$. Take
$$
 \begin{split}
      X_v&=\operatorname{Im} L_v,\qquad
      m=\lceil\log B\rceil,\qquad W=K^m X,\qquad G=\|W\|_{\mathcal H}^2,\\
      \delta&=1/B,\qquad F=(\delta^2+G)^{1/2},\qquad f_*=\exp(i F/\delta).
 \end{split}                                                        \tag{7}
$$
This is a local gauge-invariant center-even observable, since every averaged product is an adjoint transport and the squares are contractible. We have $\|X_v\|\le1$ and
$$
                         \mathbb E\|X\|^2\le C R^2/B^2                \tag{8}
$$
by (3). All the polynomials below use ordinary quaternion conjugation for inverses in ambient coordinates. They need only have the stated estimates at unit links.

## 4. One tick in time

Write $U,U'$ for the consecutive spatial fields in the gauge fixing of [the Gaussian inequality](WILSON_SPREAD_RECTANGLES.md#2-a-gaussian-inequality-including-higher-derivatives). For any real polynomial $G\ge0$ on the fields, that inequality has the weighted consequence
$$
 \mathbb E\left(\sqrt{\delta^2+G(U)}-\sqrt{\delta^2+G(U')}\right)^2
        \le \frac14\sum_{j\ge1}\frac{1}{j!\,b^j}
                  \mathbb E\frac{\|D^jG(U)\|_{\rm HS}^2}{\delta^2+G(U)}.    \tag{9}
$$
Use the same kernel proof with the auxiliary positive semidefinite kernel multiplied by $a(U)a(U')$, $a=(\delta^2+G)^{-1/2}$, retaining the original normalization. This bounds the expectation of $a(U)a(U')(G(U)-G(U'))^2$ by the derivative sum with $a(U)^2$ by Cauchy. The square of the sum of the two roots is at least four times their product. This proves (9) with no differentiation of a square root. The sum terminates at the polynomial degree.

### 4.1 Derivatives of the transport average

Regard $J_j=D^jW$ for $j\ge1$ as a linear map from the $j$-fold tensor of the ambient link coordinate space to $\mathcal H$. The following deterministic estimates hold on unit fields,
$$
  \|J_j\|_{\rm op}^2\le (C m^2)^j R^{j-2},\qquad
  \|J_j\|_{\rm HS}^2\le C(C m^2)^{j-1}R^{j-1}.                       \tag{10}
$$
In particular $\|J_1\|_{\rm HS}^2\le C$. The first operator bound can be improved to
$$
                     \|J_1\|_{\rm op}^2\le
                       (C/R)(1+m^2\|X\|^2).                         \tag{11}
$$

For (10) expand the $m$ independent choices in a row into a random word. It runs from the initial vertex through $m$ independent uniform vertices, uses the final square and returns, with imaginary part or conjugation. Its total length is at most $C mR$, and multiplicity at most $C m$. Let $p_i^*(v)$ count the expected occurrences in this full word at initial vertex $v$. The first leg obeys (5). Subsequent legs and the final square have individual loads at most $C/R^2$ per link since the initial vertex of each is uniform, and a square side fixes two coordinates. Hence
$$
     \mathop{\rm av}_v p_i^*(v)\le C m/R^2,\qquad
     \sup_v\sum_i p_i^*(v)^2\le C(1+m^2/R)\le C .
$$
For the second bound use the $\ell^\infty$ bound times the total load for all contributions beyond the first leg, and take $B$ sufficiently large.

Let $p_I(v)$ be the expected number of assignments of the ordered list of $j$ differentiated coordinates $I$ to distinct word occurrences, with each coordinate assigned to its own link. The norm of the corresponding vector derivative is at most $p_I(v)$ by multilinearity. Summing over all $I$ costs at most $(C mR)^j$. Fixing its first coordinate at link $i$ gives $p_I(v)\le(C m)^{j-1}p_i^*(v)$ and the sum over the remaining coordinates is at most $(C mR)^{j-1}p_i^*(v)$. The product of the last two bounds summed in the first coordinate proves the Hilbert–Schmidt bound. Cauchy with weights $p_I(v)$ bounds the squared operator norm by the largest row sum times $\max_I\operatorname{av}_v p_I(v)$, proving the other bound in (10).

For (11), differentiate $K^m X$ on its separate factors. In $K^m D X$ at least one application of $K$ precedes the differentiated square, so its derivative row sum is $O(R)$ and every entry has bound $C/R^2$. The squared operator cost is at most $C/R$. For the derivative of one $K$, normalized vectors $u,v\in\mathcal H$ and a unit input direction $q$,
$$
 |\langle u,(D_q K)v\rangle|
 \le C\mathop{\rm av}_{x,y}\mathbb E_{\rm paths}
              |u_x|\,|v_y|\sum_{i\in D_{xy}} |q_i|
 \le C\sqrt{R\mathop{\rm av}_{x,y}\mathbb E_{\rm paths}
                             \sum_{i\in D_{xy}}|q_i|^2}
 \le C/\sqrt R.
$$
The first Cauchy step uses independent uniform endpoints, and the last bound uses (5). Apply this to each of the $m$ factors using contraction of the others. This proves (11). In particular by (8), $\mathbb E\|J_1\|_{\rm op}^2\le C/R$ since $mR/B$ is bounded.

### 4.2 Derivatives of the square

The terms with all derivatives on one factor of $G=\langle W,W\rangle$ have combined Hilbert–Schmidt norm at most $2\|J_j\|_{\rm op}\|W\|$. For $0<l<j$ a product-rule term contracts $J_l$ with $J_{j-l}$ and has Hilbert–Schmidt norm at most $\|J_l\|_{\rm op}\|J_{j-l}\|_{\rm HS}$. This follows by flattening the indicated sets of indices into two tensor indices, up to a permutation. Thus
$$
  \frac{\|D^j G\|_{\rm HS}^2}{\delta^2+G}
       \le 8\|J_j\|_{\rm op}^2+
            2\cdot4^j B^2\max_{1\le l<j}
                      \|J_l\|_{\rm op}^2\|J_{j-l}\|_{\rm HS}^2,       \tag{12}
$$
with maximum zero for $j=1$. Insert in (9) and multiply by $B^2$ to bound the squared change of $f_*$. At $j=1$ the cost is $C/R$ by (11). At $j=2$ the cost is at most $C m^4/B^2+C/R$ by (10) and (11). For $j\ge3$, dropping $1/j!$, the cost is bounded by the sum of
$$
                 (C m^2)^j\left(\frac{R^{j-2}}{B^{2j-2}}
                                +\frac{R^{j-3}}{B^{2j-4}}\right).
$$
The ratio $C m^2 R/B^2$ tends to zero and the term at $j=3$ is $O(m^6/B^2)=o(1/R)$. We conclude that
$$
                \mathbb E|f_*(U)-f_*(U')|^2\le C/R .                \tag{13}
$$
The weighted estimate and the two distinct tensor norms in (12) avoid any assumption on how often the average is close to zero.

## 5. A displacement at bounded entropy cost

As in the [rectangle argument](WILSON_SPREAD_RECTANGLES.md#5-a-local-change-of-variables) vary only $x$ links starting at $3R\le x<5R$ with transverse coordinate $v=(y,z,t)$, and use
$$
       h(v)=\chi(y)\chi(z)(1-|t|/R)_+,
       \qquad \alpha=\frac{\delta}{2R}.
$$
Here $\chi$ is one on $[R,2R]$, zero off $[0,3R]$ and linear in between. We next define a vector $c_{xv}(a)$ of norm at most one, linear in the unit root color $a$, using only **unchanged** links. The map $\mathcal T_a$ multiplies those $x$ links on the left by $\exp(\alpha h(v)c_{xv}(a))$. Its inverse is $\mathcal T_{-a}$ and it preserves Haar by conditioning on the unchanged links.

### 5.1 Average on the transverse coordinates

Work at each fixed $x$. Use a cube of transverse lattice vertices $[-4R,4R]^3$ covering the support and neighbors. Choose a uniform shift modulo $16R$ in each of the three axes. Consider the nested half-open grid of dyadic cubes with this common shift and sides $1,2,\ldots,16R$, restricted to the transverse cube. Adjoin a final single cell. Each nonempty cell has a fixed representative among its vertices, for example the smallest in lexicographic order, with the transverse origin used in the final cell. Connect each representative to that of its parent by a coordinate path. With path orientations reversed as needed this gives a path from the transverse origin to each $v$. Precede it by the common trunk along $x$ from the four-dimensional origin to the transverse origin, and denote the product by $D_{xv}$. Define
$$
               c_{xv}(a)=\mathbb E_{\rm shift}
                              \operatorname{Ad}_{D_{xv}^{-1}} a .
$$
The trunk is unchanged since $h(0,0,0)=0$. The transverse paths never use $x$ links. The expectation is a deterministic function of the field and the full map uses this average inside the exponential.

The following two estimates use (3),
$$
 \begin{split}
  \|c_{xv}(a)-\operatorname{Ad}_{B_{(x,v)}^{-1}}a\|_2&\le C R/B,\\
  \|c_{xv}(a)-\operatorname{Ad}_{E}c_{xv'}(a)\|_2&\le C\log(2R)/B
                           \qquad(v\sim v').                         \tag{14}
 \end{split}
$$
Here $E$ is the transverse link from $v$ to $v'$. For the first comparison, commute segments at each scale against the standard paths as for (4). The path between a child and parent at side $d$ uses three segments of lengths $O(d)$, including at the final added step with $d=16R$. The sum of $C\sqrt{dR}/B$ is bounded by $C R/B$. For the second, couple the two paths with **the same shift**. If the first common cell has side $d$, remove the common prefix. The remaining paths can be compared to coordinate paths from its representative at cost $C d/B$ by the same geometric sum, now entirely in that cell. Closing with the one transverse edge costs at most $C\sqrt d/B$ more by the strip comparison. The final common cell can be counted at side $32R$. The probability of separate cells at the preceding scale is at most $2/d$ since they are neighbors and the shift there is uniform. Intersecting with the transverse cube does not separate two points that shared a cell before restriction. Hence the $L^2$ norm of the **average difference** is at most $C/B$ per scale by the triangle inequality. This proves (14). No independence across scales is used.

### 5.2 Change of probability

For the actual finite periodic law $\mu$,
$$
               D_{\rm KL}((\mathcal T_a)_*\mu\Vert\mu)
                    \le C\left(1+R^2\log^2(2R)/B^2\right)\le C .    \tag{15}
$$
The relative entropy is the mean loss of the log weight by Haar preservation. Add the losses at $a$ and $-a$ and use nonnegativity of each entropy. For an affected plaquette transport its two multiplying colors to the first tail and call the resulting vectors including $h$ by $u,v$. By cyclicity the new real part is $\operatorname{Re}(e^{-\alpha v}e^{\alpha u}Q)$ for the old oriented loop $Q$ based at that tail. After sign averaging the real part of the prefactor differs from one by at most $\alpha^2|u-v|^2/2$, by the chord between the two exponentials. For imaginary unit quaternions in the Lie algebra the differential of the group exponential has norm at most one, by integrating left and right unit multiplications. The even imaginary part has norm at most $\alpha^2|v\times u|\le\alpha^2|u-v|$ by the two sine factors. These inequalities include zero vectors. By (14), the cutoff and (3),
$$
        \|u-v\|_2\le C(1/R+\log(2R)/B),\qquad
        \||1-Q|\|_2\le C/B .
$$
Thus the expected sign-averaged log cost per face is at most $C b\alpha^2(R^{-2}+\log^2(2R)/B^2)$. There are $O(R^4)$ faces. This proves (15).

### 5.3 Action on the vector of loops

Of the links of each square, exactly $2R$ on its first side change, all with $h=1$. No link of $K$ or of the root paths in $J$ changes. We have
$$
     \left(\mathbb E\|X(\mathcal T_a U)-X(U)-\delta Ja\|^2\right)^{1/2}
                          \le C\delta(R/B+\delta).                  \tag{16}
$$
Indeed move each insertion to the front of the square's word. Its color differs in $L^2$ from the root color transported to the starting point of the square by at most $CR/B$. To see this first apply (14) at the changed link. Then compare the path from the origin through the base point and along the lower side with the standard path to the changed link. Commuting the $x$ segment back across $y,z$ gives two rectangles of side at most $C R$, so (3) applies. Each replacement in the product costs at most $\alpha$ times this color error, by the exponential bound. Sum $2R$ terms, expand $\exp(\delta Ja)$ componentwise about one, and use (8) or (3) on the square chord multiplying the linear term. This gives (16).

## 6. Excitation of the observed mode

Choose a fixed large $C_0$ so the event
$$
             \|K-P\|_{\rm op}\le \sigma=C_0/\log B
$$
has probability at least $7/8$ by (6). Let $E$ be the spectral projection of $K$ above $1/2$. For sufficiently large $B$ this space has dimension three with eigenvalues in $[1-\sigma,1]$, and the complementary spectrum lies in $[-\sigma,\sigma]$ by the variational principle. On $E\mathcal H$,
$$
          \|(1-P)E\|_{\rm op}\le \sigma/(1-\sigma),\qquad
          \|(1-E)P\|_{\rm op}\le \sigma/(1-\sigma).
$$
For the first apply $(1-P)K$ to the inverse of $K$ on $E\mathcal H$. For the second apply $(1-E)(P-K)$ to $P$ and invert $1-K$ on the complement. In particular $(1-\sigma)^m$ has a positive lower bound $c_0$ independent of $b$, while $\sigma^m=o(\delta)$.

With the stated $m$ and fixed $C_0$, the constant $c_0$ can be very small. Put $H=K^m J$. On this event the operator $H$ has norm at most one and its projection on $E\mathcal H$ has smallest singular value at least $c_0/2$. Since $\|(1-E)W\|\le\sigma^m$,
$$
                 |H^* W|\ge (c_0/2)\|W\|-2\sigma^m.                 \tag{17}
$$
Indeed the projected operator has equal-dimensional source and target and its adjoint has the same least singular value. Choose one of the six signed imaginary coordinate units $a$ so that $\langle W,Ha\rangle\ge |H^*W|/\sqrt3$. It follows that
$$
          \|W+\delta Ha\|^2-\|W\|^2
                      \ge c_1\,\delta(\|W\|+\delta)
$$
for large $B$, using $\|Ha\|\ge c_0/2$ and $\sigma^m=o(\delta)$. Divide by the sum of the two regularized norms in (7). This gives an increase at least $c_2\delta$, at most $\delta$ by the Lipschitz bound.

By (16), contraction and the fact that $K$ is unchanged, the actual displacement differs in $\mathcal H$ norm from $\delta Ha$ by at most $\min(c_2/2,1/2)\delta$ for all six choices on a further event of probability tending to one. Thus some **fixed** choice of $a$ has probability at least $1/12$ of
$$
              (c_2/2)\delta\le F(\mathcal T_a U)-F(U)
                                         \le (3/2)\delta .
$$
In particular $|f_*(\mathcal T_a U)-f_*(U)|\ge d_0>0$ there. For any complex predictor $Z$ unchanged by the transformations, the set $A=\{|f_*-Z|\ge d_0/2\}$ satisfies
$\mu(A)+(\mathcal T_a)_*\mu(A)\ge1/12$.
If $\mu(A)<1/24$, the binary relative entropy inequality and (15) give
$$
           \tfrac1{24}\log(1/\mu(A))\le C+\log 2.
$$
This proves
$$
                       \mathbb E |f_*-Z|^2\ge d>0                   \tag{18}
$$
uniformly. In particular one may use every predictor built from readings on other disjoint spatial patches on the same slice. There is no assumption of a lower bound on $\|W\|$ in this argument.

## 7. Return to the spectrum

Equations (13) and (18) pass to the stationary vacuum by taking time to infinity first at fixed spatial periods, using trace convergence for bounded multipliers. For the predictors one can first use bounded functions of the other phases. The infinite-time marginal also admits the same statement for arbitrary square-integrable predictors on their generated sigma algebra by truncation.

Pack at least $c V/R^3$ disjoint translates. As in [the spectral and information argument](WILSON_SPREAD_RECTANGLES.md#6-spectral-weight-and-a-volume-factor-in-the-logarithm-of-the-trace), successively subtract each phase's conditional expectation given the earlier ones. These residuals are bounded by two, pairwise orthogonal, neutral and have squared norms at least $d$. Each has inner product at least $d$ with its original phase of norm one. The latter has normalized transfer energy at most $C/R$ in the sense of $1-T/\lambda_0$ by (13). Thus the spectral window $[1-C'/R,1]$ of the normalized transfer captures norm at least $d/2$ of each residual by Cauchy for $C'$ sufficiently large. This yields the stated count by Bessel and an autocorrelation lower bound $c\exp(-Cn/R)$ for each residual. The first is just a centered local phase. Both the bound and centering pass to every local vacuum limit at fixed $b$.

For the trace use the stationary pair separated by $n$, with the kernel projected to the neutral sector by averaging the eight center flips. Its mutual information is at most $\log z_0(2n)$ by Jensen and the Hilbert–Schmidt identity. The conditional information from each next phase to the far slice given previous phases is at least $c\exp(-C n/R)$ by testing conditional joint versus product with the real part of the product of the conjugated near residual and its far translate, using Pinsker and Jensen. The test is bounded by four and has conditional product mean zero. Sum by the chain rule, and use monotonicity to replace $2n$ by $n$. This proves (1) on large boxes and (2) follows from $z(2n)\le z(n)$ and $z(n)\ge z_0(n)$.

If a spatial period $s$ is shorter than $40R$, the [winding-line proof](WILSON_SPREAD_RECTANGLES.md#7-short-periods) gives $\gamma\le C s/b\le C/R$. This completes the uniform upper estimate.

Consequently a refining family with a uniform **positive lower** bound on the full lattice gap in physical units, with $D$ ticks per physical unit, requires $D\ge c\sqrt b/\log b$. The local version requires control of the neutral observations in these growing supports. The bound is consistent with the much faster growth of $D$ expected in asymptotically free scaling.
