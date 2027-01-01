# A form estimate for a gauge-covariant matrix vanishing at flat data

27 December 2026 · Proof for review · [Signed curvature](WILSON_SIGNED_COARSE_CURVATURE.md) · [Local factorization](WILSON_MATRIX_ENERGY_LIFT.md) · [Gradient consequence](WILSON_GRADIENT_INVERSE_COST.md)

## 1. Reduction to a signed first variation

Use the law and period assumptions of [the coarse curvature bound](WILSON_SIGNED_COARSE_CURVATURE.md). Work with four adjoint vectors $a_i(x)$ per final vertex $x$, meaning the link variables of a tangent test assigned to their **terminal** vertex. Thus $\sum_i\mathcal D_V(a_i)=\|D_V a\|^2$ for [the difference operator](WILSON_COVARIANT_VELOCITY.md#2-substituting-parallel-transports).

Suppose that a real matrix $R(V)$ on these arrays, with $3$ by $3$ entries, satisfies the following. Assume the hypotheses also on all larger rectangular repetitions of the periods with the same polynomial constants.

1. It is translation covariant, gauge covariant in the two vertex frames and $R(1)=0$. On repeated data applied to a repeated vector its result is repeated from the smaller period.
2. Its entries and their data derivatives of orders one and two in unit link directions obey bounds
$$
  |\partial_{z_1}\cdots\partial_{z_k} R_{xi,yj}|
             \le P\exp[-\operatorname{diam}(x,y,z_1,\ldots,z_k)/P],
                              \qquad k=0,1,2 .                       \tag{1}
$$
Use exponential coordinate derivatives at the field in question. Any bounded shift between assigned vertices and the initial points in the derivative indices is harmless.

Then for $0<\epsilon\le1$ there exist weights, independent of $a$, such that
$$
 \boxed{\begin{aligned}
             |\langle a,R(V)a\rangle|&\le
                  \epsilon\|D_V a\|^2+\sum_x W_x\sum_i |a_i(x)|^2,\\
             0\le W_x&\le P,\qquad
           \mathbb E\exp\left(\frac{\epsilon b W_x}
                                           {P\log^2(2b)}\right)\le 2 .
 \end{aligned}}                                                       \tag{2}
$$
Constants may depend on the polynomials in (1). A proof using the **absolute** first variation of the matrix entries would have a $b^{-1/2}$ cost in place of $\log^2(2b)/b$ for fixed $\epsilon$.

## 2. Taylor expansion in a separate frame at each row

Use a larger repetition of the torus, repeating $V,a$ exactly. Divide all form sums there by the number of copies. At each fixed row $x,i$ choose the ordered-path frame based at $x$ on a cover cube of radius $m$ about $x$, embedded in this larger torus with periods at least $8(m+1)$. Use the rotation $B_z$ equal to the product of $V$ along the ordered path from $x$ to $z$, and extend the rotations arbitrarily outside the cube. Write $V'$ for the transformed data. For incidences in the cube the paths have length $O(1+d(x,z))$ and at most $O((1+d(x,z))^2)$ elementary face moves compare the two paths giving one transformed link. Therefore
$$
        |1-V'_{z,l}|
          \le C(1+d(x,z))^2
                    \sum_{f\ {\rm within}\ d(x,z)+2\ {\rm of}\ x}|1-V_f| .
                                                                        \tag{3}
$$
Use the cover for this sum. The paths, including the one additional edge, can be reordered inside this box. Count repeated occurrences with the polynomial factor. The corresponding entry of the form has vectors $a_i(x)$ and $\operatorname{Ad}_{B_y}a_j(y)$ against $R(V')_{xi,yj}$.

Interpolate each $V'$ link from identity by a shortest arc, with log of norm at most $\pi|1-V'|/2$. Taylor-expand the **matrix entry alone** to first order, and use (1) on the integral second derivative. The linear term may use $\operatorname{Im} V'$ in place of the log since their difference is at most $C|1-V'|^2$. Entries with $y$ outside the inner cube of radius $m/2$, and derivatives on any link outside that cube, can be bounded with no Taylor smallness by (1) and the bounded arcs. Their total form contribution is at most
$P e^{-m/P}\sum_{x,i}|a_i(x)|^2$ after division by the repetition count, in original-site notation. After using (3), the remaining error is bounded in absolute form by
$$
      \sum_x Q_x\sum_i |a_i(x)|^2,\qquad
      Q_x=P\sum_z e^{-d(x,z)/P}\sum_{f\ {\rm at}\ z}|1-V_f|^2 .       \tag{4}
$$
Here and below the polynomial in such an envelope may be increased. For clarity, the second derivative estimate gives a factor exponential in the joint diameter of $x,y,z_1,z_2$. Replace $|1-V'_{z_1}||1-V'_{z_2}|$ by half the sum of squares. In (3) squared, Cauchy costs a polynomial in the diameter. Reserve part of the exponential for the distances $x,y$ to each individual face, and sum the remaining powers over all indices, including any images of a given site. Apply $2|a_i(x)||a_j(y)|\le |a_i(x)|^2+|a_j(y)|^2$. These operations prove (4). In particular $Q_x$ is bounded by a polynomial and $\mathbb E\exp(bQ_x/P)\le2$ by the [stack moment](WILSON_STACK_ENERGY_MOMENTS.md#3-one-exponential-inequality-including-the-transformed-variables).

## 3. Structure of the linear terms

For the linear contribution at $z,l$ set $u=\operatorname{Im}V'$. The sum of $u$ along each ordered frame path is zero up to a quadratic error since the transformed path product is identity. Here and below the discrepancy between the imaginary part of a word and the signed sum of the imaginary parts is at most $C(\sum|1-V'|)^2$ by telescoping unit quaternion products. The loop formed by the path to $z$, the edge $z,l$, and the reverse path from its endpoint is an oriented sum of at most $C(1+d(x,z))^2$ elementary boundaries. Thus $u_{z,l}$ is, to that order, the corresponding signed sum of
$$
               \operatorname{Ad}_{B_r} \operatorname{Im}V_f ,
                                   \qquad f \text{ based at } r .
$$
Indeed $d u$ on a face equals its transformed imaginary part up to the same quadratic error. By (3) and the exponential derivative bound all these quadratic costs are covered by (4) with a larger polynomial. All paths used here are inside the embedded box for $m$ large.

The first derivative of $R_{xi,yj}$ at identity acts on the two test vectors and the field increment as an invariant trilinear form on $\mathbb R^3$. Constant gauge rotations fix identity, and the adjoint action is the full rotation group. Such a form is a scalar multiple of the scalar triple product. For a direct proof the half turns about the axes require all three coordinate indices to occur once. Signed permutations with determinant one then require the alternating signs. Consequently the terms that remain are deterministic multiples of
$$
  (\operatorname{Ad}_{B_r}\operatorname{Im}V_f)\cdot
                   (a_i(x)\times\operatorname{Ad}_{B_y}a_j(y)).         \tag{5}
$$
Their coefficient absolute sums, also weighted by an exponential in the maximum distance between the three sites with sufficiently small inverse-polynomial rate, are bounded by $P$ at each site. This includes path multiplicities and the sums over $z,l$ by (1).

Replace both vectors in (5) by the corresponding $\operatorname{Ad}_{B_r}a_i(r),\operatorname{Ad}_{B_r}a_j(r)$. By telescoping the two factors the discrepancy uses one difference of transported test vectors and one endpoint value. Bound the difference by the sum of covariant link differences on the frame paths, including the return through $x$ when needed. If the elementary term has coefficient $c$, the bound after this telescoping uses
$$
  |c|\,|D_V a|\,|\operatorname{Im}V_f|\,|a_{\rm end}|
       \le |c|\left(s |D_V a|^2+
                         \frac{|1-V_f|^2}{4s}|a_{\rm end}|^2\right).
$$
Here each occurrence is at a specified path edge. The coefficient sum over all occurrences at any given edge is polynomial. Indeed given its location, the possible origins at maximum distance $d$ from any of the involved sites cost at most polynomially in $1+d$, paid by the exponential in the diameter. Choose $s=\epsilon/P_1$ sufficiently small to cost at most $\epsilon\|D_V a\|^2/2$ in total. The rest is bounded by (4) with the weight $P_2 Q_x/\epsilon$. To retain a polynomial upper bound independent of $\epsilon$, for $|1-V_f|>s$ one can instead use the original two triple products and pay $C |1-V_f|$ times endpoint squares. This price is bounded by both an absolute constant and $C |1-V_f|^2/s$. The weights from the two cases therefore have both required bounds.

## 4. Returning to the original torus

After replacement the rotations cancel, and the terms are multiples of
$\operatorname{Im}V_f\cdot(a_i(r)\times a_j(r))$. At fixed $i,j$ and orientation, each base vertex $r$ has the same coefficient by translation covariance of the derivative at identity and consistent ordered paths. If a sign reverses in the chosen face representation, use the negative coefficient for the linear boundary. Use elementary faces based at their canonical positive origins. In particular the coefficients are independent of the field and bounded by $P$. Apply [the signed curvature bound](WILSON_SIGNED_COARSE_CURVATURE.md#1-result-and-setup) on the **original** torus with allowance $\epsilon/P_3$, choosing $P_3$ large enough for the remaining half of the derivative budget. These bounds can be taken simultaneously for all coefficients just described, by using the finite list of forms with unit coefficients and multiplying their bounds by the uniform coefficient bound. They therefore do not depend on the size of the repetition.

All sums after division by the number of copies now have bounds on the original torus, with weights independent of $m$ by the exponential envelopes and the preceding finite list. The terms $P e^{-m/P}\|a\|^2$ tend to zero, giving (2) after summation of the weights by Jensen. No probabilistic estimate was applied to an artificially repeated field as if it were a larger random Wilson sample.

This argument relies both on the signed curvature estimate and on $R(1)=0$ as a matrix. A mere inequality tested at a single constant vector at flat data would not give the asserted first-variation structure.
