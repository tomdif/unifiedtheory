# Reflection positivity controls the size of six color vectors by their spatial oscillation

29 December 2026 · Proof for review · [Flow window](WILSON_REFLECTION_FLOW_WINDOW.md) · [Use in the chart induction](WILSON_EXTENDING_THE_CHARTS.md)

## 1. A rank estimate

Let $X=(X_i)_{i\in I}$ consist of six real three-vectors, indexed by the two-element subsets of four axes. Use the Gram matrix $G_{ij}=X_i\cdot X_j$ and $N=\operatorname{tr}G=|X|^2$. If $i,j$ share one axis, write $i\sim j$ and count each unordered pair once. Define the following quadratic scalars $P$:
$$
         G_{ij}\quad(i<j),\qquad
                      G_{ii}-G_{jj}\quad(i\sim j).
$$
We have
$$
                      N^2\le 12\sum_P P(X)^2.                       \tag{1}
$$
Indeed $\operatorname{tr}G^2\ge N^2/3$ since $G$ has rank at most three. Subtracting $N^2/6$ gives
$$
      N^2/6\le 2\sum_{i<j}G_{ij}^2+
                                      \sum_i(G_{ii}-N/6)^2.
$$
The last variance is $1/6$ times the sum of squared differences over all unordered pairs. The three missing pairs are complementary. Join each by a two-edge path through a shared neighbor and use $(a+b)^2\le2(a^2+b^2)$. Even bounding the extra charge to any edge by six gives coefficient $7/6<2$ on the included pairs. This proves (1).

## 2. An oscillation inequality

Suppose on a translation invariant lattice law we have bounded local readings $X(z)$ with the following covariance property. The Gram matrix is a translate of one local function of a cube centered at $z$. Under any coordinate or permutation reflection, it transforms by the signed permutation of two-forms on its indices and reflection of its argument. A common orthogonal transformation of the six color vectors, possibly depending on the field, is immaterial. We require reflection positivity on the positive half-space in the mirrors used below.

For each $P$ choose a reflection and a reflected center $z_P$ such that $P$ is odd under the reflection on indices. For $G_{ij}$ flip an axis in exactly one of $i,j$. For the diagonal difference exchange the two axes not in the intersection of $i,j$. The latter map is reflection in a diagonal plane with normal the difference of two coordinate vectors. Choose the plane at integer height with the cube about $z$ strictly to one side. This can be done with $|z-z_P|_\infty$ at most a fixed multiple of the side of the cube. Define
$$
       \delta_P=\inf_{O\in O(3)} |X(z)-O X(z_P)|,
$$
using one rotation or reflection on all six vectors. For $p=4m+4$, $m$ a nonnegative integer, we claim
$$
         \boxed{\displaystyle
             \||X(z)|\|_p\le C_p \max_P\|\delta_P\|_p.}              \tag{2}
$$
The constant is independent of the bound on the readings, the coupling and the cube sizes.

For $W_P=N^m P(X)$, reflection positivity gives
$$
       \mathbb E[W_P(z) W_P(z_P)]\le0,\qquad
       \|W_P(z)\|_2^2\le \tfrac12\|W_P(z)-W_P(z_P)\|_2^2
$$
since the actual reflected test is $-W_P(z_P)$ and the norms are equal by translation invariance. Subtract the homogeneous polynomials after a common alignment. Taking the infimum gives
$$
  |W_P(z)-W_P(z_P)|\le
        C_p (|X(z)|+|X(z_P)|)^{p/2-1}\delta_P .
$$
Multiply (1) by $N^{2m}$ and take expectations. By the preceding bounds and Hölder,
$$
 \mathbb E|X(z)|^p\le C_p\ \||X(z)|\|_p^{p-2}
                                     \max_P \|\delta_P\|_p^2 .
$$
This proves (2) including the zero case. Uniform estimates at the indicated powers imply estimates at all smaller positive orders by monotonicity.

## 3. A Wilson reading with the required symmetry

Use a periodic Gibbs state of the isotropic four-dimensional $SU(2)$ Wilson model on $\mathbb Z^4$. We use the [periodic mirror argument](WILSON_PERIODIC_MIRRORS.md#1-claim-and-scope) for the two mirror families and translation invariance. We make no assertion of diagonal positivity for a general finite periodic rectangle.

In a cube centered on $z$, use a small rooted open Coulomb chart and a symmetry-preserving cutoff on its link and primitive magnitudes, with zero reading off the chart. For $r=2^t\ge1$ choose an odd side comparable to $r$ with sufficiently large fixed multiplicative room for the [compact kernel](WILSON_SMOOTH_LINK_SHELLS.md#1-filters). For $\mu<\nu$ use
$$
    X_{\mu\nu}(z)=\frac{r^2}{4}
       \sum_{\alpha,\beta\in\{0,1\}}
       (d M_t a)_{\mu\nu}(z-\alpha\hat\mu-\beta\hat\nu).             \tag{3}
$$
Under a coordinate reversal a positive link becomes a negative link, whose log is minus the original log. The open differential, orthogonal projection and inverse Laplacian are natural for this oriented action, including the shifts of bases. The convolution $M_t$ is a polynomial in the scalar lattice Laplacian on each cell orientation in the interior and respects the action. The four bases in (3) close the list under signs about the vertex. By uniqueness of the rooted chart, the Gram entries have exactly the prescribed transformation under changes of axes. Choose the root at the center. A change of that root conjugates all entries by one group element. Thus (2) applies. The individual readings for fixed parameters are bounded local functions because of the cutoff.

The obstruction to a nonzero constant tensor in this argument is specific to a small color dimension. If six independent orthonormal colors are available, their Gram matrix is identity and the right side of (1) vanishes. Reflection positivity alone would not exclude such a tensor by these tests.

