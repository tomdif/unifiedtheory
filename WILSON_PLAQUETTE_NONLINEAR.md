# Nonlinear functions of collective Wilson plaquette sums

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Gradient estimate](WILSON_GRADIENT_GRAM.md) · [Finite checks](scripts/wilson_plaquette_nonlinear.py) · [Record](data/wilson_plaquette_nonlinear.json) · [Full covariance limit](WILSON_PLAQUETTE_LIMIT.md) · [Box variance argument](WILSON_DIRICHLET_VARIANCE.md) · [Moments](WILSON_MARKED_RECTANGLES.md)

Use the prescribed reference cubes and all the hypotheses of [the covariance limit, §1](WILSON_PLAQUETTE_LIMIT.md#1-statement-and-inputs). We can compare a fixed number of linear statistics to the **entire distant link record**, even when a statistic uses a macroscopic number of faces. The dependence tends to zero in total variation for every fixed number of real statistics. This includes arbitrary thresholding and other discontinuous tests. [A quantitative argument](WILSON_GROWING_RANK.md) allows the rank to grow. [A separate transfer estimate](WILSON_RARE_BAND.md) covers rare observations on thin slabs with stationary variance normalization.

## 1. Two forms of decoupling

Let $w^1,\ldots,w^k$ be deterministic real orthonormal coefficient vectors on faces, $k$ fixed. Write $S$ for the union of their supports, $X_f=b(1-W_f)$ and
$$
        Y_a=\sum_f w^a_f(X_f-\mathbb E X_f),\qquad a=1,\ldots,k.
$$
The vectors and their supports may change with the mesh. Let $\mathcal E$ be the information in **all links** at quotient distance at least $d_n\to\infty$ ticks from $S$, measuring the minimum distance of vertices. This can be a vanishing physical distance. Write $\mu_{\mathcal E}$ for the conditional law of $Y$ and $\mu$ for its ordinary law.

Let $P=P_n$ project onto discrete curls on the periodic cube. With three independent standard real Gaussian vectors $\xi_c$ on faces define the centered quadratic statistics
$$
     Z_a(P)=\frac12\sum_{c=1}^3\sum_f w_f^a
                \left[(P\xi_c)_f^2-P_{ff}\right].
$$
For any fixed $k$ we prove, uniformly in the weights,
$$
  \boxed{\displaystyle \mathbb E\, W_2^2(\mu_{\mathcal E},
                        \mathcal L(Z(P)))\longrightarrow0.}           \tag{1}
$$
Here $W_2^2$ is the minimum expected squared Euclidean distance over couplings. The expectation in (1) averages over the exterior. No estimate on the worst boundary value is asserted.

For every fixed $k$ we also prove
$$
       \boxed{\displaystyle \mathbb E\|\mu_{\mathcal E}-\mu\|_{\rm TV}
                             \longrightarrow0.}                    \tag{2}
$$
Use the supremum over tests bounded by one in absolute value as the norm. The centered scaling and orthonormalization in the definition of $Y$ do not restrict (2). Any list of real linear statistics of rank at most $k$ on $S$ is an affine image of such a vector supported on $S$. Contraction under measurable maps applies even if the coefficients are ill-conditioned.

## 2. Projecting out what the boxes cannot explain

Fix an integer $L\ge3$. Use the packings and forest coordinates of [the Dirichlet calculation, §§2–5](WILSON_DIRICHLET_VARIANCE.md#2-boxes-and-the-boundary-condition). Let $Q\le P$ be the direct sum of the Dirichlet curl projections. For a real weight $w$ put
$$
      g_Q(w)=\tfrac32\operatorname{Tr}(Q D_w Q D_w),
                       \qquad D_w=\operatorname{diag}(w).
$$
By (4) there and translation averaging, choose a single translated packing with
$$
       0\le\sum_a(g_P(w^a)-g_Q(w^a))\le C k(1/L+L/n).             \tag{3}
$$
Only boxes with an active **variable** face need be retained. Discarding all other boxes leaves every $g_Q(w^a)$ unchanged. Freeze the links outside the retained interiors, with information $\mathcal B$. All links in each retained interior are within $O(L)$ of an active face. Thus $\mathcal E\subset\mathcal B$ for all sufficiently large $n$ at this fixed $L$.

Given $\mathcal B$, the box interiors are independent. In each box take the local part of $Y$ and do the following separately in each coordinate. For a good gauged boundary, restrict to the coordinate ball used in the Dirichlet proof. Under the conditional distribution on that ball subtract the orthogonal projection onto the affine functions of the rescaled free coordinates. Extend the residual by zero off the ball and set it to zero everywhere for a bad boundary. Denote the vector so obtained by $R_j$ for box $j$ and write $R=\sum_j R_j$.

The conditional mean of $R_j$ is zero. Its inner product with the original local part is exactly its squared norm, including the probability of the ball. Fixed faces contribute only conditional constants. By conditional independence and [the local quadratic limit (3)](WILSON_DIRICHLET_VARIANCE.md#4-removing-the-linear-term),
$$
 \mathbb E\|Y-R\|^2=\mathbb E\|Y\|^2-\mathbb E\|R\|^2,\qquad
       \mathbb E\|R\|^2=\sum_a g_Q(w^a)+o_L(1).                  \tag{4}
$$
Here $o_L(1)\to0$ during refinement for each fixed $L$. The local estimate is uniform on the unit ball of the finite coefficient space, so its error in each box is bounded by a vanishing constant times the local sum of squared weights. The probability of a bad boundary tends to zero uniformly in the location. Summing uses total squared weight $k$, regardless of the number of boxes. By [the full operator estimate](WILSON_PLAQUETTE_LIMIT.md#1-statement-and-inputs), $\mathbb E\|Y\|^2=\sum_a g_P(w^a)+o(1)$.

## 3. Conditional coupling

In each retained box couple $R_j$ to the corresponding Gaussian quadratic for $Q_j$, independently given $\mathcal B$. Here are details giving the required small squared error.

On a good boundary and inside the chart the rescaled free variable has a density converging in $L^1$ to the fixed normal density of the Dirichlet calculation, with bounded moments of every fixed order. Use the common part of the two densities for an exact match and sample the residual densities on the complement. This can be done measurably in the boundary by taking the pointwise minimum and normalizing the two remainders when necessary. The mismatch probability tends uniformly to zero at fixed $L$. The exact affine part, including any diverging linear term, disappears under the regression. The remainder converges in squared mean to the quadratic polynomial minus its Gaussian affine projection. This follows from the fourth-moment Gram matrix calculation there and the Taylor error, with higher moments controlling mismatches by Cauchy–Schwarz. The linear part of the Gaussian projection is zero by parity. Pushing the matched normal through the box curl gives three Gaussian colors with projection $Q_j$. Off the chart or on bad boundaries use a fresh independent Gaussian. These exceptional branches have vanishing averaged probability. In every case the Gaussian marginal given the frozen links is the same.

Every difference has conditional mean zero. The squared errors thus add over boxes. The same uniformity on bounded local coefficient sets as in (4) yields a coupling with
$$
               \mathbb E\|R-Z(Q)\|^2=o_L(1).
$$
Add an independent Gaussian with projection $P-Q$ in each color to the underlying Gaussian with projection $Q$. The resulting full Gaussian has projection $P$ and is independent of $\mathcal B$ in distribution. The cross covariance of the two linear Gaussian fields is $Q$, so Wick's rule gives
$$
        \mathbb E\|Z(P)-Z(Q)\|^2=\sum_a(g_P(w^a)-g_Q(w^a)).
$$
The triangle inequality, (3) and (4) bound the averaged conditional squared transport cost by $C k(1/L+L/n)+o_L(1)$. The Gaussian marginal is the same for every frozen configuration, so it is unchanged when conditioning on $\mathcal E$ alone. Take the refinement limit and then $L\to\infty$ to prove (1).

The same argument for an arbitrary finite matrix $A$ of real weights, even with a growing number of rows, gives an averaged squared cost at most $o(1)\|A\|_{\rm HS}^2$. Indeed use (3) with the total squared coefficient norm replacing $k$, and couple each **whole** local chart once, using the same Gaussian coordinates for every output. Orthogonality of different outputs is unnecessary when adding the individual squared errors. This extension concerns the transport bound. For the following total variation argument the output dimension stays fixed.

## 4. Uniform smoothing of the conditional laws

Give each unit quaternion link its round metric. Write $D_i$ for the three invariant derivatives on each link, multiplied by $b^{-1/2}$, with $i$ ranging over the link and the color. Take $D$ to be their vector, $V=b\sum_f(1-W_f)$ and
$$
   \mathcal L=\sum_i [D_i^2-(D_iV)D_i],\qquad
   M_{ac}=\sum_i D_i Y_a\,D_i Y_c.
$$
The derivatives may be taken on the full torus. In any expression multiplied by $D_iY_a$ the link indexed by $i$ cannot belong to the distant record. We use the following [Gram matrix estimate](WILSON_GRADIENT_GRAM.md) for orthonormal rows.
$$
 \lim_{\delta\downarrow0}\limsup_n\sup_w
                  \Pr\{\lambda_{\min}(M)\le\delta\}=0 .            \tag{5}
$$
This estimate is for each fixed $k$. We do not use an inverse-moment bound.

### Integration by parts with constants independent of volume

Each link lies in six faces. By the bounded first moment of $X_f$, the squared-gradient estimate and deterministic Hessian bound are
$$
       \mathbb E|D Y_a|^2\le C,\qquad \sum_{i,j}|D_iD_j Y_a|^2\le C.
$$
For the first estimate a derivative of a real trace is a component of the imaginary part of its transported unit quaternion, of squared length at most $2(1-W_f)$. Apply Cauchy–Schwarz over incident faces. In the second estimate both factors of $b^{-1/2}$ cancel $b$, the face derivatives are bounded, and only pairs of links on the same face occur. Sum the resulting bound by squared weights.

We also have $\mathbb E|\mathcal L Y_a|^2\le C$. Here are the details to keep track of the number of links. For a real smooth function $f$, Haar integration by parts with the Wilson density gives
$$
 \mathbb E(\mathcal L f)^2
  = \sum_{i,j}\mathbb E(D_jD_i f)^2
           -\sum_i\mathbb E[D_i f\, [D_i,\mathcal L] f].
$$
The invariant sum of squares on a link commutes with its invariant derivatives, by antisymmetry of the structure constants, and different links commute. Hence
$$
 [D_i,\mathcal L]f=-\sum_j(D_iD_jV)D_jf-\sum_j(D_jV)[D_i,D_j]f.
$$
The Hessian of $V$ has bounded entries and a bounded number of nonzero terms per row and column. Each $|D_j V|\le C\sqrt b$, and brackets on the same link have structure coefficients $O(b^{-1/2})$ in the scaled frame. The second term in the expectation is therefore bounded in absolute value by $C\mathbb E|Df|^2$. Apply this with $f=Y_a$.

### A cutoff on the derivative matrix

For fixed $R$ large and $\delta>0$ small take a smooth cutoff $0\le\psi(M)\le1$, equal to one for $\operatorname{tr}M\le R$ and $\lambda_{\min}(M)\ge\delta$, supported where $\operatorname{tr}M\le 2R$ and $\det M\ge\delta^k/2$ on the positive cone. One can take a product of smooth cutoffs in the trace and determinant. By (5) and the gradient estimate,
$$
 \lim_{R\to\infty}\lim_{\delta\downarrow0}\limsup_n\sup_w
                   \mathbb E(1-\psi)=0 .                         \tag{6}
$$
Set $B(M)=\psi(M)M^{-1}$, extended by zero at singular matrices. On the positive cone $B$ and its first derivatives are bounded by constants depending only on $R,\delta,k$. For each output $a$ put $A_i=\sum_c B_{ac}D_iY_c$. Then for smooth tests of $Y$,
$$
 \sum_i A_i D_i\phi(Y)=\psi\,\partial_a\phi(Y),\qquad
 \sum_i(D_i A_i-A_i D_iV)
      =\sum_c B_{ac}\mathcal L Y_c+\sum_{i,c}(D_i B_{ac})D_iY_c .
$$
The rightmost expression is bounded in $L^1$ by $C_{R,\delta,k}$. For the second sum use $|DM_{ac}|\le C(|DY_a|+|DY_c|)$ by the Hessian bound and Cauchy–Schwarz. Only links in the support of $Y$ contribute to this divergence. Thus integration by parts is valid conditionally given the exterior, and the expectation of the conditional absolute divergence has the same bound.

For clarity let $\lambda_{\mathcal E}$ be the conditional law weighted by $\psi$, without renormalizing. Its distributional first derivatives are finite signed measures, whose expected total variation norms are at most $C_{R,\delta,k}$ by the preceding identity. This follows directly by fixing the exterior links in the product integral and integrating the interior variables by parts. The conditional normalizer is independent of these variables. For a translation by $h\in\mathbb R^k$ it follows that
$$
   \mathbb E\|\tau_h\lambda_{\mathcal E}-\lambda_{\mathcal E}\|_{\rm TV}
       \le C_{R,\delta,k}|h|.
$$
Integrate the derivative along the segment first on smooth compactly supported tests, which suffice for the total variation of finite Borel measures. The omitted measure has expected mass $\mathbb E(1-\psi)$. Therefore for a smooth probability mollifier $\rho_\epsilon$ supported in the ball of radius $\epsilon$,
$$
    \mathbb E\|\rho_\epsilon*\mu_{\mathcal E}-\mu_{\mathcal E}\|_{\rm TV}
     \le 2\mathbb E(1-\psi)+C_{R,\delta,k}\epsilon.                 \tag{7}
$$
This also bounds the unconditional smoothing cost by convexity.

Finally (1) and the triangle inequality imply $\mathbb E W_2^2(\mu_{\mathcal E},\mu)\to0$, since the conditional couplings also give an unconditional coupling. For fixed $\epsilon$, convolution of any test bounded by one with the reflected mollifier has Lipschitz constant $\le C_k/\epsilon$. Thus the expected distance in total variation between the two smoothed laws tends to zero. Use (7), then take $\epsilon$ small with the cutoffs fixed and remove the cutoffs by (6). This proves (2).

In fact one can replace $\mu$ in (2) by the cutoff-dependent Gaussian quadratic law $\mathcal L(Z(P))$. Apply the same argument to $Z(P)$ on standard Gaussian space using the Gaussian version of (5) in [the Gram estimate, §6](WILSON_GRADIENT_GRAM.md#6-gaussian-comparison). Its Hessian is block diagonal with three blocks $P D_{w^a}P$, of squared Hilbert–Schmidt norm at most three in total. The expected squared gradient norm is this same sum of squared matrix norms. The Gaussian generator $\Delta-\xi\cdot\nabla$ acts by $-2$ on each centered quadratic, so its $L^2$ bound follows from Wick's formula. These facts give (7) for the Gaussian target with no conditioning. For the smoothed comparison use (1) directly. This is a statement about the distribution of **quadratic functions** of Gaussian coordinates, which can be non-Gaussian.

## 5. Consequence for a macroscopic slab

Use a slab of width $r$ ticks with $n-2r\to\infty$. Let $F$ be a centered function of **any fixed number of real plaquette sums** on the slab. The sums, the measurable function and the width may all vary with $n$. Suppose the squares $|F|^2$ are uniformly integrable along the sequence. This holds in particular for all tests bounded by a common constant. Then for $\theta_n\ge0$ tending to zero in tick units,
$$
          \boxed{\displaystyle \nu_F(E\le\theta_n)\to0 .}          \tag{8}
$$
For tests bounded by a common constant, convergence is uniform over the tests and all their coefficients. For a relative bound on the variance fraction it suffices to impose uniform integrability **after** normalizing the centered readings to unit ordinary variance.

Indeed (2) gives $\|\mathbb E[F\mid\mathcal E]\|_2\to0$ for bounded $F$, since the conditional mean is bounded by the supremum norm times the conditional total variation distance and that distance is at most two. For uniformly integrable squares, truncate, center again and use $L^2$ contraction. Choose the separating gap as in [the spectral argument](WILSON_PLAQUETTE_LIMIT.md#4-consequences-for-arbitrary-separated-linear-readings). The reflected copy belongs to the exterior information and has the same ordinary norm. Cauchy–Schwarz bounds the reflected pairing by $\|F\|_2\|\mathbb E[F\mid\mathcal E]\|_2$. The exponential cost on the band is bounded, proving (8).

Even without (5), (1) gives this conditional mean conclusion for Lipschitz tests of a vector of scaled centered prices with $\operatorname{Lip}(F)\|A\|_{\rm HS}$ bounded, including growing output dimension. The averaged squared transport error bounds the squared conditional mean fluctuation after multiplication by $\operatorname{Lip}(F)^2$. The ordinary variance is bounded by the same Lipschitz and coefficient budget using [the covariance bound](WILSON_PLAQUETTE_LIMIT.md#1-statement-and-inputs).

In particular a single arbitrary threshold, or a Boolean combination of a fixed number of threshold tests, cannot carry positive limiting absolute weight in the band. An unrestricted function of the entire cut can use an increasing number of independent statistics with no Lipschitz control. [Growing Boolean tests](WILSON_GROWING_TESTS.md) and [sparse raw link data](WILSON_SPARSE_LINKS.md) give further examples. General cut observations, renormalizations with unbounded ordinary variance and a common positive physical mass remain open.
