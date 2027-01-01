# Uniform exclusion for sums of readings on overlapping Wilson rectangles

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Conditional density estimate](WILSON_GRAPH_EXCLUSION.md#2-the-actual-conditional-products) · [Internal path signs](WILSON_PATH_SIGN.md) · [Checks](scripts/wilson_path_sign.py)

One sign under one link motion cannot cover a sum over many shapes and positions. For axis-aligned rectangles we can instead control the ordinary variance from below, even if the coefficients depend on the cutoff. The key geometric fact is that each pair of distinct rectangles has an entire side of one rectangle absent from the other. There need not be any side private to a rectangle against the **whole** collection.

The [straight-segment proof](WILSON_STRAIGHT_SEGMENTS.md) extends suppression to sums of functions of three rectangles at a time. The [four-trace formula](WILSON_RECTANGLE_ALGEBRA.md) recovers a microscopic plaquette after a transfer step.

## 1. Statement

Take $M\ge1$ distinct unoriented axis-aligned rectangles on the periodic spatial cut of the stationary isotropic $SU(2)$ Wilson transfer. All periods are at least three. Each side has length at least $L$ ticks and strictly less than half its coordinate period. Use one holonomy $H_i$ per rectangle, with a fixed base point and orientation. For each take an arbitrary square-integrable class function $f_i$ on $SU(2)$, possibly cutoff dependent. It may include any coefficient. Write
$$
     T=\sum_{i=1}^M f_i(H_i),\qquad G=T-\mathbb E T ,
     \quad \beta=e^{-L/(4b+1)},\qquad
     \delta=\frac{1+\beta}{(1-\beta)^3}-1 .
$$
If $M\delta\le1/4$, then
$$
 \boxed{\displaystyle
   \|PG\|_\pi^2\le 2M\delta^2\|G\|_\pi^2,\qquad
   \|\Pi_{E_*}G\|_\pi^2
          \le 2 e^{2aE_*}M\delta^2\|G\|_\pi^2 .}                 \tag{1}
$$
Here $b$ is the plaquette coefficient, $a$ the tick and $\pi$ the stationary law. The class functions can be nonlinear and need no uniform bound. Coincident geometric rectangles are combined before counting. Changing the base point conjugates the holonomy, and inversion on $SU(2)$ preserves its conjugacy class.

On an ordinary four-dimensional **periodic Wilson torus** the rectangles may use **all four directions**, including time. Let $\mathcal O$ be the sigma field of all spacetime links outside the union of the rectangle edges. For the ordinary Wilson law on this torus the same hypothesis gives
$$
          \boxed{\displaystyle
              \|\mathbb E[G\mid\mathcal O]\|_2^2
                        \le2M\delta^2\|G\|_2^2 .}                \tag{2}
$$
In particular the squared correlation with any square-integrable reading supported off the union is at most $2M\delta^2$. This conclusion concerns ordinary correlations. The spectral version (1) uses the stationary time cylinder.

## 2. An estimate from a single side

Subtract the probability Haar mean of each $f_i$, which does not change $G$, and put $u_i=\|f_i\|_{L^2(\mathrm{Haar})}$. Choose one entire side of rectangle $i$. Condition on every other link. On the stationary cylinder also retain the two neighboring cuts and use the temporal-gauge representation of [the conditional law](WILSON_PATH_SIGN.md#1-the-orbit-and-the-conditional-law).

Two different links on this straight side cannot belong to a common plaquette. The conditional law is thus a product of tilted Haar laws of strengths at most $6b$. Fixed intervening multipliers and link inversions do not affect the Fourier norm bounds. By [the conditional product calculation (2)](WILSON_GRAPH_EXCLUSION.md#2-the-actual-conditional-products) the density of $H_i$ relative to Haar differs from one by at most
$$
       \sum_{\ell\ge1}(\ell+1)^2\beta^\ell=\delta.
$$
This applies also on the four-torus by the same six-plaquette calculation. Calling the retained data $\mathcal R_i$, we have pointwise
$$
 |\mathbb E[f_i(H_i)\mid\mathcal R_i]|\le\delta u_i,\qquad
 (1-\delta)u_i^2\le\mathbb E[|f_i(H_i)|^2\mid\mathcal R_i]
                                      \le(1+\delta)u_i^2 .       \tag{3}
$$

## 3. A uniform bound on cancellations

Associate to each side its full coordinate line, given by the running direction and the fixed transverse coordinates. Each rectangle has four different lines. The set of four lines determines its coordinate plane, its transverse position and both pairs of endpoints. Between each pair of endpoints the shorter interval is unique by the strict half-period assumption. Hence distinct rectangles have distinct line sets, of equal size. For $i\ne j$ there is a line of $i$ absent from $j$. Its side shares no link with rectangle $j$, even if the rectangles intersect in vertices.

Choose this side for (3) separately for each pair. The second reading is measurable in the retained data, so
$$
    |\mathbb E[f_i(H_i)\overline{f_j(H_j)}]|
                         \le\delta\sqrt{1+\delta}\,u_i u_j .
$$
Use $(\sum_i u_i)^2\le M\sum_i u_i^2$ for the off-diagonal terms and for the squared mean. It follows that
$$
 \begin{aligned}
   \|G\|_2^2
   &\ge [1-\delta-(M-1)\delta\sqrt{1+\delta}-M\delta^2]\sum_i u_i^2\\
   &\ge (1-2M\delta)\sum_i u_i^2\ge \tfrac12\sum_i u_i^2 .        \tag{4}
 \end{aligned}
$$
Here $\delta\le1/4$. This lower estimate is what allows arbitrary signed or complex linear combinations.

By the tower property, each uncentered reading conditioned on the preceding cut, or on $\mathcal O$ in the torus case, has absolute value at most $\delta u_i$. The squared norm of the sum is at most $M\delta^2\sum_i u_i^2$. Subtracting its ordinary mean only decreases this norm. Equation (4) proves (2) and the first part of (1). The second follows from the spectral theorem.

## 4. The physical limit

In a fixed physical box with tick $a$ there are at most $O(a^{-5})$ distinct spatial rectangles or $O(a^{-6})$ spacetime rectangles, by counting initial points and the two integer lengths. Fix a positive lower physical side length $\ell$ and take $L\ge\ell/a$. If $\log(1/a)/b\to\gamma\in(0,\infty)$, then $\delta=O(e^{-L/(4b+1)})$. The bounds go to zero faster than any power of $a$, uniformly over this entire linear span, at each fixed physical volume. An ordered volume limit of these zero bounds remains zero.

For instance a linear combination of the differences of bare rectangle traces in two planes is covered, even with arbitrary smearing coefficients across locations. For a reflected pairing in separated regions on the four-torus, the reflected reading is supported off the union and has the same ordinary norm. Thus every sequence in this span with bounded ordinary variance has vanishing such pairing. This does not assert that all orientation witnesses are sums of single-rectangle functions. Joint functions of multiple holonomies, products on dense grids, smoothed observables and sequences normalized by a diverging ordinary norm require separate estimates. No density result identifying this span with the reconstructed field space is assumed.

The [checks](scripts/wilson_path_sign.py) enumerate periodic rectangle lines and verify the variance constants. The conditional Fourier input and the operator arguments are analytic.
