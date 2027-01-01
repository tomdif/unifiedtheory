# A scalar Wilson cell test from the curvature of the log partition function

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Spectral conventions](WILSON_MOMENTUM_UPPER.md) · [Signed grid estimates](WILSON_ODD_GRID.md) · [Checks](scripts/wilson_cell_curvature.py) · [Record](data/wilson_cell_curvature.json)

A real Wilson action density is fully symmetric under signed coordinate permutations. The [orientation bound](WILSON_SOURCE_LIMIT.md) leaves this component open. For the elementary four-cell there is a separate finite-volume estimate. It works at the prescribed coupling in terms of a scalar curvature, and bounds the measure of exceptional couplings without any pressure hypothesis. It does not remove those exceptions at a prescribed bare coefficient.

**Subsequent results.** Under the pinned recursion estimates [the prescribed susceptibility](WILSON_VACUUM_LEADING.md) excludes these exceptional values on the selected reference cube. [The full plaquette result](WILSON_PLAQUETTE_LIMIT.md) also handles all orientations and macroscopic time slabs with the pressure and transfer hypotheses there.

## 1. The scalar estimate

Use the ordinary homogeneous $SU(2)$ Wilson torus of $n^4$ sites, $n\ge4$, coefficient $b\ge1$, probability Haar and fundamental half traces $W_p$. Put
$$
 f_n(b)=n^{-4}\log\int \exp\!\left(b\sum_p W_p\right),\qquad
 f_n''(b)=n^{-4}\operatorname{Var}\left(\sum_p W_p\right).
$$
The usual linear subtraction in the action leaves the second derivative unchanged. The uncentered cell mark is $A_x=\tfrac14\sum_{p\subset x+[0,1]^4}W_p$. There are 24 faces in this sum. Each plaquette belongs to four cells, so $\sum_x A_x=\sum_p W_p$.

At time zero let $G=\sum_{\mathbf x}w_{\mathbf x}(A_{(0,\mathbf x)}-\mathbb E A_{(0,\mathbf x)})$ with arbitrary complex coefficients on the spatial three-torus. Write $\nu_G$ for its finite-torus reflected transfer measure with the two one-tick rows **touching** at zero free gap, in signed tick energies. For $\theta\ge0$ we obtain
$$
 \boxed{\displaystyle
  \nu_G((-\infty,\theta])\le
        \left(\theta+\frac1{n-1}\right) f_n''(b)
                                  \sum_{\mathbf x}|w_{\mathbf x}|^2 .}   \tag{1}
$$
In particular the static contribution is included. If $n$ is even and the nonzero weights are on the even spatial subgrid, then
$$
 \boxed{\displaystyle
  \nu_G((-\infty,\theta])\le C b^2
        \left(\theta+\frac1{n-1}\right) f_n''(b)\, \mathbb E|G|^2.}        \tag{2}
$$
This also holds with a changed constant whenever the squared Euclidean norm of the resulting plaquette coefficients is at least a fixed positive fraction of $\sum |w_{\mathbf x}|^2$. In particular the uniform sum over all positions qualifies. The ordinary norm is used before reflection or heat evolution.

## 2. Why the zero Fourier mode suffices

Let $C(x)$ be the ordinary covariance of the cell mark with its translate, and take $\widehat C(k)=\sum_x e^{ik\cdot x}C(x)$ at the characters of the entire finite torus. We claim
$$
                       0\le\widehat C(k)\le\widehat C(0)=f_n''(b).
$$
The first inequality is variance positivity. For the second use any coordinate as the clock and Fourier transform in the other three. For each fixed transverse character the row mark is **even** under reflection in its center plane, which exchanges the two faces perpendicular to the clock. Reflection and conjugation give the adjoint row operator. Thus at each separation $1\le j<n$ the transverse Fourier covariance is nonnegative. Indeed it is a sum of absolute squares of centered row matrix entries times $\lambda_l^{j-1}\lambda_m^{n-j-1}$ with positive normalization, for eigenvalues of the physical positive transfer. This applies at $j=1$ because the two rows share only the boundary cut, and multiplication by observables on that cut is allowed. Replacing the remaining character by the trivial one increases the real Fourier sum. Repeat in each direction. The identity at zero follows by counting cells.

Let $G_j$ be the translate of $G$ by $j$ time steps. Spatial Fourier inversion and the preceding bound give
$$
       \sum_{j=0}^{n-1}\mathbb E[\overline G G_j]
                      \le f_n''(b)\sum_{\mathbf x}|w_{\mathbf x}|^2.
$$
For $j\ge1$ the same row expansion is $\int e^{-(j-1)E}\,d\nu_G(E)$, where $E=-\log(\lambda_l/\lambda_m)$ and the row weights at $j=1$ include $\lambda_m^{n-2}$. One may restrict to positive eigenvalues on the physical space. Possible zero modes of an unreduced transfer give nonnegative endpoint terms that can be discarded for an upper bound on finite energies. As $G$ is supported on a single time row, no estimate at a negative free gap is needed.

For $E\le\theta$ the sum of the heat factors over $1\le j<n$ is at least
$$
        \sum_{j=0}^{n-2} e^{-j\theta}\ge
                         \frac1{\theta+1/(n-1)} .
$$
Use $1-e^{-\theta}\le\theta$ and $e^{-(n-1)\theta}\le(1+(n-1)\theta)^{-1}$, or the limit at zero. Dropping the ordinary equal-time term now proves (1).

## 3. A uniform lower bound on the ordinary variance

For arbitrary complex coefficients on distinct plaquettes of the four-torus we have
$$
             \operatorname{Var}\left(\sum_p c_p W_p\right)
                          \ge c b^{-2}\sum_p |c_p|^2              \tag{3}
$$
with a numerical $c>0$. Here complex variance uses the absolute square. We give the details since a small ordinary norm would otherwise make (1) insufficient for (2).

Choose two opposite edges on each target plaquette. No other face contains both, since all periods are at least four. Color the targets so no Wilson face contains chosen links of two different targets of the same color. At most 577 colors suffice. Starting at one target, choose one of its four links, a face containing it, one of that face's four links and a target through the latter. This reaches at most $4\cdot6\cdot4\cdot6$ targets including itself. Use greedy coloring and pick a color carrying at least $1/577$ of $\sum |c_p|^2$. Condition on every link except the two chosen edges of each target of this color. The remaining blocks are independent because each interaction hits at most one. The sum of traces is a constant plus a sum of functions of the individual blocks.

In one such block write $\rho(x)$ for its conditional density, $x=(x_1,x_2)$ two unit quaternions. Starting from a random $x$ with this law, perturb the links independently given $x$ by
$$
       y_i=x_i\cos r+v_i\sin r,\qquad r=b^{-1/2},
$$
where $v_i$ is uniform on the hemisphere of the unit tangent sphere for which $v_i\cdot\nabla_i\log\rho(x)\ge0$. Choose any hemisphere for a zero gradient. The initial directional derivative of the log density is nonnegative. The absolute second derivative along the product path at unit speed on each link is at most $48b$ by the four-term square bound on each plaquette and six faces per link. Thus $\rho(x)\le e^{24}\rho(y)$. The hemisphere transition is bounded by four times the full-sphere transition. The latter preserves product Haar by spherical invariance. Integrating this comparison shows that the law of $y$ has density at most $4 e^{24}\rho(y)$.

Fix $x$. In the product probability space of the $v_i$, project the block sum onto the part centered separately in **both** variables. This kills every face except the target. Inverting an oriented quaternion and multiplying by the retained unit factors are real orthogonal maps. Thus the projected target is
$$
       c_p\sin^2(r)\,\langle v_1-\mathbb E v_1,O(v_2-\mathbb E v_2)\rangle
$$
for some orthogonal map $O$ of $\mathbb R^4$. On each three-dimensional tangent space the covariance of the hemisphere law is at least $I/12$. Its second moment is $I/3$ and its mean is the pole divided by two. The two tangent spaces after the orthogonal identification intersect in dimension at least two. Hence the squared moment of the centered inner product is at least $2/12^2=1/72$, by the trace of the product of the two covariance matrices.

The conditional variance under the perturbations therefore dominates $|c_p|^2\sin^4(r)/72$. Integrate in $x$ and use the density comparison on the squared deviation from the original block mean. Since $\sin r\ge r/2$, the original block variance is at least a numerical constant times $|c_p|^2 b^{-2}$. Add over the independent blocks and remove the conditioning to obtain (3).

Cells with lower spatial corners on the even subgrid have disjoint faces, so the squared coefficient sum is $24\sum|w_{\mathbf x}|^2/16$. For constant weights all overlaps add with the same phase. This proves (2).

The variance proof itself applies on rectangular periodic tori with all periods at least four. In particular it passes to any fixed finite collection of spatial plaquettes on the stationary cylinder by sending the time period to infinity.

## 4. The size of the exceptional set

The derivative $f_n'$ lies between $-6$ and $6$, so $\int_I f_n''(b)\,db\le12$ on **every** coefficient interval $I$. In particular outside a set of Lebesgue measure at most $12/B$, $f_n''(b)\le B$. This single exceptional set works for all choices of weights in (1)–(2) simultaneously.

For example take fixed physical side $P$, tick $a=P/n$, $\theta=aE_*$, and $b$ of order $\log n$. For any $0<\delta<1$ set $B=n^\delta$. The squared weight fraction in (2) is at most
$$
             C_{P,E_*}(\log n)^2 n^{-1+\delta}
$$
outside a set of length at most $12 n^{-\delta}$. For geometric even sizes $n_j$ and **any** central sequence $b_j$ of that order, almost every fixed offset $u$ in a bounded interval gives this estimate eventually at $b_j+u$, by summability of the exceptional lengths. One can even use $b_j+u n_j^{-\alpha}$ for any $0<\alpha<\delta$, since the exceptional lengths in $u$ are then at most $12n_j^{\alpha-\delta}$.

The exceptional sets may contain the prescribed $b_j$ at every size. The offset assertion does not transfer a continuum theory or its renormalization conditions between two choices of bare coefficient. Conversely a surviving fixed fraction at the specified coefficients would force $f_n''(b_j)\gtrsim n_j/(\log n_j)^2$ on that subsequence. This is a test on the actual partition sum, with no claimed pointwise upper bound ruling it out. The result also concerns one scalar density and its linear translates. It gives no uniform decay theorem for general scalar readings.

The [checks](scripts/wilson_cell_curvature.py) enumerate the faces and color conflicts on a periodic cube, test the tangent-space lower estimate and verify heat sums at signed transfer energies. The analytical estimates concern the full Wilson law.
