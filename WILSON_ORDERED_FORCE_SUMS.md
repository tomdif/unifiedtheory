# An ordered estimate on Wilson force sums

28 December 2026 · Analytic proof for review · [Green corrections](WILSON_PAIRED_FORCE_ROTATION.md) · [Averaged paths](WILSON_AVERAGED_DETOURS.md) · [Checks](scripts/wilson_path_rigidity_checks.py)

## 1. A triangular integration by parts

For the actual Wilson price $S$ write $J_k=D_k S$ in the left multiplication frame at link $k$. Take ordered slots $k_1,\ldots,k_m$ and real matrices $T_j$ from color to a common Euclidean space. Let
$$
    X_j=\sum_{a\le j}T_a J_{k_a},\qquad X_0=0,\qquad
              \|T_j\|_{\rm op}\le t_j,\quad B^2=\sum_j t_j^2
$$
with deterministic upper bounds. Suppose $T_j$ and $X_{j-1}$ are measurable off the coordinate $k_j$. They may be nonlinear or discontinuous in the other coordinates. For any scalar or vector weight $f$ in the first Sobolev space put $F=\|f\|_2^2$ and $E=\sum_j\|D_{k_j} f\|_2^2$. Then
$$
  \boxed{\displaystyle
       \max_{j\le m}\mathbb E|f|^2|X_j|^2
                     \le B^2(36 F/\beta+16 E/\beta^2).}             \tag{1}
$$
No probabilistic independence of the force sequence or of the weight is assumed.

Indeed the difference of consecutive squared norms is $J_{k_j}\cdot T_j^\top (X_j+X_{j-1})$. Integrate the force by parts with $|f|^2$ inserted. Only $J_{k_j}$ in $X_j$ and the weight require differentiation. In the trace against $T_j^\top T_j$ only the symmetric derivative of $J_{k_j}$ enters. This equals the round Hessian of the one-link price, a multiple of the identity with eigenvalue $\operatorname{Re}(U_{k_j}\overline{\Sigma_{k_j}})$ at most six, since the price is a constant minus a linear coordinate function on the sphere. The trace thus costs at most $18t_j^2$. The left multiplication fields have zero Haar divergence.

Write $P^2$ for the maximum on the left of (1). After summing to a maximizing index the contributions from differentiating $|f|^2$ are at most
$4 P\sum_j t_j\|D_{k_j} f\|_2$ by Cauchy–Schwarz. Thus
$$
               \beta P^2\le 18B^2 F+4P B\sqrt E ,
$$
which gives (1) by Young's inequality. All integrations can be made conditionally on the exterior of $k_j$, so no other derivatives of $T_j$ are needed. Approximation at fixed mesh suffices for the Sobolev weights.

## 2. Rows built using shortest paths

For one root use a box inside the radius-$R$ ball with a chosen scale $m\ge2$. Take any deterministic shortest path on the cover to each slot tail. One can also make local replacements within a fixed distance of each step. In a row at output $l$, allow input coefficients bounded by
$$
                   t_{lk}\le C (1+|x_l-x_k|)^{-2} p_l p_k,          \tag{2}
$$
where $0\le p_k\le1$. The unweighted finite support case takes $p_k=\mathbf1_{\{|x_k|\le m\}}$. Another choice is $p_k=\exp(-c|x_k|/m)$, with $x_k$ measured from the root. Midpoints and tails in such bounds are interchangeable up to constants. The following conditions describe the dependence that is used.

* Apart from an exceptional subset $I_l$, the row can be factored as $T^{\rm out}_l\sum_{k\notin I_l}T_{lk}J_k$, with $\|T^{\rm out}_l\|\le1$. The output factor may use any links. The input $T_{lk}$ satisfies (2), omits $k$, and uses only links within a fixed distance of the shortest input path to $k$. This includes an input path locally detoured to avoid $l$ and $k$, as well as normalized or clipped averages of such products.
* The exceptional part is bounded pointwise in norm by $C\sum_{k\in I_l} t_{lk}|J_k|$ with $\sum_{k\in I_l} t_{lk}\le C p_l$. In particular take the diagonal and all links within fixed distance of the output path. The sum converges uniformly along such a tube since the remaining length of a shortest path is the remaining distance in sum norm. The diagonal [pole formula](WILSON_PAIRED_FORCE_ROTATION.md#2-diagonal-terms-without-a-pole-denominator) has norm bounded by twice the coefficient norm times $|J_l|$.

Sort the inputs by increasing sum distance of the tail from the root, splitting into a fixed number of classes to apply (1). Specifically color links by tail coordinates modulo a large fixed integer and orientation, so that links in a class are separated by more than any of the local stencil diameters. Use lifted coordinates in the ball, which is far from its periodic copies. For an earlier input $k'$ in the same class, a link from the input neighborhood of its path at radius at least that of $k'$ must be within bounded distance of its endpoint. This follows by subtracting the radius reached on the shortest path from the endpoint radius. Thus $k$ cannot belong to any earlier input neighborhood, and $J_{k'}$ also omits $k$. This proves the exact triangular hypothesis including ties.

For either profile in (2), $\sum_k t_{lk}^2\le C p_l^2\log(2+m)$ by dyadic shells centered at $l$. Up to distance $m$ use four-dimensional counting. Beyond $m$ use the bound $C/m^4$ for the inverse fourth power and $\sum_k p_k^2=O(m^4)$. Apply (1) class by class to the ordinary part, then the singleton case of (1) and the triangle inequality in weighted $L^2$ to the exceptional part. Writing $Z_l$ for the combined row gives
$$
       \mathbb E |f|^2 |Z_l|^2
           \le C p_l^2 \log(2+m)
                    \left(F/\beta+\sum_k\|D_k f\|^2/\beta^2\right).
$$
Consequently, since $\sum_l p_l^2/w_l\le C m^2$ in the support,
$$
   \boxed{\displaystyle
       \mathbb E |f|^2\|W^{-1/2}Z\|^2\le
         C m^2\log(2+m)\left(F/\beta+\sum_k\|D_k f\|^2/\beta^2\right).} \tag{3}
$$
Here $W$ repeats the weights $w_l$ on velocity components. This uses a squared sum of input coefficients in the ordinary part. Replacing the signed forces by their sizes at the outset would lose powers of $m$.

## 3. A longer necessary range

Under the assumptions of [the single-path theorem](WILSON_SINGLE_PATH_OBSTRUCTION.md#1-result), consider rows satisfying these hypotheses with support or exponential scale $m$. If
$$
                   m^2\log(2+m)\log\beta=o(\beta),
$$
then the normalized squared residual of the [paired-force test](WILSON_PAIRED_FORCE_ROTATION.md#3-a-concrete-residual-test) satisfies
$$
                   \liminf(\log\beta)\mathcal D\ge4\pi^2 .         \tag{4}
$$
Indeed apply (3) at each root to $f_i$, sum and use the derivative hypothesis. The normalized mean squared size of the correction is $o(1/\log\beta)$. The distance to the set of gauge velocities is 1-Lipschitz in the inverse-weight norm. For the zero correction its squared distance is at least the [capacity floor](WILSON_GAUGE_CAPACITY_FLOOR.md#1-capacity-lower-bound) with high probability, transferred from $|c_i|^2$ to $|f_i|^2$ by their squared-distance assumption. The reverse triangle inequality in the selecting $L^2$ norm proves (4).

Thus the earlier [sixth-power range restriction](WILSON_ROOTED_FORCE_PAIRS.md#3-a-range-requirement-for-all-the-allowed-force-corrections) strengthens to a square with logarithmic factors for these ordered rows. This conclusion also holds for deterministic convex averages that obey (3) by Jensen, with the same constants. It does not assert sufficiency of any longer range.
