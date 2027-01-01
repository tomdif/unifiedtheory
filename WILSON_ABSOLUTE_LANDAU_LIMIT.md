# Local fluctuations in a global minimizing Wilson gauge

29 December 2026 · Analytic argument for review · [Periodic extension](WILSON_GLOBAL_QUATERNION_GAUGE.md) · [Fixed patches](WILSON_PROJECTED_PATCH_FRAMES.md) · [Averaging over anchors](WILSON_OVERLAPPING_COLOR_FRAMES.md) · [Local curl law](WILSON_LOCAL_CURL_LIMIT.md)

## 1. Statement and convention

Take the homogeneous periodic four-dimensional $SU(2)$ Wilson lattice with $\beta\to\infty$ and shortest period $p_*$ satisfying $p_*/\sqrt\beta\to\infty$. Use the fundamental quaternion links and probability Haar. Let $V$ denote the number of sites, and put
$$
     g(p)_j=e^{ip_j}-1,\qquad \omega(p)=|g(p)|^2,\qquad
     G_4=\int_{[-\pi,\pi]^4}\frac{d^4p}{(2\pi)^4\omega(p)} .
$$
The following argument gives
$$
 \boxed{\displaystyle
         \frac{\beta}{V}\min_{u}\sum_{e=(x,y)}
               |1-u_x U_e u_y^{-1}|^2\ \longrightarrow\ 9G_4
                                \quad\text{in } L^1.}               \tag{1}
$$
The sum has one positive bond per site and direction. The gauges are periodic vertex quaternions. This is the absolute minimum over all gauges.

Choose any measurable minimizer, translate the resulting field by a uniform independent lattice translation, and apply a common independent Haar conjugation. Call its links $W$. The field $A_e=\sqrt\beta\operatorname{Im} W_e$ converges on every fixed finite list, in law and second moments, to a centered stationary Gaussian vector field with three independent colors and one-color matrix symbol
$$
           \boxed{\displaystyle
                 \frac1{\omega(p)}
                    \left(I-\frac{g(p)g(p)^*}{\omega(p)}\right).}    \tag{2}
$$
The convention uses forward differences based at the starting sites. In particular the result is independent of the choice among absolute minima after the indicated randomizations. The same conclusion holds for fields attaining the minimum up to an expected $o(V/\beta)$ in the unscaled sum. This is a fixed-link ultraviolet statement. Its Gaussian covariance does not give a mass or masslessness at fixed physical distances.

## 2. Approximate quaternion frames on larger patches

Choose integers $m$ with $\sqrt\beta\ll m$, $m\log(2m)=o(\beta)$ and $1000 m<p_*$. All auxiliary choices can be made along any sequence satisfying the hypotheses. Write $\nabla_U F(x,\nu)=F(x)-U_{x,\nu}F(x+\hat\nu)$ for quaternion vertex fields. We first obtain contractions $F(x,y)$ on a cube of radius $2m$ about $y$, with
$$
 \begin{aligned}
       &|F|\le1,\qquad \sup_x\mathbb E(1-|F(x,y)|)^2=o(1),\\
       &\sup_x\beta\sum_\nu\mathbb E|\nabla_U F(x,\nu;y)|^2
                                                    \le 9G_4+o(1).
 \end{aligned}                                                       \tag{3}
$$
Only internal bonds are summed. We will need uniform integrability of those scaled squared differences as well.

Use the quaternion version of [the projected frame](WILSON_PROJECTED_PATCH_FRAMES.md#2-construction-by-the-open-projection) on a fixed cube of radius $s_0$. For explicitness take the coordinate path $p_x$ from $y$ to $x$ and $a_e=\sqrt\beta\operatorname{Im}(p_x U_e p_{x'}^{-1})$. With $\Pi$ the open cycle projection onto divergence-free link lists, solve $D h=(I-\Pi)a$, $h_y=0$, and put $F_{s_0}(x,y)=p_x^{-1}\exp(-h_x/\sqrt\beta)$. Then for this fixed cube,
$$
 \begin{aligned}
 \limsup_{\beta\to\infty}\ \sup_x
       \beta\mathbb E|F_{s_0}(x,y)-p_x^{-1}|^2 &\le C s_0\log(2s_0),\\
 \lim_{\beta\to\infty}\frac{\beta}{(2s_0-1)^4}
      \sum_{e\text{ internal}}\mathbb E|\nabla_U F_{s_0}(e;y)|^2
                &=\frac{3\operatorname{Tr} C_{2s_0+1}^{\infty}}{(2s_0-1)^4}
                     \ \longrightarrow\ 9G_4 .                    \tag{4}
 \end{aligned}
$$
Indeed $h_x$ is the negative path sum of $\Pi a$ by prefix consistency. Use the [segment bound](WILSON_PROJECTED_PATCH_FRAMES.md#3-controlling-a-segment-in-the-projected-field) for its limiting second moment. The scaled quaternion edge discrepancies, in the new frames, tend to the projected Gaussian with covariance $C^\infty$ in each color, by the local curl law and the first-order exponential expansion there. For the fundamental squared chord the coefficient per color is one. The [cycle trace](WILSON_CYCLE_COVARIANCE_TRACE.md#1-the-compressed-covariance) gives the final limit. At each fixed $s_0$ the scaled differences have bounded fourth moments by the fixed fillings and face moments, and their limiting fourth moments are uniformly bounded even as $s_0$ increases. Indeed the open inverse domination in the segment bound gives a diagonal at most $C$ uniformly by summing the open Dirichlet/Neumann modes $C(2s_0+1)^{-4}\sum_{n\ne0} (2s_0+1)^2/|n|^2$ over indices of size $O(s_0)$.

Choose $s_0\to\infty$ sufficiently slowly to keep (4) with vanishing energy error, the uniform fourth-moment bound and $s_0\ll m$. Double by
$$
          F_{2s}(x,y)=\sum_z w_s(x-z)F_s(x,z)P(z,y),\quad
       w_s(z)=(2s-1)^{-4}\mathbf1_{\{|z|_\infty\le s-1\}},
$$
where $P(x,y)$ is coordinate transport from the frame at $y$ to that at $x$, equal to $p_x^{-1}$ with the convention above. Convexity preserves contraction. Sorting the two paths into one uses a bounded number of [coordinate rectangles](WILSON_OPEN_PATHS.md#1-result) of lengths $O(s)$, so
$$
             \|P(x,z)P(z,y)-P(x,y)\|_2
                                    \le C\sqrt{s\log(2s)/\beta}.
$$
Here and in the rest of this section $\|\cdot\|_2$ for a single random quantity denotes its probability norm. Iteration gives this same bound up to constants on $\|F_s-P\|_2$.

Apply a covariant difference to the doubling formula. The main part is the same weighted average of $\nabla_U F_s$ times the right quaternion factors. The term differentiating the weights can subtract $P(x',y)$ from the output at $x'$ before summing. Its scaled $L^2$ norm is at most $C\sqrt{\log(2s)/s}$ by the path estimate and $\sum_z|w_s(x-z)-w_s(x'-z)|=2/(2s-1)$. At the first doubling Jensen and translation bound the scaled main squared energy summed in all four directions by the second line of (4). Subsequent weighted averages are contractions in the supremum of these vector $L^2$ norms. The sum of the errors through all doublings is $o(1)$. This gives (3) at the first radius at least $2m$, as in [the adjoint calculation §3](WILSON_OVERLAPPING_COLOR_FRAMES.md#3-energy).

Moreover the main part iterated all the way from $s_0$ has uniformly bounded scaled fourth moments by Jensen and unit right factors. The total remaining scaled error is $o(1)$ in $L^2$ uniformly in positions. This proves the uniform integrability needed in (3) without a rate of moment convergence in the first patch.

## 3. Producing an actual periodic gauge without excess leading energy

Partition each circle into consecutive intervals of lengths $m$ to $2m$. In each product box use (3) at its center. Multiply its quaternion field by a scalar cutoff which is zero on boundary sites, one outside a boundary layer of width $l=\lceil\sqrt\beta\rceil$, and linear in maximum-norm distance to the boundary until then. This defines a single periodic quaternion contraction $B_x$. At a uniformly sampled site (and each outgoing direction),
$$
   |B_x|\to1\text{ in probability},\quad
   \beta\sum_\nu \mathbb E|\nabla_U B(x,\nu)|^2\le 9G_4+o(1)
$$
and the scaled squared differences are uniformly integrable. Indeed the seam edges are zero at both ends and the additional scaled squared energy is $O(\beta/l^2)$ on a fraction $O(l/m)=o(1)$. Use the triangle inequality in the summed norm and (3).

Write $G_x$ for the **inverse** of the unit gauge at $x$ given by [the periodic extension](WILSON_GLOBAL_QUATERNION_GAUGE.md#1-result). Then $\mathbb E|\sqrt\beta\nabla_U G|^3\le C$. Take one independent standard four-vector $Z$, viewed as a quaternion. For fixed $0<\tau<1$ put
$$
      L_x=B_x+\tau G_x Z,\qquad
                         F_x=L_x/|L_x| .
$$
This single Gaussian is common to the whole torus. The inverses of the $F_x$ are a periodic unit gauge. For nonzero quaternions $a,b$ one has
$$
         \left|\frac{a}{|a|}-\frac{b}{|b|}\right|^2\le |a-b|^2/(|a||b|).
$$
In fact subtract $(|a|-|b|)^2$ from the numerator on the right for equality.

Here is a precise estimate on the normalization. At an edge $e=(x,y)$ and conditionally on all data except $Z$, write
$$
    u_e=\mathbb E_Z\frac1{|L_x||L_y|},\qquad
    v_e=\mathbb E_Z\frac{|Z|^2}{|L_x||L_y|}.
$$
Both are bounded by $C/\tau^2$ by Cauchy and Gaussian integration. Indeed the inverse square is locally integrable in dimension four, and the Gaussian density times $1+|Z|^2$ is bounded and integrable. On $|B_x|,|B_y|\ge 1-\delta$, for fixed $\delta<1/2$,
$$
       u_e\le (1-\delta)^{-2}+o_{\tau\downarrow0}(1),\qquad v_e\le C.
$$
For each endpoint restrict first to $|\tau Z|\le1/4$, using the uniform Lipschitz bound on the inverse square away from zero there. On the complement use half the Gaussian exponent to pay $e^{-c/\tau^2}$ times the previous inverse-moment bound.

By the triangle inequality the square root of the scaled mean energy of $F$ is at most
$$
   \left(\beta\,\mathbb E\sum_\nu u_e |\nabla_U B(e)|^2\right)^{1/2}
    +\tau\left(\beta\,\mathbb E\sum_\nu v_e |\nabla_U G(e)|^2\right)^{1/2}.
$$
At fixed $\delta,\tau$ the complement of the good endpoint event has vanishing contribution by uniform integrability. Send $\beta\to\infty$, then $\tau\downarrow0$, then $\delta\downarrow0$. This proves the expected limsup in (1). The perturbation uses the baseline gauge to control the cost on sites where $B$ has small norm.

## 4. Recovering the field from its curl

For any of the stated near-minimizing gauges the expected scaled energy per site has limsup at most $9G_4$. After uniform translation the fields $A$ therefore have bounded second moments. Take a subsequential limit on finite lists, using tightness on the countable lattice. Its law is stationary. The curl of the limit has the Gaussian law of [the rooted Wilson curl](WILSON_LOCAL_CURL_LIMIT.md#1-statement). To check this, on a fixed patch parallel transport each face to the origin along a fixed path in $W$. The transported face list is the corresponding original transported list conjugated by the gauge at that origin and the common independent Haar variable. Their product is Haar conditional on the original field, minimizer and translation. The limiting rooted law is rotation invariant. All fixed paths in $W$ tend to one in probability, so removing the transport costs $o_{\Pr}(1)$ on the tight scaled faces. Expanding the face products gives $dA$ up to an error vanishing in $L^1$ by the chord second moments. No independence between a minimizer and the plaquettes is being assumed.

Let $Z_0$ be this limiting curl, with covariance the projection onto the image of free curl for each color. The minimum second-moment stationary primitive has Fourier multiplier $d(p)^*/\omega(p)$ applied to $Z_0$. Here is one way to see both existence and minimality. Use the bounded polynomial approximations
$$
      B_N=d^* \sum_{l=0}^{N-1}(I-\Delta/16)^l Z_0/16 .
$$
They converge in probability-space $L^2$ at each link to a Gaussian field $B_\infty$ with symbol (2) by dominated convergence using $1/\omega\in L^1$. Its curl is $Z_0$. In the stationary inner product per site, $B_N$ is orthogonal to $A-B_\infty$ by translation and the zero curl of that difference. This uses $d^*$ as the sum of backward differences and so needs no decay of correlations. Consequently
$$
       \mathbb E\sum_\nu|A(0,\nu)|^2
            = 9G_4+\mathbb E\sum_\nu|A(0,\nu)-B_\infty(0,\nu)|^2 .
$$
The coefficient counts three transverse polarizations in the Euclidean four-dimensional link space per color. Lower semicontinuity and the limsup force equality and give (2), convergence of second moments and vanishing expected loss in replacing the scaled chord squares by imaginary-part squares. This also proves convergence of the expected minimum in (1).

## 5. Convergence of the per-site minimum in mean absolute error

The local nonnegative scaled energy has convergence in distribution and first moment by §4, hence is uniformly integrable. For each fixed averaging cube, Jensen bounds the expected absolute deviation of the full average from $9G_4$ by that of the cube average at a uniform translate. Take the lattice limit first, obtaining the expected absolute deviation of the corresponding Gaussian energy average. The Fourier density in (2) is integrable, so the covariances tend to zero at infinity. Gaussian fourth moments give decay of the energy covariance, and its average over pairs in an increasing cube tends to zero. Thus the Gaussian averages converge in $L^2$ to $9G_4$, proving (1).

The observable in (1) is the mean gauge cost of the **fundamental** links. The limit in (2) does not purport to construct a gauge-dependent field at finite physical separation or to give a positive lower bound on the gauge-invariant spectrum.

