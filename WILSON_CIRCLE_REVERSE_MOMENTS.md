# Reverse moments for total frequency under product circle tilts

27 December 2026 · Proof for review · [Weighted derivative](WILSON_WEIGHTED_CIRCLE_DEGREES.md) · [Face application](WILSON_PLAQUETTE_DERIVATIVE_BUDGET.md)

## 1. Claim

On any finite product of circles with independent tilts
$$
       d\nu_i=Z_i^{-1}\exp(r_i\cos(t_i-\alpha_i))\,dt_i,\qquad r_i\ge0 ,
$$
let $p$ be a scalar trigonometric polynomial of total frequency at most $d$, i.e. supported on $\sum_i|k_i|\le d$. With a universal $C\ge1$,
$$
 \|p\|_4\le C^d\|p\|_2,\qquad
 \|p\|_2\le C^{2d(2-s)/s}\|p\|_s \quad(1\le s\le2).                  \tag{1}
$$
The second estimate follows by interpolating $L^s$ with $L^4$ at $L^2$, using weight $s/(4-s)$ on $L^s$. The constants are uniform in all tilt amplitudes including zero.

## 2. One circle

By translation take $\alpha=0$ and angles in $[-\pi,\pi]$. With $R=1+r$ the density has bounds
$$
        c\sqrt R\, e^{-C R t^2}
                     \le d\nu/dt\le C\sqrt R\, e^{-c R t^2}.          \tag{2}
$$
Use the two quadratic bounds for $1-\cos t$ and normalize by integrating, enlarging constants on $0\le r\le1$.

For degree $j\ge1$, set $\delta=\min(1,\sqrt{j/R})$. On $[0,\delta]$ the lower bound in (2) is at least $c\sqrt R\,e^{-Cj}$. In the [interpolation proof](WILSON_RANDOM_TARGET_ROTATION.md#3-interpolation) use these nodes but evaluate at $e^{it}$ instead of $-1$. The numerator of each Lagrange polynomial is at most $(|t|+\delta)^{2j}$. Since $\delta\sqrt R\ge1$, this gives
$$
             |p(t)|\le C^j(1+|t|/\delta)^{2j}\|p\|_2 .
$$
The expectation of $(1+|t|/\delta)^{8j}$ is at most $C^j$. When $\delta=1$ use $|t|\le\pi$, and otherwise use (2) with $y=\sqrt R t$ and bound $(1+|y|/\sqrt j)^{8j}e^{-c y^2/2}$ by the $j$-th power of the finite maximum of $(1+|z|)^8 e^{-c z^2/2}$. Thus $\|p\|_4\le C_0^j\|p\|_2$, with equality for constants at $j=0$ in this bound.

## 3. Tensorization with a total budget

Use the nested weighted orthogonal blocks $H_j$ of [the derivative proof](WILSON_WEIGHTED_CIRCLE_DEGREES.md#2-a-trace-identity-in-one-variable). On a finite sum of them write $T$ for the operator multiplying $H_j$ by $\lambda^j$, where $\lambda>0$ is a small numerical constant. Then
$$
                             \|T p\|_4\le\|p\|_2 .
$$
Indeed decompose $p=a+p_+$ into its mean and mean-zero part. The triangle inequality and Cauchy over $j\ge1$ give
$$
    \|T p_+\|_4\le\left(\sum_{j\ge1}(\lambda C_0)^{2j}\right)^{1/2}
                         \|p_+\|_2\le\tfrac14\|p_+\|_2 .
$$
For mean-zero $v$, the expansion of $|a+v|^4$ gives
$$
 \mathbb E|a+v|^4\le |a|^4+6|a|^2\|v\|_4^2+4|a|\|v\|_4^3+\|v\|_4^4.
$$
Substituting $v=T p_+$ bounds this by $(|a|^2+\|p_+\|_2^2)^2$ by the elementary product inequality.

The product of these $T$'s is still a contraction from $L^2$ to $L^4$ on finite tensor spans. For two factors apply the estimate in the second variable first, exchange $L^4_x L^2_y$ for the larger $L^2_y L^4_x$ by the triangle inequality for squared moduli, then apply the first estimate. Iterate. As in the derivative proof, the ordinary total-frequency subspace is the orthogonal sum of the weighted tensor blocks with $|j|_1\le d$. On this sum the inverse multiplier has $L^2$ norm at most $\lambda^{-d}$. This proves (1).

## 4. Gradient for the original Wilson marginal

For a polynomial $g$ of total degree at most $d$ in real entries of spatial links, let $\nabla g$ be the vector of the three derivatives per link. For $1\le s\le2$ in any of the Wilson slice laws of [the one-slice proof](WILSON_PREDICTABLE_SLICE_GRADIENTS.md),
$$
       \|\ |\nabla g|\ \|_s\le
        27(d+2\sqrt{12db})\, C^{2d(2-s)/s}\|g\|_s .                 \tag{3}
$$
Indeed use one of the 27 families there and condition on all retained coordinates and the exterior, obtaining the independent tilted circles of amplitude at most $6b$. The conditional $L^s$ norm of the length of that part of the gradient is bounded by its conditional $L^2$ norm, then by the [weighted derivative estimate (1)](WILSON_WEIGHTED_CIRCLE_DEGREES.md) times the conditional $L^2$ norm of $g$. Use (1) before integrating the $s$-th powers, then sum over the families. This proves (3) without requiring a reverse moment bound for the whole interacting law. In particular for $d\le 4m$ and $2-s\le 1/(2m)$ the exponential factor is bounded by an absolute constant.
