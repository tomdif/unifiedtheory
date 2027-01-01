# Tracking a bounded function of all the thermal probabilities

27 December 2026 (New York) · Proof for review · [Balanced spectral test](WILSON_LAG_BALANCE.md) · [Fisher bound](WILSON_DIAGONAL_FISHER.md) · [Exact-cube criterion](WILSON_EXACT_CUBE_CRITERION.md)

## 1. Fix the scale of the bounded test throughout a log interval

Use the rectangular extraction of [the Fisher estimate](WILSON_DIAGONAL_FISHER.md) and the [common-mass comparison on an arc](WILSON_BRIDGE_GRADIENT.md#1-a-square-root-in-the-speed-of-a-pair-law). Let $\theta=\log P$ and take an interval $J=[u,v]$ of length at most 1 sufficiently far above the reference, including for the clocks down to $P/64$. Use ordered thermal probabilities $p_i(\theta)>0$ and set
$$
    W_i=-\log p_i,\qquad
    H=\mathbb E_p W,\qquad
    \mathcal I=\sum_i\dot p_i^2/p_i .
$$
Here $W_i=X_i+Y(P)$ in terms of the dimensionless energy and the log thermal trace. Take
$$
   B\ge1+\sup_{u-\log4\le y\le v}H(y),\qquad
         M=65 B,\qquad L=1024\sqrt M .
$$
These constants stay **fixed over $J$**. For each point let $m=m(\theta)$ be the unique real solution of
$$
        \mathbb E_p T=0,\qquad T_i=\tanh((m-W_i)/L).
$$
Existence and uniqueness follow from strict monotonicity and the two limits at infinity.

At a cube of $s$ ticks with $16\mid s$ take the supremum of the opposite covariance of a real symmetric test of two complete cuts, at lag $s/4$, with absolute value at most one. More precisely use
$$
     \operatorname{Cov}(f(X_0,X_{s/4}),f(X_{s/2},X_{3s/4})).
$$
Here $X_t$ denotes the cut record, independently of the energy notation. Use the actual ordinary periodic law with all sectors. The test is invariant under gauge transformations on each cut separately. For the present argument one can impose simultaneous spatial symmetries as in [the lag estimate §2](WILSON_LAG_BALANCE.md#2-two-opposite-signs-from-the-same-kernel). Suppose the lower limit of these suprema at physical size $e^\theta$ is at most $D(\theta)$. Then
$$
                        \mathbb E_p T^2\le21D(\theta).              \tag{1}
$$

Indeed $Y_P(P/4)\le64 B<M$ by the [pressure estimate (3)](WILSON_CUBE_CURVATURE.md#2-the-entropy-bound). At this fixed size the still earlier trace at $P/64$ has a finite bound by the extraction, however large. At the mesh choose an even integer displacement no greater than $s/(512\sqrt M)$ and within two of it. The [bridge estimate (2)](WILSON_BRIDGE_GRADIENT.md#1-a-square-root-in-the-speed-of-a-pair-law) gives common mass at least $7/8$. The [balanced bound (1)](WILSON_LAG_BALANCE.md#1-a-clipped-second-moment) gives $16/(7/8)^2<21$ times the tested covariance. Its multiplier coefficient tends to $1/L$ and the shift from energy to $W_i$ is constant in the index. Along a subsequence realizing the lower limit, convergence of the ordered probabilities with their total mass implies convergence of the bounded balancing expectations at each trial center. Strict monotonicity brackets the zeros, so the centers converge as well. This proves (1).

## 2. The derivative uses the centered score

For $D(\theta)\le10^{-3}$ one has
$$
 \boxed{\displaystyle
   |H-m|\le50000 B\sqrt{D(\theta)},\qquad
   |\dot m|\le40000\sqrt{B D(\theta)}\sqrt{\mathcal I(\theta)}
                       \quad\text{almost everywhere for the derivative}.} \tag{2}
$$
To see the first estimate,
$$
       \mathbb E_p e^{3W/4}
             =\sum_i p_i^{1/4}=e^{Y_P(P/4)-Y_P(P)/4}\le e^{64B}.
$$
Thus $\|(W-96B)_+\|_2^2\le(32/9)e^{-8B}$ by integrating the exponential tail, and $\|W\|_2\le100 B$. Use $|z|\le(1+|z|)|\tanh z|$, which follows from $e^{2|z|}\ge1+2|z|$. Consequently
$$
 |H-m|\le\mathbb E|W-m|
       \le(L+100 B+B+|H-m|)\sqrt{21D}.
$$
Use $L\le8256\sqrt B$, $B\ge1$ and absorb the final term.

For the second estimate, let $s_i=\dot p_i/p_i$. The ordered lists have the differentiability and local summability properties in [§2 of the Fisher argument](WILSON_DIAGONAL_FISHER.md#2-ordering-and-derivatives). The balancing mean is locally Lipschitz in $\theta$ uniformly on bounded sets of centers, since its summands have derivatives bounded in absolute value by $(1+1/L)|\dot p_i|$ at fixed center. At the balanced center the derivative in $m$ is $(1-\mathbb E T^2)/L>0$. This derivative is continuous by uniform convergence on compact sets. Hence the center is locally Lipschitz by bracketing and the mean-value theorem. Differentiating at common differentiability points gives
$$
     \dot m(1-\mathbb E T^2)=-\mathbb E_p[s_i(L T_i-T_i^2)] .
$$
The constant part of the derivative of the hyperbolic tangent dropped out because $\mathbb E_p s_i=0$. It follows that
$$
        |\dot m|\le\frac{(L+1)\sqrt{21D}}{1-21D}\sqrt{\mathcal I}.
$$
This proves (2). Using the derivative of the ordinary entropy here would introduce the untruncated variance. A very small probability at a large energy can defeat that substitution.

## 3. Integrating over a fixed window

If $D\le10^{-3}$ on $J$, the change of the center from $u$ to any point in $J$ is bounded by
$$
          1.08\cdot10^6 B\left(\int_J D(\theta)\,d\theta\right)^{1/2}.
                                                                    \tag{3}
$$
Indeed apply Cauchy–Schwarz and [the Fisher bound (2)](WILSON_DIAGONAL_FISHER.md#1-statement), using $\sqrt{708}<27$. If $D\le d^2$ on $J$, (2) at the two ends and (3) yield
$$
             |H(y)-H(u)|\le1.2\cdot10^6\,B\,d
                   \qquad (u\le y\le v).                            \tag{4}
$$
A dense set of successful tests with the same $d$ suffices for (4) since the left side of (1) is continuous. There is no need for a fine grid chosen in proportion to the size of the entropy.

There is a stronger way to use (3) if the averages are smaller than the pointwise bounds. One may hold $B$ at its final value for a **whole string** of log intervals. On interval $j$ use $B_j$ for the entropy bound in the Fisher estimate, keeping $B$ for the test. The change over that interval is at most
$$
       1.08\cdot10^6 \sqrt{B B_j}
                  \left(\int_{J_j}D(\theta)\,d\theta\right)^{1/2}.   \tag{5}
$$
The endpoints in (2) then need to be used only at the initial size and at the largest entropy. The [criterion](WILSON_EXACT_CUBE_CRITERION.md) uses this procedure.
